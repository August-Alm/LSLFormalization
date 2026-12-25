import Formalization.RankReturn

namespace LSL.Source.Scott.Environment.Formation

def Apart (region target : Addr) := ∀ addr, region <:+ addr → ¬ target <:+ addr

theorem Apart.argument {call region target : Addr} (arg : Dir.arg :: call <:+ region)
    (fn : Dir.fn :: call <:+ target) : Apart region target := by
  intro addr left right
  obtain ⟨xs, hx⟩ := arg.trans left
  obtain ⟨ys, hy⟩ := fn.trans right
  have eq := congrArg List.reverse (hx.trans hy.symm)
  simp at eq

theorem Provenance.of_regions {t ranks childAddr fresh target} (regions : List Addr)
    (apart : ∀ region ∈ regions, Apart region target)
    (origin : ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr →
      ranks binderAddr = ranks target → ∃ region ∈ regions, region <:+ addr) :
    Provenance t ranks childAddr fresh target := by
  intro addr mem binderAddr hit tie
  obtain ⟨region, member, below⟩ := origin addr mem binderAddr hit tie
  exact .inr (apart region member addr below)

theorem Provenance.append {t ranks childAddr left right target} :
    Provenance t ranks childAddr (left ++ right) target ↔
      Provenance t ranks childAddr left target ∧ Provenance t ranks childAddr right target := by
  simp [Provenance, List.mem_append, or_imp, forall_and]

private theorem increase {t start next addr} (step : pstep t start = .next next)
    (more : start.hist.count addr < next.hist.count addr) :
    start.pos = .down addr ∧ ∃ target, binderOf t addr = some target := by
  obtain ⟨pos, tape, log, hist⟩ := start
  change hist.count addr < next.hist.count addr at more
  cases pos with
  | up path =>
    cases path with
    | nil => cases step
    | cons edge path =>
      cases edge with
      | body => cases step; simp at more
      | arg => cases log <;> cases step; simp at more
      | fn =>
        cases tape with
        | nil => cases step
        | cons item rest => cases item <;> cases step <;> simp at more
  | down path =>
    cases sub : t.sub path with
    | none => simp [pstep, sub] at step
    | some term =>
      cases term with
      | app => simp [pstep, sub] at step; subst next; simp at more
      | var index =>
        cases bound : binder path index <;> simp [pstep, sub, bound] at step
        subst next
        by_cases eq : path = addr
        · subst addr; simp [binderOf, sub, bound]
        · simp [eq] at more
      | lam =>
        cases tape with
        | nil => simp [pstep, sub] at step
        | cons item rest =>
          cases item with
          | q => simp [pstep, sub] at step; subst next; simp at more
          | p exit =>
            by_cases hit : binderOf t exit.occ = some path
            · cases pop : popNewest t path hist with
              | none => simp [pstep, sub, hit, pop] at step
              | some pair =>
                obtain ⟨found, remaining⟩ := pair
                by_cases eq : found = exit.occ <;> simp [pstep, sub, hit, pop, eq] at step
                subst next
                change hist.count addr < remaining.count addr at more
                rw [(pop_perm pop).1.count_eq addr, List.count_cons] at more
                omega
            · simp [pstep, sub, hit] at step

def Visited (t : Term) (start last : PState) (addr : Addr) :=
  ∃ mid next, PReach t start mid ∧ mid.pos = .down addr ∧ pstep t mid = .next next ∧ PReach t next last

theorem returned_visit {t start last fresh} (run : PReach t start last)
    (hist : last.hist = fresh ++ start.hist) {addr} (mem : addr ∈ fresh) : Visited t start last addr := by
  have more : start.hist.count addr < last.hist.count addr := by
    rw [hist, List.count_append]
    have positive := List.count_pos_iff.mpr mem
    omega
  clear hist mem
  induction run with
  | refl => exact False.elim (Nat.lt_irrefl _ more)
  | @head first mid last step rest ih =>
    by_cases grows : first.hist.count addr < mid.hist.count addr
    · exact ⟨_, _, .refl, (increase step grows).1, step, rest⟩
    obtain ⟨pos, next, reach, down, event, finish⟩ := ih (by omega)
    exact ⟨pos, next, .head step reach, down, event, finish⟩

theorem Provenance.of_visits {t ranks childAddr fresh target start last}
    (run : PReach t start last) (hist : last.hist = fresh ++ start.hist)
    (safe : ∀ addr, Visited t start last addr → ∀ binderAddr, binderOf t addr = some binderAddr →
      ranks binderAddr = ranks target → ¬ target <:+ addr) :
    Provenance t ranks childAddr fresh target := by
  intro addr mem binderAddr hit tie
  exact .inr (safe addr (returned_visit run hist mem) binderAddr hit tie)

def FromArgument (call : Addr) (fresh : List Addr) :=
  ∀ addr ∈ fresh, Dir.arg :: call <:+ addr

theorem FromArgument.protect {call fresh} (origin : FromArgument call fresh)
    {t ranks childAddr target} (within : Dir.fn :: call <:+ target) :
    Provenance t ranks childAddr fresh target := by
  intro addr mem _ _ _
  exact .inr (Apart.argument (region := .arg :: call) ⟨[], rfl⟩ within addr (origin addr mem))

theorem caller {t : Term} {call occ index ann body saved input output fresh}
    (use : t.sub occ = some (.var index [])) (bound : binder occ index = .inr (.fn :: call))
    (lam : t.sub (.fn :: call) = some (.lam ann body))
    (depth : List.length saved = argDepth occ - argDepth (.fn :: call))
    (origin : FromArgument call fresh)
    (route : Route t (.arg :: call) (argument occ saved input)
      {argument occ saved output with hist := fresh ++ occ :: output.hist}) :
    Route t occ (under saved input) (under saved {output with hist := fresh ++ output.hist}) := by
  have hit : binderOf t occ = some (.fn :: call) := by simp [binderOf, use, bound]
  have safe : Provenance t (fun _ => 0) (.arg :: call) fresh (.fn :: call) := origin.protect ⟨[], rfl⟩
  have apart : ¬ (Dir.arg :: call) <:+ (Dir.fn :: call) := by
    intro suffix
    cases suffix.eq_of_length rfl
  refine capturedWith use bound lam depth (active := fresh ++ occ :: output.hist) ?_
    (Formation.skip hit fresh output.hist (fun _ mem => safe.exclude apart mem))
  refine .head rfl ?_
  have extend {first last : PState} (run : PReach t first last) {next} (step : pstep t last = .next next) :
      PReach t first next := by
    induction run with
    | refl => exact .head step .refl
    | head move _ ih => exact .head move (ih step)
  exact extend route rfl

namespace SameRank

open _root_.LSL.Source.Scott.Examples

def program := Expr.bind (.data 0 []) (bit true)
  (.casesOnData (.con 1 [] 0 [.var 0]) (.data 0 []) [.var 0] 1)

theorem admitted : Admits decls [] program (.data 0 []) := by
  have fits : Fits table [] (.data 0 []) (.data 0) := .data rfl rfl .nil
  refine ⟨table, .data 0, layouts_ok, fits, .bind fits (.con rfl rfl .nil rfl .nil) ?_⟩
  exact .cases (slot := 1) (.con rfl rfl .nil rfl (.cons (.var (zone := .glob) rfl (by decide)) .nil))
    rfl rfl fits (.cons (.var (zone := .loc) rfl (by decide)) .nil)

def plain := Term.app (.lam .o (.app (.app (constructor 1 0 1) (.var 0 []))
  (.lam .o (.var 0 [])))) (constructor 2 0 0)

theorem compiled : compile decls [] 12 none program = some plain := rfl

def call : Addr := [.body, .fn]
def root := selector call 0
def stored := slot root 0 0
def patternBinder : Addr := .arg :: call
def fieldUse : Addr := .body :: patternBinder
def childAddr := armAt root 0
def returned : Addr := [.body, .body, .arg]
def ranks (_ : Addr) := rank table (.data 0)

theorem origin : FromArgument [] [returned] := by
  intro addr mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨[.body, .body], rfl⟩

theorem strict : ¬ RankLocal plain ranks childAddr [returned] (ranks patternBinder) ∧
    Provenance plain ranks childAddr [returned] patternBinder ∧
    Provenance plain ranks childAddr [returned] stored := by
  refine ⟨?_, origin.protect ⟨[.arg, .body], rfl⟩, origin.protect ⟨[.fn, .fn, .body], rfl⟩⟩
  intro localAt
  have size := (localAt returned (by simp) [.arg] rfl rfl).length_le
  exact (by decide : ¬ childAddr.length ≤ [Dir.arg].length) size

def input (tail : List Item) (older : List Addr) : Port := ⟨.q :: .q :: tail, [], older⟩
def output (tail : List Item) (older : List Addr) : Port := ⟨.p ⟨returned, []⟩ :: tail, [], older⟩
def wrap (port : Port) := armEnv (token root 1 1) (mark (headOcc root 1 1) port)

theorem childRoute (tail older saved) :
    Route plain childAddr (child root 1 1 0 ⟨fieldUse, saved⟩ (mark fieldUse (input tail older)))
      {child root 1 1 0 ⟨fieldUse, saved⟩ (output tail older) with
        hist := returned :: fieldOcc root 1 1 0 :: fieldUse :: older} := by
  let payload : List Exit := [⟨fieldOcc root 1 1 0, [⟨fieldUse, saved⟩]⟩]
  let hist := fieldOcc root 1 1 0 :: fieldUse :: older
  have value := inspection (t := plain) (root := [.arg]) (count := 2) (tag := 0) (size := 0)
    (values := []) (by decide) rfl rfl ⟨tail, [⟨childAddr, payload⟩], childAddr :: hist⟩
  exact caller (t := plain) (call := []) (occ := childAddr) (index := 0) (ann := .o)
    (body := .app (.app (constructor 1 0 1) (.var 0 [])) (.lam .o (.var 0 [])))
    (saved := payload) (input := input tail hist) (output := output tail hist)
    rfl rfl rfl rfl origin value.1

theorem routed (tail older) :
    Route plain fieldUse (wrap (input tail older)) (wrap (output tail (returned :: older))) := by
  exact directPatternFrom (t := plain) (call := call) (earlier := []) (count := 1) (size := 1)
    (before := []) (after := []) (value := .var 0 []) (rest := .var 0 [])
    (occ := fieldUse) (varIndex := 0) (saved := []) (input := input tail older)
    (output := output tail older) (fresh := [returned]) (rankOf := ranks)
    (by decide) rfl rfl rfl rfl rfl strict.2.2 strict.2.1 (childRoute tail older [])

theorem actual :
    stop plain 12 (.first 2) = .next (atPos (.down fieldUse) (wrap (input [] []))) ∧
    stop plain 27 (.first 2) = .next (atPos (.up childAddr)
      {child root 1 1 0 ⟨fieldUse, []⟩ (output [] []) with
        hist := [returned, fieldOcc root 1 1 0, fieldUse]}) ∧
    stop plain 35 (.first 2) = .next (atPos (.up fieldUse) (wrap (output [] [returned]))) :=
  ⟨rfl, rfl, rfl⟩

end SameRank
end LSL.Source.Scott.Environment.Formation
