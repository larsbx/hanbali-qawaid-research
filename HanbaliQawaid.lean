import HanbaliFormalKernel
import Usul.Qawaid

namespace Hanbali.Qawaid

/-- Applicability of a candidate maxim relative to an explicit exception inventory.
    This is evidence status, not a final juristic ruling. -/
inductive Applicability where
  | candidateApplies | exceptionApplies | pending
  deriving DecidableEq, Repr

/-- A satisfied guard means that an exception applies; a blocked guard means
    its applicability has been ruled out. Unknown is not absence. -/
def assessExceptions : List GuardState → Applicability
  | [] => .candidateApplies
  | .satisfied :: _ => .exceptionApplies
  | .blocked :: xs => assessExceptions xs
  | .unknown :: xs =>
    match assessExceptions xs with
    | .exceptionApplies => .exceptionApplies
    | _ => .pending

def assess (coverage : Coverage) (exceptionGuards : List GuardState) :
    Applicability :=
  match assessExceptions exceptionGuards with
  | .exceptionApplies => .exceptionApplies
  | .pending => .pending
  | .candidateApplies =>
    match coverage with
    | .certified => .candidateApplies
    | .incomplete => .pending

theorem incomplete_inventory_never_applies (xs : List GuardState) :
    assess .incomplete xs ≠ .candidateApplies := by
  unfold assess
  cases assessExceptions xs <;> decide

theorem explicit_exception_overrides (coverage : Coverage) (xs : List GuardState) :
    assess coverage (.satisfied :: xs) = .exceptionApplies := rfl

/-- Reuse the inherited suspension semantics; an unresolved challenger
    must not be silently treated as a resolved exception. -/
theorem suspended_challenger_inert {V : Type} (cur ev : Usul.Qawaid.Held V)
    (h : ev.Suspended = true) :
    Usul.Qawaid.update cur ev = cur :=
  Usul.Qawaid.suspended_inert cur ev h

example : assess .certified [.unknown, .satisfied] = .exceptionApplies := by decide
example : assess .certified [.blocked, .unknown] = .pending := by decide
example : assess .incomplete [] = .pending := by decide
example : assess .certified [.blocked, .blocked] = .candidateApplies := by decide

#print axioms incomplete_inventory_never_applies
#print axioms explicit_exception_overrides
#print axioms suspended_challenger_inert


/-- Identity is relative to an externally fixed catalogue, not supplied by the replay. -/
structure MaximKey where
  locator : String
  recordBlob : String
  profile : Nat
  deriving DecidableEq, Repr

structure Catalogue where
  key : MaximKey
  version : Nat
  exceptions : List Nat

structure Observation where
  exceptionId : Nat
  evidenceId : Nat
  status : EvidenceStatus
  guard : GuardState

def effective (row : Observation) : GuardState :=
  if row.status = .attested ∧ row.evidenceId ≠ 0 then row.guard else .unknown

structure Replay where
  key : MaximKey
  version : Nat
  rows : List Observation
  competingMaxim : GuardState

def inventory (c : Catalogue) (r : Replay) : FiniteCoverageReceipt MaximKey Nat :=
  ⟨c.version, [c.key], [r.key], c.exceptions, r.rows.map Observation.exceptionId⟩

/-- A competing or unresolved maxim suspends this route; no precedence is inferred. -/
def Ready (c : Catalogue) (r : Replay) : Prop :=
  verifyCoverage (inventory c r) = .certified ∧
  c.version = r.version ∧ c.key.profile ≠ 0 ∧ c.key.locator ≠ "" ∧
  c.key.recordBlob ≠ "" ∧ c.exceptions ≠ [] ∧ r.competingMaxim = .blocked

instance (c : Catalogue) (r : Replay) : Decidable (Ready c r) := by
  unfold Ready
  infer_instance

def evaluate (c : Catalogue) (r : Replay) : Applicability :=
  if Ready c r then assessExceptions (r.rows.map effective) else .pending

theorem unready_pending (c : Catalogue) (r : Replay) (h : ¬ Ready c r) :
    evaluate c r = .pending := by
  simp [evaluate, h]

theorem candidate_inventory_valid (c : Catalogue) (r : Replay)
    (h : evaluate c r = .candidateApplies) : (inventory c r).Valid := by
  by_cases hr : Ready c r
  · exact (verifyCoverage_certified_iff _).mp hr.1
  · rw [unready_pending c r hr] at h
    contradiction

theorem satisfied_anywhere (xs : List GuardState) (h : GuardState.satisfied ∈ xs) :
    assessExceptions xs = .exceptionApplies := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst x
      rfl
    · cases x with
      | satisfied => rfl
      | blocked => exact ih ht
      | unknown => simp [assessExceptions, ih ht]

theorem applicable_exception_blocks (c : Catalogue) (r : Replay)
    (hr : Ready c r) (row : Observation) (hm : row ∈ r.rows)
    (hs : effective row = .satisfied) : evaluate c r = .exceptionApplies := by
  simp only [evaluate, hr, ↓reduceIte]
  exact satisfied_anywhere _ (List.mem_map.mpr ⟨row, hm, hs⟩)

theorem candidate_only_blocked (xs : List GuardState)
    (h : assessExceptions xs = .candidateApplies) :
    ∀ g ∈ xs, g = .blocked := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | satisfied => simp [assessExceptions] at h
    | unknown =>
      cases he : assessExceptions xs <;> simp [assessExceptions, he] at h
    | blocked =>
      intro g hg
      rcases List.mem_cons.mp hg with eq | mem
      · exact eq
      · exact ih h g mem

theorem candidate_rows_checked (c : Catalogue) (r : Replay)
    (h : evaluate c r = .candidateApplies) (row : Observation) (hm : row ∈ r.rows) :
    row.status = .attested ∧ row.evidenceId ≠ 0 ∧ row.guard = .blocked := by
  unfold evaluate at h
  split at h
  · have hb := candidate_only_blocked _ h (effective row)
      (List.mem_map.mpr ⟨row, hm, rfl⟩)
    unfold effective at hb
    split at hb
    · rename_i he
      exact ⟨he.1, he.2, hb⟩
    · contradiction
  · contradiction

/-- Synthetic controls only. The actual Q127 packet has no exception catalogue. -/
private def pilot : Catalogue :=
  ⟨⟨"src:openiti-rajab-shamela21730/v01:p284#q127",
    "b599ebdb37efc8383295c189569188b6026b33ef", 1⟩, 1, []⟩
private def fixture : Catalogue := { pilot with exceptions := [1, 2] }
private def rowA : Observation := ⟨1, 10, .attested, .blocked⟩
private def rowB : Observation := ⟨2, 20, .attested, .blocked⟩
private def sample : Replay := ⟨fixture.key, 1, [rowA, rowB], .blocked⟩

example : evaluate pilot { sample with rows := [] } = .pending := by decide
example : evaluate fixture sample = .candidateApplies := by decide
example : evaluate fixture { sample with rows := [rowA] } = .pending := by decide
example : evaluate fixture { sample with rows := [rowB, rowA] } = .pending := by decide
example : evaluate fixture { sample with rows := [rowA, rowA] } = .pending := by decide
example : evaluate fixture { sample with version := 2 } = .pending := by decide
example : evaluate fixture { sample with competingMaxim := .satisfied } = .pending := by decide
example : evaluate fixture { sample with competingMaxim := .unknown } = .pending := by decide
example : evaluate fixture { sample with key := { fixture.key with profile := 2 } } =
    .pending := by decide
example : evaluate fixture { sample with rows := [{ rowA with status := .contested }, rowB] } =
    .pending := by decide
example : evaluate fixture { sample with rows := [rowA, { rowB with evidenceId := 0 }] } =
    .pending := by decide
example : evaluate fixture { sample with rows :=
    [{ rowA with status := .unreviewed }, { rowB with guard := .satisfied }] } =
    .exceptionApplies := by decide

#print axioms unready_pending
#print axioms candidate_inventory_valid
#print axioms satisfied_anywhere
#print axioms applicable_exception_blocks
#print axioms candidate_only_blocked
#print axioms candidate_rows_checked

end Hanbali.Qawaid
