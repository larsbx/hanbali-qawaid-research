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

end Hanbali.Qawaid
