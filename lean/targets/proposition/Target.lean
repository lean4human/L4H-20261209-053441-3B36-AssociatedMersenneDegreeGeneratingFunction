import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc

/-- Add an offset to a labelled position, wrapping around the word. -/
def mersenneCyclicAdd {n : ℕ} (i : Fin n) (j : ℕ) : Fin n :=
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  Fin.ofNat n (i.val + j)

def mersennePredecessor {n : ℕ} (i : Fin n) : Fin n :=
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  Fin.ofNat n (i.val + n - 1)

def mersenneRunStart {n : ℕ} (w : Fin n → Bool) (i : Fin n) (r : ℕ) : Prop :=
  w (mersennePredecessor i) = false ∧
    (∀ j < r, w (mersenneCyclicAdd i j) = true) ∧
    w (mersenneCyclicAdd i r) = false

/-- The empty word is allowed. At positive lengths the word must contain a zero,
and a run of r ones must be followed by at least r + 1 zeros. -/
def mersenneAdmissible {n : ℕ} (w : Fin n → Bool) : Prop :=
  (n = 0 ∨ ∃ i, w i = false) ∧
    ∀ i r, mersenneRunStart w i r →
      ∀ j ≤ r, w (mersenneCyclicAdd (mersenneCyclicAdd i r) j) = false

def mersenneFlip {n : ℕ} (w : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update w i (!w i)

noncomputable def mersenneDegree {n : ℕ} (w : Fin n → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => mersenneAdmissible (mersenneFlip w i))).card

noncomputable def mersenneDegreeCount (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun w : Fin n → Bool => mersenneAdmissible w ∧ mersenneDegree w = k)).card

/-- The power series index records word length and the polynomial exponent records degree. -/
noncomputable def mersenneDegreeSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (mersenneDegreeCount n k : ℤ) * Polynomial.X ^ k)

noncomputable def mersenneX : Polynomial (Polynomial ℤ) := Polynomial.X
noncomputable def mersenneY : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X

noncomputable def mersenneA : Polynomial (Polynomial ℤ) := 1 - mersenneX ^ 2

noncomputable def mersenneB : Polynomial (Polynomial ℤ) :=
  mersenneX ^ 3 * mersenneY * mersenneA + mersenneX ^ 5 * mersenneY ^ 2

noncomputable def mersenneP : Polynomial (Polynomial ℤ) :=
  (1 - mersenneX * mersenneY) * mersenneA ^ 2 - mersenneB * mersenneA +
    mersenneX * (mersenneY - 1) * mersenneB ^ 2

noncomputable def mersenneDen : Polynomial (Polynomial ℤ) :=
  mersenneP * mersenneA ^ 2

/-- Derivatives are taken in the length variable, holding the degree variable fixed. -/
noncomputable def mersenneNum : Polynomial (Polynomial ℤ) :=
  (1 + mersenneX * (1 - mersenneY) + mersenneX ^ 2 * (1 - mersenneY ^ 2)) *
      mersenneP * mersenneA ^ 2 -
    mersenneX * mersenneP.derivative * mersenneA ^ 2 +
    2 * mersenneX * mersenneA.derivative * mersenneP * mersenneA +
    mersenneX * (1 - mersenneY) * mersenneP *
      (mersenneB * mersenneA +
        mersenneX * (mersenneB.derivative * mersenneA - mersenneB * mersenneA.derivative))

def wishpool_target_prop : Prop :=
  mersenneDegreeSeries * (mersenneDen : PowerSeries (Polynomial ℤ)) =
    (mersenneNum : PowerSeries (Polynomial ℤ))
