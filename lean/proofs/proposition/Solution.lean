-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22

import Target
import D5.S1.Words.AssociatedMersenne.DegreeGeneratingFunction

open D5.S1.Words.AssociatedMersenne.DegreeGeneratingFunction

private theorem mersenneSeries_eq : mersenneDegreeSeries = degSeries := rfl

private theorem mersenneDen_eq : (mersenneDen : PowerSeries (Polynomial ℤ)) = DEN := by
  let den : Polynomial (Polynomial ℤ) :=
    ∑ j ∈ Finset.range 16, Polynomial.monomial j (denCoeff j)
  calc
    (mersenneDen : PowerSeries (Polynomial ℤ)) = (den : PowerSeries (Polynomial ℤ)) := by
      congr 1
      norm_num [den, denCoeff, Finset.sum_range_succ, mersenneDen, mersenneP, mersenneB,
        mersenneA, mersenneX, mersenneY, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.C_ofNat]
      ring
    _ = DEN := by
      apply PowerSeries.ext
      intro n
      simp only [DEN, PowerSeries.coeff_mk, Polynomial.coeff_coe, den,
        Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hn : n < 16
      · simp [Finset.sum_ite_eq', hn]
      · have hz : denCoeff n = 0 := by
          unfold denCoeff
          split <;> first | omega | rfl
        simp [Finset.sum_ite_eq', hn, hz]

private theorem mersenneNum_eq : (mersenneNum : PowerSeries (Polynomial ℤ)) = NUM := by
  let num : Polynomial (Polynomial ℤ) :=
    ∑ j ∈ Finset.range 20, Polynomial.monomial j (numCoeff j)
  calc
    (mersenneNum : PowerSeries (Polynomial ℤ)) = (num : PowerSeries (Polynomial ℤ)) := by
      congr 1
      norm_num [num, numCoeff, Finset.sum_range_succ, mersenneNum, mersenneP, mersenneB,
        mersenneA, mersenneX, mersenneY, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
        Polynomial.C_ofNat]
      ring
    _ = NUM := by
      apply PowerSeries.ext
      intro n
      simp only [NUM, PowerSeries.coeff_mk, Polynomial.coeff_coe, num,
        Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hn : n < 20
      · simp [Finset.sum_ite_eq', hn]
      · have hz : numCoeff n = 0 := by
          unfold numCoeff
          split <;> first | omega | rfl
        simp [Finset.sum_ite_eq', hn, hz]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [mersenneSeries_eq, mersenneDen_eq, mersenneNum_eq]
  change claim
  exact result
