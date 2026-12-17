import Proofs.normalized_log_discriminant
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

theorem degree_bound_by_log_discriminant (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ 2 * (1 + Real.log |(discr F : ℝ)|) := by
  set d := finrank ℚ F
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_log_nonneg_6 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  rcases Nat.lt_or_ge 1 d with hd | hd
  · have hM : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d ≤ |(discr F : ℝ)| := by
      have h := abs_discr_ge hd
      rwa [Int.cast_abs] at h
    have hpos : 0 < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d := by positivity
    have hl := Real.log_le_log hpos hM
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    have h1 : -1 ≤ Real.log (4 / 9 : ℝ) := by
      have e1 : Real.log (4 / 9 : ℝ) = 2 * Real.log (2 / 3) := by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.log_pow]
        norm_num
      have e2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
        rw [← Real.log_inv]
        norm_num
      have h32 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have h2 : 1 / 2 ≤ Real.log (3 * Real.pi / 4) := by
      have hx : 0 < 4 / (3 * Real.pi) := by positivity
      have hle := Real.log_le_sub_one_of_pos hx
      have e : Real.log (4 / (3 * Real.pi)) = -Real.log (3 * Real.pi / 4) := by
        rw [← Real.log_inv, inv_div]
      have h_j_bound_2 : 4 / (3 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hmul : (d : ℝ) * (1 / 2) ≤ d * Real.log (3 * Real.pi / 4) :=
      mul_le_mul_of_nonneg_left h2 moller_character_formula
    linarith
  · have h : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField MvPolynomial IsDedekindDomain

theorem nonneg_of_real_valuation {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ diophantine_approximation_height_bounds.normalized_varying_places_height x := by
  unfold diophantine_approximation_height_bounds.normalized_varying_places_height
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma valuation_of_quotient_algebraic_number_theory_minkowski_3 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (a b : 𝓞 F) (hb : b ≠ 0) :
    v.valuation F ((a : F) / b) = v.intValuation a / v.intValuation b ∧
      v.valuation F ((a : F) / b - 1) = v.intValuation (a - b) / v.intValuation b := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  have hsub : (a : F) / b - 1 = ((a - b : 𝓞 F) : F) / b := by
    push_cast
    field_simp
  rw [hsub, map_div₀, map_div₀]
  simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, and_self]

private lemma finite_set_small_valuation {F : Type} [Field F] [NumberField F] (r : 𝓞 F)
    (hr : r ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.intValuation r < 1}.Finite := by
  simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
  exact Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

theorem product_inequality_versus_opaque_function {F : Type} [Field F] [NumberField F] (a b : 𝓞 F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) :
    valuation_sum_height 3 (X 0 * X 1 * (X 0 - X 1)) a b ≤ diophantine_approximation_height_bounds.normalized_varying_places_height ((a : F) / b) := by
  unfold valuation_sum_height diophantine_approximation_height_bounds.normalized_varying_places_height
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heval : MvPolynomial.eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) =
      a * b * (a - b) := by simp
  simp only [heval]
  have hr : a * b * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)
  have factorization_eq : {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3} ⊆
      {v | v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} := by
    intro v boolean_component_weight
    simp only [Set.mem_ofPred_eq] at boolean_component_weight ⊢
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := valuation_of_quotient_algebraic_number_theory_minkowski_3 v a b hb
    have hbv : v.intValuation b ≠ 0 := v.intValuation_ne_zero b hb
    rw [e1, div_eq_one_iff_eq hbv] at h1
    rw [e2, div_eq_one_iff_eq hbv] at h2
    rw [map_mul, map_mul, h1, h2, max_self, pow_three, mul_assoc] at boolean_component_weight
    exact lt_irrefl _ boolean_component_weight
  have hRS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} ⊆
      {v | v.intValuation (a * b * (a - b)) < 1} := by
    intro v boolean_component_weight
    simp only [Set.mem_ofPred_eq] at boolean_component_weight ⊢
    by_contra h
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem] at h
    have h3 : a - b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    obtain ⟨e1, e2⟩ := valuation_of_quotient_algebraic_number_theory_minkowski_3 v a b hb
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
    rw [e1, e2, h1, h2, h3, div_one] at boolean_component_weight
    simp at boolean_component_weight
  have hS := finite_set_small_valuation (a * b * (a - b)) hr
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3},
      Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1},
      Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS.subset (factorization_eq.trans hRS)),
    finsum_mem_eq_finite_toFinset_sum _ (hS.subset hRS)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using factorization_eq)
    fun _ _ _ => Real.log_natCast_nonneg _

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski
open MvPolynomial

private theorem x0_minus_x1_irreducible (K : Type) [Field K] :
    Irreducible (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  have hc : (X 0 - X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
    have kernel_nonzero : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
    simp [coeff_X, kernel_nonzero]
  refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · have h := le_totalDegree (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at h
  · exact isUnit_of_dvd_one (hc ▸ hx _)

private theorem nondivisibility_via_evaluation {K : Type} [Field K] {p q : MvPolynomial (Fin 2) K}
    (f : Fin 2 → K) (hp : eval f p = 0) (hq : eval f q ≠ 0) : ¬ p ∣ q := fun h =>
  hq (zero_dvd_iff.mp (hp ▸ map_dvd (eval f) h))

theorem x0_x1_x0_minus_x1_squarefree (K : Type) [Field K] :
    Squarefree (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) K) := by
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have height_zero_one_bound : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (nondivisibility_via_evaluation ![0, 1] (by simp) (by simp))
  have h0d : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (nondivisibility_via_evaluation ![0, 1] (by simp) (by simp))
  have h_deriv_ext_alg_closed : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h1.isRelPrime_iff_not_dvd.mpr (nondivisibility_via_evaluation ![1, 0] (by simp) (by simp))
  exact squarefree_mul_iff.mpr ⟨h0d.mul_left h_deriv_ext_alg_closed,
    squarefree_mul_iff.mpr ⟨height_zero_one_bound, h0.squarefree, h1.squarefree⟩,
    (x0_minus_x1_irreducible K).squarefree⟩

end bounded_height_framework.algebraic_number_theory_minkowski
