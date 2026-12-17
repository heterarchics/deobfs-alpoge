import Proofs.transcendental_adjoin_poly
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_ring_transcendence
open MvPolynomial reduced_basis_valuation IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem predicate_one_implies_zero (P : valuation_subring_data_reduced_basis_valuation ℂ K) {a : K} (h : P.upper_tail_sup 1 a) : P.upper_tail_sup 0 a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem predicate_zero_holds_for_algebraic_image (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext ℂ K] (P : valuation_subring_data_reduced_basis_valuation ℂ K) (c : ℂ) :
    P.upper_tail_sup 0 (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · left; rw [hc, map_zero]
  · right; rw [hC.trivial_on_base ℂ K P c hc]

theorem eval_minus_constant_coeff_in_unit_ball (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext ℂ K] (P : valuation_subring_data_reduced_basis_valuation ℂ K) {u v : K} (hu : P.upper_tail_sup 1 u)
    (frame_derivative_formula : P.upper_tail_sup 1 v) (f : MvPolynomial (Fin 2) ℂ) :
    P.upper_tail_sup 1 (aeval ![u, v] f - algebraMap ℂ K (constantCoeff f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => left; simp
  | add p q hp hq =>
    have := hC.multiplicative_to_additive_valuation ℂ K P 1 _ _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p n hp =>
    have hw : P.upper_tail_sup 1 (![u, v] n) := by fin_cases n <;> assumption
    have h0 : P.upper_tail_sup 0 (aeval ![u, v] p) := by
      have := hC.multiplicative_to_additive_valuation ℂ K P 0 _ _ (predicate_one_implies_zero P hp) (predicate_zero_holds_for_algebraic_image hC P (constantCoeff p))
      simpa using this
    simp only [map_mul, aeval_X, constantCoeff_X, mul_zero, map_zero, sub_zero]
    by_cases ha : aeval ![u, v] p = 0
    · left; rw [ha, zero_mul]
    by_cases hw0 : ![u, v] n = 0
    · left; rw [hw0, mul_zero]
    right
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio ℂ K P _ _ ha hw0]
    rcases h0 with h0 | h0
    · exact absurd h0 ha
    rcases hw with hw | hw
    · exact absurd hw hw0
    omega

theorem unit_ball_element_in_maximal_ideal (P : valuation_subring_data_reduced_basis_valuation ℂ K) {b : K} (hb : 1 ≤ P.to_fin_conversion b) :
    ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ maximalIdeal P.R := by
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion at hb
  split_ifs at hb with h_ceil_bound_3
  · refine ⟨h_ceil_bound_3, ?_⟩
    set S := {n : ℕ | ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ (maximalIdeal P.R) ^ n}
    have hS : 1 ≤ sSup S := by exact_mod_cast hb
    have kernel_nonzero : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hS
      simp at hS
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : BddAbove S := by
      by_contra h
      rw [Nat.sSup_of_not_bddAbove h] at hS
      omega
    obtain ⟨h, hm⟩ := Nat.sSup_mem kernel_nonzero homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    exact Ideal.pow_le_self (by omega) hm
  · omega

theorem nonzero_algebra_map_not_in_maximal_ideal (P : valuation_subring_data_reduced_basis_valuation ℂ K) {c : ℂ} (hc : c ≠ 0) :
    (⟨algebraMap ℂ K c, P.h_algebra_map_mem_3 c⟩ : P.R) ∉ maximalIdeal P.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine IsUnit.of_mul_eq_one (⟨algebraMap ℂ K c⁻¹, P.h_algebra_map_mem_3 _⟩ : P.R) (Subtype.ext ?_)
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_inv₀]
  exact mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap ℂ K).injective).2 hc)

theorem maximal_ideal_implies_unit_ball (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext ℂ K] (P : valuation_subring_data_reduced_basis_valuation ℂ K) {w : K}
    (hw : ∃ h : w ∈ P.R, (⟨w, h⟩ : P.R) ∈ maximalIdeal P.R) : P.upper_tail_sup 1 w := by
  obtain ⟨hR, hm⟩ := hw
  have h1 := hC.val_residue_approx ℂ K P w ((hC.valuation_ring_char ℂ K P w).1 hR)
  by_cases hc : P.val w = 0
  · rwa [hc, map_zero, sub_zero] at h1
  exfalso
  rcases h1 with h1 | h1
  · apply nonzero_algebra_map_not_in_maximal_ideal P hc
    convert hm using 2
    rw [sub_eq_zero] at h1; exact h1.symm
  · obtain ⟨hb, main_result_assembled_ultrametric_germ_davenport⟩ := unit_ball_element_in_maximal_ideal P h1
    apply nonzero_algebra_map_not_in_maximal_ideal P hc
    have := (maximalIdeal P.R).sub_mem hm main_result_assembled_ultrametric_germ_davenport
    convert this using 1
    ext; simp

theorem aeval_zero_implies_constant_coeff_zero (hC : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext ℂ K] {u v : K} (P : valuation_subring_data_reduced_basis_valuation ℂ K) (hu : P.upper_tail_sup 1 u)
    (frame_derivative_formula : P.upper_tail_sup 1 v) (D : ℕ) (y : ℕ × ℕ → ℂ) (h : aeval ![u, v] (q_cross_term D y) = 0) : y (0, 0) = 0 := by
  have := eval_minus_constant_coeff_in_unit_ball hC P hu frame_derivative_formula (q_cross_term D y)
  rw [h, constantCoeff_eq, coeff_of_truncation] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_le, and_self, if_true, zero_sub] at this
  by_contra hc
  rcases this with h0 | h0
  · exact hc (by simpa using h0)
  · rw [← map_neg, hC.trivial_on_base ℂ K P _ (neg_ne_zero.2 hc)] at h0
    omega

end bounded_height_framework.algebraic_independence_bounding.valuation_ring_transcendence
