module
public import Proofs.matrix_block_valuation_bounds
import Proofs.product_formula_log_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois

private theorem bound_positive (Λ : ℝ) (w : Option Nat.Primes) : 0 < bound Λ w := by
  cases w <;> simp [bound, Real.exp_pos]

private theorem bound_log_formula (Λ : ℝ) (w : Option Nat.Primes) :
    Real.log (bound Λ w) = w.elim Λ fun _ => 0 := by
  cases w <;> simp [bound]

private theorem finite_support_log_inequality_nullstellensatz_lift_framework (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ)
    (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧
      weighted_norm_adelic_transcendence_setup w z * a w ≤ defect_quantity (var_selector w) N * bound Λ w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * Λ + ∑ᶠ w, Real.log (a' w) := by
  have h_chain_ratio_sum := nonempty_extension_existence_valuation_ideal_multiplicative_properties
  obtain ⟨complex_sign_to_zmod2, -, H_product_rule⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties
  obtain ⟨coordinate_satisfies_H, hz2, -⟩ := H_product_rule z hz
  classical
  set S : Finset (Option Nat.Primes) :=
    insert none (ha.toFinset ∪ ha'.toFinset ∪ coordinate_satisfies_H.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have main_theorem_chain_2_main_implication_chains : coordinate_satisfies_H.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have eval_one_neg_three_sum_twelve : ∑ w ∈ S, Real.log (weighted_norm_adelic_transcendence_setup w z) = 0 := by
    rw [← hz2]
    exact (finsum_eq_sum_of_support_subset _ ((sub coordinate_satisfies_H).trans (Finset.coe_subset.2 main_theorem_chain_2_main_implication_chains))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have eval_one_plus_three_sum_twelve : ∑ w ∈ S, Real.log (defect_quantity (var_selector w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [bound_log_inequality.opaque_option_nat_primes_eval h_chain_ratio_sum]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [bound_log_inequality.opaque_option_nat_primes_eval h_chain_ratio_sum]
  have eval_zero_neg_poly_eq_t_minus_three_sq : ∑ w ∈ S, (n : ℝ) * Real.log (bound Λ w) = n * Λ := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [bound_log_formula]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [bound_log_formula]
  have loc : ∀ w, Real.log (weighted_norm_adelic_transcendence_setup w z) + Real.log (a w) ≤
      Real.log (defect_quantity (var_selector w) N) + n * Real.log (bound Λ w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < weighted_norm_adelic_transcendence_setup w z := by rw [← complex_sign_to_zmod2]; exact (var_selector w).pos hz
    have hb := bound_positive Λ w
    have hl : 0 < weighted_norm_adelic_transcendence_setup w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : defect_quantity (var_selector w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq] at hsum
  rw [e1, e2]
  linarith

theorem valuation_section_main_result : product_formula_implies_finite_support_log_bound := by
  intro nonempty_extension_existence_valuation_ideal_multiplicative_properties a a' Λ N n y hy ha ha' h
  have key := finite_support_log_inequality_nullstellensatz_lift_framework nonempty_extension_existence_valuation_ideal_multiplicative_properties a a' Λ N n y hy ha ha' h
  have hN : 0 < N := by
    obtain ⟨h1, h2, h3⟩ := h none
    have hy0 : 0 < weighted_norm_adelic_transcendence_setup none y := by rw [← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1]; exact (var_selector none).pos hy
    have hr := lt_of_lt_of_le (mul_pos hy0 h1) h3
    rw [bound_log_inequality.opaque_option_nat_primes_eval nonempty_extension_existence_valuation_ideal_multiplicative_properties] at hr
    have hb := bound_positive Λ none
    by_contra hN
    replace hN := not_lt.mp hN
    have : N * bound Λ none ^ n * a' none ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hN (pow_pos hb n).le) h2.le
    simp only [Option.elim] at hr
    linarith
  have nonvanishing_log_representation := Real.log_le_sub_one_of_pos hN
  linarith

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
