module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Filter bounded_height_framework.V.adelic_transcendence_setup

namespace bound_log_inequality

theorem opaque_option_nat_primes_eval (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (N : ℝ) (w : Option Nat.Primes) :
    defect_quantity (var_selector w) N = w.elim N fun _ => 1 := by
  obtain ⟨complex_sign_to_zmod2, hna, -⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties
  cases w with
  | some q => simp [defect_quantity, hna q]
  | none =>
    unfold defect_quantity
    split_ifs with h
    · have h2 := h 1 1
      simp only [complex_sign_to_zmod2, weighted_norm_adelic_transcendence_setup, Option.elim] at h2
      norm_num at h2
    · rfl

theorem bound_pos_x (𝒮 : number_field_setup) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

theorem log_bound_pow_mul (𝒮 : number_field_setup) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) :
    Real.log (bound 𝒮 μ i w) = w.elim (-μ * 𝒮.J i) fun _ => 0 := by
  cases w <;> simp [bound]

theorem sum_log_weighted_monotone (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (𝒮 : number_field_setup) (a a' : Option Nat.Primes → ℝ) (μ N : ℝ) (n : ℕ)
    (i : ℕ) (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧ weighted_norm_adelic_transcendence_setup w z * a w ≤ defect_quantity (var_selector w) N * bound 𝒮 μ i w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' w) := by
  have h_chain_ratio_sum := nonempty_extension_existence_valuation_ideal_multiplicative_properties
  obtain ⟨complex_sign_to_zmod2, -, H_product_rule⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties
  obtain ⟨coordinate_satisfies_H, hz2, -⟩ := H_product_rule z hz
  classical
  set S : Finset (Option Nat.Primes) := insert none (ha.toFinset ∪ ha'.toFinset ∪ coordinate_satisfies_H.toFinset) with hS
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
    rw [← hz2]; exact (finsum_eq_sum_of_support_subset _ ((sub coordinate_satisfies_H).trans (Finset.coe_subset.2 main_theorem_chain_2_main_implication_chains))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have eval_one_plus_three_sum_twelve : ∑ w ∈ S, Real.log (defect_quantity (var_selector w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [opaque_option_nat_primes_eval h_chain_ratio_sum]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [opaque_option_nat_primes_eval h_chain_ratio_sum]
  have eval_zero_neg_poly_eq_t_minus_three_sq : ∑ w ∈ S, (n : ℝ) * Real.log (bound 𝒮 μ i w) = n * (-μ * 𝒮.J i) := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [log_bound_pow_mul]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [log_bound_pow_mul]
  have loc : ∀ w, Real.log (weighted_norm_adelic_transcendence_setup w z) + Real.log (a w) ≤
      Real.log (defect_quantity (var_selector w) N) + n * Real.log (bound 𝒮 μ i w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < weighted_norm_adelic_transcendence_setup w z := by rw [← complex_sign_to_zmod2]; exact (var_selector w).pos hz
    have hb := bound_pos_x 𝒮 μ i w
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

end bound_log_inequality

open bound_log_inequality in
theorem product_formula_implies_finite_support_log_sum_lift_preservation_proofs : product_formula_implies_finite_support_log_bound := by
  intro values nonempty_extension_existence_valuation_ideal_multiplicative_properties 𝒮 a a' x x' μ N n y hy hloc ha ha'
  have kernel_nonzero := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 y hy
  have left_kernel_of_one_minus_eps : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have key : ∀ᶠ i in (𝒮.U : Filter ℕ), (∑ᶠ w, Real.log (a i w)) / 𝒮.J i ≤
      Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
    filter_upwards [hloc, kernel_nonzero, left_kernel_of_one_minus_eps] with i ⟨h1, h2, h3⟩ hi hJi
    have := sum_log_weighted_monotone nonempty_extension_existence_valuation_ideal_multiplicative_properties 𝒮 (a i) (a' i) μ N n i _ hi h1 h2 h3
    have e : Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i =
        (Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right this hJi.le
  have hlim : Tendsto (fun i => Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i)
      (𝒮.U : Filter ℕ) (nhds (0 - n * μ + x')) :=
    ((tendsto_const_nhds.div_atTop 𝒮.tendsto).sub tendsto_const_nhds).add ha'
  have := le_of_tendsto_of_tendsto ha hlim key
  linarith

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
