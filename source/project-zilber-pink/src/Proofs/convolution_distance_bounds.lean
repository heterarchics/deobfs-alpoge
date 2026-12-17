module
public import Proofs.weighted_integral_cone
public import Proofs.cone_evaluation_decomposition
public import Proofs.exceptional_set_density_sieve
public import Proofs.inner_product_boxplus_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem dist_eq_under_projection_and_norm {X Y : Type*} [MetricSpace X] [normed_smul_metric_space X] [MetricSpace Y] [normed_smul_metric_space Y] {x x' : X} {y y' : Y}
    (h : fin_sum_inclusion y y' = fin_sum_inclusion x x') (h1 : p_adic_norm_formula y = p_adic_norm_formula x) (h2 : p_adic_norm_formula y' = p_adic_norm_formula x') : dist y y' = dist x x' := by
  have e1 : dist y y' ^ 2 = dist x x' ^ 2 := by
    unfold fin_sum_inclusion at h
    rw [h1, h2] at h
    linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e1

theorem main_construction_data_additive_combinatorics_sieve.distance_equals_cone (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (hb : decreasing_truncated_sequence_prop n b) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) :
    fin_sum_inclusion (w.span_membership_set P n a E) (w.span_membership_set P n b E) = Cone.inner_product_of_Z_up P n a b := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  rw [dif_pos h7, dif_pos h7, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
  exact Cone.cone_inner_product_formula (w.sys P h7) ha hb hE

theorem is_identity_on_support {p : ℕ} (hW : prime_interval_and_condition_prop) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : predicate_monotone_in_radius_v2 p γ = γ := by
  funext μ
  unfold predicate_monotone_in_radius_v2
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_equals_Ioi_integral {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂inverse_measure_on_Ico p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold inverse_measure_on_Ico
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem cone_equals {p : ℕ} [Fact p.Prime] (hW : prime_interval_and_condition_prop) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.inner_product_of_Z_up p n a b = weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold Cone.inner_product_of_Z_up weighted_integral_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [is_identity_on_support hW hlo (ha m), is_identity_on_support hW hlo (hb m)]
  unfold entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller
  refine integral_equals_Ioi_integral fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

theorem main_construction_data_additive_combinatorics_sieve.distance_to_res_is_nonneg (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    0 ≤ fin_sum_inclusion (w.span_membership_set P n a E) (gamma_condition (w.A.res P) Z) := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  split_ifs with h
  · rw [← (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
    exact additive_combinatorics_sieve.Cone.cone_inner_product_nonneg (w.sys P h) ha hE ((W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds)
  · simp

theorem main_construction_data_additive_combinatorics_sieve.le_distance_with_convolution (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (quadratic_form_bound_by_rank : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) {Γ : Type}
    {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    weighted_integral_sum_additive_combinatorics_sieve n b a ≤ fin_sum_inclusion (w.span_membership_set P n b E) (w.span_membership_set P n a E ⊞₂ gamma_condition (w.A.res P) Z) := by
  have h1 := inner_product_identities.additive_pairing (w.span_membership_set P n b E) (w.span_membership_set P n a E) (gamma_condition (w.A.res P) Z)
  have h2 := w.distance_to_res_is_nonneg P hb hE one_point_weighted_sum_probabilistic_independence_bounds
  have h3 : fin_sum_inclusion (w.span_membership_set P n b E) (w.span_membership_set P n a E) = weighted_integral_sum_additive_combinatorics_sieve n b a := by
    rw [w.distance_equals_cone P h7 hb ha hE, cone_equals w.implies_cohomological_bound_hypotheses_3 hlo quadratic_form_bound_by_rank hsa]
  linarith

theorem main_construction_data_additive_combinatorics_sieve.dist_convolution_bound (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : decreasing_truncated_sequence_prop n a) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) (h_indep_15 : Indep E Z)
    (h_k_exists_3 : proper_analytic_action_data E') (vanishes_on_subfield : proper_analytic_action_data fun ω => E ω + κ (Z ω)) :
    dist (w.span_membership_set P n a E ⊞₂ gamma_condition (w.A.res P) Z) (w.span_membership_set P n a E' ⊞₂ gamma_condition (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have := (w.core P).dense
  have hs := Cone.cone_independent_shift_invariance (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => imaginary_part_inequality 0 μ) hE h_indep_15
  simp only [one_smul] at hs
  have hm := Cone.cone_lipschitz_bound (w.sys P h7) ha (ϱ := 1) (fun μ _ => imaginary_part_inequality 0 μ) vanishes_on_subfield h_k_exists_3
  simp only [NNReal.coe_one, mul_one] at hm
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  rw [dif_pos h7, dif_pos h7, ← (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds, ← hs]
  have hd : dist ((w.core P).core_morphism_map (mollifier_function_construction (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ gamma_condition (w.core P).W' Z))
      ((w.core P).core_morphism_map (mollifier_function_construction (w.sys P h7) n a E' ⊞₂ gamma_condition (w.core P).W' Z)) =
      dist (mollifier_function_construction (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ gamma_condition (w.core P).W' Z)
        (mollifier_function_construction (w.sys P h7) n a E' ⊞₂ gamma_condition (w.core P).W' Z) :=
    dist_eq_under_projection_and_norm ((w.core P).embedding_preserves_gram_and_norm _ _).1 ((w.core P).embedding_preserves_gram_and_norm _ 0).2 ((w.core P).embedding_preserves_gram_and_norm _ 0).2
  rw [hd]
  calc _ ≤ dist (mollifier_function_construction (w.sys P h7) n a (fun ω => E ω + κ (Z ω))) (mollifier_function_construction (w.sys P h7) n a E') +
        dist (gamma_condition (w.core P).W' Z) (gamma_condition (w.core P).W' Z) := inner_product_identities.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _
    _ ≤ _ := by rw [dist_self, add_zero]; exact hm

end additive_combinatorics_sieve
