import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences
open bounded_height_framework_2.G (partition_block dimension_parameters)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem main_data_bundle.auxiliary_structure_auxiliary_submodule_constructions.lattice_point_existence_main_implication_chain_2 (hR : all_carry_structures_hold) {a : main_data_bundle K dep τ} (hK : K.parameter_constraints_scaled_element_existence) (V : a.auxiliary_structure_auxiliary_submodule_constructions)
    {g : exists_renaming_subgroup} {z : ι → ℤ} {s t : partition_block dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : exists_nonvanishing_homogeneous (transformed_process g a.F) (G.adjugate_matrix_from_b dep z a.F) K.π) :
    K.circuit_decomposition_def (G.adjugate_matrix_from_b dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.scaled_lambda 52) 90 1 := by
  have L := hR K hK (dimension_parameters dep)
  have h₁ := L.mv a.F _ _ _ _ _ g a.indexed_family_indep.1 (V.rep s t hst).2.1
  have h₂ := L.off _ _ _ _ _ 99 _ hoff h₁
  have h₃ := L.mono _ _ _ _ _ _ 90 _ 1 h₂ (hK.w_antitone (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₃

theorem main_data_bundle.auxiliary_structure_auxiliary_submodule_constructions.step_descent_estimate (hS : approximation_step_property_sieve_bilinear_intersection_axioms) {a : main_data_bundle K dep τ} (hK : K.parameter_constraints_scaled_element_existence)
    (h_intro_139 : monomial_kind K dep τ) (V : a.auxiliary_structure_auxiliary_submodule_constructions) {g : exists_renaming_subgroup} {z : ι → ℤ} {s t : partition_block dep → ℝ≥0} (l : ℤ)
    (hw : nontrivial_weight_pair s t)
    (h : K.circuit_decomposition_def (G.adjugate_matrix_from_b dep z a.F) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.scaled_lambda 52) 90 1) :
    a.growth_bounds_and_global_properties (act_on_subgroup A g ((V.x s t).step l)) (a.construct_submodule_family z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_intro_139 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem public_result_37 : implication_chain_g_sieve_bilinear_intersection_axioms := by
  intro _ hR hF hS hO A d n ι _ _ K dep τ a hK h_intro_139 V
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ (g : exists_renaming_subgroup) z s t (l : ℤ), nontrivial_weight_pair s t → exists_nonvanishing_homogeneous (transformed_process g a.F) (G.adjugate_matrix_from_b dep z a.F) K.π →
      a.growth_bounds_and_global_properties (act_on_subgroup A g ((V.x s t).step l)) (a.construct_submodule_family z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.growth_bounds_and_global_properties (act_on_subgroup A g ((V.x s t).step l)) (a.construct_submodule_family 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := V.lattice_point_existence_main_implication_chain_2 hR hK hw.1 hoff
    refine ⟨V.step_descent_estimate hS hK h_intro_139 l hw hrp, fun hle => V.step_descent_estimate hS hK h_intro_139 l hw ?_⟩
    have h₀ := (hF K a.F z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hrp
    exact (hF K a.F 0 s t _ _ _ _ _ fun β => Or.inr rfl).2 h₀
  refine ⟨indicator_weighted_sum_circuit_complexity_encoding, fun x hx => ⟨(indicator_weighted_sum_circuit_complexity_encoding (a.mv x.y) x.y x.s x.t _ hx.2 (a.twisted_step_bound x.y hx.1)).1, ?_⟩⟩
  have hrp := V.lattice_point_existence_main_implication_chain_2 hR hK hx.2.1 (a.twisted_step_bound x.y hx.1)
  have h_ball_bound := V.shift_join x.s x.t x.β
  have hb : |((V.tag_of x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.scaled_lambda 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_ball_bound.1, h_ball_bound.2]
  have h₁ := hS a hK h_intro_139 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.scaled_lambda 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
    field_simp [hK.lam_pos_parameter_bounds_inequalities.ne', (hK.q_pow_pos 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.q_pow_pos 4) (hK.q_pow_monotone (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.scaled_lambda 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_intro_139 _ (V.val x) _ (V.submodule_family_from_aux x) _ _ _ _ h₁).1 hle le_rfl

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
