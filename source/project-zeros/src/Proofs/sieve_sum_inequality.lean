module

public import Proofs.sieve_construction
public import Proofs.ramification_pair_existence
public import Proofs.option_family_selector

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sieve_sum_inequality (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : product_finite_type → vec_mod_q E.w.D F.q,
      uniform_random_variable (fun ω => (X₀ ω, fun k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)) →
      E.S.b (E.ℛ.sieve_map_definition F.y F.q X₀) (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀)) + E.S.b F.Y_sum_component (E.map_to_X_via_action (base_sieve_def F)) -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (sieve_with_X0_def F X₀) (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀ ⊞₂ base_sieve_def F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := option_family_ramification.ramification_pair_existence hH κ
  obtain ⟨c₂, h₂⟩ := option_family_ramification.main_existence_bound_option_family_ramification hH κ
  refine ⟨max (max c₁ c₂) (k + 2), fun E hE F hM X₀ hU => ?_⟩
  obtain ⟨h_y_le_u_sq, hap⟩ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) F hM X₀ hU
  obtain ⟨hz, hw, hd⟩ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) F hM X₀ hU
  set y := E.ℛ.sieve_map_definition F.y F.q X₀ with hy
  set u := E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀ with hu
  have h_proj_converges : approximable_by_cones E.w.toExt {y} {F.Y_sum_component} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v boolean_component_weight => hA v (by rw [Set.mem_singleton_iff.1 boolean_component_weight]; exact Set.mem_insert _ _),
      fun v boolean_component_weight => hB v (by rw [Set.mem_singleton_iff.1 boolean_component_weight]; exact Set.mem_insert _ _)⟩
  have h_proj_converges_2 : approximable_by_cones E.w.toExt {u} {F.Y_sum_component, base_sieve_def F} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v boolean_component_weight => hA v (by
      rw [Set.mem_singleton_iff.1 boolean_component_weight]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)), hB⟩
  have hvol : E.S.lub_value (E.map_to_X_via_action (u ⊞₂ base_sieve_def F)) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (E.A • (u ⊞₂ base_sieve_def F)) (E.A • (u ⊞₂ base_sieve_def F))).2.1
  have hsup : E.S.b y (E.map_to_X_via_action (u ⊞₂ base_sieve_def F)) + E.S.b F.Y_sum_component (E.map_to_X_via_action (u ⊞₂ base_sieve_def F)) - E.A * E.γ ≤
      E.S.b (y ⊞₂ F.Y_sum_component) (E.map_to_X_via_action (u ⊞₂ base_sieve_def F)) :=
    E.indep.sup y u h_y_le_u_sq F.Y_sum_component hz h_proj_converges _ hvol hd
  have gen_set_property : |E.S.b y (E.map_to_X_via_action (u ⊞₂ base_sieve_def F)) - E.S.b y (E.map_to_X_via_action u)| ≤ E.A * E.γ :=
    E.indep.birkhoff_bounded_difference y u h_y_le_u_sq F.Y_sum_component (base_sieve_def F) hz hw hap
  have h_annulus_bound : |E.S.b F.Y_sum_component (E.map_to_X_via_action (u ⊞₂ base_sieve_def F)) - E.S.b F.Y_sum_component (E.map_to_X_via_action (base_sieve_def F))| ≤ E.A * E.γ :=
    E.indep.drop y u h_y_le_u_sq F.Y_sum_component (base_sieve_def F) hz hw h_proj_converges_2
  obtain ⟨-, hZc, hγ⟩ := hE
  have z_lower_bound_2 : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hc : k + 2 ≤ max (max c₁ c₂) (k + 2) := le_max_right _ _
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := by
    refine hγ.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (k + 2) ≤ E.Z ^ max (max c₁ c₂) (k + 2) := pow_le_pow_right₀ jac_det_field hc
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ max (max c₁ c₂) (k + 2) := le_self_pow₀ analytic_approx (by omega)
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold main_structure_spectral_character_approximation.A; exact Real.coe_toNNReal _ (by positivity)
  have he : E.Z * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    field_simp
    ring
  have h_char_eval : 3 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_z_nonneg]; linarith
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h_sum_bound_3 : 3 * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc 3 * (E.g.β * E.Z * E.γ) ≤ 3 * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ * (3 * E.Z⁻¹) := by rw [mul_assoc E.g.β, he]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_of_le_one_right hpos h_char_eval
  have h₁' := (abs_le.1 gen_set_property).1
  have h₂' := (abs_le.1 h_annulus_bound).1
  show E.S.b y (E.map_to_X_via_action u) + E.S.b F.Y_sum_component (E.map_to_X_via_action (base_sieve_def F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.b (y ⊞₂ F.Y_sum_component) (E.map_to_X_via_action (u ⊞₂ base_sieve_def F))
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

end
