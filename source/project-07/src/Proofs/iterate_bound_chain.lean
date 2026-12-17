module
public import Proofs.valuation_height_framework
public import Proofs.fast_growing_iterate_bounds
public import Proofs.derivation_kernel_uniqueness
public import Proofs.derivation_transcendence_lift
public import Proofs.height_degree_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity

private theorem iterate_bound_chain_height_bound_framework_3 {G G₁ H G' : ℕ → ℕ} (hA : lift_chain G G₁ H G') {i b x : ℕ} (hx : x ≤ G^[i] b)
    (hi : i ≤ 99) : x ≤ H b ∧ x ≤ H^[99] b ∧ x ≤ G' b := by
  have h₁ : x ≤ H b := (hA.1.le hx hi).trans (hA.2.1 b)
  have h₂ : x ≤ H^[99] b :=
    h₁.trans (by simpa using hA.2.2.1.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 99) (by norm_num) (le_refl b))
  exact ⟨h₁, h₂, h₂.trans (hA.2.2.2 b)⟩

private theorem real_bound_from_iterate {G G₁ H G' : ℕ → ℕ} (hA : lift_chain G G₁ H G') {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} {J : ℝ}
    (hd : X.existence_condition_embedding_conditions_and_enumeration G' g J) {i x : ℕ} (hx : x ≤ G^[i] g) (hi : i ≤ 99) : (x : ℝ) ≤ J := by
  obtain ⟨-, -, g', hg', height_and_eval_zero, -⟩ := hd
  have h₁ : x ≤ H^[99] g := (iterate_bound_chain_height_bound_framework_3 hA hx hi).2.1
  have h₂ : H^[99] g ≤ H^[99] g' := hA.2.2.1.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hg'
  exact (Nat.cast_le.mpr (h₁.trans (h₂.trans (hA.2.2.2 g')))).trans height_and_eval_zero.1

private theorem derivation_count_bound_height_bound_framework_3 (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (boolean_component_weight : X.vertical_independent g v) :
    r ≤ X.s := by
  classical
  have exp_nilpotent_intertiner := (bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection.lift_preserves_property_f_theorem bounded_height_framework.V.derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2).1
  have h_matrix_identity_2 : bounded_height_framework.V.derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have h_deformation : ∀ a, v a ∈ Submodule.span X.K ((Finset.univ.image X.D : Finset _) : Set _) := by
    intro a
    rw [exp_nilpotent_intertiner X.K X.κ X.s X.T X.D X.basis h_matrix_identity_2 (v a) (boolean_component_weight.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span_aux' v boolean_component_weight.2.1 _ (by rintro _ ⟨a, rfl⟩; exact h_deformation a)
  simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h
  exact h.trans (Finset.card_image_le.trans (by simp))

private theorem iterate_growth_lower_bound_height_bound_framework_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    8 * (g + 1) ^ 2 ≤ G^[3] g ∧ 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g ∧ G (8 * (g + 1) ^ 2) ≤ G^[4] g ∧
      (8 * (g + 1) ^ 2 + 1) * G (G (8 * (g + 1) ^ 2)) ≤ G^[6] g := by
  have a₁ : g + 1 ≤ G^[1] g := by simpa using hG.lower_tail_sup g
  have a₂ : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have a₃ : 8 * (g + 1) ^ 2 ≤ G^[3] g := by
    rw [sq]; exact hG.entropy_subadditive a₂ (hG.entropy_subadditive a₁ a₁)
  have a₄ : 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g :=
    hG.c_plus_8_le_C a₃ (le_trans (by norm_num) (hG.up a₂ (by norm_num)))
  have a₅ : G (8 * (g + 1) ^ 2) ≤ G^[4] g := hG.iterate_bound_apply_g a₃
  have a₆ : G (G (8 * (g + 1) ^ 2)) ≤ G^[5] g := hG.iterate_bound_apply_g a₅
  exact ⟨a₃, a₄, a₅, hG.entropy_subadditive (hG.up a₄ (by norm_num)) a₆⟩

private theorem defect_upper_bound (g : ℕ) {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) :
    (2 * g + 5) * (J / ((8 * (g + 1) ^ 2 : ℕ) + 1)) ≤ J / (g + 1) := by
  have hp : (0 : ℝ) < (8 * (g + 1) ^ 2 : ℕ) + 1 := by positivity
  have hq : (0 : ℝ) < g + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  have h : ((2 * g + 5) * (g + 1) : ℝ) ≤ (8 * (g + 1) ^ 2 : ℕ) + 1 := by
    push_cast; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h left_kernel_of_one_minus_eps]

theorem main_result_inductive_step : inductive_step_bound_height_bound_framework_3 := by
  intro mono n G G₁ H G' hA values cone_dichotomy_for_element monotone_upper_algebraic_adjoin_dependence recursive_finset space step below X E Φ r g v J hr h_intro_hypothesis_2 hΦ boolean_component_weight
  have hG : good_function_structure_probabilistic_independence_bounds G := hA.1.1
  have hH : good_function_structure_probabilistic_independence_bounds H := hA.2.2.1
  have hGG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (iterate_bound_chain_height_bound_framework_3 hA le_rfl hi).2.2
  have left_kernel_of_one_minus_eps : 0 ≤ J := by
    obtain ⟨-, -, g', -, height_and_eval_zero, -⟩ := h_intro_hypothesis_2
    exact filtration_data_structure_submodule_filtration_floor_decomposition.implies_nonneg_J X height_and_eval_zero
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · exact below X E Φ r g v J hlt
      (mono G G' X g g 0 J hG le_rfl le_rfl (fun b _ => hGG' 3 (by norm_num) b) h_intro_hypothesis_2) hΦ boolean_component_weight
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨b₃, b₄, h_b3_prop, b₆⟩ := iterate_growth_lower_bound_height_bound_framework_3 hG g
  set g₂ := 8 * (g + 1) ^ 2 with hg₂
  set g₃ := G g₂ with hg₃
  have g_le_g2 : g ≤ g₂ := by rw [hg₂]; nlinarith
  have g2_le_g3 : g₂ ≤ g₃ := (hG.lower_tail_sup g₂).le
  have h_g_le_g3 : g ≤ g₃ := g_le_g2.trans g2_le_g3
  have h_compat_expansion : X.valuation_compatibility_state_machine_expansion g₂ (G g₂) J :=
    filtration_data_structure_submodule_filtration_floor_decomposition.iterate_bound_transfer X mono values hG (k := 3) g_le_g2 b₃ (fun b _ => hGG' _ (by norm_num) b) h_intro_hypothesis_2
  have h_compat_4 : X.valuation_compatibility_state_machine_expansion g₃ (G g₃) J :=
    filtration_data_structure_submodule_filtration_floor_decomposition.iterate_bound_transfer X mono values hG (k := 4) h_g_le_g3 h_b3_prop (fun b _ => hGG' _ (by norm_num) b) h_intro_hypothesis_2
  have h_commutator_sq : X.existence_condition_embedding_conditions_and_enumeration H g₃ J := by
    refine mono H G' X g g₃ 1 J hH h_g_le_g3 (by simpa using (iterate_bound_chain_height_bound_framework_3 hA h_b3_prop (by norm_num)).1) ?_ h_intro_hypothesis_2
    intro b _
    exact (hH.iterate_monotone_in_exponent_height_bounds_transfer (i := 1 + 3) (j := 99) (by norm_num) le_rfl).trans (hA.2.2.2 b)
  have commutator_sq_cond : X.existence_condition_embedding_conditions_and_enumeration G g₃ J :=
    mono G G' X g g₃ 4 J hG h_g_le_g3 h_b3_prop (fun b _ => hGG' _ (by norm_num) b) h_intro_hypothesis_2
  have place_log_norm_eq : r ≤ g := by
    have h := h_intro_hypothesis_2.1.card_le
    have := derivation_count_bound_height_bound_framework_3 X boolean_component_weight.1
    omega
  set u := J / ((g₂ : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hp₂ : (0 : ℝ) < (g₂ : ℝ) + 1 := by positivity
  have h_unipotent_radical_subgroup : (G g₃ : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hp₂, mul_comm]
    exact_mod_cast real_bound_from_iterate hA h_intro_hypothesis_2 b₆ (by norm_num)
  have h_t_bound : (2 * g + 5) * u ≤ J / (g + 1) := defect_upper_bound g left_kernel_of_one_minus_eps
  have h_j_over_bound : J / ((g₃ : ℝ) + 1) ≤ u :=
    div_le_div_of_nonneg_left left_kernel_of_one_minus_eps hp₂ (by exact_mod_cast Nat.succ_le_succ g2_le_g3)
  have hint : X.completable_to_basis (G g₂) v := by
    refine recursive_finset X E Φ r g₂ v J h_compat_expansion (filtration_data_structure_submodule_filtration_floor_decomposition.finset_property_monotone X hΦ g_le_g2) (filtration_data_structure_submodule_filtration_floor_decomposition.monotone_in_degree_monotonicity_of_valuation_and_height_conditions_6 X boolean_component_weight g_le_g2) ?_
    intro Φ' diagonalize_cover_result hsub
    rcases cone_dichotomy_for_element X E Φ' r g₃ v (-2 * u) J h_compat_4 diagonalize_cover_result (filtration_data_structure_submodule_filtration_floor_decomposition.has_derivatives_monotone X boolean_component_weight.1 h_g_le_g3) with group_convolution_form | hbasis
    · exfalso
      have hΛ : -(g₃ * J) ≤ -2 * u := by
        have h₁ : u ≤ J := div_le_self left_kernel_of_one_minus_eps (by linarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)])
        have h₂ : (2 : ℝ) ≤ g₃ := by exact_mod_cast le_trans (by omega) (hG.frame_growth_lower_bound g₂)
        nlinarith
      obtain ⟨X', weight_data_hypothesis, r', g₁, v', hr', hg₁, h_remaining_7, h_eval_sum_endo, hv', hex⟩ :=
        step X E Φ' r g₃ v (-2 * u) J h_commutator_sq diagonalize_cover_result (filtration_data_structure_submodule_filtration_floor_decomposition.monotone_in_degree_monotonicity_of_valuation_and_height_conditions_6 X boolean_component_weight h_g_le_g3) hΛ group_convolution_form
      have h₁ := below X' E weight_data_hypothesis r' g₁ v' J hr' h_remaining_7 h_eval_sum_endo hv'
      have h₂ := monotone_upper_algebraic_adjoin_dependence X E Φ Φ' r g₃ v J h_compat_4 (filtration_data_structure_submodule_filtration_floor_decomposition.finset_property_monotone X hΦ h_g_le_g3) diagonalize_cover_result hsub
        (filtration_data_structure_submodule_filtration_floor_decomposition.has_derivatives_monotone X boolean_component_weight.1 h_g_le_g3)
      have h₃ : ((g : ℝ) + 1) * (-2 * u) ≤ min (-2 * u) (r * (-2 * u)) := by
        have hr' : (r : ℝ) ≤ g := by exact_mod_cast place_log_norm_eq
        exact le_min (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) (by nlinarith)
      have h₄ : J / ((g₁ : ℝ) + 1) ≤ J / ((g₃ : ℝ) + 1) :=
        div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (by positivity) (by exact_mod_cast Nat.succ_le_succ hg₁)
      nlinarith
    · exact filtration_data_structure_submodule_filtration_floor_decomposition.monotone_in_Lambda X hbasis (by linarith)
  have h := space X E Φ r g₃ v J commutator_sq_cond (filtration_data_structure_submodule_filtration_floor_decomposition.finset_property_monotone X hΦ h_g_le_g3) (filtration_data_structure_submodule_filtration_floor_decomposition.has_derivatives_monotone X boolean_component_weight.1 h_g_le_g3) hint
  have h' : J / ((g₃ : ℝ) + 1) ≤ J / ((g : ℝ) + 1) :=
    div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (by positivity) (by exact_mod_cast Nat.succ_le_succ h_g_le_g3)
  linarith

end bounded_height_framework.V.height_bound_framework_2
