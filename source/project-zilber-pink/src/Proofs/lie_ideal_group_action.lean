import Proofs.bilinear_form_matrix
import Proofs.analytic_map_transfer
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem action_composition_law_number_theoretic_transfer (choice_q_H_pi_bound : symplectic_action_axiom) (δ γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : multiplicative_action_instance (δ * γ).1 τ = multiplicative_action_instance δ.1 (multiplicative_action_instance γ.1 τ) := by
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := choice_q_H_pi_bound g
  rw [a1, a1, a1, ← ((a_le_t_minus_invR_times_J_with_Q _ (a2 γ).1).2 τ h).2.2 _ (a2 δ).1]
  exact congrArg (mobius_transform_matrix_quadratic_form_bounds · τ) (norm_mul_group_action_estimates (R := ℚ) δ γ)

theorem action_identity_law_number_theoretic_transfer (choice_q_H_pi_bound : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  obtain ⟨a1, -, a3, -⟩ := choice_q_H_pi_bound g
  rw [a1]
  exact (congrArg (mobius_transform_matrix_quadratic_form_bounds · τ) (norm_one_group_action_estimates (R := ℚ))).trans (a3 τ).1

theorem lie_algebra_conjugation_iff {γ : multiplicative_submultiplicative g} {𝔩 coset_elem : Lie g} (h : compatible_data (omega_is_good γ.1) 𝔩 coset_elem) (A : matrix_over g ℚ) : conjugate_by_gamma_group_action_analytic_solution ℚ γ⁻¹ A ∈ 𝔩 ↔ A ∈ coset_elem := by
  have := h (conjugate_by_gamma_group_action_analytic_solution ℚ γ⁻¹ A)
  rw [show omega_is_good γ.1 = coord_is_special ℚ γ from rfl, norm_inv_eq_inv_norm] at this
  rw [this]
  exact iff_of_eq (congrArg (· ∈ coset_elem) (group_action_inv_left_group_action_estimates γ A))

theorem lie_ideal_existence_under_action (choice_q_H_pi_bound : symplectic_action_axiom) (action_preserves_subspace_and_rank : axiom_equivariance) (α : multiplicative_submultiplicative g) {τ : triplet_structure g} {𝔥 : Lie g} (h : unimodular_closure_property 𝔥 τ) :
    ∃ witness_lie, compatible_data (omega_is_good α.1) 𝔥 witness_lie ∧ unimodular_closure_property witness_lie (multiplicative_action_instance α.1 τ) ∧ ∀ N, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N → valuation_divisibility_property_bounded_integer_matrix_constructions (witness_lie : Set (matrix_over g ℚ)) N := by
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := action_preserves_subspace_and_rank g _ ((choice_q_H_pi_bound g).2.1 α).1
  obtain ⟨witness_lie, hc⟩ := bound_iterated 𝔥
  obtain ⟨-, block_matrix_assembly, le_two_pow_T⟩ := card_le_two_pow_T _ _ hc
  rw [(choice_q_H_pi_bound g).1]
  refine ⟨witness_lie, hc, ⟨(le_two_pow_T τ h.1.1).2.2.1 h.1, fun A hA B hB => ?_⟩, block_matrix_assembly α rfl⟩
  rw [← lie_algebra_conjugation_iff (k_leq_R_bound τ h.1.1).1, group_action_sub, group_action_mul_linear, group_action_mul_linear]
  exact h.2 _ ((lie_algebra_conjugation_iff hc A).2 hA) _ ((lie_algebra_conjugation_iff hc B).2 hB)

theorem action_preserves_bound_number_theoretic_transfer (choice_q_H_pi_bound : symplectic_action_axiom) (action_preserves_subspace_and_rank : axiom_equivariance) (α : multiplicative_submultiplicative g) {τ : triplet_structure g} {Y : ℝ} (h : choice_admissibility τ Y) : choice_admissibility (multiplicative_action_instance α.1 τ) Y := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := action_preserves_subspace_and_rank g _ ((choice_q_H_pi_bound g).2.1 α).1
  obtain ⟨exponential_size_witness, hc⟩ := bound_iterated 𝔫
  obtain ⟨-, block_matrix_assembly, le_two_pow_T⟩ := card_le_two_pow_T _ _ hc
  rw [(choice_q_H_pi_bound g).1]
  refine ⟨exponential_size_witness, N, fun h => h1 (eq_bot_iff.2 fun A hA => ?_), (le_two_pow_T τ h2.1.1).2.1 h2,
    fun A hA => (lie_algebra_conjugation_iff (k_leq_R_bound τ h2.1.1).1 A).1 (h3 ((lie_algebra_conjugation_iff hc A).2 hA)), block_matrix_assembly α rfl N h4, h5⟩
  have reduction_coordinate_height_dichotomy := (lie_algebra_conjugation_iff hc (conjugate_by_gamma_group_action_analytic_solution ℚ α A)).1 (by rwa [group_action_inv_right])
  rw [h, LieSubalgebra.mem_bot] at reduction_coordinate_height_dichotomy
  rw [LieSubalgebra.mem_bot, ← group_action_inv_right α A, reduction_coordinate_height_dichotomy]
  simp [conjugate_by_gamma_group_action_analytic_solution]

theorem dual_lattice_product_bound (P Q : indexed_function g ℤ) {Λ Λ' : Set (indexed_function g ℤ)} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ span_of_integer_set Λ, int_to_real_matrix P * y * int_to_real_matrix Q ∈ span_of_integer_set Λ' := fun y hy => by
  refine Submodule.span_le (p := (span_of_integer_set Λ').comap ((LinearMap.mulRight ℝ (int_to_real_matrix Q)).comp (LinearMap.mulLeft ℝ (int_to_real_matrix P))))
    |>.2 ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨_, h z hz, by rw [cast_mul_2, cast_mul_2]; rfl⟩

theorem conjugation_formula_number_theoretic_transfer {G : Type} [Group G] (α : multiplicative_submultiplicative g) (ρ : G →* multiplicative_submultiplicative g) (γ : G) : conjugated_representation α ρ γ = α * ρ γ * α⁻¹ := rfl

theorem conjugated_action_identity (choice_q_H_pi_bound : symplectic_action_axiom) (α δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    multiplicative_action_instance (α * δ * α⁻¹).1 (multiplicative_action_instance α.1 τ) = multiplicative_action_instance α.1 (multiplicative_action_instance δ.1 τ) := by
  rw [← action_composition_law_number_theoretic_transfer choice_q_H_pi_bound _ _ h, ← action_composition_law_number_theoretic_transfer choice_q_H_pi_bound _ _ h, inv_mul_cancel_right]

theorem conjugated_family_preserves_structure (choice_q_H_pi_bound : symplectic_action_axiom) {G : Type} [Group G] {ρ : Bool → G →* multiplicative_submultiplicative g} {𝒯 : Set (Bool → triplet_structure g)} (h : compatible_family_truncated_gauge_approximation ρ 𝒯)
    (α : Bool → multiplicative_submultiplicative g) : compatible_family_truncated_gauge_approximation (fun j => conjugated_representation (α j) (ρ j)) (map_submodule_by_linear α '' 𝒯) where
  mem := by
    rintro _ ⟨τ, hτ, rfl⟩ j
    exact (equivariance_of_embedding choice_q_H_pi_bound _ (h.mem τ hτ j)).1
  lift_matrix_invariance := by
    rintro γ _ ⟨τ, hτ, rfl⟩
    exact ⟨_, h.lift_matrix_invariance γ τ hτ, funext fun j => (conjugated_action_identity choice_q_H_pi_bound _ _ (h.mem τ hτ j)).symm⟩
  conn := h.conn.image _ (continuousOn_pi.2 fun j => by
    simp only [map_submodule_by_linear, (choice_q_H_pi_bound g).1]
    exact ContinuousOn.comp (f := fun τ : Bool → triplet_structure g => τ j) ((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 (α j)).1).1
      (continuous_apply j).continuousOn fun τ hτ => h.mem τ hτ j)
  four := fun j γ => by
    have e : (α j * ρ j γ * (α j)⁻¹).1 - 1 = (α j).1 * ((ρ j γ).1 - 1) * ((α j)⁻¹).1 := by
      rw [mul_sub, sub_mul, mul_one, inv_mul_cancel_left_2]
      rfl
    have : p_adic_valuation_bound_spectral_decomposition_core 4 ((α j * ρ j γ * (α j)⁻¹).1 - 1) := e ▸ det_divisible_left_mul (det_divisible_right_mul _ (h.four j γ)) _
    exact this
  key := by
    rintro i j Λ hΛ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ y hy
    have h1 := h.key i j {z | kronecker_conjugation_matrix (α j) * z * kronecker_conjugation_matrix (α i)⁻¹ ∈ Λ} (fun γ z hz => by
      have := hΛ γ _ hz
      simp only [conjugation_formula_number_theoretic_transfer, _root_.mul_inv_rev, inv_inv, matrix_rep_mul_group_action_estimates, mul_assoc] at this
      rw [← mul_assoc (kronecker_conjugation_matrix (α j)⁻¹), matrix_rep_inv_left, one_mul, ← mul_assoc (kronecker_conjugation_matrix (α i)⁻¹), matrix_rep_inv_left, one_mul] at this
      simpa only [Set.mem_setOf_eq, mul_assoc] using this) τ hτ τ' hτ' _
      (dual_lattice_product_bound (kronecker_conjugation_matrix (α j)⁻¹) (kronecker_conjugation_matrix (α i)) (fun z hz => by
        simp only [Set.mem_setOf_eq, mul_assoc]
        rwa [matrix_rep_inv_right, mul_one, ← mul_assoc, matrix_rep_inv_right, one_mul]) y hy)
    have h2 := dual_lattice_product_bound (kronecker_conjugation_matrix (α j)) (kronecker_conjugation_matrix (α i)⁻¹) (Λ' := Λ) (fun z hz => hz) _ h1
    rw [← norm_equivariance_of_mul] at h2
    simp only [mul_assoc] at h2
    rw [norm_mul_inv_eq_one, mul_one, ← mul_assoc, norm_mul_inv_eq_one, one_mul] at h2
    simpa only [map_submodule_by_linear, (equivariance_of_embedding choice_q_H_pi_bound _ (h.mem τ hτ _)).2, (equivariance_of_embedding choice_q_H_pi_bound _ (h.mem τ' hτ' _)).2, group_action_sub] using h2
  split := fun j => by
    obtain ⟨Z, h1, h2⟩ := h.split j
    refine ⟨conjugate_by_gamma_group_action_analytic_solution ℝ (α j) Z, fun γ => by rw [conjugation_formula_number_theoretic_transfer, mul_right_mul, mul_right_mul, group_action_inv_right, h1], ?_⟩
    rintro U hU _ ⟨τ, hτ, rfl⟩ a ha
    have h3 : conjugate_by_gamma_group_action_analytic_solution ℝ (α j) _ ∈ U := h2 (U.comap ((LinearMap.mulRight ℝ (coord_is_special ℝ (α j)⁻¹)).comp
      (LinearMap.mulLeft ℝ (coord_is_special ℝ (α j))))) (fun γ x hx => by
        have := hU γ (conjugate_by_gamma_group_action_analytic_solution ℝ (α j) x) hx
        rw [conjugation_formula_number_theoretic_transfer, mul_right_mul, mul_right_mul, group_action_inv_right] at this
        exact this) τ hτ (conjugate_by_gamma_group_action_analytic_solution ℝ (α j)⁻¹ a) (by
        show conjugate_by_gamma_group_action_analytic_solution ℝ (α j) _ ∈ U
        rwa [group_action_inv_left_group_action_estimates])
    simpa only [map_submodule_by_linear, (equivariance_of_embedding choice_q_H_pi_bound _ (h.mem τ hτ _)).2, group_action_sub, group_action_mul_linear, group_action_inv_left_group_action_estimates] using h3

theorem map_beta_commutes_with_evaluation (f : upper_triangle_function g → upper_triangle_function g) (a : bounded_by_iterated g) (t : ℂ) : (a.map f).β t = f (a.β t) := rfl
theorem pairwise_op_decomp (α : Bool → multiplicative_submultiplicative g) (τ : Bool → triplet_structure g) (j : Bool) : map_submodule_by_linear α τ j = multiplicative_action_instance (α j).1 (τ j) := rfl

theorem map_composition_equivalence {a : bounded_by_iterated g} {f₁ f₂ f₃ f₄ : upper_triangle_function g → upper_triangle_function g} (h : ((a.map f₁).map f₂).integral_at_top)
    (he : ∀ t ∈ ball a.c a.R, f₂ (f₁ (a.β t)) = f₄ (f₃ (a.β t))) : weight_split_data ((a.map f₁).map f₂) ((a.map f₃).map f₄) :=
  eqOn_implies_relation h rfl rfl he

theorem existence_of_transition_matrix : hypothesis_chain_for_inductive_step := by
  intro delta_eq_difference h_main_implication choice_q_H_pi_bound action_preserves_subspace_and_rank construct_submodule_family equiv_preserves_unit_coordinate _ _ g
  refine ⟨fun c₀ G _ ρ 𝒯 A a τ₀ Y α h => ?_, fun α τ hτ => ⟨fun Y h => ?_, fun 𝔥 h =>
    (lie_ideal_existence_under_action choice_q_H_pi_bound action_preserves_subspace_and_rank α h).imp fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  swap
  · have := action_preserves_bound_number_theoretic_transfer choice_q_H_pi_bound action_preserves_subspace_and_rank α⁻¹ h
    rwa [← action_composition_law_number_theoretic_transfer choice_q_H_pi_bound _ _ hτ, inv_mul_cancel, action_identity_law_number_theoretic_transfer choice_q_H_pi_bound] at this
  obtain ⟨C, -, hE⟩ := equiv_preserves_unit_coordinate g
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := h.base
  have h2 := h.two
  have han : ∀ δ : multiplicative_submultiplicative g, AnalyticOnNhd ℂ (extend_action δ) (transcendence_flatness_framework g) := fun δ => ((h_main_implication g).2.2 δ).1
  have hmp : ∀ δ : multiplicative_submultiplicative g, Set.MapsTo (extend_action δ) (transcendence_flatness_framework g) (transcendence_flatness_framework g) := fun δ v boolean_component_weight => ((delta_eq_difference g).2.2.2 δ v boolean_component_weight).2.1
  have hsy : ∀ τ ∈ 𝒯, ∀ t, τ false = sym (a.β t) → map_submodule_by_linear α τ false = sym ((a.map (extend_action (α false))).β t) :=
    fun τ hτ v boolean_component_weight => by rw [map_beta_commutes_with_evaluation, extend_action, ← boolean_component_weight, (delta_eq_difference g).1 _ (equivariance_of_embedding choice_q_H_pi_bound _ (h.height_bind_le.mem τ hτ _)).1, pairwise_op_decomp]
  refine ⟨by linarith, conjugated_family_preserves_structure choice_q_H_pi_bound h.height_bind_le α, h.gen, ⟨map_preserves_property_number_theoretic_transfer bound_iterated (han _) (hmp _), k_leq_R_bound,
    (Real.exp_le_exp.2 (by linarith)).trans card_le_two_pow_T, ⟨_, block_matrix_assembly, rfl⟩, hsy _ block_matrix_assembly _ le_two_pow_T⟩, ?_, fun γ hγ j => ?_,
    fun m Q hQ hm hR => ?_⟩
  · obtain ⟨k, hk, hs⟩ := h.ch
    refine ⟨k + 1, by push_cast; linarith, fun γ hγ => ?_⟩
    refine (construct_submodule_family _ _ weight_split_data (weight_split_data (g := g)) k 1 _ _ _).2.1 (map_preserves_relation_number_theoretic_transfer (hs γ hγ) (han _) (hmp _))
      ((construct_submodule_family _ _ weight_split_data (weight_split_data (g := g)) 0 0 _ _ a).2.2.2.1.1
        (map_composition_equivalence (map_preserves_property_number_theoretic_transfer (map_preserves_property_number_theoretic_transfer bound_iterated (han _) (hmp _)) (han _) (hmp _)) fun t ht => ?_))
    rw [← ((delta_eq_difference g).2.2.2 _ _ (bound_iterated.2.2 ht)).2.2.2, ← ((delta_eq_difference g).2.2.2 _ _ (bound_iterated.2.2 ht)).2.2.2, conjugation_formula_number_theoretic_transfer,
      inv_mul_cancel_right]
  · have m1 := h.height_bind_le.mem _ block_matrix_assembly j
    have double_poly_map := (equivariance_of_embedding choice_q_H_pi_bound (ρ j γ) m1).1
    have e1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
    have e2 : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
    have h3 := (((hE _ m1).2.2.2 _ double_poly_map).2 _ e1 (h.eq γ hγ j)).2.1 _ e2
    have h4 := (((hE _ m1).2.2.2 _ double_poly_map).2 _ (e1.trans e2) h3).2.2.2.1 (α j)
    rwa [pairwise_op_decomp, conjugation_formula_number_theoretic_transfer, conjugated_action_identity choice_q_H_pi_bound _ _ m1]
  · obtain ⟨τ, hτ, h3, 𝔥, N, h4, h5, reduction_coordinate_height_dichotomy⟩ := h.modular_form_norm_estimates m Q hQ hm hR
    obtain ⟨witness_lie, -, h7, z_sub_x_ne_zero⟩ := lie_ideal_existence_under_action choice_q_H_pi_bound action_preserves_subspace_and_rank (α false) h4
    have := Real.log_natCast_nonneg Q
    exact ⟨_, ⟨τ, hτ, rfl⟩, hsy τ hτ _ h3, witness_lie, N, by rwa [pairwise_op_decomp], z_sub_x_ne_zero N h5,
      reduction_coordinate_height_dichotomy.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer
