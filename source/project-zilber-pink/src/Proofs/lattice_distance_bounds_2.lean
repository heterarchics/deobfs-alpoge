module
public import Proofs.equivariant_retraction_congruence
public import Proofs.martingale_eval_projection
public import Proofs.step_integral_minimizer

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator

section section_name_104
variable {L : Type*} [valued_complete_lattice L]

theorem lattice_function_subadditivity {f g k : L → ℝ} (f_i_nonzero : f ⊥ = 0) (g_at_base : g ⊥ = 0) (kappa_injective : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) :
    step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps f x - step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps g x ≤ step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps k x := by
  have hf := step_integral_minimizer.integrable_finite_range f_i_nonzero hx
  have hg := step_integral_minimizer.integrable_finite_range g_at_base hx
  have hk := step_integral_minimizer.integrable_finite_range kappa_injective hx
  rw [step_integral_minimizer.eq_integral hf, step_integral_minimizer.eq_integral hg,
    step_integral_minimizer.eq_integral hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  have := le (x.step a)
  dsimp only
  split_ifs <;> linarith
end section_name_104

variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c : pair_with_step_bound M} {F : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

private theorem gen_element_distance_bound (y : M.F) (i : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    transfer_structure_embedding_tower_proportionality.derivation_image s y (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h) - transfer_structure_embedding_tower_proportionality.derivation_image s ((Λ.Q j)⁻¹ • c.z) (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h) ≤
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (F (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h))) (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [chain_threshold_structure.Q, pow_add]; push_cast; ring
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u => by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.q_positive j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).map_gen_x.to_module_map u = c.map_gen_x.to_module_map u := fun u =>
    step_function_structure_entropy_decomposition_determinant.ext (funext fun a => hF.smul_q_invariant_on_sub_unit i (u.step a))
  have key := integral_element_structure.main_potential_bound (det_nonzero_one_point (Λ.factorization_exponent_stability_result (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [smul_z_component, ← eval2_homogeneous_scaling_compatible_embedding_lifting, smul_z_prime_component, ← eval2_homogeneous_scaling_compatible_embedding_lifting, hd, finite_strict_complete_distance.chain_transfer_class.equivariant_map_smul, ← box_equivariant, inner_smul_right_normed_cone_structure] at key
  rw [transfer_structure_embedding_tower_proportionality.evaluation_agrees_on_generators, transfer_structure_embedding_tower_proportionality.evaluation_agrees_on_generators, integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.q_positive (j + i)), gen_sub_def, mul_comm]
  exact key

theorem per_element_bound (y : M.F) (x : transfer_structure_embedding_tower_proportionality Λ M) : transfer_structure_embedding_tower_proportionality.derivation_image s y x - transfer_structure_embedding_tower_proportionality.derivation_image s ((Λ.Q j)⁻¹ • c.z) x ≤
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (F x)) (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  set C := p_adic_norm_formula y + p_adic_norm_formula z + p_adic_norm_formula w
  have hC : 0 ≤ C := by have := norm_nonneg_normed_cone_structure_3 y; have := norm_nonneg_normed_cone_structure_3 z; have := norm_nonneg_normed_cone_structure_3 w; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := element_belongs_to_epsilon_level_set j x ((ε / (C + 1)) ^ 2) (by positivity)
  set t := √(valued_lattice.D1_lt_d x (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h))
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h1 := transfer_structure_embedding_tower_proportionality.quotient_distance_bound s y x (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h)
  have h2 := transfer_structure_embedding_tower_proportionality.quotient_distance_bound s z (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h) x
  have h3 := gen_element_distance_bound hF y i 𝔟 h
  rw [← hz, ← hw] at h3
  have h4 := (abs_le.1 (step_function_structure_entropy_decomposition_determinant.lipschitz_bound_dual_step_coupling_integrals (F (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h)) (F x) w)).2
  have h5 : √(valued_lattice.D1_lt_d (F (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h)) (F x)) ≤ t := by
    exact (Real.sqrt_le_sqrt (hF.map_contracting _ _)).trans_eq (by rw [valued_lattice.dist_comm_modular_lattice_metric_3])
  rw [valued_lattice.dist_comm_modular_lattice_metric_3] at h2
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 (norm_nonneg_normed_cone_structure_3 w)
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

theorem quotient_distance_bound (y : M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth.derivation_image s y ξ - martingale_type_via_monotone_linear_growth.derivation_image s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    fin_sum_inclusion (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') (step_function_structure_entropy_decomposition_determinant.map_step_function F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have lipschitz_ext_zero : ∀ u : M.F, transfer_structure_embedding_tower_proportionality.derivation_image s u (⊥ : transfer_structure_embedding_tower_proportionality Λ M) = 0 := fun u => by
    rw [← transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot (Λ := Λ), transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties]
  have ctop : ∀ u : M.F, transfer_structure_embedding_tower_proportionality.derivation_image s u (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = u.step_mean := fun u => by
    rw [← transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top (Λ := Λ), transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]
  have cont : ∀ u : M.F, Continuous fun η : martingale_type_via_monotone_linear_growth Λ M => martingale_type_via_monotone_linear_growth.derivation_image s u η := fun u =>
    (LipschitzWith.of_le_add_mul' (p_adic_norm_formula u) fun η η' => by
      linarith [martingale_type_via_monotone_linear_growth.eval_lipschitz_bound_evaluation_continuity_lipschitz η η' s u]).continuous
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed {η : martingale_type_via_monotone_linear_growth Λ M | martingale_type_via_monotone_linear_growth.derivation_image s y η - martingale_type_via_monotone_linear_growth.derivation_image s z η ≤ fin_sum_inclusion w (step_function_structure_entropy_decomposition_determinant.map_step_function F hF.val hF.top η)} :=
    isClosed_le ((cont y).sub (cont z))
      (continuous_inner_product_identities_2.comp (continuous_const.prodMk (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one F hF.val hF.top).continuous))
  refine nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.closure_subset_iff.2 (fun η hη => ?_) (step_function_structure_entropy_decomposition_determinant.finite_step_dense ξ)
  have e : fin_sum_inclusion w (step_function_structure_entropy_decomposition_determinant.map_step_function F hF.val hF.top η) = step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (fun x => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (F x)) w) η := by
    rw [hermitian_trace_form_symmetric, step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals]; simp only [step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, hF.top]
  simp only [Set.mem_ofPred_eq, martingale_type_via_monotone_linear_growth.derivation_image, e]
  refine lattice_function_subadditivity (lipschitz_ext_zero y) (lipschitz_ext_zero z) (by rw [hF.bot_2, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties]) ?_ (hF.per_element_bound y) hη
  rw [ctop, ctop, hF.top, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, finite_strict_complete_distance.chain_transfer_class.determinant_preserves_second_component, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition,
    c.weight_inverse_exists.step_mean]
  ring
end monotone_retraction_structure

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
