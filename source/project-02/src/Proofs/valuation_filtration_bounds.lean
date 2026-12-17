module

public import Proofs.gl_action_compat
public import Proofs.evaluation_projection_bounds
public import Proofs.step_integral

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator

section section_name_63
variable {L : Type*} [valued_complete_lattice L]

theorem integral_subadditivity_monotone_retraction_generator {f g k : L → ℝ} (pair_zero_eq_encode_decode_state : f ⊥ = 0) (g_at_base : g ⊥ = 0) (drop_first_var_aeval : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) :
    step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps f x - step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps g x ≤ step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps k x := by
  have hf := step_integral_minimizer.integrable_step_function_finite_range pair_zero_eq_encode_decode_state hx
  have hg := step_integral_minimizer.integrable_step_function_finite_range g_at_base hx
  have hk := step_integral_minimizer.integrable_step_function_finite_range drop_first_var_aeval hx
  rw [step_integral_minimizer.integral_formula_for hf, step_integral_minimizer.integral_formula_for hg, step_integral_minimizer.integral_formula_for hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end section_name_63

variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c : pair_with_step_bound M} {F : type_c Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

private theorem valuation_bound_generated (y : M.F) (i : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    type_c.congruence_bound s y (type_c.gen Λ (j + i) 𝔟 h) - type_c.congruence_bound s ((Λ.Q j)⁻¹ • c.z) (type_c.gen Λ (j + i) 𝔟 h) ≤
      inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (F (type_c.gen Λ (j + i) 𝔟 h))) (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.q_positive j).ne'
    rw [← mul_smul]
    congr 1
    simp only [chain_threshold_structure.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have map_gen_x : ∀ w, (c.smul (Λ.q ^ i)).map_gen_x.to_module_map w = c.map_gen_x.to_module_map w := fun w =>
    step_function_structure_entropy_decomposition_determinant.ext (funext fun a => hF.smul_power_invariance i _)
  have count := 𝔟.functional_bound_main (det_ne_zero_2 (Λ.punctured_nhdb_image_power (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [map_gen_x, smul_z_component, smul_z_prime_component, scale, scale, finite_strict_complete_distance.submodule_morphism.to_module_map, step_function_structure_entropy_decomposition_determinant.projection_smul, ← smul_sup_x, bregman_smul_right] at count
  rw [type_c.lipschitz_extension_eval, type_c.lipschitz_extension_eval, hF.gen, integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.q_positive _))]
  exact count

theorem valuation_bound_filtration (y : M.F) (x : type_c Λ M) : type_c.congruence_bound s y x - type_c.congruence_bound s ((Λ.Q j)⁻¹ • c.z) x ≤
    inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (F x)) (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (valued_lattice.le_of_step_le_on_dense (element_in_scaled_submodule_generator j)
    (f := fun x => type_c.congruence_bound s y x - type_c.congruence_bound s z x - inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < norm_from_origin y + norm_from_origin z + norm_from_origin w + 1 := by linarith [norm_nonneg_normed_cone_structure_2 y, norm_nonneg_normed_cone_structure_2 z, norm_nonneg_normed_cone_structure_2 w]
    refine ⟨(ε / (norm_from_origin y + norm_from_origin z + norm_from_origin w + 1)) ^ 2, by positivity, fun x' of_target => ?_⟩
    have root : √(valued_lattice.join_meet_val_diff x x') ≤ ε / (norm_from_origin y + norm_from_origin z + norm_from_origin w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, of_target.le⟩
    have h₁ := type_c.valuation_bound_extended s y x x'
    have h₂ := type_c.valuation_bound_extended s z x' x
    have h₃ := (abs_le.1 (step_function_structure_entropy_decomposition_determinant.eval_lipschitz_bound_orthogonal_pair_lattice_steps_2 (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.pt_bound_by_dist x x')) (norm_nonneg_normed_cone_structure_2 w)
    rw [valued_lattice.dist_comm_modular_lattice_metric_2] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (valued_lattice.join_meet_val_diff x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.valuation_bound_generated y i 𝔟 h)

theorem valuation_bound_extended (y : M.F) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s y ξ - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    inner_product_form (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') (step_function_structure_entropy_decomposition_determinant.ball_map F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s u : transcendental_extension_transcendental_valuation_approximation_2 Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨norm_from_origin u, norm_nonneg_normed_cone_structure_2 u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (transcendental_extension_transcendental_valuation_approximation_2.lipschitz_bound_evaluation_continuity_lipschitz ξ η s u)).continuous
  refine step_function_structure_entropy_decomposition_determinant.dense_finite_step_range.induction (P := fun ξ => transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s y ξ - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s z ξ ≤
    inner_product_form w (step_function_structure_entropy_decomposition_determinant.ball_map F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (inner_continuous_normed_cone_structure_2.comp (continuous_const.prodMk (step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, type_c.congruence_bound s u (⊤ : type_c Λ M) = u.step_mean := fun u => by rw [← type_c.unit_submodule_map_top, type_c.lipschitz_extension_on_trivial_submodule, step_function_structure_entropy_decomposition_determinant.inner_top_eq]
  have bot : ∀ u : M.F, type_c.congruence_bound s u (⊥ : type_c Λ M) = 0 := fun u => by
    rw [← type_c.unit_submodule_map_bot, type_c.lipschitz_extension_on_trivial_submodule, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2]
  have local_existence_main : y.step_mean = z.step_mean + w.step_mean := by
    have law : (c.map_gen_x.to_module_map y).step_mean = y.step_mean := by rw [step_function_structure_entropy_decomposition_determinant.step_mean, finite_strict_complete_distance.submodule_morphism.field_preserved_under_projection_spectral_projection_determinant_2, step_function_structure_entropy_decomposition_determinant.step_mean]
    rw [hw, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (c.H_dominates_image.smul _).step_mean, law]
    ring
  have le := integral_subadditivity_monotone_retraction_generator (k := fun x => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (F x)) w) (bot y) (bot z)
    (by rw [hF.app_bot, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2]) (by rw [top, top, hF.top, step_function_structure_entropy_decomposition_determinant.inner_top_eq, local_existence_main, add_sub_cancel_left])
    (hF.valuation_bound_filtration y) hξ
  rw [dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.eval_as_supremum]
  simpa only [transcendental_extension_transcendental_valuation_approximation_2.congruence_bound, step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, hF.top] using le
end monotone_retraction_structure

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
