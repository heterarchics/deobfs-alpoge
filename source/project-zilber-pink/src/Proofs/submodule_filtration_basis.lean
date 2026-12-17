module
public import Proofs.truncation_ergodic_convergence
import Proofs.basis_hom_scaling
import Proofs.measure_step_bounds
import Proofs.flag_preserving_linear_map

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def displacement_bound_condition (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace integral_element_structure
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M)
include hg
theorem swap_image_rank_one : finite_strict_complete_distance.theta_log_map (𝔟.proj_map_x g c) = 𝔟.rank_in_subset := shifted_submodule_hilbert_sieve.swap_image_rank_one hg 𝔟 c
omit hg in
theorem monotone_in_basis {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) : 𝔟.proj_map_x g c ≤ approx_extension.proj_map_x g c :=
  shifted_submodule_hilbert_sieve.monotone_in_basis h g c
theorem const_submodule (S : M.Sub Unit) : (const S).proj_map_x g c = c.chain_equals Unit S :=
  shifted_submodule_hilbert_sieve.const_submodule hg c S
theorem proj_map_integrality : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (𝔟.proj_map_x g c) := shifted_submodule_hilbert_sieve.proj_map_integrality 𝔟 g c
theorem step_filter_sup_inf_identity (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.proj_map_x g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.div_nat_map g c.z c.R j := by
  have h := shifted_submodule_hilbert_sieve.step_filter_sup_inf_identity 𝔟 g c ⟨j, by omega⟩
  simp only [shifted_submodule_hilbert_sieve.approx_star, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at h
  exact h
theorem map_invariant_under_z_shift {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : pair_with_step_bound M)
    (m : ℤ) (hz : c'.z = c.z.translate_step m) (hz' : c'.z' = c.z'.translate_step (-m)) :
    𝔟.proj_map_x g' c' = 𝔟.proj_map_x g c :=
  (shifted_submodule_hilbert_sieve.scalar_row_invariance hg hg' h 𝔟 c').trans (shifted_submodule_hilbert_sieve.evaluation_independent_of_c hz hz' hg 𝔟)
theorem zero_chain_eq (hz : c.z = 0) : 𝔟.proj_map_x g c = 𝔟.box_sum_over_finite_set (matrix_to_pair g) :=
  shifted_submodule_hilbert_sieve.zero_chain_eq hg 𝔟 hz
theorem bilinear_gl_action_equiv (γ : GL (Fin 2) K) : (𝔟.gamma_order_equiv γ).proj_map_x (g * γ) c = 𝔟.proj_map_x g c := by
  simp only [integral_element_structure.proj_map_x, integral_element_structure.div_nat_map, gl_action_right_mul_invariance]
theorem compatible_with_hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z') :
    (𝔟.hom φ).proj_map_x g c' = φ.app Unit (𝔟.proj_map_x g c) :=
  shifted_submodule_hilbert_sieve.compatible_with_hom φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem pull_smul_identity (Λ : chain_threshold_structure K) (s : OnePoint K) :
    (𝔟.pull Λ).proj_map_x (one_point_matrix_matrix_step_filtration_foundations s) (c.smul Λ.q) = 𝔟.proj_map_x (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) c :=
  shifted_submodule_hilbert_sieve.pull_smul_identity 𝔟 c Λ s
theorem main_potential_bound (y : M.F) :
    𝔟.derivation_image g y - 𝔟.derivation_image g c.z ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') :=
  shifted_submodule_hilbert_sieve.main_potential_bound hg 𝔟 c y
theorem step_distance_bound_by_compl (c' : pair_with_step_bound M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, displacement_bound_condition A B (c.z.step a) ∧ displacement_bound_condition A B (c.z'.step a) ∧ displacement_bound_condition A B (c'.z.step a) ∧
      displacement_bound_condition A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    valued_lattice.D1_lt_d (𝔟.proj_map_x g c) (𝔟.proj_map_x g c') ≤ 4 * finite_strict_complete_distance.theta_log_map B := by
  refine shifted_submodule_hilbert_sieve.step_distance_bound_by_compl hg 𝔟 c c' hAB (fun a S hS => ?_) he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  exacts [h₁, h₂, h₃, h₄]
end integral_element_structure

theorem step_function_structure_matrix_step_filtration_foundations.matrix_transform_preserves_step_property (b : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : pair_with_step_bound M) :
    step_function_props fun a => (b.step a).proj_map_x g c :=
  b.monotone_map_preserves_step (fun 𝔟 => 𝔟.proj_map_x g c) (fun _ _ h => shifted_submodule_hilbert_sieve.monotone_in_basis h g c)
    ((shifted_submodule_hilbert_sieve.const_submodule hg c ⊤).trans (c.pair_filter_map_top_is_top Unit))
    ((shifted_submodule_hilbert_sieve.const_submodule hg c ⊥).trans (c.comap_bot_is_bot Unit))
def step_function_structure_matrix_step_filtration_foundations.proj_map_x (b : step_function_structure_matrix_step_filtration_foundations M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : pair_with_step_bound M) : M.F :=
  (b.matrix_transform_preserves_step_property hg c).to_module_map
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
