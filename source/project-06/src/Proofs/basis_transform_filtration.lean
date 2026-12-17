module

public import Proofs.ergodic_average_convergence
import Proofs.lattice_sieve_valuation
import Proofs.measure_step_filtration_bounds
import Proofs.flag_preserving_maps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def displacement_control_property (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace integral_element_structure
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M)
include hg
theorem swap_image_rank_one : finite_strict_complete_distance.log_cubed_bound (𝔟.proj_map_x g c) = 𝔟.rank_in_subset := shifted_submodule_hilbert_sieve.swap_image_rank_one hg 𝔟 c
omit hg in
theorem basis_transform_monotone {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) : 𝔟.proj_map_x g c ≤ approx_extension.proj_map_x g c := shifted_submodule_hilbert_sieve.basis_transform_monotone h g c
theorem const_lattice_transform (S : M.Sub Unit) : (const S).proj_map_x g c = c.pair_filter_map Unit S := shifted_submodule_hilbert_sieve.const_lattice_transform hg c S
theorem proj_map_integrality : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (𝔟.proj_map_x g c) := shifted_submodule_hilbert_sieve.proj_map_integrality 𝔟 g c
theorem basis_transform_step_decomposition_identity (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.proj_map_x g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.stab_sup_pi g c.z c.R j := by
  rw [shifted_submodule_hilbert_sieve.step_real_eq_step_integer c.z (m := c.R - j) (by simp), shifted_submodule_hilbert_sieve.step_real_eq_step_integer c.z (m := c.R - j + 1) (by simp)]
  exact shifted_submodule_hilbert_sieve.basis_transform_step_decomposition_identity 𝔟 g c ⟨j, Nat.lt_succ_of_le hj⟩
theorem proj_map_z_equiv_invariance {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : pair_with_step_bound M)
    (m : ℤ) (hz : c'.z = c.z.is_unit_translation m) (hz' : c'.z' = c.z'.is_unit_translation (-m)) : 𝔟.proj_map_x g' c' = 𝔟.proj_map_x g c :=
  (shifted_submodule_hilbert_sieve.evaluation_independent_of_c hz hz' hg' 𝔟).trans (shifted_submodule_hilbert_sieve.evaluation_invariant_under_row_scaling hg hg' h 𝔟 c)
theorem proj_map_trivial_when_z_zero (hz : c.z = 0) : 𝔟.proj_map_x g c = 𝔟.ef (matrix_to_pair g) := shifted_submodule_hilbert_sieve.proj_map_trivial_when_z_zero hg 𝔟 hz
theorem gl_equivariance (γ : GL (Fin 2) K) : (𝔟.F_gl_action_compat γ).proj_map_x (g * γ) c = 𝔟.proj_map_x g c := by
  simp only [proj_map_x, stab_sup_pi, gl_action_lattice_eq]
theorem basis_hom_map_commutes {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z') :
    (𝔟.hom φ).proj_map_x g c' = φ.app Unit (𝔟.proj_map_x g c) := shifted_submodule_hilbert_sieve.basis_hom_map_commutes φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem pull_smul_commutes (Λ : chain_threshold_structure K) (s : OnePoint K) :
    (𝔟.pull Λ).proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations s) (c.smul Λ.q) = 𝔟.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) c := shifted_submodule_hilbert_sieve.pull_smul_commutes 𝔟 c Λ s
theorem functional_bound_main (y : M.F) :
    𝔟.congruence_bound g y - 𝔟.congruence_bound g c.z ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.proj_map_x g c)) (c.map_gen_x.to_module_map y ⊞₂ c.z') := shifted_submodule_hilbert_sieve.functional_bound_main hg 𝔟 c y
theorem distance_bound_four_B (c' : pair_with_step_bound M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, displacement_control_property A B (c.z.step a) ∧ displacement_control_property A B (c.z'.step a) ∧ displacement_control_property A B (c'.z.step a) ∧
      displacement_control_property A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    valued_lattice.join_meet_val_diff (𝔟.proj_map_x g c) (𝔟.proj_map_x g c') ≤ 4 * finite_strict_complete_distance.log_cubed_bound B :=
  shifted_submodule_hilbert_sieve.distance_bound_four_B hg 𝔟 c c' hAB (fun a => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, displacement_control_property] using hs a) he
end integral_element_structure

theorem step_function_structure_matrix_step_filtration_foundations.b_step_map_well_defined (b : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : pair_with_step_bound M) :
    step_function_props fun a => (b.step a).proj_map_x g c :=
  b.monotone_composition_bounded (·.proj_map_x g c) (fun _ _ h => integral_element_structure.basis_transform_monotone c h) ((integral_element_structure.const_lattice_transform hg c _).trans (c.pair_filter_map_top_is_top _))
    ((integral_element_structure.const_lattice_transform hg c _).trans (c.comap_bot_is_bot _))
def step_function_structure_matrix_step_filtration_foundations.proj_map_x (b : step_function_structure_matrix_step_filtration_foundations M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : pair_with_step_bound M) : M.F :=
  (b.b_step_map_well_defined hg c).to_module_map
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
