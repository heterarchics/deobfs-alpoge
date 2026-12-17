module

public import Proofs.mollifier_step_functions
import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem projection_map_nonexpansive (z z' : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.base_point z) (v.base_point z') ≤ dist z z' :=
  (v.g_lipschitz_and_bilinear_bound z z').1.trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial z z')

theorem b_function_at_zero_vanishes (n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : v.b (0 : step_function_structure_entropy_decomposition_determinant 𝔏) n = 0 := by
  have h := v.bilinear_form_bounded_by_norm_times_distance 0 n
  have hn : norm_from_origin (0 : step_function_structure_entropy_decomposition_determinant 𝔏).is_rat_of = 0 :=
    le_antisymm ((step_function_structure_entropy_decomposition_determinant.le_R v.sub_unit_trivial 0).trans (by simp)) (by unfold normed_smul_metric_space.norm_from_origin; exact dist_nonneg)
  rw [hn, zero_mul] at h
  exact abs_nonpos_iff.1 h

end additive_combinatorics_sieve
