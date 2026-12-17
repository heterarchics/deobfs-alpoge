module

public import Proofs.gl_action_compat
public import Proofs.step_function_infimum

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator

section Lattice
variable {L : Type*} [valued_complete_lattice L]

theorem relation_symmetry_transfer {n n' z z' : step_function_structure_entropy_decomposition_determinant L} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (k : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z)
    (k' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' n ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' n' := by
  have h₁ := (hn.step_decomposition_iff z).1 k
  have h₂ := (hn.step_decomposition_iff z').1 k'
  have h₃ := hz.mirror_inner_product_nonpos n
  have h₄ := hz.mirror_inner_product_nonpos n'
  rw [hz.step_decomposition_iff, hz.step_decomposition_iff]
  rw [dist_symm_normed_cone_structure z n, dist_symm_normed_cone_structure z n'] at h₁
  rw [dist_symm_normed_cone_structure z' n, dist_symm_normed_cone_structure z' n'] at h₂
  constructor <;> linarith

theorem val_le_add_of_sup {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [valued_lattice.val_add_lattice A B, valued_complete_lattice.padic_val_nonneg_from_norm_bound (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

variable [Infinite K]

theorem val_subadditive_pointwise (x : iteration_data Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ iteration_data.const_nat_is_pred Λ S) ≤ val (x ⊓ iteration_data.const_nat_is_pred Λ A) + val (x ⊓ iteration_data.const_nat_is_pred Λ B) :=
  le_of_tendsto_of_tendsto' (iteration_data.tendsto_inf_of_pair x (iteration_data.const_nat_is_pred Λ S))
    ((iteration_data.tendsto_inf_of_pair x (iteration_data.const_nat_is_pred Λ A)).add (iteration_data.tendsto_inf_of_pair x (iteration_data.const_nat_is_pred Λ B))) h

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c : pair_with_step_bound M} {F F' : iteration_data Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

theorem F_additive_on_disjoint_decomposition (x : iteration_data Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (threshold_k : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A) (beta_r_times_V_b1_eq_M1_c_minus_a : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ iteration_data.const_nat_is_pred Λ S) = F (x ⊓ iteration_data.const_nat_is_pred Λ A) ⊔ F (x ⊓ iteration_data.const_nat_is_pred Λ B) :=
  valued_complete_lattice.monotone_decomposition_of_join F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (val_subadditive_pointwise x fun t => val_le_add_of_sup (h t))
    (hAB.mono (hF.retraction_bound_by_submodule threshold_k inf_le_right) (hF.retraction_bound_by_submodule beta_r_times_V_b1_eq_M1_c_minus_a inf_le_right))

theorem F_preserves_relation_retraction_valuation_congruence_2 {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z) (hz' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z')
    {x : iteration_data Λ M} (hx : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (x.1 t)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (F x) := by
  obtain ⟨k, k'⟩ := relation_symmetry_transfer hn c.H_dominates_image hz hz'
  refine (hn.stab_iff_stabilizes_all_pi _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.F_additive_on_disjoint_decomposition x le_top le_top (hn.ker_range_is_compl ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.stab_iff_stabilizes_all_pi _).1 (hx t) a ha
  rw [iteration_data.unit_submodule_map_top, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.retraction_bound_by_submodule (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.retraction_bound_by_submodule (k' (-a)) inf_le_right)))

end monotone_retraction_structure

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
