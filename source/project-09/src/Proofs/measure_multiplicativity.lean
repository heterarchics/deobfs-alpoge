module

public import Proofs.supported_path_algebra
public import Proofs.submodule_generation_measure
import Proofs.kronecker_product_embedding

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {r : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)}

open submodule_rank_relation in
theorem measure_multiplicativity (h : compatible_relation r) {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ) {I I' : Finset Nat_index_type} (hd : Disjoint I I')
    (w : product_extension_data r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : submodule_generation_predicate (step_function_set path_x.shift_admissible_point m.F I) ι S) (hT : submodule_generation_predicate (step_function_set path_x.shift_admissible_point m.F I') κ T) :
    finite_strict_complete_distance.log_cubed_bound (M := m.W.N) (S.rel_prod_x T) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound T := by
  obtain ⟨ρ'⟩ := w.r.nonempty_indexed_norm_entropy_fiber
  obtain ⟨W⟩ : Nonempty (parameter_conditions ρ' (w.A.pc path_x.zero_2, w.B.pc path_x.zero_2) (w.A.pr path_x.zero_2, w.B.pr path_x.zero_2)) :=
    exists_sup_shift _ _ _ le_sup_right (by rw [ρ'.M.rel_sup_right, ρ'.rel_U_K_eq]; exact ENNReal.ofReal_ne_top)
  have L := disjoint_sum_with_coupling ρ ρ'
  obtain ⟨S', C_times_plus_T_pow, _, _, U, hU, element_of_S_j⟩ := existence_of_decomposition_A W m h hS
  obtain ⟨T', eT, _, _, U', hU', param_power⟩ := existence_of_decomposition_B W m h hT
  exact (L.sub_equiv_card (L.rel_prod_x C_times_plus_T_pow eT)).trans ((smul_submodule_rank W hU hU' element_of_S_j param_power).trans
    (congrArg₂ (· * ·) (L.sub_equiv_card C_times_plus_T_pow).symm (L.sub_equiv_card eT).symm))

theorem measure_extension_exists (h : compatible_relation r) {ρ : relation_data_indexed_norm_entropy_fiber r} (m : step_readability_data ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (product_extension_data r I I')) : product_multiplicativity_entropy_decomposition_determinant path_x.shift_admissible_point m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    measure_multiplicative_on_product _ _ (fun S T hS hT => measure_multiplicativity h m hd w S T hS hT) S T hS hT

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
