module

public import Proofs.matroid_scaling_product
import Proofs.submodule_interval_map
import Proofs.decomposition_chain_lifts
import Proofs.submodule_closure_determinant
import Proofs.quotient_submodule_lifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open normed_smul_metric_space
namespace submodule_morphism
variable (d : submodule_morphism M N)
@[simp] theorem smul_step_commutes (x : M.F) (a : ℝ) : (d.to_module_map x).step a = d.full_step_window_sub Unit (x.step a) := rfl
include d in
theorem top_val : N.top_val = M.top_val := by rw [finite_strict_complete_distance.top_val, ← d.map_top_is_top, d.length_preserved_by_graded, finite_strict_complete_distance.top_val]
theorem projection_of_bot_is_bot_spectral_projection_determinant : d.full_step_window_sub ι ⊥ = ⊥ := step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps _ (d.length_preserved_by_graded ι)
theorem projection_commutes_with_matrix_map [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : d.full_step_window_sub κ (A.map t) = (d.full_step_window_sub ι A).map t := chain_submodule_lifts.projection_commutes_with_matrix_map d h' A
theorem projection_commutes_with_pi_sub {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.full_step_window_sub (ι × J) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => d.full_step_window_sub ι (A j) := chain_submodule_lifts.projection_commutes_with_pi_sub d A
theorem projection_is_lipschitz_one : LipschitzWith 1 d.to_module_map := step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ (d.length_preserved_by_graded Unit) (d.map_top_is_top Unit)
theorem mirror_inner_product_nonpos (x y : M.F) : inner_product_form x y ≤ inner_product_form (d.to_module_map x) (d.to_module_map y) := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ x y).1
theorem norm_preserved_under_partial_spectral_sum (x : M.F) : norm_from_origin (d.to_module_map x) = norm_from_origin x := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ x x).2
theorem field_preserved_under_projection_spectral_projection_determinant_2 (x : M.F) : (d.to_module_map x).C_measure_equals = x.C_measure_equals := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ x
theorem field_preserved_under_projection_spectral_projection_determinant_3 (x : M.F) : (d.to_module_map x).step_mean = x.step_mean := step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ x
theorem group_action_smul_linear (t : ℝ≥0) (x : M.F) : d.to_module_map (t • x) = t • d.to_module_map x := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ t x
theorem smul_preserves_zero : d.to_module_map 0 = 0 := step_function_structure_entropy_decomposition_determinant.projection_zero _ _ _
theorem smul_preserves_sup {x y : M.F} (h : inner_product_form (d.to_module_map x) (d.to_module_map y) = inner_product_form x y) : d.to_module_map (x ⊞₂ y) = d.to_module_map x ⊞₂ d.to_module_map y :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ _ _ x y h
theorem relation_preserved_under_isometric_projection {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (e : dist (d.to_module_map x) (d.to_module_map x') = dist x x') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x') := h.ball_map _ _ _ e
end submodule_morphism

namespace filtration_x
variable (C : M.filtration_x)
theorem chain_antitone (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
theorem rank_meet_lift_alternate (S T : M.Sub ι) : neg_log (C.filtration_order_embedding ι S ⊓ C.filtration_order_embedding ι T) =
    ∑ j, neg_log (quotient_subspace_map (C.chain_antitone j) ι S ⊓ quotient_subspace_map (C.chain_antitone j) ι T) := chain_submodule_lifts.rank_meet_lift_alternate C S T
theorem exists_hom_recovering_measure : ∃ φ : (finite_strict_complete_distance.Sub_prod fun j => M.quotient_module_matroid_filtration_valuation _ _ (C.chain_antitone j)).tomatroid_structure_entropy_decomposition_determinant_2.Hom C.full_step_window_sub.tomatroid_structure_entropy_decomposition_determinant_2, preserves_length φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule fun j => quotient_subspace_map (C.chain_antitone j) ι S) = C.filtration_order_embedding ι S :=
  chain_submodule_lifts.exists_hom_recovering_measure C
theorem exists_action_lift {G : Type} [Group G] (a : group_action_on_matroid G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : group_action_on_matroid G C.full_step_window_sub, C.map_gen_x.equivariant_submodule_morphism a b ∧
      ∀ g ι [Fintype ι] S, strict_complete_distance.lift ((b.hom g).app ι S) = (a.hom g).app _ (strict_complete_distance.lift S) :=
  chain_submodule_lifts.exists_action_lift C a h
theorem chain_equiv_preserved {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hc : ∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (C.c j)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (C.step_chart_map n) (C.step_chart_map n') := chain_submodule_lifts.chain_equiv_preserved C h hc
end filtration_x

section section_start_4
variable {b a : M.Sub Unit} (h : b ≤ a)
@[simp] theorem step_commutes_with_lift (x : M.F) (c : ℝ) : (lattice_homomorphism_construction h x).step c = quotient_subspace_map h Unit (x.step c) := rfl
theorem lift_surjective_matroid_filtration_valuation : Function.Surjective (quotient_subspace_map h ι) := fun T => ⟨_, interval_module_maps.submodule_interval_inverse_left_inv T⟩
theorem lift_le_iff_matroid_filtration_valuation {S T : M.Sub ι} :
    quotient_subspace_map h ι S ≤ quotient_subspace_map h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← interval_module_maps.lift_sub_le_iff, interval_module_maps.closure_of_restrict_eq_meet_join, interval_module_maps.closure_of_restrict_eq_meet_join, sup_le_iff, and_iff_left le_sup_right]
theorem lift_inf_of_le_a_pow {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    quotient_subspace_map h ι (S ⊓ T) = quotient_subspace_map h ι S ⊓ quotient_subspace_map h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_mono h)
  refine interval_module_maps.lift_sub_injective ?_
  rw [interval_module_maps.lift_sub_inf, interval_module_maps.closure_of_restrict_eq_meet_join, interval_module_maps.closure_of_restrict_eq_meet_join, interval_module_maps.closure_of_restrict_eq_meet_join, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
theorem lift_sup_of_le_a_pow {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    quotient_subspace_map h ι (S ⊔ T) = quotient_subspace_map h ι S ⊔ quotient_subspace_map h ι T := by
  refine interval_module_maps.lift_sub_injective ?_
  rw [interval_module_maps.lift_sub_sup, interval_module_maps.closure_of_restrict_eq_meet_join, interval_module_maps.closure_of_restrict_eq_meet_join, interval_module_maps.closure_of_restrict_eq_meet_join, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
theorem lift_map_matrix_inequality (t : Matrix κ ι R) (S : M.Sub ι) : (quotient_subspace_map h ι S).map t ≤ quotient_subspace_map h κ (S.map t) := by
  rw [← interval_module_maps.lift_sub_le_iff, interval_module_maps.closure_map_matrix, interval_module_maps.closure_of_restrict_eq_meet_join, interval_module_maps.closure_of_restrict_eq_meet_join]
  exact sup_le (interval_module_maps.map_meet_join_bound t S a b) le_sup_right
theorem lift_map_matrix_equality (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    quotient_subspace_map h κ (S.map t) = (quotient_subspace_map h ι S).map t := by
  refine le_antisymm ?_ (lift_map_matrix_inequality h t S)
  rw [← interval_module_maps.lift_sub_le_iff, interval_module_maps.closure_map_matrix, interval_module_maps.closure_of_restrict_eq_meet_join, interval_module_maps.closure_of_restrict_eq_meet_join, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono t le_sup_left)) _
theorem fact_b_le_a_instance_matroid_filtration_valuation_2 (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (lattice_homomorphism_construction h x) (lattice_homomorphism_construction h y) = step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_function_structure_entropy_decomposition_determinant.residue_map_abbrev b a x) (step_function_structure_entropy_decomposition_determinant.residue_map_abbrev b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [interval_module_maps.factorization_through_interval_equiv, interval_module_maps.factorization_through_interval_equiv]
  exact step_function_structure_entropy_decomposition_determinant.dist_eq_under_map _ _ _ (interval_module_maps.interval_order_equiv h).map_inf _ _
theorem lift_lipschitz_one : LipschitzWith 1 (lattice_homomorphism_construction h) :=
  .mk_one fun x y => (step_function_structure_entropy_decomposition_determinant.dist_lipschitz_sqrt_C (quotient_subspace_map h Unit) 1 _ _ _ x y).trans_eq (by simp)
end section_start_4
end finite_strict_complete_distance

end entropy_decomposition_determinant
