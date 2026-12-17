module

public import Proofs.matroid_scaling_product
public import Proofs.matrix_kronecker_submodule_maps

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub interval_module_maps
variable {M : strict_complete_distance.{0} ℚ} {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def gen_set_at_j (T : (M.product_matroid A B h hfin).Sub ι) : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι := (up ι).symm (strict_complete_distance.lift T)

def complexity_eval (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι →o (M.product_matroid A B h hfin).Sub ι where
  toFun S := strict_complete_distance.project_x h hfin (up ι S)
  monotone' _ _ l := strict_complete_distance.galois_connection_monotone ((up ι).monotone l)

theorem sub_to_ambient_up_lift (T : (M.product_matroid A B h hfin).Sub ι) : up ι (gen_set_at_j T) = strict_complete_distance.lift T := (up ι).apply_symm_apply _
theorem lift_sub_injective : Function.Injective (gen_set_at_j : (M.product_matroid A B h hfin).Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :=
  (up ι).symm.injective.comp strict_complete_distance.lift_injective_product_matroid_lift
theorem lift_sub_inf (S T : (M.product_matroid A B h hfin).Sub ι) : gen_set_at_j (S ⊓ T) = gen_set_at_j S ⊓ gen_set_at_j T :=
  (congrArg (up ι).symm (strict_complete_distance.lift_inf_2 S T)).trans ((up ι).symm.map_inf _ _)
theorem lift_sub_sup (S T : (M.product_matroid A B h hfin).Sub ι) : gen_set_at_j (S ⊔ T) = gen_set_at_j S ⊔ gen_set_at_j T :=
  (congrArg (up ι).symm (strict_complete_distance.lift_sup_x S T)).trans ((up ι).symm.map_sup _ _)
theorem closure_top_eq_a_pow : gen_set_at_j (⊤ : (M.product_matroid A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (strict_complete_distance.lift_top_2.trans (up_pow_eq_restrict A).symm)
theorem bot_sub_eq_pow_succ : gen_set_at_j (⊥ : (M.product_matroid A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (strict_complete_distance.g_lift_bottom_is_bottom.trans (up_pow_eq_restrict B).symm)
theorem closure_map_matrix (t : Matrix κ ι ℚ) (S : (M.product_matroid A B h hfin).Sub ι) :
    gen_set_at_j (S.map t : (M.product_matroid A B h hfin).Sub κ) = (gen_set_at_j S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 <| (strict_complete_distance.lift_map_matrix_product_matroid_lift_2 t S).trans <| by rw [OrderIso.map_sup, up_map_commutes, up_pow_eq_restrict, sub_to_ambient_up_lift]
theorem closure_comap_matrix (t : Matrix κ ι ℚ) (S : (M.product_matroid A B h hfin).Sub κ) :
    gen_set_at_j (S.reindex_T t : (M.product_matroid A B h hfin).Sub ι) = (gen_set_at_j S).reindex_T t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 <| (strict_complete_distance.lift_kronecker_map_eq_inf t S).trans <| by rw [OrderIso.map_inf, up_comap_commutes, up_pow_eq_restrict, sub_to_ambient_up_lift]
theorem closure_ge_b_pow (T : (M.product_matroid A B h hfin).Sub ι) : B.pow ι ≤ gen_set_at_j T :=
  bot_sub_eq_pow_succ.ge.trans ((up ι).symm.monotone (strict_complete_distance.lift_le_of_bound.2 bot_le))
theorem closure_le_a_pow (T : (M.product_matroid A B h hfin).Sub ι) : gen_set_at_j T ≤ A.pow ι :=
  ((up ι).symm.monotone (strict_complete_distance.lift_le_of_bound.2 le_top)).trans closure_top_eq_a_pow.le
theorem sub_to_ambient_preserves_rel (S T : (M.product_matroid A B h hfin).Sub ι) : (M.product_matroid A B h hfin).rel S T = M.rel (gen_set_at_j S) (gen_set_at_j T) := by
  rw [strict_complete_distance.product_matroid_rel_eq_lift_rel, ← sub_to_ambient_up_lift, ← sub_to_ambient_up_lift, rel_up_eq_rel_interval_module_maps_2]

theorem ambient_sub_to_interval_roundtrip {S : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) : gen_set_at_j (complexity_eval h hfin ι S) = S :=
  (up ι).symm_apply_eq.2 <| (strict_complete_distance.lift_galois_connection_eq_inf_sup _).trans <| by
    rw [← up_pow_eq_restrict, ← up_pow_eq_restrict, ← OrderIso.map_inf, ← OrderIso.map_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem submodule_section_retraction_left_inverse (T : (M.product_matroid A B h hfin).Sub ι) : complexity_eval h hfin ι (gen_set_at_j T) = T :=
  lift_sub_injective (ambient_sub_to_interval_roundtrip (closure_ge_b_pow T) (closure_le_a_pow T))
theorem submodule_section_retraction_right_inverse {S : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {T : (M.product_matroid A B h hfin).Sub ι} (e : gen_set_at_j T = S) : complexity_eval h hfin ι S = T :=
  e ▸ submodule_section_retraction_left_inverse T

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
