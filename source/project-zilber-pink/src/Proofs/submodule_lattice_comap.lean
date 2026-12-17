module

public import Proofs.scaled_product_modules
public import Proofs.matrix_reindex_submodule

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub interval_module_maps
variable {M : strict_complete_distance.{0} ℚ} {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def gen_set_at_j (T : (M.e_is_idempotent A B h hfin).Sub ι) : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι := (up ι).symm (strict_complete_distance.lift T)

def mv_coeff_divisibility (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] :
    M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι →o (M.e_is_idempotent A B h hfin).Sub ι where
  toFun S := strict_complete_distance.lift_zmod_equidistribution_approximation h hfin (up ι S)
  monotone' _ _ l := strict_complete_distance.monotone_product_matroid_lift ((up ι).monotone l)

theorem up_of_eq_lift (T : (M.e_is_idempotent A B h hfin).Sub ι) : up ι (gen_set_at_j T) = strict_complete_distance.lift T :=
  (up ι).apply_symm_apply _

theorem lift_sub_injective :
    Function.Injective (gen_set_at_j : (M.e_is_idempotent A B h hfin).Sub ι → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :=
  (up ι).symm.injective.comp strict_complete_distance.lift_injective_product_matroid_lift

theorem lift_sub_inf (S T : (M.e_is_idempotent A B h hfin).Sub ι) : gen_set_at_j (S ⊓ T) = gen_set_at_j S ⊓ gen_set_at_j T := by
  rw [gen_set_at_j, strict_complete_distance.lift_preserves_inf_product_matroid_lift, OrderIso.map_inf]; rfl

theorem lift_sub_sup (S T : (M.e_is_idempotent A B h hfin).Sub ι) : gen_set_at_j (S ⊔ T) = gen_set_at_j S ⊔ gen_set_at_j T := by
  rw [gen_set_at_j, strict_complete_distance.lift_preserves_sup_product_matroid_lift, OrderIso.map_sup]; rfl

theorem maps_top : gen_set_at_j (⊤ : (M.e_is_idempotent A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [strict_complete_distance.lift_top_2, up_pow_commutes])

theorem maps_bot : gen_set_at_j (⊥ : (M.e_is_idempotent A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [strict_complete_distance.lift_bot_x, up_pow_commutes])

theorem map_matrix_interval_module_maps (t : Matrix κ ι ℚ) (S : (M.e_is_idempotent A B h hfin).Sub ι) :
    gen_set_at_j (S.map t : (M.e_is_idempotent A B h hfin).Sub κ) = (gen_set_at_j S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 (by rw [strict_complete_distance.lift_map_matrix_product_matroid_lift_3, OrderIso.map_sup, up_map_a_eq_up, up_of_eq_lift, up_pow_commutes])

theorem closure_comap_matrix_inf_upper_bound (t : Matrix κ ι ℚ) (S : (M.e_is_idempotent A B h hfin).Sub κ) :
    gen_set_at_j (S.preimage_2 t : (M.e_is_idempotent A B h hfin).Sub ι) = (gen_set_at_j S).preimage_2 t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [strict_complete_distance.comap_matrix_lift, OrderIso.map_inf, up_comap_matrix_commute, up_of_eq_lift, up_pow_commutes])

theorem b_pow_le (T : (M.e_is_idempotent A B h hfin).Sub ι) : B.pow ι ≤ gen_set_at_j T :=
  maps_bot (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (strict_complete_distance.real_inequality_chain_2.2 bot_le)

theorem val_le_pow_upper (T : (M.e_is_idempotent A B h hfin).Sub ι) : gen_set_at_j T ≤ A.pow ι :=
  maps_top (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (strict_complete_distance.real_inequality_chain_2.2 le_top)

theorem interval_sub_rel_preserved (S T : (M.e_is_idempotent A B h hfin).Sub ι) :
    (M.e_is_idempotent A B h hfin).rel S T = M.rel (gen_set_at_j S) (gen_set_at_j T) := by
  rw [strict_complete_distance.product_module_rel_eq_lift_rel, ← up_of_eq_lift S, ← up_of_eq_lift T, rel_up_eq_rel_interval_module_maps_3]

theorem roundtrip_interval_to_sub {S : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) :
    gen_set_at_j (mv_coeff_divisibility h hfin ι S) = S := by
  refine (up ι).symm_apply_eq.2 ?_
  change strict_complete_distance.lift (strict_complete_distance.lift_zmod_equidistribution_approximation h hfin (up ι S)) = _
  rw [strict_complete_distance.lift_formula, ← up_pow_commutes, ← up_pow_commutes, inf_eq_left.2 ((up ι).monotone h₂),
    sup_eq_left.2 ((up ι).monotone h₁)]

theorem roundtrip_sub_to_interval (T : (M.e_is_idempotent A B h hfin).Sub ι) : mv_coeff_divisibility h hfin ι (gen_set_at_j T) = T :=
  lift_sub_injective (roundtrip_interval_to_sub (b_pow_le T) (val_le_pow_upper T))

theorem interval_sub_inverse_unique {S : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {T : (M.e_is_idempotent A B h hfin).Sub ι} (e : gen_set_at_j T = S) :
    mv_coeff_divisibility h hfin ι S = T :=
  e ▸ roundtrip_sub_to_interval T

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
