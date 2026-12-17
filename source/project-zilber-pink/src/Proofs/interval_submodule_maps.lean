module

public import Proofs.scaled_product_modules
public import Proofs.submodule_scaled_bounded
public import Proofs.lattice_eval_orthogonal

@[expose] public section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.interval_module_maps
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section section_start_5
variable {b a : M.Sub Unit} {h : b ≤ a}

def gen_set_at_j (T : (M.interval_module b a h).Sub ι) : M.Sub ι := (up ι).symm (strict_complete_distance.lift T)

theorem up_of_eq_lift (T : (M.interval_module b a h).Sub ι) : up ι (gen_set_at_j T) = strict_complete_distance.lift T :=
  (up ι).apply_symm_apply _

theorem lift_sub_le_iff {S T : (M.interval_module b a h).Sub ι} : gen_set_at_j S ≤ gen_set_at_j T ↔ S ≤ T :=
  (up ι).symm.le_iff_le.trans strict_complete_distance.real_inequality_chain_2

theorem lift_sub_injective : Function.Injective (gen_set_at_j : (M.interval_module b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (lift_sub_le_iff.1 e.le) (lift_sub_le_iff.1 e.ge)

theorem of_interval_module_maps (S : M.Sub ι) : gen_set_at_j (interval_submodule_map h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show (up ι).symm (submoduleEmbedding (preimage_sub_x h (up ι S))) = _
  rw [proj_interval_up, OrderIso.symm_apply_apply]

theorem lift_sub_inf (S T : (M.interval_module b a h).Sub ι) : gen_set_at_j (S ⊓ T) = gen_set_at_j S ⊓ gen_set_at_j T := by
  show (up ι).symm (strict_complete_distance.lift (S ⊓ T)) = _
  exact (congrArg _ (strict_complete_distance.lift_preserves_inf_product_matroid_lift S T)).trans (OrderIso.map_inf _ _ _)

theorem lift_sub_sup (S T : (M.interval_module b a h).Sub ι) : gen_set_at_j (S ⊔ T) = gen_set_at_j S ⊔ gen_set_at_j T := by
  show (up ι).symm (strict_complete_distance.lift (S ⊔ T)) = _
  exact (congrArg _ (strict_complete_distance.lift_preserves_sup_product_matroid_lift S T)).trans (OrderIso.map_sup _ _ _)

theorem map_matrix_interval_module_maps (t : Matrix κ ι R) (S : (M.interval_module b a h).Sub ι) :
    gen_set_at_j (S.map t : (M.interval_module b a h).Sub κ) = (gen_set_at_j S).map t ⊔ b.pow κ := by
  rw [gen_set_at_j, OrderIso.symm_apply_eq, OrderIso.map_sup, up_map_a_eq_up, up_of_eq_lift, up_pow_commutes]
  exact strict_complete_distance.lift_map_matrix_product_matroid_lift_3 t S

theorem mem_iff_lift_mem {T : (M.interval_module b a h).Sub ι} {x} :
    x ∈ (gen_set_at_j T).1 ↔ (fun p => x p.1) ∈ (strict_complete_distance.lift T).1 :=
  submodule_equiv_of_equiv_mem_inv

theorem b_pow_le (T : (M.interval_module b a h).Sub ι) : b.pow ι ≤ gen_set_at_j T := by
  rw [gen_set_at_j, OrderIso.le_symm_apply, up_pow_commutes]; exact le_of_sub_mem_bound T

theorem val_le_pow_upper (T : (M.interval_module b a h).Sub ι) : gen_set_at_j T ≤ a.pow ι := by
  rw [gen_set_at_j, OrderIso.symm_apply_le, up_pow_commutes]; exact sub_le_pow_of_comap T

theorem val_of_interval_subobj_eq {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) :
    gen_set_at_j (interval_submodule_map h ι S) = S := by
  rw [of_interval_module_maps, inf_eq_left.2 h₂, sup_eq_left.2 h₁]

theorem submodule_interval_inverse_left_inv (T : (M.interval_module b a h).Sub ι) : interval_submodule_map h ι (gen_set_at_j T) = T :=
  lift_sub_injective (val_of_interval_subobj_eq (b_pow_le T) (val_le_pow_upper T))

theorem submodule_interval_inverse_of_Icc (c : Set.Icc b a) : gen_set_at_j (interval_submodule_map h Unit c.1) = c.1 :=
  val_of_interval_subobj_eq ((sub_pow_unit_eq_id b).le.trans c.2.1) (c.2.2.trans (sub_pow_unit_eq_id a).ge)

theorem interval_subobj_order_iff {c d : Set.Icc b a} : interval_submodule_map h Unit c.1 ≤ interval_submodule_map h Unit d.1 ↔ c ≤ d := by
  rw [← lift_sub_le_iff, submodule_interval_inverse_of_Icc, submodule_interval_inverse_of_Icc]; rfl

def interval_sub_equiv (h : b ≤ a) : Set.Icc b a ≃o (M.interval_module b a h).Sub Unit where
  toFun c := interval_submodule_map h Unit c.1
  invFun T := ⟨gen_set_at_j T, (sub_pow_unit_eq_id b).ge.trans (b_pow_le T),
    (val_le_pow_upper T).trans (sub_pow_unit_eq_id a).le⟩
  left_inv c := Subtype.ext (submodule_interval_inverse_of_Icc c)
  right_inv := submodule_interval_inverse_left_inv
  map_rel_iff' := interval_subobj_order_iff

theorem interval_sub_equiv_val [Fact (b ≤ a)] (c : Set.Icc b a) : val (interval_sub_equiv h c) = val c := by
  show val (interval_submodule_map h Unit c.1) = _
  rw [val_unfold, interval_rank_subtraction, sub_pow_unit_eq_id, sub_pow_unit_eq_id, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1,
    valued_complete_lattice.interval_val_eq_sub, val_unfold, val_unfold]

theorem interval_sub_equiv_inv [Fact (b ≤ a)] (S : M.Sub Unit) :
    interval_sub_equiv h (step_function_structure_entropy_decomposition_determinant.matrix_mod_hom b a S) = interval_submodule_map h Unit S := by
  apply lift_sub_injective
  show gen_set_at_j (interval_submodule_map h Unit (S ⊓ a ⊔ b)) = _
  rw [of_interval_module_maps, of_interval_module_maps, sub_pow_unit_eq_id, sub_pow_unit_eq_id, 
    inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem rel_via_interval_sub_equiv [Fact (b ≤ a)] (x : M.F) : lattice_homomorphism_construction h x =
    step_function_structure_entropy_decomposition_determinant.map_step_function ⟨interval_sub_equiv h, (interval_sub_equiv h).monotone⟩ interval_sub_equiv_val (interval_sub_equiv h).map_top (step_function_structure_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation b a x) :=
  step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun c _ => by
    simp only [lattice_homomorphism_construction, step_function_structure_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, step_function_structure_entropy_decomposition_determinant.monotone_map_commutes_step]
    exact (interval_sub_equiv_inv _).symm
end section_start_5

end entropy_decomposition_determinant.interval_module_maps
