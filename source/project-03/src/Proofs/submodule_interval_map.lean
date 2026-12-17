module

public import Proofs.matroid_scaling_product
public import Proofs.scaled_metric_properties
public import Proofs.lattice_eval_norm_properties

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.interval_module_maps
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section section_start_2
variable {b a : M.Sub Unit} {h : b ≤ a}

def gen_set_at_j (T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : M.Sub ι := (up ι).symm (strict_complete_distance.lift T)

theorem sub_to_ambient_up_lift (T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : up ι (gen_set_at_j T) = strict_complete_distance.lift T := (up ι).apply_symm_apply _
theorem lift_sub_le_iff {S T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι} : gen_set_at_j S ≤ gen_set_at_j T ↔ S ≤ T := (up ι).symm.le_iff_le.trans strict_complete_distance.lift_le_of_bound
theorem lift_sub_injective : Function.Injective (gen_set_at_j : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (lift_sub_le_iff.1 e.le) (lift_sub_le_iff.1 e.ge)
theorem closure_of_restrict_eq_meet_join (S : M.Sub ι) : gen_set_at_j (quotient_subspace_map h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (up ι).symm_apply_eq.2 (proj_interval_up h S)
theorem lift_sub_inf (S T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : gen_set_at_j (S ⊓ T) = gen_set_at_j S ⊓ gen_set_at_j T :=
  (congrArg (up ι).symm (strict_complete_distance.lift_inf_2 S T)).trans ((up ι).symm.map_inf _ _)
theorem lift_sub_sup (S T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : gen_set_at_j (S ⊔ T) = gen_set_at_j S ⊔ gen_set_at_j T :=
  (congrArg (up ι).symm (strict_complete_distance.lift_sup_x S T)).trans ((up ι).symm.map_sup _ _)
theorem closure_map_matrix (t : Matrix κ ι R) (S : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) :
    gen_set_at_j (S.map t : (M.quotient_module_matroid_filtration_valuation b a h).Sub κ) = (gen_set_at_j S).map t ⊔ b.pow κ :=
  (up κ).symm_apply_eq.2 <| (strict_complete_distance.lift_map_matrix_product_matroid_lift_2 t S).trans <| by rw [OrderIso.map_sup, up_map_commutes, up_pow_eq_restrict, sub_to_ambient_up_lift]
theorem submodule_interval_map_mem_iff {T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι} {x} : x ∈ (gen_set_at_j T).1 ↔ (fun p => x p.1) ∈ (strict_complete_distance.lift T).1 :=
  mem_symm_sub_equiv_of_equiv_index
theorem closure_ge_b_pow (T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : b.pow ι ≤ gen_set_at_j T :=
  (up ι).le_iff_le.1 (by rw [up_pow_eq_restrict, sub_to_ambient_up_lift]; exact image_above_B T)
theorem closure_le_a_pow (T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : gen_set_at_j T ≤ a.pow ι :=
  (up ι).le_iff_le.1 (by rw [up_pow_eq_restrict, sub_to_ambient_up_lift]; exact image_below_A T)
theorem submodule_interval_inverse_roundtrip_bounded {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) : gen_set_at_j (quotient_subspace_map h ι S) = S := by
  rw [closure_of_restrict_eq_meet_join, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem submodule_interval_inverse_left_inv (T : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : quotient_subspace_map h ι (gen_set_at_j T) = T :=
  lift_sub_injective (submodule_interval_inverse_roundtrip_bounded (closure_ge_b_pow T) (closure_le_a_pow T))

theorem submodule_interval_inverse_of_Icc (c : Set.Icc b a) : gen_set_at_j (quotient_subspace_map h Unit c.1) = c.1 :=
  submodule_interval_inverse_roundtrip_bounded ((sub_pow_unit_eq_id b).le.trans c.2.1) (c.2.2.trans (sub_pow_unit_eq_id a).ge)

theorem interval_map_le_iff {c d : Set.Icc b a} : quotient_subspace_map h Unit c.1 ≤ quotient_subspace_map h Unit d.1 ↔ c ≤ d := by
  rw [← lift_sub_le_iff, submodule_interval_inverse_of_Icc, submodule_interval_inverse_of_Icc, Subtype.coe_le_coe]

def interval_order_equiv (h : b ≤ a) : Set.Icc b a ≃o (M.quotient_module_matroid_filtration_valuation b a h).Sub Unit where
  toFun c := quotient_subspace_map h Unit c.1
  invFun T := ⟨gen_set_at_j T, (sub_pow_unit_eq_id b).ge.trans (closure_ge_b_pow T), (closure_le_a_pow T).trans (sub_pow_unit_eq_id a).le⟩
  left_inv c := Subtype.ext (submodule_interval_inverse_of_Icc c)
  right_inv := submodule_interval_inverse_left_inv
  map_rel_iff' := interval_map_le_iff

theorem interval_equiv_val_eq [Fact (b ≤ a)] (c : Set.Icc b a) : val (interval_order_equiv h c) = val c := by
  refine (rank_subtraction_formula_matroid_filtration_valuation_2 h c.1).trans ?_
  rw [sub_pow_unit_eq_id, sub_pow_unit_eq_id, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1]
  rfl

theorem interval_equiv_symm_roundtrip [Fact (b ≤ a)] (S : M.Sub Unit) : interval_order_equiv h (step_function_structure_entropy_decomposition_determinant.clamp_to_interval b a S) = quotient_subspace_map h Unit S := by
  refine lift_sub_injective ((closure_of_restrict_eq_meet_join (S ⊓ a ⊔ b)).trans ?_)
  rw [closure_of_restrict_eq_meet_join, sub_pow_unit_eq_id, sub_pow_unit_eq_id, inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem factorization_through_interval_equiv [Fact (b ≤ a)] (x : M.F) : lattice_homomorphism_construction h x =
    step_function_structure_entropy_decomposition_determinant.ball_map ⟨interval_order_equiv h, (interval_order_equiv h).monotone⟩ interval_equiv_val_eq (interval_order_equiv h).map_top (step_function_structure_entropy_decomposition_determinant.project_x b a x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun c => (interval_equiv_symm_roundtrip (x.step c)).symm)
end section_start_2

end entropy_decomposition_determinant.interval_module_maps
