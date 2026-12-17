module

public import Proofs.submodule_determinant_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace chain_submodule_lifts
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance normed_smul_metric_space
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  (C : M.filtration_x)

def submodule_pi_construction (Y : Fin C.n → M.Sub ι) : C.to_onnf_abbrev.Sub ι := strict_complete_distance.lift_to_power C.succ_le_castSucc_chain (rel_C_L_finite _ _) (block_diagonal_matrix_house_bound_infrastructure Y)

theorem lift_of_bounded_family {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (submodule_pi_construction C Y) = block_diagonal_matrix_house_bound_infrastructure Y := by
  simp only [lift, submodule_pi_construction, strict_complete_distance.lift_formula, iSup_pow_eq_map, ← prod_submodule_inf, ← sup_iSup_submodule, inf_of_le_left,
    sup_of_le_left, ha, hb]

theorem lift_commutes_with_map_chain_submodule_lifts (t : Matrix κ ι R) (X : C.to_onnf_abbrev.Sub ι) : lift C (X.map t) =
    (lift C X).map (kron_id _ t) ⊔ block_diagonal_matrix_house_bound_infrastructure fun j : Fin C.n => (C.c j.succ).pow κ :=
  (chain_submodule_lifts.lift_map_matrix_product_matroid_lift_3 (M := M) t X).trans (by rw [iSup_pow_eq_map]; rfl)

theorem lift_commutes_with_comap_chain_submodule_lifts (t : Matrix κ ι R) (X : C.to_onnf_abbrev.Sub κ) : lift C (X.preimage_2 t) =
    (lift C X).preimage_2 (kron_id _ t) ⊓ block_diagonal_matrix_house_bound_infrastructure fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (chain_submodule_lifts.comap_matrix_lift (M := M) t X).trans (by rw [iSup_pow_eq_map]; rfl)

abbrev chain_module_at_index (j : Fin C.n) : finite_strict_complete_distance.{u} R := M.interval_module _ _ (difference_lower_bound C j)

def lift_family_submodule (S : ∀ j, (chain_module_at_index C j).Sub ι) : C.to_onnf_abbrev.Sub ι := submodule_pi_construction C fun j => gen_set_at_j (S j)

theorem lift_of_piwise_family (S : ∀ j, (chain_module_at_index C j).Sub ι) :
    lift C (lift_family_submodule C S) = block_diagonal_matrix_house_bound_infrastructure fun j => gen_set_at_j (S j) :=
  lift_of_bounded_family C (fun j => b_pow_le (S j)) (fun j => val_le_pow_upper (S j))

theorem piwise_preserves_meet (S T : ∀ j, (chain_module_at_index C j).Sub ι) :
    lift_family_submodule C (S ⊓ T) = lift_family_submodule C S ⊓ lift_family_submodule C T :=
  lift_injective_chain_submodule_lifts (by simp only [lift_preserves_inf_product_matroid_lift, lift_of_piwise_family, Pi.inf_apply, lift_sub_inf, prod_submodule_inf])

theorem piwise_preserves_join (S T : ∀ j, (chain_module_at_index C j).Sub ι) :
    lift_family_submodule C (S ⊔ T) = lift_family_submodule C S ⊔ lift_family_submodule C T :=
  lift_injective_chain_submodule_lifts (by simp only [lift_preserves_sup_product_matroid_lift, lift_of_piwise_family, Pi.sup_apply, lift_sub_sup, sup_iSup_submodule])

theorem lift_family_preserves_top : lift_family_submodule C (⊤ : ∀ j, (chain_module_at_index C j).Sub ι) = ⊤ :=
  lift_injective_chain_submodule_lifts (by simp only [lift_top_x, lift_of_piwise_family, Pi.top_apply, maps_top])

theorem lift_family_preserves_bot : lift_family_submodule C (⊥ : ∀ j, (chain_module_at_index C j).Sub ι) = ⊥ :=
  lift_injective_chain_submodule_lifts (by simp only [lift_bot_x, lift_of_piwise_family, Pi.bot_apply, maps_bot])

theorem lift_family_commutes_with_map (t : Matrix κ ι R) (S : ∀ j, (chain_module_at_index C j).Sub ι) :
    lift_family_submodule C (fun j => (S j).map t) = (lift_family_submodule C S).map t :=
  lift_injective_chain_submodule_lifts (by simp only [lift_commutes_with_map_chain_submodule_lifts, lift_of_piwise_family, map_matrix_interval_module_maps, sup_iSup_submodule, iSup_map_matrix])

theorem lift_family_commutes_with_comap (t : Matrix κ ι R) (S : ∀ j, (chain_module_at_index C j).Sub κ) :
    lift_family_submodule C (fun j => (S j).preimage_2 t) = (lift_family_submodule C S).preimage_2 t :=
  lift_injective_chain_submodule_lifts (by simp only [lift_commutes_with_comap_chain_submodule_lifts, lift_of_piwise_family, closure_comap_matrix_inf_upper_bound, prod_submodule_inf, iSup_comap_matrix])

theorem lift_family_rank_additive (S : ∀ j, (chain_module_at_index C j).Sub ι) : is_pow_of_succ (lift_family_submodule C S) = ∑ j, is_pow_of_succ (S j) := by
  simp only [length_lift_as_sum C (lift_of_piwise_family C S), closure_length_subtraction]

theorem piwise_of_single_module (S : M.Sub ι) :
    lift_family_submodule C (fun j => interval_submodule_map (difference_lower_bound C j) ι S) = C.chain_order_hom ι S :=
  lift_injective_chain_submodule_lifts (by simp only [lift_of_piwise_family, of_interval_module_maps, lift_chain_hom_eq_transfer]; rfl)

private theorem graded_component_injective {J : Type} {P : J → matroid_structure_entropy_decomposition_determinant_4.{u} R} {A : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x P).Sub ι}
    {S : ∀ j, (P j).Sub ι} (h : pi_submodule_lift_algebraic_endomorphism_submodule S = A) : piLift_sections A = S :=
  h ▸ pi_submodule_left_inverse S

theorem graded_hom_existence {J : Type} {P : J → matroid_structure_entropy_decomposition_determinant_4.{u} R} {N : matroid_structure_entropy_decomposition_determinant_4.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T)
    (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.preimage_2 t (S j)) = (ψ κ S).preimage_2 t) :
    ∃ φ : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (pi_submodule_lift_algebraic_endomorphism_submodule S) = ψ ι S := by
  refine ⟨⟨fun ι _ =>
    { toFun := fun A => ψ ι (piLift_sections A)
      map_sup' := fun A B =>
        (congrArg (ψ ι) (graded_component_injective (by simp only [pi_submodule_sup, piLift_sections_left_inverse]))).trans (sup ι _ _)
      map_inf' := fun A B =>
        (congrArg (ψ ι) (graded_component_injective (by simp only [pi_submodule_inf, piLift_sections_left_inverse]))).trans (inf ι _ _)
      map_top' := by simp only [← pi_submodule_lift_preserves_top, pi_submodule_left_inverse, top]
      map_bot' := by simp only [← pi_submodule_lift_preserves_bot, pi_submodule_left_inverse, bot] },
    fun t A => (congrArg (ψ _) (graded_component_injective (by simp only [pi_submodule_map_matrix_algebraic_endomorphism_submodule_3, piLift_sections_left_inverse]))).trans
      (map _ _ t _),
    fun t B => (congrArg (ψ _) (graded_component_injective (by simp only [pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3, piLift_sections_left_inverse]))).trans
      (comap _ _ t _)⟩,
    fun ι _ S => congrArg (ψ ι) (pi_submodule_left_inverse S)⟩

theorem rank_decomposition_sum {J : Type} [Fintype J] {P : J → finite_strict_complete_distance.{u} R} (A : (finite_strict_complete_distance.iInf_mem_x P).Sub ι) :
    is_pow_of_succ A = ∑ j, is_pow_of_succ (M := P j) (piLift_sections A j) := by
  show (∑ j, (P j).rel (matroid_structure_entropy_decomposition_determinant_4.piLift_sections A j)
    (matroid_structure_entropy_decomposition_determinant_4.piLift_sections (⊥ : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun j => (P j).tomatroid_structure_entropy_decomposition_determinant_4).Sub ι) j)).toReal = _
  rw [← pi_submodule_lift_preserves_bot, pi_submodule_left_inverse, ENNReal.toReal_sum fun j _ => finite_strict_complete_distance.rel_C_L_finite _ _]
  rfl

theorem chain_complex_hom_existence :
    ∃ φ : (finite_strict_complete_distance.iInf_mem_x fun j => M.interval_module _ _ (difference_lower_bound C j)).tomatroid_structure_entropy_decomposition_determinant_4.Hom C.to_onnf_abbrev.tomatroid_structure_entropy_decomposition_determinant_4, preserves_length φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι),
      φ.app ι (pi_submodule_lift_algebraic_endomorphism_submodule fun j => interval_submodule_map (difference_lower_bound C j) ι S) = C.chain_order_hom ι S := by
  obtain ⟨φ, hφ⟩ := graded_hom_existence (P := fun j => (chain_module_at_index C j).tomatroid_structure_entropy_decomposition_determinant_4) (N := C.to_onnf_abbrev.tomatroid_structure_entropy_decomposition_determinant_4)
    (fun ι _ => lift_family_submodule C) (fun ι _ => piwise_preserves_meet C) (fun ι _ => piwise_preserves_join C)
    (fun ι _ => lift_family_preserves_top C) (fun ι _ => lift_family_preserves_bot C) (fun ι κ _ _ => lift_family_commutes_with_map C)
    (fun ι κ _ _ => lift_family_commutes_with_comap C)
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (piwise_of_single_module C S)⟩
  obtain ⟨S, rfl⟩ := pi_submodule_bijective.2 A
  erw [hφ, lift_family_rank_additive, rank_decomposition_sum (P := chain_module_at_index C) (pi_submodule_lift_algebraic_endomorphism_submodule S), pi_submodule_left_inverse]
end chain_submodule_lifts

end entropy_decomposition_determinant
