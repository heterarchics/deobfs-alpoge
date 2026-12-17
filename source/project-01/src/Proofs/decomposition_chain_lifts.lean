module

public import Proofs.submodule_closure_determinant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace chain_submodule_lifts
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance normed_smul_metric_space
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.filtration_x)

def adjusted_value (Y : Fin C.n → M.Sub ι) : C.subring_of_pairs.Sub ι := strict_complete_distance.project_x C.filtration_succ_le_castSucc (rank_relation_finite _ _) (main_existence_theorem_homogeneous_approximation_4 Y)

theorem lift_of_bounds_eq_sup_pow {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (adjusted_value C Y) = main_existence_theorem_homogeneous_approximation_4 Y :=
  (strict_complete_distance.lift_galois_connection_eq_inf_sup _).trans (by
    rw [submodule_pi_lift_pow_eq, submodule_pi_lift_pow_eq, inf_eq_left.2 (pi_sub_lift_mono ha), sup_eq_left.2 (pi_sub_lift_mono hb)])

theorem lift_map_decomposition_chain_submodule_lifts (t : Matrix κ ι R) (X : C.subring_of_pairs.Sub ι) : lift C (X.map t) =
    (lift C X).map (kron_id _ t) ⊔ main_existence_theorem_homogeneous_approximation_4 fun j : Fin C.n => (C.c j.succ).pow κ :=
  (lift_map_matrix_product_matroid_lift_2 t X).trans (congrArg _ (submodule_pi_lift_pow_eq _))

theorem lift_comap_decomposition (t : Matrix κ ι R) (X : C.subring_of_pairs.Sub κ) : lift C (X.reindex_T t) =
    (lift C X).reindex_T (kron_id _ t) ⊓ main_existence_theorem_homogeneous_approximation_4 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (lift_kronecker_map_eq_inf t X).trans (congrArg _ (submodule_pi_lift_pow_eq _))

abbrev chain_module_at_index (j : Fin C.n) : finite_strict_complete_distance.{u} R := M.quotient_module_matroid_filtration_valuation _ _ (chain_antitone C j)

def lift_family_submodule (S : ∀ j, (chain_module_at_index C j).Sub ι) : C.subring_of_pairs.Sub ι := adjusted_value C fun j => gen_set_at_j (S j)

theorem lift_lift_family_eq_sup (S : ∀ j, (chain_module_at_index C j).Sub ι) : lift C (lift_family_submodule C S) = main_existence_theorem_homogeneous_approximation_4 fun j => gen_set_at_j (S j) :=
  lift_of_bounds_eq_sup_pow C (fun j => closure_ge_b_pow (S j)) fun j => closure_le_a_pow (S j)

theorem lift_family_preserves_inf (S T : ∀ j, (chain_module_at_index C j).Sub ι) : lift_family_submodule C (S ⊓ T) = lift_family_submodule C S ⊓ lift_family_submodule C T :=
  lift_injective_chain_submodule_lifts (by simp only [lift_inf_2, lift_lift_family_eq_sup, Pi.inf_apply, lift_sub_inf, pi_sub_lift_inf])

theorem lift_family_preserves_sup (S T : ∀ j, (chain_module_at_index C j).Sub ι) : lift_family_submodule C (S ⊔ T) = lift_family_submodule C S ⊔ lift_family_submodule C T :=
  lift_injective_chain_submodule_lifts (by simp only [lift_sup_2, lift_lift_family_eq_sup, Pi.sup_apply, lift_sub_sup, pi_sub_lift_sup])

theorem lift_family_preserves_top : lift_family_submodule C (⊤ : ∀ j, (chain_module_at_index C j).Sub ι) = ⊤ :=
  lift_injective_chain_submodule_lifts (by simp only [lift_top_2, lift_lift_family_eq_sup, Pi.top_apply, closure_top_eq_a_pow])

theorem lift_family_preserves_bot : lift_family_submodule C (⊥ : ∀ j, (chain_module_at_index C j).Sub ι) = ⊥ :=
  lift_injective_chain_submodule_lifts (by simp only [g_lift_bottom_is_bottom, lift_lift_family_eq_sup, Pi.bot_apply, bot_sub_eq_pow_succ])

theorem lift_family_commutes_with_map (t : Matrix κ ι R) (S : ∀ j, (chain_module_at_index C j).Sub ι) :
    lift_family_submodule C (fun j => (S j).map t) = (lift_family_submodule C S).map t :=
  lift_injective_chain_submodule_lifts (by simp only [lift_map_decomposition_chain_submodule_lifts, lift_lift_family_eq_sup, closure_map_matrix, pi_sub_lift_sup, submodule_pi_lift_map_kron])

theorem lift_family_commutes_with_comap (t : Matrix κ ι R) (S : ∀ j, (chain_module_at_index C j).Sub κ) :
    lift_family_submodule C (fun j => (S j).reindex_T t) = (lift_family_submodule C S).reindex_T t :=
  lift_injective_chain_submodule_lifts (by simp only [lift_comap_decomposition, lift_lift_family_eq_sup, closure_comap_matrix, pi_sub_lift_inf, submodule_pi_lift_comap_kron])

theorem lift_family_rank_additive (S : ∀ j, (chain_module_at_index C j).Sub ι) : r_log_bound (lift_family_submodule C S) = ∑ j, r_log_bound (S j) := by
  simp only [rank_lift_decomposition_chain_submodule_lifts_2 C (lift_lift_family_eq_sup C S), closure_decomposition]

theorem lift_family_of_single_submodule (S : M.Sub ι) : lift_family_submodule C (fun j => quotient_subspace_map (chain_antitone C j) ι S) = C.filtration_order_embedding ι S :=
  lift_injective_chain_submodule_lifts (by simp only [lift_lift_family_eq_sup, closure_of_restrict_eq_meet_join, lift_map_eq_decompose]; rfl)

theorem universal_lift_family_hom {J : Type} {P : J → matroid_structure_entropy_decomposition_determinant_2.{u} R} {N : matroid_structure_entropy_decomposition_determinant_2.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.reindex_T t (S j)) = (ψ κ S).reindex_T t) :
    ∃ φ : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (pi_submodule_lift_algebraic_endomorphism_submodule S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (piLift_sections A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (piLift_sections_right_inverse S)⟩
  · rw [← sup, ← piLift_sections_left_inverse A, ← piLift_sections_left_inverse B, ← pi_submodule_lift_preserves_join]; simp only [piLift_sections_right_inverse]
  · dsimp only
    rw [← inf, ← piLift_sections_left_inverse A, ← piLift_sections_left_inverse B, ← pi_submodule_lift_preserves_meet]; simp only [piLift_sections_right_inverse]
  · dsimp only
    rw [← pi_submodule_lift_preserves_top, piLift_sections_right_inverse, top]
  · dsimp only
    rw [← pi_submodule_lift_preserves_bot, piLift_sections_right_inverse, bot]
  · change ψ _ (piLift_sections (A.map t)) = (ψ _ (piLift_sections A)).map t
    rw [← map, ← piLift_sections_left_inverse A, ← piLift_map_commute]; simp only [piLift_sections_right_inverse]
  · change ψ _ (piLift_sections (A.reindex_T t)) = (ψ _ (piLift_sections A)).reindex_T t
    rw [← comap, ← piLift_sections_left_inverse A, ← piLift_vmap_commute]; simp only [piLift_sections_right_inverse]

theorem rank_decomposition_via_projections {J : Type} [Fintype J] {P : J → finite_strict_complete_distance.{u} R} (A : (finite_strict_complete_distance.Sub_prod P).Sub ι) :
    r_log_bound A = ∑ j, r_log_bound (M := P j) (piLift_sections A j) := by
  have bot : piLift_sections (N := fun j => (P j).tomatroid_structure_entropy_decomposition_determinant_2) (⊥ : (finite_strict_complete_distance.Sub_prod P).Sub ι) = ⊥ :=
    (congrArg piLift_sections pi_submodule_lift_preserves_bot.symm).trans (piLift_sections_right_inverse _)
  refine (ENNReal.toReal_sum fun j _ => rank_relation_finite _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (piLift_sections A j) B).toReal) (congrFun bot j)

theorem exists_hom_recovering_measure : ∃ φ : (finite_strict_complete_distance.Sub_prod fun j => M.quotient_module_matroid_filtration_valuation _ _ (chain_antitone C j)).tomatroid_structure_entropy_decomposition_determinant_2.Hom C.subring_of_pairs.tomatroid_structure_entropy_decomposition_determinant_2, preserves_length φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (pi_submodule_lift_algebraic_endomorphism_submodule fun j => quotient_subspace_map (chain_antitone C j) ι S) = C.filtration_order_embedding ι S := by
  obtain ⟨φ, hφ⟩ := universal_lift_family_hom (P := fun j => (chain_module_at_index C j).tomatroid_structure_entropy_decomposition_determinant_2) (N := C.subring_of_pairs.tomatroid_structure_entropy_decomposition_determinant_2) (fun ι _ => lift_family_submodule C)
    (fun _ _ => lift_family_preserves_inf C) (fun _ _ => lift_family_preserves_sup C) (fun _ _ => lift_family_preserves_top C) (fun _ _ => lift_family_preserves_bot C)
    (fun _ _ _ _ => lift_family_commutes_with_map C) fun _ _ _ _ => lift_family_commutes_with_comap C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (lift_family_of_single_submodule C S)⟩
  have e : φ.app ι A = lift_family_submodule C (piLift_sections A) := (congrArg _ (piLift_sections_left_inverse A).symm).trans (hφ ι _)
  exact (congrArg r_log_bound e).trans ((lift_family_rank_additive C _).trans (rank_decomposition_via_projections A).symm)
end chain_submodule_lifts

end entropy_decomposition_determinant
