import Proofs.reduction_map_structure
import Proofs.lattice_isometry_transfer

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W] [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem tensor_action_fixes_algebra_map [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    multiplicative_action_instance W (t.map (algebraMap K K')) x = multiplicative_action_instance W t x := by
  funext k
  simp only [mulVec_apply_x, Matrix.map_apply, algebraMap_smul]

theorem map_restrictScalars_commute [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (multiplicative_action_instance W (t.map (algebraMap K K')))).restrictScalars K = (B.restrictScalars K).map (multiplicative_action_instance W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, tensor_action_fixes_algebra_map]

theorem comap_restrictScalars_commute [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (multiplicative_action_instance W (t.map (algebraMap K K')))).restrictScalars K = (B.restrictScalars K).comap (multiplicative_action_instance W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, tensor_action_fixes_algebra_map]

theorem comap_funLeft_restrictScalars_commute (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem map_algebraMap_eq_algebraic_number_theory_minkowski_3 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (matrix_map_int_to_ring K t).map (algebraMap K K') = matrix_map_int_to_ring K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : finite_strict_complete_distance.{0} K')

@[reducible] def module_compHom_algebraMap : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] module_compHom_algebraMap

theorem isScalarTower_K_K'_MW : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] isScalarTower_K_K'_MW

def restrictScalars_image_set (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem bot_mem_instance : DistinguishedSubmoduleSet K M.W (restrictScalars_image_set K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, map_restrictScalars_commute t B⟩
  mem_comap_of_mem_valuation_subring t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.mem_comap_of_mem_valuation_subring (t.map (algebraMap K K')) hC, comap_restrictScalars_commute t C⟩

def restrict_scalars_module : matroid_structure_entropy_decomposition_determinant_4.{0} K := matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound M.W (restrictScalars_image_set K M) (bot_mem_instance K M)

theorem exists_lift_submodule {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (restrict_scalars_module K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def submodule_order_iso (ι : Type) [Fintype ι] : M.Sub ι ≃o (restrict_scalars_module K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(exists_lift_submodule K M A.2).choose, (exists_lift_submodule K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K = B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (exists_lift_submodule K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem submodule_iso_map_forward (t : Matrix κ ι K) (B : M.Sub ι) :
    submodule_order_iso K M κ (B.map (t.map (algebraMap K K'))) = (submodule_order_iso K M ι B).map t :=
  Subtype.ext (map_restrictScalars_commute t B.1)

theorem submodule_iso_comap_forward (t : Matrix κ ι K) (B : M.Sub κ) :
    submodule_order_iso K M ι (B.preimage_2 (t.map (algebraMap K K'))) = (submodule_order_iso K M κ B).preimage_2 t :=
  Subtype.ext (comap_restrictScalars_commute t B.1)

theorem submodule_iso_map_inverse (t : Matrix κ ι K) (A : (restrict_scalars_module K M).Sub ι) :
    (submodule_order_iso K M κ).symm (A.map t) = ((submodule_order_iso K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, submodule_iso_map_forward, OrderIso.apply_symm_apply]

theorem submodule_iso_comap_inverse (t : Matrix κ ι K) (A : (restrict_scalars_module K M).Sub κ) :
    (submodule_order_iso K M ι).symm (A.preimage_2 t) = ((submodule_order_iso K M κ).symm A).preimage_2 (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, submodule_iso_comap_forward, OrderIso.apply_symm_apply]

theorem submodule_iso_sum (B : M.Sub ι) (C : M.Sub κ) :
    submodule_order_iso K M (ι ⊕ κ) (B.sum_submodule C) = (submodule_order_iso K M ι B).sum_submodule (submodule_order_iso K M κ C) :=
  Subtype.ext <| by
    show (entropy_decomposition_determinant.sum_submodule B.1 C.1).restrictScalars K = entropy_decomposition_determinant.sum_submodule (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [entropy_decomposition_determinant.sum_submodule, Submodule.restrictScalars_inf, comap_funLeft_restrictScalars_commute]

theorem submodule_iso_pi {J : Type} [Fintype J] (B : J → M.Sub ι) :
    submodule_order_iso K M (ι × J) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x B) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => submodule_order_iso K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, comap_funLeft_restrictScalars_commute]

variable (K M) in
abbrev restricted_rel_dist {ι : Type} [Fintype ι] (A B : (restrict_scalars_module K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((submodule_order_iso K M ι).symm A) ((submodule_order_iso K M ι).symm B)

variable (K M) in
theorem restricted_rel_is_pseudo_metric : distance_axioms_entropy_decomposition_determinant (restrict_scalars_module K M) (restricted_rel_dist K M) where
  rel_zero_of_le h := M.rel_zero_of_le ((submodule_order_iso K M _).symm.monotone h)
  rel_inf_eq_rel A B := by simp only [restricted_rel_dist, map_inf, M.rel_inf_eq_rel]
  rel_add h h' := M.rel_add ((submodule_order_iso K M _).symm.monotone h) ((submodule_order_iso K M _).symm.monotone h')
  rel_map t A B := by
    simp only [restricted_rel_dist, map_sup, submodule_iso_map_inverse, submodule_iso_comap_inverse]
    exact M.rel_map _ _ _

variable (K M) in
theorem restricted_rel_is_strict : strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (restrict_scalars_module K M) (restricted_rel_dist K M) (restricted_rel_is_pseudo_metric K M)) where
  strict h := (submodule_order_iso K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (submodule_order_iso K M _).symm (A n))
        ((submodule_order_iso K M _).symm.monotone.comp hA) h
      exact ⟨submodule_order_iso K M _ B, fun n => by simpa [restricted_rel_dist] using le n, by simpa [restricted_rel_dist] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (submodule_order_iso K M _).symm (A n))
        ((submodule_order_iso K M _).symm.monotone.comp_antitone hA) h
      exact ⟨submodule_order_iso K M _ B, fun n => by simpa [restricted_rel_dist] using le n, by simpa [restricted_rel_dist] using lim⟩⟩
  fin := by simpa [restricted_rel_dist] using M.fin

variable (K M) in
def restricted_metric_space : finite_strict_complete_distance.{0} K :=
  finite_strict_complete_distance.of_exists_and_bound (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (restrict_scalars_module K M) (restricted_rel_dist K M) (restricted_rel_is_pseudo_metric K M)) (restricted_rel_is_strict K M)

variable (K M) in
def restricted_submodule_order_iso_metric (ι : Type) [Fintype ι] : M.Sub ι ≃o (restricted_metric_space K M).Sub ι := submodule_order_iso K M ι

theorem restricted_metric_iso_map (t : Matrix κ ι K) (B : M.Sub ι) :
    restricted_submodule_order_iso_metric K M κ (B.map (t.map (algebraMap K K'))) = (restricted_submodule_order_iso_metric K M ι B).map t :=
  submodule_iso_map_forward t B

theorem restricted_metric_iso_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    restricted_submodule_order_iso_metric K M ι (B.preimage_2 (t.map (algebraMap K K'))) = (restricted_submodule_order_iso_metric K M κ B).preimage_2 t :=
  submodule_iso_comap_forward t B

theorem map_commutes_with_equiv_map (t : Matrix κ ι K) (A : (restricted_metric_space K M).Sub ι) :
    (restricted_submodule_order_iso_metric K M κ).symm (A.map t) = ((restricted_submodule_order_iso_metric K M ι).symm A).map (t.map (algebraMap K K')) :=
  submodule_iso_map_inverse t A

theorem commutes_with_equiv_map (t : Matrix κ ι K) (A : (restricted_metric_space K M).Sub κ) :
    (restricted_submodule_order_iso_metric K M ι).symm (A.preimage_2 t) = ((restricted_submodule_order_iso_metric K M κ).symm A).preimage_2 (t.map (algebraMap K K')) :=
  submodule_iso_comap_inverse t A

theorem equiv_preserves_sup_of_sum (B : M.Sub ι) (C : M.Sub κ) :
    restricted_submodule_order_iso_metric K M (ι ⊕ κ) (B.sum_submodule C) = (restricted_submodule_order_iso_metric K M ι B).sum_submodule (restricted_submodule_order_iso_metric K M κ C) :=
  submodule_iso_sum B C

theorem equiv_preserves_pi_sup {J : Type} [Fintype J] (B : J → M.Sub ι) :
    restricted_submodule_order_iso_metric K M (ι × J) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x B) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => restricted_submodule_order_iso_metric K M ι (B j) :=
  submodule_iso_pi B

theorem rank_of_equiv_eq_rank (A : (restricted_metric_space K M).Sub ι) :
    finite_strict_complete_distance.theta_log_map (M := restricted_metric_space K M) A = finite_strict_complete_distance.theta_log_map ((restricted_submodule_order_iso_metric K M ι).symm A) := by
  show (M.rel ((submodule_order_iso K M ι).symm A) ((submodule_order_iso K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem rank_of_equiv_image_eq_rank (B : M.Sub ι) : finite_strict_complete_distance.theta_log_map (M := restricted_metric_space K M) (restricted_submodule_order_iso_metric K M ι B) = finite_strict_complete_distance.theta_log_map B := by
  rw [rank_of_equiv_eq_rank, OrderIso.symm_apply_apply]

theorem equiv_commutes_with_iSup_smul {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) (restricted_submodule_order_iso_metric K M Unit (U i)) : (restricted_metric_space K M).Sub ρ) =
      restricted_submodule_order_iso_metric K M ρ (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [finite_strict_complete_distance.sup_diagonal_map_eq_map_pi (M := restricted_metric_space K M) v fun i => restricted_submodule_order_iso_metric K M Unit (U i),
    finite_strict_complete_distance.sup_diagonal_map_eq_map_pi (M := M) (v.map (algebraMap K K')) U, ← equiv_preserves_pi_sup, ← restricted_metric_iso_map]
  rfl

def lift_group_action_to_matrix_submodule {G : Type} [Group G] (a : finite_strict_complete_distance.group_action_on_matroid G M) : finite_strict_complete_distance.group_action_on_matroid G (restricted_metric_space K M) where
  hom g :=
    { app ι _ :=
        { toFun A := restricted_submodule_order_iso_metric K M ι ((a.hom g).app ι ((restricted_submodule_order_iso_metric K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      eval_map_commutes_group_action_estimates t A := by
        show restricted_submodule_order_iso_metric K M _ ((a.hom g).app _ ((restricted_submodule_order_iso_metric K M _).symm (A.map t))) =
          (restricted_submodule_order_iso_metric K M _ ((a.hom g).app _ ((restricted_submodule_order_iso_metric K M _).symm A))).map t
        rw [map_commutes_with_equiv_map, (a.hom g).eval_map_commutes_group_action_estimates, restricted_metric_iso_map]
      reindex_t_app t A := by
        show restricted_submodule_order_iso_metric K M _ ((a.hom g).app _ ((restricted_submodule_order_iso_metric K M _).symm (A.preimage_2 t))) =
          (restricted_submodule_order_iso_metric K M _ ((a.hom g).app _ ((restricted_submodule_order_iso_metric K M _).symm A))).preimage_2 t
        rw [commutes_with_equiv_map, (a.hom g).reindex_t_app, restricted_metric_iso_comap] }
  one ι _ A := by
    show restricted_submodule_order_iso_metric K M ι ((a.hom 1).app ι ((restricted_submodule_order_iso_metric K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show restricted_submodule_order_iso_metric K M ι ((a.hom (g * h)).app ι ((restricted_submodule_order_iso_metric K M ι).symm A)) =
      restricted_submodule_order_iso_metric K M ι ((a.hom g).app ι ((restricted_submodule_order_iso_metric K M ι).symm
        (restricted_submodule_order_iso_metric K M ι ((a.hom h).app ι ((restricted_submodule_order_iso_metric K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  theta_log_map g ι _ A := by
    show finite_strict_complete_distance.theta_log_map (M := restricted_metric_space K M) (restricted_submodule_order_iso_metric K M ι ((a.hom g).app ι ((restricted_submodule_order_iso_metric K M ι).symm A))) = _
    rw [rank_of_equiv_image_eq_rank, a.theta_log_map, rank_of_equiv_eq_rank]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : admissible_structure_entropy_decomposition_determinant ℚ} {T : ring_like_structure_on_relation} {b : sub_module_morphism_entropy_decomposition_determinant A.M T}

theorem reduction_preserves_rank_condition (r : reduction_map_structure A b K') :
    r.res.transfer_structure_data (restricted_metric_space K r.res.M) ⟨restricted_submodule_order_iso_metric K r.res.M Unit, (restricted_submodule_order_iso_metric K r.res.M Unit).monotone⟩
      (lift_group_action_to_matrix_submodule (⟨r.res.act, r.res.log_bound_invariant⟩ : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) r.res.M)) where
  theta_log_map := rank_of_equiv_image_eq_rank
  top := (restricted_submodule_order_iso_metric K r.res.M Unit).map_top
  act g S := by
    show restricted_submodule_order_iso_metric K _ Unit ((r.res.act.hom g).app Unit ((restricted_submodule_order_iso_metric K _ Unit).symm (restricted_submodule_order_iso_metric K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show finite_strict_complete_distance.theta_log_map (restricted_submodule_order_iso_metric K _ Unit _ ⊓ restricted_submodule_order_iso_metric K _ Unit _) = finite_strict_complete_distance.theta_log_map _
    rw [← map_inf, rank_of_equiv_image_eq_rank]
  power c _ _ _ _ v x a hx := by
    show finite_strict_complete_distance.theta_log_map (M := restricted_metric_space K r.res.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => v k i) (restricted_submodule_order_iso_metric K _ Unit _)) =
      finite_strict_complete_distance.theta_log_map (M := restricted_metric_space K r.res.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => v k i) (restricted_submodule_order_iso_metric K _ Unit _))
    rw [equiv_commutes_with_iSup_smul, equiv_commutes_with_iSup_smul, rank_of_equiv_image_eq_rank, rank_of_equiv_image_eq_rank]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def descend_reduction_to_base_field (r : reduction_map_structure A b K') : reduction_map_structure A b K where
  res := (reduction_preserves_rank_condition K r).main_application_U
  red {ι} _ := ⟨fun S => restricted_submodule_order_iso_metric K r.res.M ι (r.red S), fun _ _ h => (restricted_submodule_order_iso_metric K r.res.M ι).monotone (r.red.monotone h)⟩
  preserves_lattice_configuration_box_element S := (rank_of_equiv_image_eq_rank _).trans (r.preserves_lattice_configuration_box_element S)
  projection_commutes_with_F_embedding x a hx := congrArg (restricted_submodule_order_iso_metric K r.res.M Unit) (r.projection_commutes_with_F_embedding x a hx)
  commutes_with_action_lattice_configuration_box_element g ι _ S := by
    show restricted_submodule_order_iso_metric K _ ι (r.red _) = restricted_submodule_order_iso_metric K _ ι ((r.res.act.hom g).app ι
      ((restricted_submodule_order_iso_metric K _ ι).symm (restricted_submodule_order_iso_metric K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.commutes_with_action_lattice_configuration_box_element]
  dual_map_preserves_submodule_join S S' := by
    show restricted_submodule_order_iso_metric K _ _ (r.red (S.sum_submodule S')) = (restricted_submodule_order_iso_metric K _ _ (r.red S)).sum_submodule (restricted_submodule_order_iso_metric K _ _ (r.red S'))
    rw [r.dual_map_preserves_submodule_join, equiv_preserves_sup_of_sum]
  image_map_matrix_compatibility t S := by
    obtain ⟨le, rel⟩ := r.image_map_matrix_compatibility t S
    have e : (restricted_submodule_order_iso_metric K r.res.M _ (r.red S)).map (matrix_map_int_to_ring K t) =
        restricted_submodule_order_iso_metric K r.res.M _ ((r.red S).map (matrix_map_int_to_ring K' t)) := by
      rw [← restricted_metric_iso_map, map_algebraMap_eq_algebraic_number_theory_minkowski_3]
    refine ⟨?_, ?_⟩
    · show (restricted_submodule_order_iso_metric K r.res.M _ (r.red S)).map (matrix_map_int_to_ring K t) ≤ restricted_submodule_order_iso_metric K r.res.M _ (r.red _)
      rw [e]
      exact (restricted_submodule_order_iso_metric K r.res.M _).monotone le
    · show (restricted_metric_space K r.res.M).rel (restricted_submodule_order_iso_metric K r.res.M _ (r.red _))
        ((restricted_submodule_order_iso_metric K r.res.M _ (r.red S)).map (matrix_map_int_to_ring K t)) ≤ _
      rw [e]
      show r.res.M.rel ((restricted_submodule_order_iso_metric K r.res.M _).symm (restricted_submodule_order_iso_metric K r.res.M _ _))
        ((restricted_submodule_order_iso_metric K r.res.M _).symm (restricted_submodule_order_iso_metric K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def extract_prime_component (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) : reduction_map_structure A.toadmissible_structure_entropy_decomposition_determinant (A.T_structure_bundle P) (algebraic_closure_zmod P) where
  res := A.res P
  red := A.red P
  preserves_lattice_configuration_box_element := A.preserves_lattice_configuration_box_element P
  projection_commutes_with_F_embedding := A.projection_commutes_with_F_embedding P
  commutes_with_action_lattice_configuration_box_element := A.commutes_with_action_lattice_configuration_box_element P
  dual_map_preserves_submodule_join := A.dual_map_preserves_submodule_join P
  image_map_matrix_compatibility := A.image_map_matrix_compatibility P

end bounded_height_framework.algebraic_number_theory_minkowski
