import Proofs.reduction_map_structure
import Proofs.valuation_meet_transfer
import Proofs.lattice_base_change
import Proofs.basis_rank_decomposition

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem map_algebraMap_eq_algebraic_number_theory_minkowski_2 [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    base_tag_true W (t.map (algebraMap K K')) x = base_tag_true W t x := by
  funext k
  simp only [mulVec_apply_x, Matrix.map_apply, algebraMap_smul]

theorem map_restrict_scalars_commute_algebraic_number_theory_minkowski [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (base_tag_true W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (base_tag_true W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, map_algebraMap_eq_algebraic_number_theory_minkowski_2]

theorem comap_restrict_scalars_commute_algebraic_number_theory_minkowski [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (base_tag_true W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (base_tag_true W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, map_algebraMap_eq_algebraic_number_theory_minkowski_2]

theorem comap_funLeft_restrictScalars_commute (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem integer_matrix_map_field_extension {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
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

theorem bot_mem_instance : submodule_family_closed K M.W (restrictScalars_image_set K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, map_restrict_scalars_commute_algebraic_number_theory_minkowski t B⟩
  mem_comap_of_mem_valuation_subring t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.mem_comap_of_mem_valuation_subring (t.map (algebraMap K K')) hC, comap_restrict_scalars_commute_algebraic_number_theory_minkowski t C⟩

def restrict_scalars_module : matroid_structure_entropy_decomposition_determinant_2.{0} K := matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum M.W (restrictScalars_image_set K M) (bot_mem_instance K M)

theorem exists_lift_submodule {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (restrict_scalars_module K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def submodule_order_iso_restrict (ι : Type) [Fintype ι] : M.Sub ι ≃o (restrict_scalars_module K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(exists_lift_submodule K M A.2).choose, (exists_lift_submodule K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (exists_lift_submodule K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem submodule_iso_map_forward (t : Matrix κ ι K) (B : M.Sub ι) :
    submodule_order_iso_restrict K M κ (B.map (t.map (algebraMap K K'))) = (submodule_order_iso_restrict K M ι B).map t :=
  Subtype.ext (map_restrict_scalars_commute_algebraic_number_theory_minkowski t B.1)

theorem submodule_iso_comap_forward (t : Matrix κ ι K) (B : M.Sub κ) :
    submodule_order_iso_restrict K M ι (B.reindex_T (t.map (algebraMap K K'))) = (submodule_order_iso_restrict K M κ B).reindex_T t :=
  Subtype.ext (comap_restrict_scalars_commute_algebraic_number_theory_minkowski t B.1)

theorem iso_symm_map_commute (t : Matrix κ ι K) (A : (restrict_scalars_module K M).Sub ι) :
    (submodule_order_iso_restrict K M κ).symm (A.map t) =
        ((submodule_order_iso_restrict K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, submodule_iso_map_forward, OrderIso.apply_symm_apply]

theorem iso_symm_vmap_commute (t : Matrix κ ι K) (A : (restrict_scalars_module K M).Sub κ) :
    (submodule_order_iso_restrict K M ι).symm (A.reindex_T t) =
        ((submodule_order_iso_restrict K M κ).symm A).reindex_T (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, submodule_iso_comap_forward, OrderIso.apply_symm_apply]

theorem iso_sup_commute (B : M.Sub ι) (C : M.Sub κ) :
    submodule_order_iso_restrict K M (ι ⊕ κ) (B.Sub_sum C) = (submodule_order_iso_restrict K M ι B).Sub_sum (submodule_order_iso_restrict K M κ C) :=
  Subtype.ext <| by
    show (entropy_decomposition_determinant.Sub_sum B.1 C.1).restrictScalars K =
        entropy_decomposition_determinant.Sub_sum (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [entropy_decomposition_determinant.Sub_sum, Submodule.restrictScalars_inf, comap_funLeft_restrictScalars_commute]

theorem submodule_iso_pi {J : Type} [Fintype J] (B : J → M.Sub ι) :
    submodule_order_iso_restrict K M (ι × J) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod B) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => submodule_order_iso_restrict K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, comap_funLeft_restrictScalars_commute]

variable (K M) in
abbrev restricted_rel_dist {ι : Type} [Fintype ι] (A B : (restrict_scalars_module K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((submodule_order_iso_restrict K M ι).symm A) ((submodule_order_iso_restrict K M ι).symm B)

variable (K M) in
theorem matroid_base_change_construction : distance_axioms_entropy_decomposition_determinant (restrict_scalars_module K M) (restricted_rel_dist K M) where
  rel_eq_zero_of_le_modular_lattice_metric h := M.rel_eq_zero_of_le_modular_lattice_metric ((submodule_order_iso_restrict K M _).symm.monotone h)
  rel_inf_eq_rel A B := by simp only [restricted_rel_dist, map_inf, M.rel_inf_eq_rel]
  rel_add h h' := M.rel_add ((submodule_order_iso_restrict K M _).symm.monotone h)
      ((submodule_order_iso_restrict K M _).symm.monotone h')
  rel_map t A B := by
    simp only [restricted_rel_dist, map_sup, iso_symm_map_commute, iso_symm_vmap_commute]
    exact M.rel_map _ _ _

variable (K M) in
theorem matroid_base_change_strict : strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum (restrict_scalars_module K M) (restricted_rel_dist K M)
    (matroid_base_change_construction K M)) where
  strict h := (submodule_order_iso_restrict K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (submodule_order_iso_restrict K M _).symm (A n))
        ((submodule_order_iso_restrict K M _).symm.monotone.comp hA) h
      exact ⟨submodule_order_iso_restrict K M _ B, fun n => by simpa [restricted_rel_dist] using le n, by
          simpa [restricted_rel_dist] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (submodule_order_iso_restrict K M _).symm (A n))
        ((submodule_order_iso_restrict K M _).symm.monotone.comp_antitone hA) h
      exact ⟨submodule_order_iso_restrict K M _ B, fun n => by simpa [restricted_rel_dist] using le n, by
          simpa [restricted_rel_dist] using lim⟩⟩
  fin := by simpa [restricted_rel_dist] using M.fin

variable (K M) in
def base_change_matroid : finite_strict_complete_distance.{0} K :=
  finite_strict_complete_distance.of_fintype_sum (distance_structure_entropy_decomposition_determinant.of_fintype_sum (restrict_scalars_module K M) (restricted_rel_dist K M) (matroid_base_change_construction K M))
      (matroid_base_change_strict K M)

variable (K M) in
def restricted_submodule_order_iso_metric (ι : Type) [Fintype ι] : M.Sub ι ≃o (base_change_matroid K M).Sub ι := submodule_order_iso_restrict K M ι

theorem restricted_metric_iso_map (t : Matrix κ ι K) (B : M.Sub ι) :
    restricted_submodule_order_iso_metric K M κ (B.map (t.map (algebraMap K K'))) = (restricted_submodule_order_iso_metric K M ι B).map t :=
  submodule_iso_map_forward t B

theorem restricted_metric_iso_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    restricted_submodule_order_iso_metric K M ι (B.reindex_T (t.map (algebraMap K K'))) = (restricted_submodule_order_iso_metric K M κ B).reindex_T t :=
  submodule_iso_comap_forward t B

theorem base_change_map_commutes (t : Matrix κ ι K) (A : (base_change_matroid K M).Sub ι) :
    (restricted_submodule_order_iso_metric K M κ).symm (A.map t) =
        ((restricted_submodule_order_iso_metric K M ι).symm A).map (t.map (algebraMap K K')) :=
  iso_symm_map_commute t A

theorem base_change_smul_commutes (t : Matrix κ ι K) (A : (base_change_matroid K M).Sub κ) :
    (restricted_submodule_order_iso_metric K M ι).symm (A.reindex_T t) =
        ((restricted_submodule_order_iso_metric K M κ).symm A).reindex_T (t.map (algebraMap K K')) :=
  iso_symm_vmap_commute t A

theorem equiv_preserves_sup_of_sum (B : M.Sub ι) (C : M.Sub κ) :
    restricted_submodule_order_iso_metric K M (ι ⊕ κ) (B.Sub_sum C) = (restricted_submodule_order_iso_metric K M ι B).Sub_sum (restricted_submodule_order_iso_metric K M κ C) :=
  iso_sup_commute B C

theorem equiv_preserves_pi_sup {J : Type} [Fintype J] (B : J → M.Sub ι) :
    restricted_submodule_order_iso_metric K M (ι × J) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod B) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => restricted_submodule_order_iso_metric K M ι (B j) :=
  submodule_iso_pi B

theorem rank_of_equiv_eq_rank (A : (base_change_matroid K M).Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (M := base_change_matroid K M) A = finite_strict_complete_distance.log_cubed_bound ((restricted_submodule_order_iso_metric K M ι).symm A) := by
  show (M.rel ((submodule_order_iso_restrict K M ι).symm A) ((submodule_order_iso_restrict K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem base_change_rank_preserved (B : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (M := base_change_matroid K M) (restricted_submodule_order_iso_metric K M ι B) =
    finite_strict_complete_distance.log_cubed_bound B := by
  rw [rank_of_equiv_eq_rank, OrderIso.symm_apply_apply]

theorem equiv_commutes_with_iSup_smul {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) (restricted_submodule_order_iso_metric K M Unit (U i)) : (base_change_matroid K M).Sub ρ) =
      restricted_submodule_order_iso_metric K M ρ (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [finite_strict_complete_distance.sup_span_matrix_eq_map (M := base_change_matroid K M) v fun i => restricted_submodule_order_iso_metric K M Unit (U i),
    finite_strict_complete_distance.sup_span_matrix_eq_map (M := M) (v.map (algebraMap K K')) U, ← equiv_preserves_pi_sup, ← restricted_metric_iso_map]
  rfl

def base_change_group_action_lift_algebraic_number_theory_minkowski {G : Type} [Group G] (a : finite_strict_complete_distance.group_action_on_matroid G M) : finite_strict_complete_distance.group_action_on_matroid G (base_change_matroid K M) where
  hom g :=
    { app ι _ :=
        { toFun A := restricted_submodule_order_iso_metric K M ι ((a.hom g).app ι ((restricted_submodule_order_iso_metric K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      graded_component_homomorphism_compat t A := by
        show restricted_submodule_order_iso_metric K M _ ((a.hom g).app _ ((restricted_submodule_order_iso_metric K M _).symm (A.map t))) =
          (restricted_submodule_order_iso_metric K M _ ((a.hom g).app _ ((restricted_submodule_order_iso_metric K M _).symm A))).map t
        rw [base_change_map_commutes, (a.hom g).graded_component_homomorphism_compat, restricted_metric_iso_map]
      reindex_t_app t A := by
        show restricted_submodule_order_iso_metric K M _ ((a.hom g).app _ ((restricted_submodule_order_iso_metric K M _).symm (A.reindex_T t))) =
          (restricted_submodule_order_iso_metric K M _ ((a.hom g).app _ ((restricted_submodule_order_iso_metric K M _).symm A))).reindex_T t
        rw [base_change_smul_commutes, (a.hom g).reindex_t_app, restricted_metric_iso_comap] }
  one ι _ A := by
    show restricted_submodule_order_iso_metric K M ι ((a.hom 1).app ι ((restricted_submodule_order_iso_metric K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show restricted_submodule_order_iso_metric K M ι ((a.hom (g * h)).app ι ((restricted_submodule_order_iso_metric K M ι).symm A)) =
      restricted_submodule_order_iso_metric K M ι ((a.hom g).app ι ((restricted_submodule_order_iso_metric K M ι).symm
        (restricted_submodule_order_iso_metric K M ι ((a.hom h).app ι ((restricted_submodule_order_iso_metric K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  log_cubed_bound g ι _ A := by
    show finite_strict_complete_distance.log_cubed_bound (M := base_change_matroid K M)
        (restricted_submodule_order_iso_metric K M ι ((a.hom g).app ι ((restricted_submodule_order_iso_metric K M ι).symm A))) = _
    rw [base_change_rank_preserved, a.log_cubed_bound, rank_of_equiv_eq_rank]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : admissible_structure_entropy_decomposition_determinant ℚ} {T : ring_like_structure_on_relation}
  {b : sub_module_morphism_entropy_decomposition_determinant A.M T}

theorem base_change_rank_one (r : reduction_map_structure A b K') :
    r.res.transfer_structure_data (base_change_matroid K r.res.M)
        ⟨restricted_submodule_order_iso_metric K r.res.M Unit, (restricted_submodule_order_iso_metric K r.res.M Unit).monotone⟩
      (base_change_group_action_lift_algebraic_number_theory_minkowski (⟨r.res.act, r.res.log_bound_invariant⟩ : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) r.res.M)) where
  log_cubed_bound := base_change_rank_preserved
  top := (restricted_submodule_order_iso_metric K r.res.M Unit).map_top
  act g S := by
    show restricted_submodule_order_iso_metric K _ Unit ((r.res.act.hom g).app Unit
        ((restricted_submodule_order_iso_metric K _ Unit).symm (restricted_submodule_order_iso_metric K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show finite_strict_complete_distance.log_cubed_bound (restricted_submodule_order_iso_metric K _ Unit _ ⊓ restricted_submodule_order_iso_metric K _ Unit _) = finite_strict_complete_distance.log_cubed_bound _
    rw [← map_inf, base_change_rank_preserved]
  power c _ _ _ _ v x a hx := by
    show finite_strict_complete_distance.log_cubed_bound (M := base_change_matroid K r.res.M)
        (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun k => v k i) (restricted_submodule_order_iso_metric K _ Unit _)) =
      finite_strict_complete_distance.log_cubed_bound (M := base_change_matroid K r.res.M)
          (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun k => v k i) (restricted_submodule_order_iso_metric K _ Unit _))
    rw [equiv_commutes_with_iSup_smul, equiv_commutes_with_iSup_smul, base_change_rank_preserved, base_change_rank_preserved]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def base_change_reduction (r : reduction_map_structure A b K') : reduction_map_structure A b K where
  res := (base_change_rank_one K r).phi_lattice_hom_def
  red {ι} _ := ⟨fun S => restricted_submodule_order_iso_metric K r.res.M ι (r.red S), fun _ _ h =>
      (restricted_submodule_order_iso_metric K r.res.M ι).monotone (r.red.monotone h)⟩
  sub_module_map_compat S := (base_change_rank_preserved _).trans (r.sub_module_map_compat S)
  projection_commutes_with_F_embedding x a hx := congrArg (restricted_submodule_order_iso_metric K r.res.M Unit) (r.projection_commutes_with_F_embedding x a hx)
  group_action_submodule_compat g ι _ S := by
    show restricted_submodule_order_iso_metric K _ ι (r.red _) = restricted_submodule_order_iso_metric K _ ι ((r.res.act.hom g).app ι
      ((restricted_submodule_order_iso_metric K _ ι).symm (restricted_submodule_order_iso_metric K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.group_action_submodule_compat]
  preserves_sum_submodule S S' := by
    show restricted_submodule_order_iso_metric K _ _ (r.red (S.Sub_sum S')) =
        (restricted_submodule_order_iso_metric K _ _ (r.red S)).Sub_sum (restricted_submodule_order_iso_metric K _ _ (r.red S'))
    rw [r.preserves_sum_submodule, equiv_preserves_sup_of_sum]
  transfer_map_matrix_compatibility t S := by
    obtain ⟨le, rel⟩ := r.transfer_map_matrix_compatibility t S
    have e : (restricted_submodule_order_iso_metric K r.res.M _ (r.red S)).map (matrix_map_int_to_ring K t) =
        restricted_submodule_order_iso_metric K r.res.M _ ((r.red S).map (matrix_map_int_to_ring K' t)) := by
      rw [← restricted_metric_iso_map, integer_matrix_map_field_extension]
    refine ⟨?_, ?_⟩
    · show (restricted_submodule_order_iso_metric K r.res.M _ (r.red S)).map (matrix_map_int_to_ring K t) ≤
          restricted_submodule_order_iso_metric K r.res.M _ (r.red _)
      rw [e]
      exact (restricted_submodule_order_iso_metric K r.res.M _).monotone le
    · show (base_change_matroid K r.res.M).rel (restricted_submodule_order_iso_metric K r.res.M _ (r.red _))
        ((restricted_submodule_order_iso_metric K r.res.M _ (r.red S)).map (matrix_map_int_to_ring K t)) ≤ _
      rw [e]
      show r.res.M.rel ((restricted_submodule_order_iso_metric K r.res.M _).symm (restricted_submodule_order_iso_metric K r.res.M _ _))
        ((restricted_submodule_order_iso_metric K r.res.M _).symm (restricted_submodule_order_iso_metric K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def extract_prime_component (A : adelic_structure) (P : Nat.Primes) : reduction_map_structure A.toadmissible_structure_entropy_decomposition_determinant (A.T_structure_bundle P) (algebraic_closure_zmod P) where
  res := A.res P
  red := A.red P
  sub_module_map_compat := A.sub_module_map_compat P
  projection_commutes_with_F_embedding := A.projection_commutes_with_F_embedding P
  group_action_submodule_compat := A.group_action_submodule_compat P
  preserves_sum_submodule := A.preserves_sum_submodule P
  transfer_map_matrix_compatibility := A.transfer_map_matrix_compatibility P

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant

theorem left_mul_matrix_field_iso_invariant {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def base_change_flat_monotone_map {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem base_change_relation_preserved_algebraic_number_theory_minkowski {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [finite_strict_complete_distance.rel_eq_ofReal, valued_lattice.rel, finite_strict_complete_distance.val_unfold, ← InfHomClass.map_inf, B.log_cubed_bound_app]

variable [Algebra.IsAlgebraic K K']

theorem base_change_action_lift (A : admissible_structure_entropy_decomposition_determinant K) {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange A.M N)
    {b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.transfer_structure_data N (base_change_flat_monotone_map B Unit) b where
  log_cubed_bound := B.log_cubed_bound_app Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.log_cubed_bound_app Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem base_change_frobenius_power_trivial [Fintype K] {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'}
    (B : finite_strict_complete_distance.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        finite_strict_complete_distance.log_cubed_bound (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := galois_correspondence_rank.exists_finite_dim_extension_for_matrix t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (galois_correspondence_rank.flat_index_cardinality b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [left_mul_matrix_field_iso_invariant]

theorem base_change_frobenius_invariant_reduction [Fintype K] {A : admissible_structure_entropy_decomposition_determinant ℚ} {T : ring_like_structure_on_relation} {b : sub_module_morphism_entropy_decomposition_determinant A.M T}
    (r : reduction_map_structure A b K) :
    ∃ r' : reduction_map_structure A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      finite_strict_complete_distance.log_cubed_bound (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        finite_strict_complete_distance.log_cubed_bound (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.base_change_exists_entropy_decomposition_determinant_2 (K' := K')
  obtain ⟨a, ha⟩ := B.exists_action_lift ⟨r.res.act, r.res.log_bound_invariant⟩
  refine ⟨{ res := (base_change_action_lift r.res B fun g => ha g Unit).phi_lattice_hom_def
            red := (base_change_flat_monotone_map B _).comp r.red
            sub_module_map_compat := fun S => (B.log_cubed_bound_app _ _).trans (r.sub_module_map_compat S)
            projection_commutes_with_F_embedding := fun x c hx => congrArg (B.app Unit) (r.projection_commutes_with_F_embedding x c hx)
            group_action_submodule_compat := fun g ι _ S => (congrArg (B.app ι) (r.group_action_submodule_compat g ι S)).trans (ha g ι _).symm
            preserves_sum_submodule := fun S S' => (congrArg (B.app _) (r.preserves_sum_submodule S S')).trans (B.BaseChange_app _ _)
            transfer_map_matrix_compatibility := fun t S => ?_ }, fun t S => base_change_frobenius_power_trivial B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.transfer_map_matrix_compatibility t S
  have e := B.graded_component_homomorphism_compat (matrix_map_int_to_ring K t) (r.red S)
  rw [integer_matrix_map_field_extension] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((base_change_relation_preserved_algebraic_number_theory_minkowski B _ _).trans_le rel)⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

end
