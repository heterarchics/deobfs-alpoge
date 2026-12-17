module
public import Proofs.module_map_filtration_bounds
public import Proofs.valuation_stabilizer_algebra

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_4 matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (O : M.Sub Unit)

def zmod_char_group_homomorphism : M.W →ₗ[K] (matrix_step_filtration_foundations.e_is_idempotent ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ultraproduct_map_surjective : Function.Surjective (zmod_char_group_homomorphism O) := fun q => by
  obtain ⟨⟨v, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    (O.1.comap (⊤ : M.Sub Unit).1.subtype) (q : (⊤ : M.Sub Unit).1 ⧸ O.1.comap (⊤ : M.Sub Unit).1.subtype)
  exact ⟨v (), rfl⟩

variable {O}

theorem quotient_kernel_characterization {w : M.W} : zmod_char_group_homomorphism O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem stab_preserves_kernel {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : Stab f O) {w : M.W} (hw : zmod_char_group_homomorphism O w = 0) : zmod_char_group_homomorphism O (f.1 w) = 0 :=
  quotient_kernel_characterization.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hf (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨_, quotient_kernel_characterization.1 hw, rfl⟩))

theorem image_membership_characterization_probabilistic_independence_bounds {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (lift_zmod_equidistribution_approximation ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => zmod_char_group_homomorphism O (x i)) = y := by
  have spec := (basis_reindex_existence ⊤ O le_top).choose_spec ι S
  simp only [pi_map_top, inf_top_eq] at spec
  constructor
  · intro hy
    choose x hx using fun i => ultraproduct_map_surjective O (y i)
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((spec fun p => x p.1).1
      ⟨fun _ => trivial, show (fun i => zmod_char_group_homomorphism O (x i)) ∈ _ from funext hx ▸ hy⟩)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [← hx i, show x i = a i + b i from (congrFun e i).symm, map_add,
      quotient_kernel_characterization.2 ((pi_mem_iff_forall _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ((spec fun p => x p.1).2 (Submodule.mem_sup_left hx)).2

theorem image_top_is_top : lift_zmod_equidistribution_approximation ⊤ O le_top Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := reindex_surjective_matrix_step_filtration_foundations ⊤ O le_top Unit ⊤
  exact top_unique (hS.symm.le.trans ((lift_zmod_equidistribution_approximation ⊤ O le_top Unit).monotone le_top))

theorem image_le_iff_join {S T : M.Sub Unit} : lift_zmod_equidistribution_approximation ⊤ O le_top Unit S ≤ lift_zmod_equidistribution_approximation ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  refine ⟨fun h => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_, fun h => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y hy => ?_⟩
  · obtain ⟨t, ht, e⟩ := image_membership_characterization_probabilistic_independence_bounds.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 h (image_membership_characterization_probabilistic_independence_bounds.2 ⟨x, hx, rfl⟩))
    have hxt : zmod_char_group_homomorphism O (x () - t ()) = 0 := by rw [map_sub, ← congrFun e (), sub_self]
    exact Submodule.mem_sup.2 ⟨t, ht, x - t, quotient_kernel_characterization.1 hxt, add_sub_cancel t x⟩
  · obtain ⟨x, hx, rfl⟩ := image_membership_characterization_probabilistic_independence_bounds.1 hy
    obtain ⟨t, ht, o, ho, rfl⟩ := Submodule.mem_sup.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 h hx)
    refine image_membership_characterization_probabilistic_independence_bounds.2 ⟨t, ht, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (quotient_kernel_characterization (w := o i)).2 ho, add_zero]

theorem image_commutes_with_iSup {J : Sort*} (A : J → M.Sub Unit) :
    lift_zmod_equidistribution_approximation ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, lift_zmod_equidistribution_approximation ⊤ O le_top Unit (A j) := by
  have gc : GaloisConnection (lift_zmod_equidistribution_approximation ⊤ O le_top Unit)
      (fun X => (reindex_surjective_matrix_step_filtration_foundations ⊤ O le_top Unit X).choose ⊔ O) := fun S X => by
    have h := image_le_iff_join (O := O) (S := S) (T := (reindex_surjective_matrix_step_filtration_foundations ⊤ O le_top Unit X).choose)
    rwa [(reindex_surjective_matrix_step_filtration_foundations ⊤ O le_top Unit X).choose_spec] at h
  exact gc.l_iSup

theorem dimension_nonincreasing (S : M.Sub Unit) : finite_strict_complete_distance.theta_log_map (lift_zmod_equidistribution_approximation ⊤ O le_top Unit S) ≤ finite_strict_complete_distance.theta_log_map S := by
  have h₁ := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (S ⊓ singletons_iInf fun _ : Unit => O)
  have h₂ := finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_left : (S ⊓ singletons_iInf fun _ : Unit => (⊤ : M.Sub Unit)) ≤ S)
  rw [unit_sub_map_rank_formula]
  linarith

theorem stab_induces_quotient_map {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : Stab f O) :
    ∃ g : (matrix_step_filtration_foundations.e_is_idempotent ⊤ O le_top).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, ∀ w, g.1 (zmod_char_group_homomorphism O w) = zmod_char_group_homomorphism O (f.1 w) := by
  let ψ := (LinearMap.compLeft f.1 Unit).restrict (p := (⊤ : M.Sub Unit).1) (q := (⊤ : M.Sub Unit).1)
    fun _ _ => trivial
  let φ : Module.End K (matrix_step_filtration_foundations.e_is_idempotent ⊤ O le_top).W := Submodule.mapQ _ _ ψ
    fun x hx => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hf (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨x.1, hx, rfl⟩)
  have hφ : ∀ w, φ (zmod_char_group_homomorphism O w) = zmod_char_group_homomorphism O (f.1 w) := fun _ => rfl
  refine ⟨⟨φ, (lift_zmod_equidistribution_approximation ⊤ O le_top (Unit ⊕ Unit) (matroid_structure_entropy_decomposition_determinant_4.section_agrees_on_neighborhood f)).1, (lift_zmod_equidistribution_approximation ⊤ O le_top (Unit ⊕ Unit) (matroid_structure_entropy_decomposition_determinant_4.section_agrees_on_neighborhood f)).2,
    fun y => image_membership_characterization_probabilistic_independence_bounds.trans ⟨?_, fun hy => ?_⟩⟩, hφ⟩
  · rintro ⟨x, hx, rfl⟩
    show zmod_char_group_homomorphism O (x (.inr ())) = φ (zmod_char_group_homomorphism O (x (.inl ())))
    rw [hφ, matroid_structure_entropy_decomposition_determinant_4.mem_affine_chart_iff.1 hx]
  · obtain ⟨a, ha⟩ := ultraproduct_map_surjective O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => a) (fun _ => f.1 a), matroid_structure_entropy_decomposition_determinant_4.mem_affine_chart_iff.2 rfl, funext ?_⟩
    rintro (⟨⟩ | ⟨⟩)
    · exact ha
    · exact (hφ a).symm.trans (ha ▸ hy).symm

private theorem submodule_eq_of_pointwise_iff {g g' : (matrix_step_filtration_foundations.e_is_idempotent ⊤ O le_top).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : ∀ w, g.1 (zmod_char_group_homomorphism O w) = g'.1 (zmod_char_group_homomorphism O w)) :
    g = g' := Subtype.ext (LinearMap.ext fun q => by obtain ⟨w, rfl⟩ := ultraproduct_map_surjective O q; exact h w)

variable (O) in
theorem alg_hom_exists_compatible_with_torsion_free_submodule : ∃ Φ : stab_subalgebra O →ₐ[K] (matrix_step_filtration_foundations.e_is_idempotent ⊤ O le_top).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
    ∀ f w, (Φ f).1 (zmod_char_group_homomorphism O w) = zmod_char_group_homomorphism O (f.1.1 w) := by
  choose g hg using fun f : stab_subalgebra O => stab_induces_quotient_map (O := O) f.2
  refine ⟨{ toFun := g
            map_one' := submodule_eq_of_pointwise_iff fun w => by rw [hg]; rfl
            map_mul' := fun a b => submodule_eq_of_pointwise_iff fun w => by
              rw [hg]
              show _ = (g a).1 ((g b).1 (zmod_char_group_homomorphism O w))
              rw [hg, hg]
              rfl
            map_zero' := submodule_eq_of_pointwise_iff fun w => by rw [hg]; exact map_zero (zmod_char_group_homomorphism O)
            map_add' := fun a b => submodule_eq_of_pointwise_iff fun w => by
              rw [hg]
              show zmod_char_group_homomorphism O (a.1.1 w + b.1.1 w) = (g a).1 (zmod_char_group_homomorphism O w) + (g b).1 (zmod_char_group_homomorphism O w)
              rw [map_add, hg, hg]
            commutes' := fun c => submodule_eq_of_pointwise_iff fun w => by
              rw [hg]; exact map_smul (zmod_char_group_homomorphism O) c w }, hg⟩

variable (O) in
def alg_equiv : stab_subalgebra O →ₐ[K] (matrix_step_filtration_foundations.e_is_idempotent ⊤ O le_top).tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := (alg_hom_exists_compatible_with_torsion_free_submodule O).choose

theorem alg_equiv_apply (f : stab_subalgebra O) (w : M.W) : (alg_equiv O f).1 (zmod_char_group_homomorphism O w) = zmod_char_group_homomorphism O (f.1.1 w) :=
  (alg_hom_exists_compatible_with_torsion_free_submodule O).choose_spec f w

theorem valuation_commutes_with_submodule_map (f : stab_subalgebra O) (S : M.Sub Unit) :
    (lift_zmod_equidistribution_approximation ⊤ O le_top Unit S).sub_map_by_endomorphism (alg_equiv O f) = lift_zmod_equidistribution_approximation ⊤ O le_top Unit (S.sub_map_by_endomorphism f.1) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.1 hy
    obtain ⟨x, hx, rfl⟩ := image_membership_characterization_probabilistic_independence_bounds.1 hz
    exact image_membership_characterization_probabilistic_independence_bounds.2 ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨x, hx, rfl⟩, funext fun i => (alg_equiv_apply f (x i)).symm⟩
  · obtain ⟨x', hx', rfl⟩ := image_membership_characterization_probabilistic_independence_bounds.1 hy
    obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.1 hx'
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨_, image_membership_characterization_probabilistic_independence_bounds.2 ⟨x, hx, rfl⟩, funext fun i => alg_equiv_apply f (x i)⟩

theorem valuation_of_eq_valuation_of_f (f : stab_subalgebra O) : proj_first_component (alg_equiv O f) = lift_zmod_equidistribution_approximation ⊤ O le_top Unit (proj_first_component f.1) := by
  unfold proj_first_component
  rw [← valuation_commutes_with_submodule_map, image_top_is_top]

theorem vanishes_when_valuation_bounded {f : stab_subalgebra O} (h : proj_first_component f.1 ≤ O) : alg_equiv O f = 0 := submodule_eq_of_pointwise_iff fun w => by
  rw [alg_equiv_apply]
  exact quotient_kernel_characterization.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 h (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.conjugate_tau {f : stab_subalgebra O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (alg_equiv O f) (lift_zmod_equidistribution_approximation ⊤ O le_top Unit T) := by
  show (lift_zmod_equidistribution_approximation ⊤ O le_top Unit T).sub_map_by_endomorphism (alg_equiv O f) ≤ _
  rw [valuation_commutes_with_submodule_map]
  exact (lift_zmod_equidistribution_approximation ⊤ O le_top Unit).monotone h
end entropy_decomposition_determinant.probabilistic_independence_bounds
