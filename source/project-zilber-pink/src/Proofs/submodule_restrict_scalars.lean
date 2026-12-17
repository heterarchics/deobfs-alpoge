module

public import Proofs.cover_quotient_matroid
import Proofs.submodule_relation_props
import Proofs.submodule_rank_reindex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
omit [Algebra R S] in
private theorem tensor_action_fixes_algebra_map {W : Type u} [AddCommGroup W] [Module R W] [Algebra R S]
    [Module S W] [IsScalarTower R S W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) :
    multiplicative_action_instance W (t.map (algebraMap R S)) x = multiplicative_action_instance W t x := by
  ext k; simp [mulVec_apply_x, algebraMap_smul]

section Over
variable (M : finite_strict_complete_distance.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.tomatroid_structure_entropy_decomposition_determinant_4.graph_of_linear_map_algebraic_endomorphism_submodule (DistribSMul.toLinearMap R M.W s))

private def smul_to_linear_map (s : S) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem matrix_map_equiv_preserves_linear_combination {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (x : ι → M.W) : matroid_structure_entropy_decomposition_determinant_4.matrix_linear_map_algebraic_endomorphism_submodule (t.map (smul_to_linear_map M h)) x = multiplicative_action_instance M.W t x := by
  ext k; simp [matroid_structure_entropy_decomposition_determinant_4.matrix_endomorphism_apply, mulVec_apply_x, smul_to_linear_map]
private theorem submodule_map_restrict_commutes {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : Submodule S (ι → M.W)) : (A.map (multiplicative_action_instance M.W t)).restrictScalars R =
      (A.restrictScalars R).map (matroid_structure_entropy_decomposition_determinant_4.matrix_linear_map_algebraic_endomorphism_submodule (t.map (smul_to_linear_map M h))) := by
  ext y; simp [Submodule.mem_map, matrix_map_equiv_preserves_linear_combination]
private theorem comap_restrict_scalars_commute_matroid_filtration_valuation {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : Submodule S (κ → M.W)) : (B.comap (multiplicative_action_instance M.W t)).restrictScalars R =
      (B.restrictScalars R).comap (matroid_structure_entropy_decomposition_determinant_4.matrix_linear_map_algebraic_endomorphism_submodule (t.map (smul_to_linear_map M h))) := by
  ext y; simp [matrix_map_equiv_preserves_linear_combination]
include h in
theorem submodule_bot_mem_predicate : DistinguishedSubmoduleSet S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := by simpa using M.bot_mem ι
  inf_mem hA hB := by
    simpa [Submodule.restrictScalars_inf] using M.inf_mem hA hB
  sup_mem hA hB := by
    simpa [Submodule.restrictScalars_sup] using M.sup_mem hA hB
  map_mem t A hA := show _ ∈ M.D _ from (submodule_map_restrict_commutes M h t A).symm ▸ matroid_structure_entropy_decomposition_determinant_4.matrix_map_preserves_submodule _ ⟨_, hA⟩
  mem_comap_of_mem_valuation_subring t B hB :=
    show _ ∈ M.D _ from (comap_restrict_scalars_commute_matroid_filtration_valuation M h t B).symm ▸ matroid_structure_entropy_decomposition_determinant_4.matrix_comap_preserves_submodule _ ⟨_, hB⟩

def diagonalizable_sub_module : matroid_structure_entropy_decomposition_determinant_4.{u} S := matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (submodule_bot_mem_predicate M h)
def restrict_scalars_sub {ι : Type} (A : (diagonalizable_sub_module M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
private theorem restrict_scalars_sub_preserves_sup {ι : Type} [Fintype ι] (A B : (diagonalizable_sub_module M h).Sub ι) :
    restrict_scalars_sub M h (A ⊔ B) = restrict_scalars_sub M h A ⊔ restrict_scalars_sub M h B :=
  Subtype.ext (Submodule.restrictScalars_sup R (show Submodule S (ι → M.W) from A.1)
    (show Submodule S (ι → M.W) from B.1))
private theorem restrict_scalars_sub_commutes_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : (diagonalizable_sub_module M h).Sub ι) :
    restrict_scalars_sub M h (A.map t) = (restrict_scalars_sub M h A).sub_map_matrix (t.map (smul_to_linear_map M h)) :=
  Subtype.ext (submodule_map_restrict_commutes M h t A.1)
private theorem restrict_scalars_sub_commutes_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : (diagonalizable_sub_module M h).Sub κ) :
    restrict_scalars_sub M h (B.preimage_2 t) = (restrict_scalars_sub M h B).sub_comap_matrix (t.map (smul_to_linear_map M h)) :=
  Subtype.ext (comap_restrict_scalars_commute_matroid_filtration_valuation M h t B.1)

theorem rel_is_preorder : distance_axioms_entropy_decomposition_determinant (diagonalizable_sub_module M h) fun A B => M.rel (restrict_scalars_sub M h A) (restrict_scalars_sub M h B) where
  rel_zero_of_le hAB := M.rel_zero_of_le hAB
  rel_inf_eq_rel A B := M.rel_inf_eq_rel (restrict_scalars_sub M h A) (restrict_scalars_sub M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    rw [restrict_scalars_sub_preserves_sup, restrict_scalars_sub_commutes_map, restrict_scalars_sub_commutes_comap]
    exact distance_structure_entropy_decomposition_determinant.rel_join_matrix_adjoint_identity M.todistance_structure_entropy_decomposition_determinant _ _ _

private def lift_to_S_submodule {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) :
    (diagonalizable_sub_module M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem limit_implies_S_closure {ι : Type} [Fintype ι] {A : ℕ → (diagonalizable_sub_module M h).Sub ι}
    {B : M.Sub ι}
    (hB : Tendsto (fun n => M.rel (restrict_scalars_sub M h (A n)) B + M.rel B (restrict_scalars_sub M h (A n))) atTop
      (𝓝 0)) : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1 := by
  intro s x hx
  let f := smul_to_linear_map M h s
  refine (show B.sub_map_by_endomorphism f ≤ B from M.strict (nonpos_iff_eq_zero.1
    (ge_of_tendsto' hB fun n => ?_))) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨x, hx, rfl⟩)
  have hA : (restrict_scalars_sub M h (A n)).sub_map_by_endomorphism f ≤ restrict_scalars_sub M h (A n) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.1 hy
    exact (A n).1.smul_mem s hz
  have h1 : M.rel (B.sub_map_by_endomorphism f) ((restrict_scalars_sub M h (A n)).sub_map_by_endomorphism f) ≤ M.rel B (restrict_scalars_sub M h (A n)) := by
    rw [← distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties M.todistance_structure_entropy_decomposition_determinant, distance_structure_entropy_decomposition_determinant.rel_join_linear_map_adjoint_identity M.todistance_structure_entropy_decomposition_determinant]
    exact distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties M.todistance_structure_entropy_decomposition_determinant _ ((matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo f).le_u_l _)
  exact (distance_structure_entropy_decomposition_determinant.rel_triangle_ineq M.todistance_structure_entropy_decomposition_determinant _ ((restrict_scalars_sub M h (A n)).sub_map_by_endomorphism f) _).trans
    ((add_le_add h1 (distance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 M.todistance_structure_entropy_decomposition_determinant hA _)).trans_eq (add_comm _ _))

theorem rel_strict_on_S_submodules :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (diagonalizable_sub_module M h) (fun A B => M.rel (restrict_scalars_sub M h A) (restrict_scalars_sub M h B))
      (rel_is_preorder M h)) where
  strict hAB := M.strict hAB
  complete :=
    { up := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.up (fun n => restrict_scalars_sub M h (A n))
          hA hfin
        ⟨lift_to_S_submodule M h B (limit_implies_S_closure M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩
      down := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.down (fun n => restrict_scalars_sub M h (A n))
          hA hfin
        ⟨lift_to_S_submodule M h B (limit_implies_S_closure M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩ }
  fin := M.fin

def matroid_from_rel : finite_strict_complete_distance.{u} S := finite_strict_complete_distance.of_exists_and_bound (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (diagonalizable_sub_module M h)
  (fun A B => M.rel (restrict_scalars_sub M h A) (restrict_scalars_sub M h B)) (rel_is_preorder M h)) (rel_strict_on_S_submodules M h)
end Over

structure matroid_extension (M : finite_strict_complete_distance.{u} R) (N : finite_strict_complete_distance.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  log_cubed_bound_app : ∀ ι [Fintype ι] A, theta_log_map (app ι A) = theta_log_map A
  eval_map_commutes_group_action_estimates : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  reindex_t_app : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.preimage_2 t) = (app κ B).preimage_2 (t.map (algebraMap R S))
private theorem unit_matrix_action {W : Type u} [AddCommGroup W] [Module R W] (q : R) (x : Unit → W) :
    multiplicative_action_instance W (Matrix.of fun _ _ : Unit => q) x = q • x := by
  ext; simp [mulVec_apply_x]

section Fractions
variable (M : finite_strict_complete_distance.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R}
  (hq : IsUnit (algebraMap R S q)) (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem scalar_tower_equiv {V : Type u} [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q y, ← algebraMap_smul S r x, ← e, mul_comm, mul_smul]
  exact (hq.smul_left_cancel).symm
private theorem distrib_smul_to_linear_map : M.tomatroid_structure_entropy_decomposition_determinant_4.graph_of_linear_map_algebraic_endomorphism_submodule (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨(⊥ : Submodule R (Unit → M.W)).comap
    (multiplicative_action_instance M.W (Matrix.of fun _ (i : Unit ⊕ Unit) => Sum.elim (fun _ => -r) (fun _ => q) i)),
    M.mem_comap_of_mem_valuation_subring _ (M.bot_mem Unit), fun x => ?_⟩
  rw [DistribSMul.toLinearMap_apply, scalar_tower_equiv hq e, Submodule.mem_comap,
    Submodule.mem_bot, funext_iff]
  simp [mulVec_apply_x, neg_add_eq_zero]
  exact eq_comm
private theorem S_action_preserves_sub {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) :
    s • x ∈ A.1 := by
  classical
  have hinj : ∀ w : M.W, q • w = 0 → w = 0 := fun w hw =>
    hq.smul_left_cancel.1 (by rw [algebraMap_smul, hw, smul_zero])
  have hk : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (q • 1 : Matrix ι ι R) ⊥ = ⊥ :=
    eq_bot_iff.2 fun y (hy : multiplicative_action_instance M.W (q • 1 : Matrix ι ι R) y = 0) => by
      rw [matrix_vec_mul_smul, gl_rep_one] at hy; exact funext fun i => hinj _ (congrFun hy i)
  have hle : A.map (q • 1 : Matrix ι ι R) ≤ A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [matrix_vec_mul_smul, gl_rep_one]
    exact A.1.smul_mem q hz
  have hr : r • x ∈ (A.map (q • 1 : Matrix ι ι R)).1 :=
    by rw [rank_antisymm_matroid_filtration_valuation_3 hle (rank_map_of_ker_trivial hk A).ge]; exact A.1.smul_mem r hx
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hr
  rw [matrix_vec_mul_smul, gl_rep_one] at hzx
  exact ((funext fun i => (scalar_tower_equiv hq e).2 (congrFun hzx i)) : z = s • x) ▸ hz
end Fractions
private theorem exists_S_structure_from_unit_condition (M : finite_strict_complete_distance.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : finite_strict_complete_distance.{u} S, Nonempty (matroid_extension M N) := by
  have hd : ∀ s : S, M.tomatroid_structure_entropy_decomposition_determinant_4.graph_of_linear_map_algebraic_endomorphism_submodule (DistribSMul.toLinearMap R M.W s) := fun s =>
    let ⟨_, _, hq, e⟩ := hf s; distrib_smul_to_linear_map M hq e
  have hs : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), ∀ s : S, ∀ x ∈ A.1, s • x ∈ A.1 :=
    fun A s _ hx => let ⟨_, _, hq, e⟩ := hf s; S_action_preserves_sub M hq e A hx
  let e : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o (matroid_from_rel M hd).Sub ι := fun ι _ =>
      { toFun := fun A => lift_to_S_submodule M hd A (hs A)
        invFun := restrict_scalars_sub M hd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  refine ⟨matroid_from_rel M hd, ⟨⟨e, fun _ _ _ => rfl,
    fun t A => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_),
    fun t B => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_)⟩⟩⟩
  · show y ∈ A.1.map (multiplicative_action_instance M.W t) ↔ ∃ z ∈ A.1, multiplicative_action_instance M.W (t.map (algebraMap R S)) z = y
    simp only [Submodule.mem_map, tensor_action_fixes_algebra_map]
  · show multiplicative_action_instance M.W t y ∈ B.1 ↔ multiplicative_action_instance M.W (t.map (algebraMap R S)) y ∈ B.1
    rw [tensor_action_fixes_algebra_map]
private theorem bijective_algebra_map_from_torsion_free {M : finite_strict_complete_distance.{u} R} {q : R}
    (h : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    Function.Bijective (algebraMap R (Module.End R M.W) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a (ha : q • a = 0) => ?_, fun w => ?_⟩
  · have hx : (fun _ => a : Unit → M.W) ∈
        (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit)).1 :=
      (Submodule.mem_bot R).2 ((unit_matrix_action q _).trans (funext fun _ => ha))
    rw [h] at hx
    exact congrFun ((Submodule.mem_bot R).1 hx) ()
  have hw : (fun _ => w : Unit → M.W) ∈
      ((⊤ : M.Sub Unit).map (Matrix.of fun _ _ : Unit => q)).1 := by
    rw [rank_antisymm_matroid_filtration_valuation_3 le_top (rank_map_of_ker_trivial h _).ge]; exact Submodule.mem_top
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hw
  exact ⟨y (), by simpa [unit_matrix_action] using congrFun hy ()⟩

private theorem exists_localization_extension_torsion_free (M : finite_strict_complete_distance.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : finite_strict_complete_distance.{u} S, Nonempty (matroid_extension M N) := by
  let C := Subring.center (Module.End R M.W)
  let g : R →+* C := (algebraMap R (Module.End R M.W)).codRestrict C
    fun r => Subring.mem_center_iff.2 fun f => (Algebra.commutes r f).symm
  have hu : ∀ q : P, IsUnit (g q) := fun q => by
    have hb : IsUnit (algebraMap R (Module.End R M.W) q) :=
      (Module.End.isUnit_iff _).2 (bijective_algebra_map_from_torsion_free (h q q.2))
    exact IsUnit.of_mul_eq_one (a := g q) ⟨↑hb.unit⁻¹,
      Set.units_inv_mem_center (a := hb.unit) (by rw [hb.unit_spec]; exact (g q).2)⟩
      (Subtype.ext hb.mul_val_inv)
  let φ : S →+* Module.End R M.W := C.subtype.comp (IsLocalization.lift (M := P) (S := S) hu)
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def]⟩
  refine exists_S_structure_from_unit_condition M fun s => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective P s
  exact ⟨r, q, IsLocalization.map_units S q, IsLocalization.mk'_spec S r q⟩

private theorem exists_extension_via_surjective_divisibility (M : finite_strict_complete_distance.{u} R) (q : R)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : matroid_structure_entropy_decomposition_determinant_4.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : finite_strict_complete_distance.{u} S, Nonempty (matroid_extension M N) := by
  have zero_character_bounded_denominator : ∀ w : M.W, q • w = 0 := fun w => by
    have hw : (fun _ => q • w) ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit)).1 :=
      ⟨fun _ => w, trivial, unit_matrix_action q _⟩
    rw [h] at hw
    exact congrFun ((Submodule.mem_bot R).1 hw) ()
  let g : R →+* Module.End R M.W := algebraMap R _
  have existence_of_differentiable_determinant_function : RingHom.ker (algebraMap R S) ≤ RingHom.ker g := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r (RingHom.mem_ker.1 hr)
    refine RingHom.mem_ker.2 (LinearMap.ext fun w => ?_)
    simp [g, zero_character_bounded_denominator]
  let φ := (algebraMap R S).liftOfSurjective hs ⟨g, existence_of_differentiable_determinant_function⟩
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def, RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]⟩
  refine exists_S_structure_from_unit_condition M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩

theorem exists_rational_module_extension (M : finite_strict_complete_distance.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : finite_strict_complete_distance.{u} ℚ, Nonempty (matroid_extension M N) :=
  exists_localization_extension_torsion_free M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)

theorem exists_zmod_module_extension (M : finite_strict_complete_distance.{u} ℤ) (n : ℕ)
    (h : matroid_structure_entropy_decomposition_determinant_4.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : finite_strict_complete_distance.{u} (ZMod n), Nonempty (matroid_extension M N) :=
  exists_extension_via_surjective_divisibility M (n : ℤ)
    (ZMod.ringHom_surjective _)
    (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 (by simpa using hr)) h
end finite_strict_complete_distance

end entropy_decomposition_determinant
