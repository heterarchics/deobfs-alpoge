module

public import Proofs.approximable_valuation_place
import Proofs.submodule_relation_properties_2
import Proofs.submodule_rank_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M : finite_strict_complete_distance.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.tomatroid_structure_entropy_decomposition_determinant_2.graph_of_linear_map_algebraic_endomorphism_submodule (DistribSMul.toLinearMap R M.W s))
private def smul_to_linear_map (s : S) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem matrix_map_eval_eq {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    matroid_structure_entropy_decomposition_determinant_2.matrix_linear_map_algebraic_endomorphism_submodule (t.map (smul_to_linear_map M h)) x = base_tag_true M.W t x := funext fun k => matroid_structure_entropy_decomposition_determinant_2.matrix_linear_map_apply_algebraic_endomorphism_submodule _ x k
private theorem map_restrict_scalars_commute_matroid_filtration_valuation {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (base_tag_true M.W t)).restrictScalars R = (A.restrictScalars R).map (matroid_structure_entropy_decomposition_determinant_2.matrix_linear_map_algebraic_endomorphism_submodule (t.map (smul_to_linear_map M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, matrix_map_eval_eq]
omit [SMulCommClass S R M.W] in
private theorem sup_restrict_scalars {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem comap_restrict_scalars {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (base_tag_true M.W t)).restrictScalars R = (B.restrictScalars R).comap (matroid_structure_entropy_decomposition_determinant_2.matrix_linear_map_algebraic_endomorphism_submodule (t.map (smul_to_linear_map M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, matrix_map_eval_eq]
include h in
theorem bot_mem_diagonalizable_family : submodule_family_closed S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, map_restrict_scalars_commute_matroid_filtration_valuation M h]
    exact matroid_structure_entropy_decomposition_determinant_2.map_matrix_linear_map_is_submodule _ ⟨_, hA⟩
  mem_comap_of_mem_valuation_subring t B hB := by
    rw [Set.mem_ofPred_eq, comap_restrict_scalars M h]
    exact matroid_structure_entropy_decomposition_determinant_2.comap_matrix_linear_map_is_submodule _ ⟨_, hB⟩
def diagonalizable_sub_module : matroid_structure_entropy_decomposition_determinant_2.{u} S := matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (bot_mem_diagonalizable_family M h)
def to_M_sub {ι : Type} (A : (diagonalizable_sub_module M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem rel_is_equivalence : distance_axioms_entropy_decomposition_determinant (diagonalizable_sub_module M h) fun A B => M.rel (to_M_sub M h A) (to_M_sub M h B) where
  rel_eq_zero_of_le_modular_lattice_metric hAB := M.rel_eq_zero_of_le_modular_lattice_metric hAB
  rel_inf_eq_rel A B := M.rel_inf_eq_rel (to_M_sub M h A) (to_M_sub M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : to_M_sub M h (A.map t ⊔ B) = (to_M_sub M h A).sub_matrix_map (t.map (smul_to_linear_map M h)) ⊔ to_M_sub M h B :=
      Subtype.ext ((sup_restrict_scalars (S := S) M _ _).trans (congrArg (· ⊔ (to_M_sub M h B).1) (map_restrict_scalars_commute_matroid_filtration_valuation M h t A.1)))
    have e' : to_M_sub M h (B.reindex_T t) = (to_M_sub M h B).sub_matrix_comap (t.map (smul_to_linear_map M h)) :=
      Subtype.ext (comap_restrict_scalars M h t B.1)
    rw [e, e', M.todistance_structure_entropy_decomposition_determinant.rel_matrix_join_adjoint]
private def smul_closed_sub_to_diag_sub {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (diagonalizable_sub_module M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem limit_bound_submodule {ι : Type} [Fintype ι] (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).map_algEndo f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.map_algEndo f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.rel_triangle_inequality_modular_lattice_metric_3 _ (A n) B).trans ?_))
  rw [add_comm, ← M.todistance_structure_entropy_decomposition_determinant.rel_sup_right (B.map_algEndo f), M.todistance_structure_entropy_decomposition_determinant.rel_map_join_adjoint]
  exact add_le_add le_rfl (M.todistance_structure_entropy_decomposition_determinant.rel_antimono_right B ((matroid_structure_entropy_decomposition_determinant_2.Sub.gc_map_comap_algEndo f).le_u (hA n)))
theorem strict_order_property :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum (diagonalizable_sub_module M h) (fun A B => M.rel (to_M_sub M h A) (to_M_sub M h B)) (rel_is_equivalence M h)) where
  strict e := M.strict e
  complete := distance_structure_entropy_decomposition_determinant.cauchy_implies_convergent fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.full_limit_construction (fun n => to_M_sub M h (A n)) hA
    refine ⟨smul_closed_sub_to_diag_sub M h B fun s x hx => limit_bound_submodule M (smul_to_linear_map M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def matroid_map : finite_strict_complete_distance.{u} S := finite_strict_complete_distance.of_fintype_sum (distance_structure_entropy_decomposition_determinant.of_fintype_sum (diagonalizable_sub_module M h) (fun A B => M.rel (to_M_sub M h A) (to_M_sub M h B))
  (rel_is_equivalence M h)) (strict_order_property M h)
end Over

structure matroid_extension (M : finite_strict_complete_distance.{u} R) (N : finite_strict_complete_distance.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  log_cubed_bound_app : ∀ ι [Fintype ι] A, log_cubed_bound (app ι A) = log_cubed_bound A
  graded_component_homomorphism_compat : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  reindex_t_app : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.reindex_T t) = (app κ B).reindex_T (t.map (algebraMap R S))
section Fractions
variable (M : finite_strict_complete_distance.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem scalar_eq_iff_mul_eq {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem smul_linear_map_mem : M.tomatroid_structure_entropy_decomposition_determinant_2.graph_of_linear_map_algebraic_endomorphism_submodule (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff, DistribSMul.toLinearMap_apply, scalar_eq_iff_mul_eq hq e]
  simp [funext_iff, mulVec_apply_x, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem smul_mem_flat {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.1 hy)
    rw [matrix_toLin_smul_apply, mulVec_one_x, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.2 this
  have surjective_cover : A.map (q • (1 : Matrix ι ι R)) = A :=
    rank_antisymm_matroid_filtration_valuation_2 ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_3 q 1 A).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one A).le) (rank_map_eq_rank_of_ker_trivial ker A).ge
  obtain ⟨a, ha, idempotent_commutes_with_a⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map.1 (surjective_cover.ge (A.1.smul_mem r hx))
  rw [matrix_toLin_smul_apply, mulVec_one_x, ← scalar_eq_iff_mul_eq hq e] at idempotent_commutes_with_a
  exact idempotent_commutes_with_a ▸ ha
end Fractions
private theorem matroid_extension_exists_of_unit_condition (M : finite_strict_complete_distance.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : finite_strict_complete_distance.{u} S, Nonempty (matroid_extension M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.tomatroid_structure_entropy_decomposition_determinant_2.graph_of_linear_map_algebraic_endomorphism_submodule (DistribSMul.toLinearMap R M.W s) := fun s => smul_linear_map_mem M (hq s) (e s)
  have h_matrix_sum : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      base_tag_true M.W (t.map (algebraMap R S)) x = base_tag_true M.W t x := fun t x => funext fun k => by simp [mulVec_apply_x]
  refine ⟨matroid_map M h, ⟨⟨fun ι _ =>
    { toFun A := smul_closed_sub_to_diag_sub M h A fun s _ => smul_mem_flat M (hq s) (e s) A
      invFun := to_M_sub M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun y => ?_, fun t A => matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← h_matrix_sum t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (h_matrix_sum t x).symm)
private theorem matroid_extension_exists_localization (M : finite_strict_complete_distance.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : finite_strict_complete_distance.{u} S, Nonempty (matroid_extension M N) := by
  have galois_height_theory_from_modular_bound : ∀ (q : R) (x : Unit → M.W), base_tag_true M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [mulVec_apply_x]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 ((h q q.2).le (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [galois_height_theory_from_modular_bound]
      exact funext fun _ => hw
    · have surjective_cover := rank_antisymm_matroid_filtration_valuation_2 le_top (rank_map_eq_rank_of_ker_trivial (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map.1 (surjective_cover.ge (matroid_structure_entropy_decomposition_determinant_2.Sub.top_sub_contains_all fun _ => w))
      rw [galois_height_theory_from_modular_bound] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine matroid_extension_exists_of_unit_condition M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem matroid_extension_exists_surjective (M : finite_strict_complete_distance.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : matroid_structure_entropy_decomposition_determinant_2.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : finite_strict_complete_distance.{u} S, Nonempty (matroid_extension M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [mulVec_apply_x] using congrFun (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
  refine matroid_extension_exists_of_unit_condition M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩
theorem matroid_extension_int_to_rat (M : finite_strict_complete_distance.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : finite_strict_complete_distance.{u} ℚ, Nonempty (matroid_extension M N) :=
  matroid_extension_exists_localization M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)
theorem matroid_extension_int_to_zmod (M : finite_strict_complete_distance.{u} ℤ) (n : ℕ)
    (h : matroid_structure_entropy_decomposition_determinant_2.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : finite_strict_complete_distance.{u} (ZMod n), Nonempty (matroid_extension M N) :=
  matroid_extension_exists_surjective M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end finite_strict_complete_distance

end entropy_decomposition_determinant
