module

public import Proofs.submodule_lattice_operations_2
import Proofs.submodule_comap_map_laws

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section monotone_column_assignment
variable {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

private def pi_indexed_submodule (ι : Type) (P : ∀ i, Submodule R (ι → V i)) : Submodule R (ι → ∀ i, V i) :=
  ⨅ i, (P i).comap ((LinearMap.proj i : (∀ i, V i) →ₗ[R] V i).compLeft ι)

private theorem mem_column_span_matrix {ι : Type} {P : ∀ i, Submodule R (ι → V i)} {x : ι → ∀ i, V i} :
    x ∈ pi_indexed_submodule ι P ↔ ∀ i, (fun k => x k i) ∈ P i := Submodule.mem_iInf _

private theorem pi_submodule_inter_distributes {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    pi_indexed_submodule ι P ⊓ pi_indexed_submodule ι Q = pi_indexed_submodule ι fun i => P i ⊓ Q i := by
  ext x
  simp only [Submodule.mem_inf, mem_column_span_matrix, forall_and]

private theorem pi_submodule_sup_distributes {ι : Type} (P Q : ∀ i, Submodule R (ι → V i)) :
    pi_indexed_submodule ι P ⊔ pi_indexed_submodule ι Q = pi_indexed_submodule ι fun i => P i ⊔ Q i := by
  refine le_antisymm (sup_le (iInf_mono fun i => Submodule.comap_mono le_sup_left)
    (iInf_mono fun i => Submodule.comap_mono le_sup_right)) fun x hx => ?_
  choose y hy z hz hyz using fun i => Submodule.mem_sup.1 (mem_column_span_matrix.1 hx i)
  exact Submodule.mem_sup.2 ⟨fun k i => y i k, mem_column_span_matrix.2 hy, fun k i => z i k, mem_column_span_matrix.2 hz,
    funext fun k => funext fun i => congrFun (hyz i) k⟩

private theorem pi_submodule_map_matrix_algebraic_endomorphism_submodule_2 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (ι → V i)) :
    (pi_indexed_submodule ι P).map (base_tag_true (∀ i, V i) t) = pi_indexed_submodule κ fun i => (P i).map (base_tag_true (V i) t) := by
  ext x
  simp only [Submodule.mem_map, mem_column_span_matrix]
  refine ⟨fun ⟨y, hy, e⟩ i => e ▸ ⟨_, hy i, (submodule_constructions.matrix_transform_commutes_with_pointwise_evaluation t y i).symm⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun k i => y i k, hy, funext₂ fun k i =>
    (congrFun (submodule_constructions.matrix_transform_commutes_with_pointwise_evaluation t (fun k i => y i k) i) k).trans (congrFun (hyx i) k)⟩

private theorem pi_submodule_comap_matrix_algebraic_endomorphism_submodule_2 {ι κ : Type} [Fintype ι] (t : Matrix κ ι R)
    (P : ∀ i, Submodule R (κ → V i)) :
    (pi_indexed_submodule κ P).comap (base_tag_true (∀ i, V i) t) = pi_indexed_submodule ι fun i => (P i).comap (base_tag_true (V i) t) := by
  ext x
  simp only [Submodule.mem_comap, mem_column_span_matrix]
  exact forall_congr' fun i => by rw [submodule_constructions.matrix_transform_commutes_with_pointwise_evaluation]
end monotone_column_assignment

theorem product_submodule_is_submodule {I : Type} (M : I → matroid_structure_entropy_decomposition_determinant_4.{u} R) : DistinguishedSubmoduleSet R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} := by
  have key : ∀ {ι : Type} {A : Submodule R (ι → ∀ i, (M i).W)},
      (∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1) ↔
        ∃ S : ∀ i, (M i).Sub ι, A = pi_indexed_submodule ι fun i => (S i).1 := fun {ι A} =>
    exists_congr fun S => ⟨fun h => Submodule.ext fun x => (h x).trans mem_column_span_matrix.symm,
      fun h x => h ▸ mem_column_span_matrix⟩
  refine ⟨fun ι _ => key.2 ⟨fun _ => ⊥, ?_⟩, fun hA hB => ?_, fun hA hB => ?_, fun t _ hA => ?_,
    fun t _ hB => ?_⟩
  · ext x
    simp [mem_column_span_matrix, funext_iff, forall_comm (α := ι)]
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊓ T, pi_submodule_inter_distributes _ _⟩
  · obtain ⟨⟨S, rfl⟩, ⟨T, rfl⟩⟩ := And.intro (key.1 hA) (key.1 hB)
    exact key.2 ⟨S ⊔ T, pi_submodule_sup_distributes _ _⟩
  · obtain ⟨S, rfl⟩ := key.1 hA
    exact key.2 ⟨fun i => (S i).map t, pi_submodule_map_matrix_algebraic_endomorphism_submodule_2 t _⟩
  · obtain ⟨S, rfl⟩ := key.1 hB
    exact key.2 ⟨fun i => (S i).preimage_2 t, pi_submodule_comap_matrix_algebraic_endomorphism_submodule_2 t _⟩
def iInf_mem_x {I : Type} (M : I → matroid_structure_entropy_decomposition_determinant_4.{u} R) : matroid_structure_entropy_decomposition_determinant_4.{u} R := intro_2 (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (product_submodule_is_submodule M)
def quotient_lift_set (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
private theorem quotient_lift_eq_map_comap (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) {x : ι × κ → M.W} :
    x ∈ quotient_lift_set A B S ↔ x ∈ submodule_constructions.gen_set_at_j (submodule_constructions.curry_indexed A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S := by
  refine ⟨fun ⟨h, hs⟩ => ⟨fun i => ⟨_, h i⟩, hs, rfl⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨fun i => (y i).2, hy⟩
omit [Fintype κ] in
theorem quotient_lift_set_add_closed (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ quotient_lift_set A B S) (hy : y ∈ quotient_lift_set A B S) : x + y ∈ quotient_lift_set A B S :=
  (quotient_lift_eq_map_comap A B S).2 (add_mem ((quotient_lift_eq_map_comap A B S).1 hx) ((quotient_lift_eq_map_comap A B S).1 hy))
omit [Fintype κ] in
theorem quotient_lift_set_zero (A B : M.Sub κ) {ι : Type}
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ quotient_lift_set A B S := (quotient_lift_eq_map_comap A B S).2 (zero_mem _)
omit [Fintype κ] in
theorem quotient_lift_set_smul_closed (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ quotient_lift_set A B S) : c • x ∈ quotient_lift_set A B S :=
  (quotient_lift_eq_map_comap A B S).2 (Submodule.smul_mem _ c ((quotient_lift_eq_map_comap A B S).1 hx))
def lift_submodule_algebraic_endomorphism_submodule (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := quotient_lift_set A B S
  add_mem' := quotient_lift_set_add_closed A B S
  zero_mem' := quotient_lift_set_zero A B S
  smul_mem' := quotient_lift_set_smul_closed A B S
def Sub.diagonal_product (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.iInf_mem_x fun _ : ι => A).preimage_2 (ite_choice R Prod.swap)
theorem Sub.mem_kernel_matrix_iff {A : M.Sub κ} {x} : x ∈ (A.diagonal_product ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  by simp only [Sub.diagonal_product, Sub.sub_comap_of_linearMap_mem, Sub.mem_sub_iSup, Function.comp_apply, Prod.swap_prod_mk]
section section_name_24
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem quotient_lift_eq_map (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B S = submodule_constructions.gen_set_at_j (submodule_constructions.curry_indexed A.1 ι)
      ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  SetLike.ext fun _ => quotient_lift_eq_map_comap A B S
omit [Fintype κ] in
private theorem ultraproduct_map_surjective (ι : Type) :
    Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  submodule_constructions.surjective_comp_left_of_surjective (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem quotient_lift_le_iff {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    lift_submodule_algebraic_endomorphism_submodule A B S ≤ lift_submodule_algebraic_endomorphism_submodule A B T ↔ S ≤ T := by
  rw [quotient_lift_eq_map, quotient_lift_eq_map]
  exact submodule_constructions.lift_sub_le_iff (submodule_constructions.injective_of_comap_on_function_space _) (ultraproduct_map_surjective A B ι)
omit [Fintype κ] in
private theorem quotient_lift_inf (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B (S ⊓ T) = lift_submodule_algebraic_endomorphism_submodule A B S ⊓ lift_submodule_algebraic_endomorphism_submodule A B T := by
  simp only [quotient_lift_eq_map]
  exact submodule_constructions.lift_sub_inf (submodule_constructions.injective_of_comap_on_function_space _) S T
omit [Fintype κ] in
private theorem quotient_lift_sup (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B (S ⊔ T) = lift_submodule_algebraic_endomorphism_submodule A B S ⊔ lift_submodule_algebraic_endomorphism_submodule A B T := by
  simp only [quotient_lift_eq_map]
  exact submodule_constructions.lift_sub_sup (ultraproduct_map_surjective A B ι) S T
private theorem quotient_lift_top [Fintype ι] :
    lift_submodule_algebraic_endomorphism_submodule A B (ι := ι) ⊤ = (A.diagonal_product ι).1 :=
  SetLike.ext fun _ => (Sub.mem_kernel_matrix_iff.trans ⟨fun h => ⟨h, Submodule.mem_top⟩, fun ⟨h, _⟩ => h⟩).symm
private theorem quotient_lift_bot [Fintype ι] (hBA : B ≤ A) :
    lift_submodule_algebraic_endomorphism_submodule A B (ι := ι) ⊥ = (B.diagonal_product ι).1 :=
  SetLike.ext fun _ => (Sub.mem_kernel_matrix_iff.trans ⟨fun h => ⟨fun i => Sub.le_iff_forall_b_le.1 hBA (h i),
    by simpa [funext_iff] using h⟩,
    fun ⟨_, hs⟩ i => by simpa using congrFun ((Submodule.mem_bot R).1 hs) i⟩).symm
open Classical in
private theorem quotient_lift_map_matrix [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B (S.map (base_tag_true _ t)) =
      (lift_submodule_algebraic_endomorphism_submodule A B S).map (base_tag_true M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔
        lift_submodule_algebraic_endomorphism_submodule A B ⊥ := by
  simp only [quotient_lift_eq_map]
  exact submodule_constructions.map_matrix_interval_module_maps (ultraproduct_map_surjective A B ι) (submodule_constructions.comp_left_commutes_with_matrix_transform _ t)
    (submodule_constructions.kronecker_matrix_transform_commutes_with_submodule_map A.1 t) S
open Classical in
private theorem comap_quotient_comap_identity [Fintype ι] (t : Matrix ι' ι R)
    (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B (S.comap (base_tag_true _ t)) =
      (lift_submodule_algebraic_endomorphism_submodule A B S).comap (base_tag_true M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓
        lift_submodule_algebraic_endomorphism_submodule A B ⊤ := by
  simp only [quotient_lift_eq_map]
  exact submodule_constructions.closure_comap_matrix_inf_upper_bound (submodule_constructions.injective_of_comap_on_function_space _) (submodule_constructions.comp_left_commutes_with_matrix_transform _ t)
    (submodule_constructions.kronecker_matrix_transform_commutes_with_submodule_map A.1 t) S
omit [Fintype κ] in
private theorem exists_preimage_meets_top (X : Submodule R (ι × κ → M.W)) :
    ∃ S, lift_submodule_algebraic_endomorphism_submodule A B S = X ⊓ lift_submodule_algebraic_endomorphism_submodule A B ⊤ ⊔ lift_submodule_algebraic_endomorphism_submodule A B ⊥ := by
  refine ⟨(X.comap (submodule_constructions.curry_indexed A.1 ι)).map ((B.1.comap A.1.subtype).mkQ.compLeft ι), ?_⟩
  simp only [quotient_lift_eq_map]
  exact submodule_constructions.comap_map_comap_identity X
end section_name_24
theorem quotient_has_enough_submodules (A B : M.Sub κ) (hBA : B ≤ A) : DistinguishedSubmoduleSet R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | lift_submodule_algebraic_endomorphism_submodule A B S ∈ M.D (ι × κ)} := by
  have hbot : ∀ (ι : Type) [Fintype ι],
      lift_submodule_algebraic_endomorphism_submodule A B (⊥ : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) ∈ M.D (ι × κ) :=
    fun ι _ => quotient_lift_bot A B (ι := ι) hBA ▸ (B.diagonal_product ι).2
  refine ⟨hbot, fun hS hT => ?_, fun hS hT => ?_, fun _ _ hS => ?_, fun _ _ hS => ?_⟩
  · simpa only [Set.mem_ofPred_eq, quotient_lift_inf] using M.inf_mem hS hT
  · simpa only [Set.mem_ofPred_eq, quotient_lift_sup] using M.sup_mem hS hT
  · simpa only [Set.mem_ofPred_eq, quotient_lift_map_matrix] using M.sup_mem (M.map_mem _ hS) (hbot _)
  · simpa only [Set.mem_ofPred_eq, comap_quotient_comap_identity, quotient_lift_top A B] using
      M.inf_mem (M.mem_comap_of_mem_valuation_subring _ hS) (A.diagonal_product _).2
def quotient_submodule (A B : M.Sub κ) (hBA : B ≤ A) : matroid_structure_entropy_decomposition_determinant_4.{u} R :=
  intro_2 (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | lift_submodule_algebraic_endomorphism_submodule A B S ∈ M.D (ι × κ)}) (quotient_has_enough_submodules A B hBA)
def pi_submodule_lift_algebraic_endomorphism_submodule {I : Type} {M : I → matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (iInf_mem_x M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section section_scope_2
variable {I : Type} {N : I → matroid_structure_entropy_decomposition_determinant_4.{u} R}
omit [Fintype ι] in
theorem mem_pi_submodule_iff_algebraic_endomorphism_submodule_3 {S : ∀ i, (N i).Sub ι} {x} :
    x ∈ (pi_submodule_lift_algebraic_endomorphism_submodule S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := mem_column_span_matrix
omit [Fintype ι] in
private theorem exists_componentwise_membership (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (pi_submodule_lift_algebraic_endomorphism_submodule S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => mem_pi_submodule_iff_algebraic_endomorphism_submodule_3.trans ⟨fun h => by simpa using h i,
    fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]
  exact zero_mem _
def piLift_sections (A : (iInf_mem_x N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem piLift_sections_left_inverse (A : (iInf_mem_x N).Sub ι) : pi_submodule_lift_algebraic_endomorphism_submodule (piLift_sections A) = A :=
  Sub.ext fun x => mem_pi_submodule_iff_algebraic_endomorphism_submodule_3.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem pi_submodule_bijective : Function.Bijective (pi_submodule_lift_algebraic_endomorphism_submodule : (∀ i, (N i).Sub ι) → (iInf_mem_x N).Sub ι) :=
  ⟨fun S T h => funext fun i => Sub.ext fun x =>
    (exists_componentwise_membership i x).elim fun _ hy => by rw [← hy S, ← hy T, h],
    fun A => ⟨_, piLift_sections_left_inverse A⟩⟩
theorem pi_submodule_order_iff {S T : ∀ i, (N i).Sub ι} : pi_submodule_lift_algebraic_endomorphism_submodule S ≤ pi_submodule_lift_algebraic_endomorphism_submodule T ↔ S ≤ T :=
  ⟨fun h i => Sub.le_iff_forall_b_le.2 fun x hx =>
    (exists_componentwise_membership i x).elim fun _ hy => (hy T).1 (Sub.le_iff_forall_b_le.1 h ((hy S).2 hx)),
    fun h => Sub.le_iff_forall_b_le.2 fun _ hy => mem_pi_submodule_iff_algebraic_endomorphism_submodule_3.2 fun i => Sub.le_iff_forall_b_le.1 (h i) (mem_pi_submodule_iff_algebraic_endomorphism_submodule_3.1 hy i)⟩
private def pi_submodule_order_iso_interval_module_maps : (∀ i, (N i).Sub ι) ≃o (iInf_mem_x N).Sub ι :=
  ⟨Equiv.ofBijective pi_submodule_lift_algebraic_endomorphism_submodule pi_submodule_bijective, pi_submodule_order_iff⟩
theorem pi_submodule_inf (S T : ∀ i, (N i).Sub ι) : pi_submodule_lift_algebraic_endomorphism_submodule (S ⊓ T) = pi_submodule_lift_algebraic_endomorphism_submodule S ⊓ pi_submodule_lift_algebraic_endomorphism_submodule T :=
  pi_submodule_order_iso_interval_module_maps.map_inf S T
theorem pi_submodule_sup (S T : ∀ i, (N i).Sub ι) : pi_submodule_lift_algebraic_endomorphism_submodule (S ⊔ T) = pi_submodule_lift_algebraic_endomorphism_submodule S ⊔ pi_submodule_lift_algebraic_endomorphism_submodule T :=
  pi_submodule_order_iso_interval_module_maps.map_sup S T
theorem pi_submodule_lift_preserves_top : pi_submodule_lift_algebraic_endomorphism_submodule (⊤ : ∀ i, (N i).Sub ι) = ⊤ := pi_submodule_order_iso_interval_module_maps.map_top
theorem pi_submodule_lift_preserves_bot : pi_submodule_lift_algebraic_endomorphism_submodule (⊥ : ∀ i, (N i).Sub ι) = ⊥ := pi_submodule_order_iso_interval_module_maps.map_bot
theorem pi_submodule_map_matrix_algebraic_endomorphism_submodule_3 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) :
    pi_submodule_lift_algebraic_endomorphism_submodule (fun i => (S i).map t) = (pi_submodule_lift_algebraic_endomorphism_submodule S).map t :=
  Subtype.ext (pi_submodule_map_matrix_algebraic_endomorphism_submodule_2 t fun i => (S i).1).symm
theorem pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    pi_submodule_lift_algebraic_endomorphism_submodule (fun i => (S i).preimage_2 t) = (pi_submodule_lift_algebraic_endomorphism_submodule S).preimage_2 t :=
  Subtype.ext (pi_submodule_comap_matrix_algebraic_endomorphism_submodule_2 t fun i => (S i).1).symm
omit [Fintype ι] in
theorem pi_submodule_left_inverse (S : ∀ i, (N i).Sub ι) : piLift_sections (pi_submodule_lift_algebraic_endomorphism_submodule S) = S :=
  pi_submodule_bijective.1 (piLift_sections_left_inverse _)
def Hom.pi_lift_algebraic_endomorphism_submodule_3 (φ : ∀ i, M.Hom (N i)) : M.Hom (iInf_mem_x N) where
  app ι _ :=
    { toFun A := pi_submodule_lift_algebraic_endomorphism_submodule fun i => (φ i).app ι A
      map_sup' A B := (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun _ => map_sup _ A B)).trans (pi_submodule_sup _ _)
      map_inf' A B := (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun _ => map_inf _ A B)).trans (pi_submodule_inf _ _)
      map_top' := (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun _ => map_top _)).trans pi_submodule_lift_preserves_top
      map_bot' := (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun _ => map_bot _)).trans pi_submodule_lift_preserves_bot }
  graded_component_homomorphism_compat t A := (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun i => (φ i).graded_component_homomorphism_compat t A)).trans (pi_submodule_map_matrix_algebraic_endomorphism_submodule_3 t _)
  reindex_t_app t A := (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun i => (φ i).reindex_t_app t A)).trans (pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3 t _)
theorem Hom.pi_lift_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) :
    (Hom.pi_lift_algebraic_endomorphism_submodule_3 φ).app ι A = pi_submodule_lift_algebraic_endomorphism_submodule fun i => (φ i).app ι A := rfl
omit [Fintype ι] in
private theorem graded_component_injective {A : (iInf_mem_x N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : pi_submodule_lift_algebraic_endomorphism_submodule S = A) :
    piLift_sections A = S := h ▸ pi_submodule_left_inverse S
private def bounded_lattice_hom_eval_component (i : I) (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((iInf_mem_x N).Sub ι) ((N i).Sub ι) where
  toFun A := piLift_sections A i
  map_sup' A B := congrFun (graded_component_injective (S := piLift_sections A ⊔ piLift_sections B)
    (by rw [pi_submodule_sup, piLift_sections_left_inverse, piLift_sections_left_inverse])) i
  map_inf' A B := congrFun (graded_component_injective (S := piLift_sections A ⊓ piLift_sections B)
    (by rw [pi_submodule_inf, piLift_sections_left_inverse, piLift_sections_left_inverse])) i
  map_top' := congrFun (graded_component_injective (S := ⊤) pi_submodule_lift_preserves_top) i
  map_bot' := congrFun (graded_component_injective (S := ⊥) pi_submodule_lift_preserves_bot) i
theorem exists_product_hom_component_eval (i : I) :
    ∃ φ : (iInf_mem_x N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (pi_submodule_lift_algebraic_endomorphism_submodule S) = S i :=
  ⟨⟨fun ι _ => bounded_lattice_hom_eval_component i ι,
    fun t A => congrFun (graded_component_injective (S := fun i => (piLift_sections A i).map t)
      (by rw [pi_submodule_map_matrix_algebraic_endomorphism_submodule_3, piLift_sections_left_inverse])) i,
    fun t B => congrFun (graded_component_injective (S := fun i => (piLift_sections B i).preimage_2 t)
      (by rw [pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3, piLift_sections_left_inverse])) i⟩, fun _ _ S => congrFun (pi_submodule_left_inverse S) i⟩
end section_scope_2
section degree_bound_structure
variable {A B : M.Sub κ} {hBA : B ≤ A}
def submoduleEmbedding (S : (quotient_submodule A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨lift_submodule_algebraic_endomorphism_submodule A B S.1, S.2⟩
theorem subobject_map_order_iff {S T : (quotient_submodule A B hBA).Sub ι} : submoduleEmbedding S ≤ submoduleEmbedding T ↔ S ≤ T :=
  Sub.le_iff_forall_b_le.trans ((quotient_lift_le_iff A B).trans Sub.le_iff_forall_b_le.symm)
theorem submoduleEmbedding_inf (S T : (quotient_submodule A B hBA).Sub ι) : submoduleEmbedding (S ⊓ T) = submoduleEmbedding S ⊓ submoduleEmbedding T :=
  Subtype.ext (quotient_lift_inf A B S.1 T.1)
theorem submoduleEmbedding_sup (S T : (quotient_submodule A B hBA).Sub ι) : submoduleEmbedding (S ⊔ T) = submoduleEmbedding S ⊔ submoduleEmbedding T :=
  Subtype.ext (quotient_lift_sup A B S.1 T.1)
theorem submoduleEmbedding_top : submoduleEmbedding (⊤ : (quotient_submodule A B hBA).Sub ι) = A.diagonal_product ι := Subtype.ext (quotient_lift_top A B)
theorem submoduleEmbedding_bot : submoduleEmbedding (⊥ : (quotient_submodule A B hBA).Sub ι) = B.diagonal_product ι := Subtype.ext (quotient_lift_bot A B hBA)
open Classical in
theorem subobject_map_matrix_transform {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (quotient_submodule A B hBA).Sub ι) :
    submoduleEmbedding (S.map t) =
      (submoduleEmbedding S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.diagonal_product ι' :=
  Subtype.ext ((quotient_lift_map_matrix A B t S.1).trans (congrArg (_ ⊔ ·) (quotient_lift_bot A B hBA)))
open Classical in
theorem subobject_comap_matrix_transform {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (quotient_submodule A B hBA).Sub ι') :
    submoduleEmbedding (S.preimage_2 t) =
      (submoduleEmbedding S).preimage_2 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.diagonal_product ι :=
  Subtype.ext ((comap_quotient_comap_identity A B t S.1).trans (congrArg (_ ⊓ ·) (quotient_lift_top A B)))
theorem exists_subobject_preimage (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (quotient_submodule A B hBA).Sub ι, submoduleEmbedding S = X ⊓ A.diagonal_product ι ⊔ B.diagonal_product ι := by
  obtain ⟨S, hS⟩ := exists_preimage_meets_top A B X.1
  rw [quotient_lift_top A B, quotient_lift_bot A B hBA] at hS
  exact ⟨⟨S, show lift_submodule_algebraic_endomorphism_submodule A B S ∈ M.D (ι × κ) by rw [hS]; exact (X ⊓ A.diagonal_product ι ⊔ B.diagonal_product ι).2⟩,
    Subtype.ext hS⟩
def preimage_sub_x (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (quotient_submodule A B hBA).Sub ι := (exists_subobject_preimage hBA X).choose
theorem preimage_sub_spec (X : M.Sub (ι × κ)) : submoduleEmbedding (preimage_sub_x hBA X) = X ⊓ A.diagonal_product ι ⊔ B.diagonal_product ι :=
  (exists_subobject_preimage hBA X).choose_spec
private theorem subobject_map_injective : Function.Injective (submoduleEmbedding : (quotient_submodule A B hBA).Sub ι → _) :=
  fun _ _ h => le_antisymm (subobject_map_order_iff.1 h.le) (subobject_map_order_iff.1 h.ge)
theorem subobject_map_monotone {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : preimage_sub_x hBA X ≤ preimage_sub_x hBA Y :=
  subobject_map_order_iff.1 (by simpa only [preimage_sub_spec] using sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.hom_app_span_mul {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.diagonal_product ι) = (φ.app κ A).diagonal_product ι := by
  simp only [Sub.diagonal_product, Hom.reindex_t_app, Hom.hom_map_sSup]
private theorem subobject_map_roundtrip {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (quotient_submodule A B hBA).Sub ι) :
    submoduleEmbedding (preimage_sub_x h' (φ.app _ (submoduleEmbedding S))) = φ.app _ (submoduleEmbedding S) := by
  subst hA hB
  rw [preimage_sub_spec, ← Hom.hom_app_span_mul, ← Hom.hom_app_span_mul, ← submoduleEmbedding_top (hBA := hBA),
    ← submoduleEmbedding_bot (hBA := hBA), inf_eq_left.2 (φ.mono (subobject_map_order_iff.2 le_top)),
    sup_eq_left.2 (φ.mono (subobject_map_order_iff.2 bot_le))]
private def induced_bounded_lattice_hom {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (ι : Type) [Fintype ι] :
    BoundedLatticeHom ((quotient_submodule A B hBA).Sub ι) ((quotient_submodule A' B' h').Sub ι) where
  toFun S := preimage_sub_x h' (φ.app _ (submoduleEmbedding S))
  map_sup' S T := subobject_map_injective (by simp only [↓subobject_map_roundtrip φ hA hB h', submoduleEmbedding_sup,
    Hom.hom_map_sup_hom_submodule_lattice_action_3])
  map_inf' S T := subobject_map_injective (by simp only [↓subobject_map_roundtrip φ hA hB h', submoduleEmbedding_inf,
    Hom.hom_map_inf_hom_submodule_lattice_action_3])
  map_top' := subobject_map_injective (by simp only [↓subobject_map_roundtrip φ hA hB h', submoduleEmbedding_top,
    Hom.hom_app_span_mul, hA])
  map_bot' := subobject_map_injective (by simp only [↓subobject_map_roundtrip φ hA hB h', submoduleEmbedding_bot,
    Hom.hom_app_span_mul, hB])
private theorem induced_hom_subobject_map_eq {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') (S : (quotient_submodule A B hBA).Sub ι) :
    submoduleEmbedding (induced_bounded_lattice_hom φ hA hB h' ι S) = φ.app _ (submoduleEmbedding S) := subobject_map_roundtrip φ hA hB h' S
private def induced_product_hom {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.Hom N) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : (quotient_submodule A B hBA).Hom (quotient_submodule A' B' h') where
  app ι _ := induced_bounded_lattice_hom φ hA hB h' ι
  graded_component_homomorphism_compat t S := subobject_map_injective (by
    simp only [induced_hom_subobject_map_eq, subobject_map_matrix_transform, Hom.hom_map_sup_hom_submodule_lattice_action_3, Hom.graded_component_homomorphism_compat, Hom.hom_app_span_mul, hB])
  reindex_t_app t S := subobject_map_injective (by
    simp only [induced_hom_subobject_map_eq, subobject_comap_matrix_transform, Hom.hom_map_inf_hom_submodule_lattice_action_3, Hom.reindex_t_app, Hom.hom_app_span_mul, hA])
theorem Hom.exists_induced_product_hom {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ}
    (hA : φ.app κ A = A') (hB : φ.app κ B = B') (h' : B' ≤ A') :
    ∃ ψ : (quotient_submodule A B hBA).Hom (quotient_submodule A' B' h'),
      ∀ ι [Fintype ι] S, submoduleEmbedding (ψ.app ι S) = φ.app _ (submoduleEmbedding S) :=
  ⟨induced_product_hom φ hA hB h', fun _ _ S => subobject_map_roundtrip φ hA hB h' S⟩
theorem group_action_on_matroid.exists_induced_product_hom {G : Type} [Group G] (a : group_action_on_matroid G M) (hBA : B ≤ A)
    (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : group_action_on_matroid G (quotient_submodule A B hBA),
      ∀ g ι [Fintype ι] S, submoduleEmbedding ((b.hom g).app ι S) = (a.hom g).app _ (submoduleEmbedding S) :=
  ⟨⟨fun g => induced_product_hom (a.hom g) (hA g) (hB g) hBA,
    fun ι _ S => subobject_map_injective ((subobject_map_roundtrip _ (hA 1) (hB 1) hBA S).trans (by rw [a.one])),
    fun g h ι _ S => subobject_map_injective (by simp only [induced_product_hom, induced_hom_subobject_map_eq, a.mul])⟩,
    fun g _ _ S => subobject_map_roundtrip (a.hom g) (hA g) (hB g) hBA S⟩
end degree_bound_structure
theorem Hom.exists_product_hom_from_family {I : Type} {N N' : I → matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (iInf_mem_x N).Hom (iInf_mem_x N'),
      ∀ ι [Fintype ι] S, Φ.app ι (pi_submodule_lift_algebraic_endomorphism_submodule S) = pi_submodule_lift_algebraic_endomorphism_submodule fun i => (φ i).app ι (S i) := by
  choose p hp using fun i => exists_product_hom_component_eval (N := N) i
  exact ⟨Hom.pi_lift_algebraic_endomorphism_submodule_3 fun i => (φ i).comp (p i), fun ι _ S => by
    simp only [Hom.pi_lift_app, Hom.hom_comp_app_hom_submodule_lattice_action_3, hp]⟩
end matroid_structure_entropy_decomposition_determinant_4

end entropy_decomposition_determinant
