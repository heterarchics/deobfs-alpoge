module

public import Proofs.submodule_lattice_ops
import Proofs.submodule_comap_map

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem product_module_bot_mem {I : Type} (M : I → matroid_structure_entropy_decomposition_determinant_2.{u} R) : submodule_family_closed R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (submodule_constructions.eval_index_apply t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((submodule_constructions.eval_index_apply t (fun k i => y i k) i).trans (e i)) k⟩
  mem_comap_of_mem_valuation_subring := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).reindex_T t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [submodule_constructions.eval_index_apply, Sub.mem_sub_comap]
def Sub_prod {I : Type} (M : I → matroid_structure_entropy_decomposition_determinant_2.{u} R) : matroid_structure_entropy_decomposition_determinant_2.{u} R := of_fintype_sum (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (product_module_bot_mem M)
def lift_submodule_carrier (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem lift_submodule_add_mem (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ lift_submodule_carrier A B S) (hy : y ∈ lift_submodule_carrier A B S) : x + y ∈ lift_submodule_carrier A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem lift_submodule_zero_mem (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ lift_submodule_carrier A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem lift_submodule_smul_mem (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ lift_submodule_carrier A B S) : c • x ∈ lift_submodule_carrier A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def lift_submodule_algebraic_endomorphism_submodule (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := lift_submodule_carrier A B S
  add_mem' := lift_submodule_add_mem A B S
  zero_mem' := lift_submodule_zero_mem A B S
  smul_mem' := lift_submodule_smul_mem A B S
section section_name_32
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem lift_submodule_eq_map (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B S = submodule_constructions.gen_set_at_j (submodule_constructions.curry_indexed A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem lifted_map_surjective (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  submodule_constructions.comp_left_surjective (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem lift_submodule_le_iff {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    lift_submodule_algebraic_endomorphism_submodule A B S ≤ lift_submodule_algebraic_endomorphism_submodule A B T ↔ S ≤ T := by
  rw [lift_submodule_eq_map, lift_submodule_eq_map, submodule_constructions.lift_sub_le_iff (submodule_constructions.curry_indexed_injective _) (lifted_map_surjective A B ι)]
omit [Fintype κ] in
private theorem lift_submodule_inf (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B (S ⊓ T) = lift_submodule_algebraic_endomorphism_submodule A B S ⊓ lift_submodule_algebraic_endomorphism_submodule A B T := by
  rw [lift_submodule_eq_map, lift_submodule_eq_map, lift_submodule_eq_map, submodule_constructions.lift_sub_inf (submodule_constructions.curry_indexed_injective _)]
omit [Fintype κ] in
private theorem lift_submodule_sup (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B (S ⊔ T) = lift_submodule_algebraic_endomorphism_submodule A B S ⊔ lift_submodule_algebraic_endomorphism_submodule A B T := by
  simp only [lift_submodule_eq_map, submodule_constructions.lift_sub_sup (lifted_map_surjective A B ι)]
omit [Fintype κ] in
private theorem lift_top_characterization {x : ι × κ → M.W} : x ∈ lift_submodule_algebraic_endomorphism_submodule A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem mem_quotient_map_bot_iff (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ lift_submodule_algebraic_endomorphism_submodule A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem mem_kernel_matrix_iff [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.Sub_prod fun _ : ι => A).reindex_T (if_then_pick R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.sub_comap_of_linearMap_mem.trans Sub.mem_sub_iSup
private theorem lift_top_eq_pi_map_full [Fintype ι] :
    lift_submodule_algebraic_endomorphism_submodule A B (ι := ι) ⊤ = ((Sub.Sub_prod fun _ : ι => A).reindex_T (if_then_pick R Prod.swap)).1 :=
  Submodule.ext fun _ => (lift_top_characterization A B).trans (mem_kernel_matrix_iff A).symm
private theorem bottom_image_eq_pi_B_kronecker [Fintype ι] (hBA : B ≤ A) :
    lift_submodule_algebraic_endomorphism_submodule A B (ι := ι) ⊥ = ((Sub.Sub_prod fun _ : ι => B).reindex_T (if_then_pick R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_quotient_map_bot_iff A B hBA).trans (mem_kernel_matrix_iff B).symm
open Classical in
private theorem map_image_under_matrix_transform [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B (S.map (base_tag_true _ t)) =
      (lift_submodule_algebraic_endomorphism_submodule A B S).map (base_tag_true M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ lift_submodule_algebraic_endomorphism_submodule A B ⊥ := by
  simp only [lift_submodule_eq_map]
  exact submodule_constructions.closure_map_matrix (lifted_map_surjective A B ι) (submodule_constructions.comp_left_matrix_commute _ t) (submodule_constructions.curry_matrix_kronecker_commute _ t) S
open Classical in
private theorem comap_image_under_matrix_transform [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    lift_submodule_algebraic_endomorphism_submodule A B (S.comap (base_tag_true _ t)) =
      (lift_submodule_algebraic_endomorphism_submodule A B S).comap (base_tag_true M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ lift_submodule_algebraic_endomorphism_submodule A B ⊤ := by
  simp only [lift_submodule_eq_map]
  exact submodule_constructions.closure_comap_matrix (submodule_constructions.curry_indexed_injective _) (submodule_constructions.comp_left_matrix_commute _ t) (submodule_constructions.curry_matrix_kronecker_commute _ t) S
omit [Fintype κ] in
private theorem surjectivity_of_onto_decomposition (X : Submodule R (ι × κ → M.W)) :
    ∃ S, lift_submodule_algebraic_endomorphism_submodule A B S = X ⊓ lift_submodule_algebraic_endomorphism_submodule A B ⊤ ⊔ lift_submodule_algebraic_endomorphism_submodule A B ⊥ := by
  simp only [lift_submodule_eq_map]
  exact ⟨_, submodule_constructions.comap_map_comap_decomposition X⟩
end section_name_32
theorem family_is_diagonal (A B : M.Sub κ) (hBA : B ≤ A) : submodule_family_closed R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | lift_submodule_algebraic_endomorphism_submodule A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], lift_submodule_algebraic_endomorphism_submodule A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [lift_top_eq_pi_map_full]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], lift_submodule_algebraic_endomorphism_submodule A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [bottom_image_eq_pi_B_kronecker A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact lift_submodule_inf A B _ _ ▸ M.inf_mem hS hT
  · exact lift_submodule_sup A B _ _ ▸ M.sup_mem hS hT
  · exact map_image_under_matrix_transform A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact comap_image_under_matrix_transform A B t _ ▸ M.inf_mem (M.mem_comap_of_mem_valuation_subring _ hS) (top _)
def product_matroid (A B : M.Sub κ) (hBA : B ≤ A) : matroid_structure_entropy_decomposition_determinant_2.{u} R :=
  of_fintype_sum (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | lift_submodule_algebraic_endomorphism_submodule A B S ∈ M.D (ι × κ)}) (family_is_diagonal A B hBA)
def pi_submodule_lift_algebraic_endomorphism_submodule {I : Type} {M : I → matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (Sub_prod M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section section_scope_6
variable {I : Type} {N : I → matroid_structure_entropy_decomposition_determinant_2.{u} R}
omit [Fintype ι] in
theorem pi_submodule_lift_membership_algebraic_endomorphism_submodule {S : ∀ i, (N i).Sub ι} {x} : x ∈ (pi_submodule_lift_algebraic_endomorphism_submodule S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem pi_submodule_lift_slice_extraction (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (pi_submodule_lift_algebraic_endomorphism_submodule S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => pi_submodule_lift_membership_algebraic_endomorphism_submodule.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem pi_submodule_lift_bijective : Function.Bijective (pi_submodule_lift_algebraic_endomorphism_submodule : (∀ i, (N i).Sub ι) → (Sub_prod N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => pi_submodule_lift_membership_algebraic_endomorphism_submodule.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := pi_submodule_lift_slice_extraction i x
  rw [← hy, ← hy, e]
theorem pi_submodule_lift_order_preserving_iff {S T : ∀ i, (N i).Sub ι} : pi_submodule_lift_algebraic_endomorphism_submodule S ≤ pi_submodule_lift_algebraic_endomorphism_submodule T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => pi_submodule_lift_membership_algebraic_endomorphism_submodule.2 fun i => h i (pi_submodule_lift_membership_algebraic_endomorphism_submodule.1 hx i)⟩
  obtain ⟨y, hy⟩ := pi_submodule_lift_slice_extraction i x
  exact (hy T).1 (h ((hy S).2 hx))
private def pi_sub_equiv_order_iso : (∀ i, (N i).Sub ι) ≃o (Sub_prod N).Sub ι := ⟨Equiv.ofBijective pi_submodule_lift_algebraic_endomorphism_submodule pi_submodule_lift_bijective, pi_submodule_lift_order_preserving_iff⟩
theorem pi_submodule_lift_preserves_meet (S T : ∀ i, (N i).Sub ι) : pi_submodule_lift_algebraic_endomorphism_submodule (S ⊓ T) = pi_submodule_lift_algebraic_endomorphism_submodule S ⊓ pi_submodule_lift_algebraic_endomorphism_submodule T := pi_sub_equiv_order_iso.map_inf S T
theorem pi_submodule_lift_preserves_join (S T : ∀ i, (N i).Sub ι) : pi_submodule_lift_algebraic_endomorphism_submodule (S ⊔ T) = pi_submodule_lift_algebraic_endomorphism_submodule S ⊔ pi_submodule_lift_algebraic_endomorphism_submodule T := pi_sub_equiv_order_iso.map_sup S T
theorem pi_submodule_lift_preserves_top : pi_submodule_lift_algebraic_endomorphism_submodule (⊤ : ∀ i, (N i).Sub ι) = ⊤ := pi_sub_equiv_order_iso.map_top
theorem pi_submodule_lift_preserves_bot : pi_submodule_lift_algebraic_endomorphism_submodule (⊥ : ∀ i, (N i).Sub ι) = ⊥ := pi_sub_equiv_order_iso.map_bot
theorem piLift_map_commute (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : pi_submodule_lift_algebraic_endomorphism_submodule (fun i => (S i).map t) = (pi_submodule_lift_algebraic_endomorphism_submodule S).map t := by
  refine Sub.ext fun x => pi_submodule_lift_membership_algebraic_endomorphism_submodule.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, pi_submodule_lift_membership_algebraic_endomorphism_submodule.2 hy,
      funext fun k => funext fun i => congrFun ((submodule_constructions.eval_index_apply t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, pi_submodule_lift_membership_algebraic_endomorphism_submodule.1 hy i, (submodule_constructions.eval_index_apply t y i).symm⟩
theorem piLift_vmap_commute (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    pi_submodule_lift_algebraic_endomorphism_submodule (fun i => (S i).reindex_T t) = (pi_submodule_lift_algebraic_endomorphism_submodule S).reindex_T t :=
  Sub.ext fun x => pi_submodule_lift_membership_algebraic_endomorphism_submodule.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (submodule_constructions.eval_index_apply t x i).symm)).trans (Sub.mem_sub_comap.trans pi_submodule_lift_membership_algebraic_endomorphism_submodule).symm
def piLift_sections (A : (Sub_prod N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem piLift_sections_left_inverse (A : (Sub_prod N).Sub ι) : pi_submodule_lift_algebraic_endomorphism_submodule (piLift_sections A) = A :=
  Sub.ext fun x => pi_submodule_lift_membership_algebraic_endomorphism_submodule.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem piLift_sections_right_inverse (S : ∀ i, (N i).Sub ι) : piLift_sections (pi_submodule_lift_algebraic_endomorphism_submodule S) = S := pi_submodule_lift_bijective.1 (piLift_sections_left_inverse _)
def Hom.piLift (φ : ∀ i, M.Hom (N i)) : M.Hom (Sub_prod N) where
  app ι _ :=
    { toFun A := pi_submodule_lift_algebraic_endomorphism_submodule fun i => (φ i).app ι A
      map_sup' A B := by rw [← pi_submodule_lift_preserves_join]; congr; funext i; exact (φ i).hom_map_sup_hom_submodule_lattice_action_2 A B
      map_inf' A B := by rw [← pi_submodule_lift_preserves_meet]; congr; funext i; exact (φ i).hom_map_inf_hom_submodule_lattice_action_2 A B
      map_top' := by rw [← pi_submodule_lift_preserves_top]; congr; funext i; exact (φ i).hom_map_top_hom_submodule_lattice_action_2
      map_bot' := by rw [← pi_submodule_lift_preserves_bot]; congr; funext i; exact (φ i).hom_map_bot_hom_submodule_lattice_action_2 }
  graded_component_homomorphism_compat t A := (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun i => (φ i).graded_component_homomorphism_compat t A)).trans (piLift_map_commute t _)
  reindex_t_app t A := (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun i => (φ i).reindex_t_app t A)).trans (piLift_vmap_commute t _)
theorem Hom.piLift_app (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.piLift φ).app ι A = pi_submodule_lift_algebraic_endomorphism_submodule fun i => (φ i).app ι A := rfl
theorem piLift_proj (i : I) : ∃ φ : (Sub_prod N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (pi_submodule_lift_algebraic_endomorphism_submodule S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => piLift_sections A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (piLift_sections_right_inverse S) i⟩
  · rw [← piLift_sections_left_inverse A, ← piLift_sections_left_inverse B, ← pi_submodule_lift_preserves_join]
    simp only [piLift_sections_right_inverse, Pi.sup_apply]
  · rw [← piLift_sections_left_inverse A, ← piLift_sections_left_inverse B, ← pi_submodule_lift_preserves_meet]
    simp only [piLift_sections_right_inverse, Pi.inf_apply]
  · rw [← pi_submodule_lift_preserves_top]
    exact congrFun (piLift_sections_right_inverse _) i
  · rw [← pi_submodule_lift_preserves_bot]
    exact congrFun (piLift_sections_right_inverse _) i
  · change piLift_sections (A.map t) i = (piLift_sections A i).map t
    rw [← piLift_sections_left_inverse A, ← piLift_map_commute, piLift_sections_right_inverse, piLift_sections_right_inverse]
  · change piLift_sections (A.reindex_T t) i = (piLift_sections A i).reindex_T t
    rw [← piLift_sections_left_inverse A, ← piLift_vmap_commute, piLift_sections_right_inverse, piLift_sections_right_inverse]
end section_scope_6
section degree_bound_structure
variable {A B : M.Sub κ} {hBA : B ≤ A}
def submoduleEmbedding (S : (product_matroid A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨lift_submodule_algebraic_endomorphism_submodule A B S.1, S.2⟩
def Sub.row_at_label (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.Sub_prod fun _ : ι => A).reindex_T (if_then_pick R Prod.swap)
theorem Sub.mem_kernel_matrix_iff {A : M.Sub κ} {x} : x ∈ (A.row_at_label ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.sub_comap_of_linearMap_mem.trans Sub.mem_sub_iSup
theorem submoduleEmbedding_le_iff {S T : (product_matroid A B hBA).Sub ι} : submoduleEmbedding S ≤ submoduleEmbedding T ↔ S ≤ T := lift_submodule_le_iff A B
theorem submoduleEmbedding_inf (S T : (product_matroid A B hBA).Sub ι) : submoduleEmbedding (S ⊓ T) = submoduleEmbedding S ⊓ submoduleEmbedding T :=
  Subtype.ext (lift_submodule_inf A B S.1 T.1)
theorem submoduleEmbedding_sup (S T : (product_matroid A B hBA).Sub ι) : submoduleEmbedding (S ⊔ T) = submoduleEmbedding S ⊔ submoduleEmbedding T :=
  Subtype.ext (lift_submodule_sup A B S.1 T.1)
theorem submoduleEmbedding_top : submoduleEmbedding (⊤ : (product_matroid A B hBA).Sub ι) = A.row_at_label ι := Subtype.ext (lift_top_eq_pi_map_full A B)
theorem submoduleEmbedding_bot : submoduleEmbedding (⊥ : (product_matroid A B hBA).Sub ι) = B.row_at_label ι := Subtype.ext (bottom_image_eq_pi_B_kronecker A B hBA)
open Classical in
theorem matrix_map_sub_join {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (product_matroid A B hBA).Sub ι) :
    submoduleEmbedding (S.map t) = (submoduleEmbedding S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.row_at_label ι' :=
  Subtype.ext ((map_image_under_matrix_transform A B t S.1).trans (congrArg _ (bottom_image_eq_pi_B_kronecker A B hBA)))
open Classical in
theorem matrix_map_sub_meet {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (product_matroid A B hBA).Sub ι') :
    submoduleEmbedding (S.reindex_T t) = (submoduleEmbedding S).reindex_T (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.row_at_label ι :=
  Subtype.ext ((comap_image_under_matrix_transform A B t S.1).trans (congrArg _ (lift_top_eq_pi_map_full A B)))
theorem exists_preimage_sub (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (product_matroid A B hBA).Sub ι, submoduleEmbedding S = X ⊓ A.row_at_label ι ⊔ B.row_at_label ι := by
  obtain ⟨S, hS⟩ := surjectivity_of_onto_decomposition A B X.1
  rw [lift_top_eq_pi_map_full, bottom_image_eq_pi_B_kronecker A B hBA] at hS
  have mem : lift_submodule_algebraic_endomorphism_submodule A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.row_at_label ι ⊔ B.row_at_label ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def preimage_sub_x (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (product_matroid A B hBA).Sub ι := (exists_preimage_sub hBA X).choose
theorem preimage_sub_spec (X : M.Sub (ι × κ)) : submoduleEmbedding (preimage_sub_x hBA X) = X ⊓ A.row_at_label ι ⊔ B.row_at_label ι :=
  (exists_preimage_sub hBA X).choose_spec
private theorem injective_algebraic_endomorphism_submodule : Function.Injective (submoduleEmbedding : (product_matroid A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (submoduleEmbedding_le_iff.1 e.le) (submoduleEmbedding_le_iff.1 e.ge)
private theorem proj_interval_inv {X : M.Sub (ι × κ)} (hB : B.row_at_label ι ≤ X) (hA : X ≤ A.row_at_label ι) :
    submoduleEmbedding (preimage_sub_x hBA X) = X := by rw [preimage_sub_spec, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem image_above_B (S : (product_matroid A B hBA).Sub ι) : B.row_at_label ι ≤ submoduleEmbedding S :=
  submoduleEmbedding_bot.ge.trans (submoduleEmbedding_le_iff.2 bot_le)
private theorem image_below_A (S : (product_matroid A B hBA).Sub ι) : submoduleEmbedding S ≤ A.row_at_label ι :=
  (submoduleEmbedding_le_iff.2 le_top).trans submoduleEmbedding_top.le
theorem preimage_sub_monotone {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : preimage_sub_x hBA X ≤ preimage_sub_x hBA Y :=
  submoduleEmbedding_le_iff.1 (by rw [preimage_sub_spec, preimage_sub_spec]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.commute_diagonal_x {N : matroid_structure_entropy_decomposition_determinant_2.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.row_at_label ι) = (φ.app κ A).row_at_label ι := by rw [Sub.row_at_label, φ.reindex_t_app, φ.hom_commutes_with_sInf, Sub.row_at_label]
theorem Hom.lift_2 {N : matroid_structure_entropy_decomposition_determinant_2.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (product_matroid A B hBA).Hom (product_matroid A' B' h'),
      ∀ ι [Fintype ι] S, submoduleEmbedding (ψ.app ι S) = φ.app _ (submoduleEmbedding S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (product_matroid A B hBA).Sub ι), ∃ T : (product_matroid _ _ h').Sub ι, submoduleEmbedding T = φ.app _ (submoduleEmbedding S) :=
    fun ι _ S => ⟨_, proj_interval_inv ((φ.commute_diagonal_x B).ge.trans (φ.mono (image_above_B S)))
      ((φ.mono (image_below_A S)).trans (φ.commute_diagonal_x A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => injective_algebraic_endomorphism_submodule ?_⟩,
    fun S T => injective_algebraic_endomorphism_submodule ?_⟩, injective_algebraic_endomorphism_submodule ?_, injective_algebraic_endomorphism_submodule ?_⟩,
    fun t S => injective_algebraic_endomorphism_submodule ?_, fun t S => injective_algebraic_endomorphism_submodule ?_⟩, lift⟩
  · simp only [lift, submoduleEmbedding_sup, hom_map_sup_hom_submodule_lattice_action_2]
  · simp only [lift, submoduleEmbedding_inf, hom_map_inf_hom_submodule_lattice_action_2]
  · simp only [lift, submoduleEmbedding_top, commute_diagonal_x]
  · simp only [lift, submoduleEmbedding_bot, commute_diagonal_x]
  · refine (lift _ _).trans ?_
    rw [matrix_map_sub_join, matrix_map_sub_join, hom_map_sup_hom_submodule_lattice_action_2, φ.graded_component_homomorphism_compat, commute_diagonal_x]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [matrix_map_sub_meet, matrix_map_sub_meet, hom_map_inf_hom_submodule_lattice_action_2, φ.reindex_t_app, commute_diagonal_x]
    exact congrArg (fun X => Sub.reindex_T _ X ⊓ _) (lift _ S).symm
theorem group_action_on_matroid.lift_2 {G : Type} [Group G] (a : group_action_on_matroid G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : group_action_on_matroid G (product_matroid A B hBA),
      ∀ g ι [Fintype ι] S, submoduleEmbedding ((b.hom g).app ι S) = (a.hom g).app _ (submoduleEmbedding S) := by
  choose ψ hψ using fun g => (a.hom g).lift_2 hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => injective_algebraic_endomorphism_submodule ?_, fun g h ι _ S => injective_algebraic_endomorphism_submodule ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end degree_bound_structure
theorem Hom.pi_lift_algebraic_endomorphism_submodule_2 {I : Type} {N N' : I → matroid_structure_entropy_decomposition_determinant_2.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (Sub_prod N).Hom (Sub_prod N'), ∀ ι [Fintype ι] S, Φ.app ι (pi_submodule_lift_algebraic_endomorphism_submodule S) = pi_submodule_lift_algebraic_endomorphism_submodule fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => piLift_proj (N := N) i
  exact ⟨Hom.piLift fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.piLift_app, Hom.hom_comp_app_hom_submodule_lattice_action_2, hπ]⟩
end matroid_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
