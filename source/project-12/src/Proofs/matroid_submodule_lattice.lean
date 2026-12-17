module

public import Proofs.matrix_linear_map

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure matroid_structure_entropy_decomposition_determinant_2 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [lie_module_add_comm_group : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (base_tag_true W t) ∈ D κ
  mem_comap_of_mem_valuation_subring : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (base_tag_true W t) ∈ D ι
attribute [instance] matroid_structure_entropy_decomposition_determinant_2.lie_module_add_comm_group matroid_structure_entropy_decomposition_determinant_2.mod

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] (M : matroid_structure_entropy_decomposition_determinant_2.{u} R)
theorem top_mem_D (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.mem_comap_of_mem_valuation_subring (ι := ι) (κ := ι) 0 (M.bot_mem ι)
  convert h using 1
  ext x; simp [base_tag_true, funext_iff]
theorem sum_mem_D {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    Sub_sum A B ∈ M.D (ι ⊕ κ) := by
  simpa [Sub_sum] using M.inf_mem (M.mem_comap_of_mem_valuation_subring (pick_element R Sum.inl) hA) (M.mem_comap_of_mem_valuation_subring (pick_element R Sum.inr) hB)
theorem iInf_mem_D {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)} (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.top_mem_D ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.top_mem_D ι⟩
  le_top _ := (le_top : _ ≤ (⊤ : Submodule R (ι → M.W)))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := (bot_le : (⊥ : Submodule R (ι → M.W)) ≤ _)
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (base_tag_true M.W t), M.map_mem t A.2⟩
def Sub.reindex_T (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (base_tag_true M.W t), M.mem_comap_of_mem_valuation_subring t B.2⟩
def Sub.Sub_sum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) := ⟨entropy_decomposition_determinant.Sub_sum A.1 B.1, M.sum_mem_D A.2 B.2⟩
theorem pi_feasible_set {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.iInf_mem_D fun j => by simpa using M.mem_comap_of_mem_valuation_subring (pick_element R fun i => (i, j)) (A j).2
def Sub.Sub_prod {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), pi_feasible_set A⟩
theorem graded_algebra_pow (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.iInf_mem_D fun i => by
    have h := M.mem_comap_of_mem_valuation_subring (pick_element R fun _ : Unit => i) U.2
    rw [reindex_map_eq_funLeft] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), graded_algebra_pow ι U⟩
def Sub.Sub_scaled (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (N : matroid_structure_entropy_decomposition_determinant_2.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  graded_component_homomorphism_compat : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  reindex_t_app : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B.reindex_T t) = (app κ B).reindex_T t
structure sub_module_monotone_structure (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι}, le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.reindex_T t) (B.reindex_T t)
end matroid_structure_entropy_decomposition_determinant_2
namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}
inductive sub_module_closure_inductive (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → sub_module_closure_inductive 𝒰 Unit U
  | bot (ι) [Fintype ι] : sub_module_closure_inductive 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : sub_module_closure_inductive 𝒰 ι A → sub_module_closure_inductive 𝒰 ι B → sub_module_closure_inductive 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : sub_module_closure_inductive 𝒰 ι A → sub_module_closure_inductive 𝒰 ι B → sub_module_closure_inductive 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : sub_module_closure_inductive 𝒰 ι A → sub_module_closure_inductive 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : sub_module_closure_inductive 𝒰 κ B → sub_module_closure_inductive 𝒰 ι (B.reindex_T t)
end matroid_structure_entropy_decomposition_determinant_2
structure matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid {R : Type} [CommRing R] (G : Type) [Group G] (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure submodule_family_closed (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (base_tag_true W t) ∈ D κ
  mem_comap_of_mem_valuation_subring : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (base_tag_true W t) ∈ D ι
@[reducible] def matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : submodule_family_closed R W D) : matroid_structure_entropy_decomposition_determinant_2.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  mem_comap_of_mem_valuation_subring := h.mem_comap_of_mem_valuation_subring

end entropy_decomposition_determinant
