module

public import Proofs.matrix_linear_map_algebra

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure matroid_structure_entropy_decomposition_determinant_4 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [lie_module_add_comm_group : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (multiplicative_action_instance W t) ∈ D κ
  mem_comap_of_mem_valuation_subring : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (multiplicative_action_instance W t) ∈ D ι
attribute [instance] matroid_structure_entropy_decomposition_determinant_4.lie_module_add_comm_group matroid_structure_entropy_decomposition_determinant_4.mod

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] (M : matroid_structure_entropy_decomposition_determinant_4.{u} R)
theorem W_E_in_cone (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.mem_comap_of_mem_valuation_subring (0 : Matrix ι ι R) (M.bot_mem ι)
  rwa [matrix_to_linear_map_zero, Submodule.comap_zero] at h
theorem direct_sum_in_D {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    sum_submodule A B ∈ M.D (ι ⊕ κ) := by
  have h₁ := M.mem_comap_of_mem_valuation_subring (ite_choice R (Sum.inl : ι → ι ⊕ κ)) hA
  have h₂ := M.mem_comap_of_mem_valuation_subring (ite_choice R (Sum.inr : κ → ι ⊕ κ)) hB
  rw [diagonal_matrix_eq_funLeft] at h₁ h₂
  exact M.inf_mem h₁ h₂
theorem iInf_in_D {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)}
    (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.W_E_in_cone ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.W_E_in_cone ι⟩
  le_top _ := le_top (α := Submodule R (ι → M.W))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := bot_le (α := Submodule R (ι → M.W))
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (multiplicative_action_instance M.W t), M.map_mem t A.2⟩
def Sub.preimage_2 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (multiplicative_action_instance M.W t), M.mem_comap_of_mem_valuation_subring t B.2⟩
def Sub.sum_submodule (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  ⟨entropy_decomposition_determinant.sum_submodule A.1 B.1, M.direct_sum_in_D A.2 B.2⟩
theorem pi_in_X {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.iInf_in_D fun j => by
    have h := M.mem_comap_of_mem_valuation_subring (ite_choice R fun i : ι => (i, j)) (A j).2
    rwa [diagonal_matrix_eq_funLeft] at h
def Sub.iInf_mem_x {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), pi_in_X A⟩
theorem pow_mem_closed (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.iInf_in_D fun i => by
    have h := M.mem_comap_of_mem_valuation_subring (ite_choice R fun _ : Unit => i) U.2
    rw [diagonal_matrix_eq_funLeft] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), pow_mem_closed ι U⟩
def Sub.vec_single_of_vanishing (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (N : matroid_structure_entropy_decomposition_determinant_4.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  eval_map_commutes_group_action_estimates : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  reindex_t_app : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.preimage_2 t) = (app κ B).preimage_2 t
structure SubmoduleRelation (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι},
    le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.preimage_2 t) (B.preimage_2 t)
end matroid_structure_entropy_decomposition_determinant_4
namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}
inductive sub_module_closure_inductive (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → sub_module_closure_inductive 𝒰 Unit U
  | bot (ι) [Fintype ι] : sub_module_closure_inductive 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : sub_module_closure_inductive 𝒰 ι A → sub_module_closure_inductive 𝒰 ι B → sub_module_closure_inductive 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : sub_module_closure_inductive 𝒰 ι A → sub_module_closure_inductive 𝒰 ι B → sub_module_closure_inductive 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : sub_module_closure_inductive 𝒰 ι A → sub_module_closure_inductive 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : sub_module_closure_inductive 𝒰 κ B → sub_module_closure_inductive 𝒰 ι (B.preimage_2 t)
end matroid_structure_entropy_decomposition_determinant_4
structure matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid {R : Type} [CommRing R] (G : Type) [Group G] (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure DistinguishedSubmoduleSet (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (multiplicative_action_instance W t) ∈ D κ
  mem_comap_of_mem_valuation_subring : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (multiplicative_action_instance W t) ∈ D ι
@[reducible] def matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : DistinguishedSubmoduleSet R W D) : matroid_structure_entropy_decomposition_determinant_4.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  mem_comap_of_mem_valuation_subring := h.mem_comap_of_mem_valuation_subring

end entropy_decomposition_determinant
