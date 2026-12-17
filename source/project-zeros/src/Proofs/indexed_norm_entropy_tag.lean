module

public import Proofs.empty_module_placeholder_2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

structure matrix_norm_structure_indexed_norm_entropy_fiber (C R : Type) [Preorder C] [Preorder R] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 0
  col : ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b : κ → R) (a : ι → C) (a' : ι' → C)
    (t : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ), (∀ i i', q i i' ≠ 0 → a' i' ≤ a i) →
      N b a' (t * q) ≤ N b a t
  row : ∀ {ι κ κ'} [Fintype ι] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (t : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ), (∀ k' k, p k' k ≠ 0 → b k ≤ b' k') →
      N b' a (p * t) ≤ N b a t
  block : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R)
    (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ),
    N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = N b a t + N b' a' t' ∧
    N b a t + N b' a' t' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')

@[ext] structure Tag (C : Type) where
  c : C
  h : ℝ

instance (C : Type) : Preorder (Tag C) where
  le a b := a.c = b.c ∧ a.h ≤ b.h
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

def Tag.up {C : Type} (c : ℝ) (a : Tag C) : Tag C := ⟨a.c, a.h + c⟩
def Tag.tag_negate {C : Type} (a : Tag C) : Tag C := ⟨a.c, -a.h⟩
def Tag.map {C C' : Type} (f : C → C') (a : Tag C) : Tag C' := ⟨f a.c, a.h⟩
def Tag.mul {C C' : Type} (a : Tag C) (a' : Tag C') : Tag (C × C') := ⟨(a.c, a'.c), a.h + a'.h⟩

abbrev tagged_rmk (C R : Type) : Type 1 := matrix_norm_structure_indexed_norm_entropy_fiber (Tag C) (Tag R)

namespace matrix_norm_structure_indexed_norm_entropy_fiber
variable {C R C' R' : Type}

def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R)
    (f : C' →o C) (g : R' →o R) :
    matrix_norm_structure_indexed_norm_entropy_fiber C' R' where
  N b a := r.N (g ∘ b) (f ∘ a)
  zero _ _ := r.zero _ _
  col _ _ _ t q h := r.col _ _ _ t q fun i i' e => f.mono (h i i' e)
  row _ _ _ t p h := r.row _ _ _ t p fun k k' e => g.mono (h k k' e)
  block b b' a a' t t' w := by
    rw [Sum.comp_elim, Sum.comp_elim]; exact r.block _ _ _ _ t t' w

def stab_one [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) (b : R) (a : C) : ℝ :=
  r.N (fun _ : Unit => b) (fun _ : Unit => a) 1

def ones_matrix [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → R) (a : ι → C) : ℝ := r.N b a fun _ _ => 1

private theorem block_swap_inequality [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ' ι ℚ) :
    r.N (Sum.elim b' b) (Sum.elim a' a) (Matrix.fromBlocks t' w 0 t) ≤
      r.N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 w t') := by
  classical
  have e : Matrix.fromBlocks t' w 0 t =
      (Matrix.fromBlocks 0 1 1 0 : Matrix (κ' ⊕ κ) (κ ⊕ κ') ℚ) *
        (Matrix.fromBlocks t 0 w t' *
          (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι') (ι' ⊕ ι) ℚ)) := by
    simp [Matrix.fromBlocks_multiply]
  rw [e]
  refine (r.row _ _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
  · rintro (i | i) (i' | i') h <;> simp_all [Matrix.one_apply]

private theorem tag_unwrap_antitone {a b : Tag C} (h : a ≤ b) : b.tag_negate ≤ a.tag_negate :=
  ⟨h.1.symm, _root_.neg_le_neg h.2⟩

theorem matrix_norm_transpose_dual (r : tagged_rmk C R) : ∃ r' : tagged_rmk R C, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag C) (a : ι → Tag R) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N (Tag.tag_negate ∘ a) (Tag.tag_negate ∘ b) m.transpose :=
  ⟨{ N b a m := r.N (Tag.tag_negate ∘ a) (Tag.tag_negate ∘ b) m.transpose
     zero b a := by simp [r.zero]
     col b a a' t q h := by
       rw [Matrix.transpose_mul]
       exact r.row _ _ _ _ _ fun k k' e => tag_unwrap_antitone (h k' k e)
     row b b' a t p h := by
       rw [Matrix.transpose_mul]
       exact r.col _ _ _ _ _ fun i i' e => tag_unwrap_antitone (h i' i e)
     block b b' a a' t t' w := by
       simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Sum.comp_elim]
       refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
       rw [add_comm]
       exact (r.block _ _ _ _ _ _ w.transpose).2.trans (block_swap_inequality r _ _ _ _ _ _ _) },
    fun _ _ _ => rfl⟩

def rmk_dual (r : tagged_rmk C R) : tagged_rmk R C := r.matrix_norm_transpose_dual.choose

theorem rmk_dual_spec (r : tagged_rmk C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R)
    (m : Matrix κ ι ℚ) : r.rmk_dual.N b a m = r.N (Tag.tag_negate ∘ a) (Tag.tag_negate ∘ b) m.transpose :=
  r.matrix_norm_transpose_dual.choose_spec b a m

structure rmk_exp_scaling (r : tagged_rmk C R) : Prop where
  col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m
  row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N (Tag.up c ∘ b) a m : ℝ) = Real.exp (-c) * r.N b a m

def column_monotone_in_tag (r : tagged_rmk C R) (u u₀ : C) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ (Option ι) ℚ) (h : ℝ),
    r.N b (fun o => o.elim ⟨u, h⟩ a) m ≤ r.N b (fun o => o.elim ⟨u₀, h⟩ a) m

def row_monotone_in_tag (r : tagged_rmk C R) (τ t₀ : R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix (Option κ) ι ℚ) (h : ℝ),
    r.N (fun o => o.elim ⟨τ, h⟩ b) a m ≤ r.N (fun o => o.elim ⟨t₀, h⟩ b) a m

end matrix_norm_structure_indexed_norm_entropy_fiber

section existence_of_characterization_data
variable {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
def pi_indexed_submodule (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : M.Sub μ :=
  univ.sup fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun m => q m i) (U i)
def diagonal_product (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : M.Sub μ :=
  univ.inf fun k => (K k).preimage_2 fun _ m => p k m
end existence_of_characterization_data

structure relation_data_indexed_norm_entropy_fiber {C R : Type} [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) where
  M : strict_complete_distance.{0} ℚ
  U : C → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit
  K : R → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit
  monotone_map_x : Monotone U
  h_monotone_5 : Monotone K
  rel_eq : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
    (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), M.rel (pi_indexed_submodule q (U ∘ a)) (diagonal_product p (K ∘ b)) = r.N b a (p * q)

namespace relation_data_indexed_norm_entropy_fiber
variable {C R C' R' : Type} [Preorder C] [Preorder R] [Preorder C'] [Preorder R']
  {r r' : matrix_norm_structure_indexed_norm_entropy_fiber C R}

abbrev Sub (ρ : relation_data_indexed_norm_entropy_fiber r) (ι : Type) := ρ.M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι

def pull (ρ : relation_data_indexed_norm_entropy_fiber r) (f : C' →o C) (g : R' →o R) : relation_data_indexed_norm_entropy_fiber (r.pull f g) where
  M := ρ.M
  U := ρ.U ∘ f
  K := ρ.K ∘ g
  monotone_map_x := ρ.monotone_map_x.comp f.mono
  h_monotone_5 := ρ.h_monotone_5.comp g.mono
  rel_eq a b p q := ρ.rel_eq (f ∘ a) (g ∘ b) p q

def low (ρ : relation_data_indexed_norm_entropy_fiber r) {κ : Type} [Fintype κ] (b : κ → R) : ρ.Sub Unit := univ.inf (ρ.K ∘ b)
def high (ρ : relation_data_indexed_norm_entropy_fiber r) {ι : Type} [Fintype ι] (a : ι → C) : ρ.Sub Unit := univ.sup (ρ.U ∘ a)

inductive submodule_correspondence (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') {infinite_place_coefficient_data : Type} [Fintype infinite_place_coefficient_data] (b₀ : infinite_place_coefficient_data → R) :
    ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
  | basic {ι κ ν μ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] (a : ι → C) (b : κ → R)
      (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (m : Matrix μ ν ℚ) :
      submodule_correspondence ρ ρ' b₀ μ ((pi_indexed_submodule q (ρ.U ∘ a) ⊓ diagonal_product p (ρ.K ∘ b)).map m ⊔ (ρ.low b₀).pow μ)
        ((pi_indexed_submodule q (ρ'.U ∘ a) ⊓ diagonal_product p (ρ'.K ∘ b)).map m ⊔ (ρ'.low b₀).pow μ)
  | sup {ι : Type} [Fintype ι] {A B A' B'} : submodule_correspondence ρ ρ' b₀ ι A A' → submodule_correspondence ρ ρ' b₀ ι B B' →
      submodule_correspondence ρ ρ' b₀ ι (A ⊔ B) (A' ⊔ B')
  | inf {ι : Type} [Fintype ι] {A B A' B'} : submodule_correspondence ρ ρ' b₀ ι A A' → submodule_correspondence ρ ρ' b₀ ι B B' →
      submodule_correspondence ρ ρ' b₀ ι (A ⊓ B) (A' ⊓ B')
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A'} : submodule_correspondence ρ ρ' b₀ ι A A' →
      submodule_correspondence ρ ρ' b₀ κ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ)
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A' B B'} :
      submodule_correspondence ρ ρ' b₀ ι A A' →
      submodule_correspondence ρ ρ' b₀ κ B B' → submodule_correspondence ρ ρ' b₀ ι (A ⊓ B.preimage_2 t) (A' ⊓ B'.preimage_2 t)
  | lim {ι : Type} [Fintype ι] {A : ℕ → ρ.Sub ι} {A' : ℕ → ρ'.Sub ι} {B B'} :
      (∀ n, submodule_correspondence ρ ρ' b₀ ι (A n) (A' n)) →
      Tendsto (fun n => ρ.M.rel (A n) B + ρ.M.rel B (A n)) atTop (𝓝 0) →
      Tendsto (fun n => ρ'.M.rel (A' n) B' + ρ'.M.rel B' (A' n)) atTop (𝓝 0) → submodule_correspondence ρ ρ' b₀ ι B B'

open Classical in
def step_indicator_diff_orthogonal_pair_lattice_steps {C R : Type} {r : tagged_rmk C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.Sub Unit :=
  if h : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G then h.choose else ⊤

end relation_data_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
