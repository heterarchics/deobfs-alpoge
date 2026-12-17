module
public import Auxiliary.factorization_relations

@[expose] public section

namespace sorting_network_permutation_bounds
open Finset cone_color_count
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) h_fintype_eq {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def depends_on_finitely_many_coords (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma depends_on_finitely_many_coords.mono {φ : (Λ → W) → α} (h : depends_on_finitely_many_coords A φ) (hA : A ≤ A') : depends_on_finitely_many_coords A' φ :=
  let ⟨s, hs, h⟩ := h; ⟨s, hs.trans hA, h⟩
lemma depends_on_finitely_many_coords.intro_2 [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    depends_on_finitely_many_coords A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y h => congrArg ψ (funext fun i => h _ (by simp))⟩
lemma depends_on_finitely_many_coords.stab_one (i : Λ) (ψ : W → α) : depends_on_finitely_many_coords 1 fun x => ψ (x i) :=
  depends_on_finitely_many_coords.intro_2 (fun _ : Unit => i) (fun y => ψ (y ())) le_rfl
lemma depends_on_finitely_many_coords.iterate_reduction {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : depends_on_finitely_many_coords A φ) (h' : depends_on_finitely_many_coords A' ψ)
    (g : α → β → γ) : depends_on_finitely_many_coords (A + A') fun x => g (φ x) (ψ x) :=
  let ⟨s, hs, h⟩ := h; let ⟨t, ht, h'⟩ := h'
  ⟨s ∪ t, (card_union_le s t).trans (by omega), fun x y e => congrArg₂ g
    (h x y fun i m => e i (mem_union_left t m)) (h' x y fun i m => e i (mem_union_right s m))⟩
lemma depends_on_finitely_many_coords.const (a : α) : depends_on_finitely_many_coords A fun _ : Λ → W => a :=
  ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma depends_on_finitely_many_coords.block_to_move (i : Λ) : depends_on_finitely_many_coords 1 fun x : Λ → W => x i :=
  depends_on_finitely_many_coords.stab_one i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma real_pow_mono_int (h : c ≤ c') : z ^ c ≤ z ^ c' :=
  Nat.pow_le_pow_right (by linarith [hz.out]) h
lemma add_le_pow_sum_plus_one {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := h.trans (real_pow_mono_int (Nat.le_add_right c c'))
  have := h'.trans (real_pow_mono_int (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hz.out]
lemma mul_le_pow_sum {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') :=
  pow_add z c c' ▸ Nat.mul_le_mul h h'
lemma nat_le_self_pow (a : ℕ) : a ≤ z ^ a :=
  (Nat.lt_pow_self (by linarith [hz.out])).le

def cost_structure (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma cost_structure.c_of_sub_eval (ι : Type) [Fintype ι] : cost_structure z (Fintype.card ι) ι :=
  nat_le_self_pow _
lemma cost_structure.fin : cost_structure z 1 (Fin z) := by
  simp [cost_structure]
lemma cost_structure.prod_finite [Fintype ι] [Fintype α] (h : cost_structure z c ι) (h' : cost_structure z c' α) :
    cost_structure z (c + c') (ι × α) := by
  simpa [cost_structure] using mul_le_pow_sum h h'
lemma cost_structure.marginalize [Fintype ι] [Fintype α] (h : cost_structure z c ι) (h' : cost_structure z c' α) :
    cost_structure z (c + c' + 1) (ι ⊕ α) := by
  simpa [cost_structure] using add_le_pow_sum_plus_one h h'
lemma cost_structure.mono [Fintype ι] (h : cost_structure z c ι) (h' : c ≤ c') : cost_structure z c' ι :=
  h.trans (real_pow_mono_int h')

end
end sorting_network_permutation_bounds
