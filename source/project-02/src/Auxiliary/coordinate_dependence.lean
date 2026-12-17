module
public import Auxiliary.factorization_divisibility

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
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma depends_on_finitely_many_coords.of_fintype_sum [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    depends_on_finitely_many_coords A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma depends_on_finitely_many_coords.multiset_nil (i : Λ) (ψ : W → α) : depends_on_finitely_many_coords 1 fun x => ψ (x i) :=
  depends_on_finitely_many_coords.of_fintype_sum (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma depends_on_finitely_many_coords.pair_satisfies {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : depends_on_finitely_many_coords A φ) (h' : depends_on_finitely_many_coords A' ψ)
    (g : α → β → γ) : depends_on_finitely_many_coords (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      degree_formula_local_embedding_approximation x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma depends_on_finitely_many_coords.const (a : α) : depends_on_finitely_many_coords A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma depends_on_finitely_many_coords.block_to_move (i : Λ) : depends_on_finitely_many_coords 1 fun x : Λ → W => x i := depends_on_finitely_many_coords.multiset_nil i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma pow_le_pow_of_le_sorting_network_permutation_bounds (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma add_le_pow_succ {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := pow_le_pow_of_le_sorting_network_permutation_bounds (z := z) (c.le_add_right c'); have := pow_le_pow_of_le_sorting_network_permutation_bounds (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma mul_le_pow_x {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma le_self_pow_sorting_network_permutation_bounds (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def bounded_val_structure (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma bounded_val_structure.card_le_pow_self (ι : Type) [Fintype ι] : bounded_val_structure z (Fintype.card ι) ι := le_self_pow_sorting_network_permutation_bounds _
lemma bounded_val_structure.fin : bounded_val_structure z 1 (Fin z) := by simp [bounded_val_structure]
lemma bounded_val_structure.finprod_2 [Fintype ι] [Fintype α] (h : bounded_val_structure z c ι) (h' : bounded_val_structure z c' α) : bounded_val_structure z (c + c') (ι × α) := by
  simpa [bounded_val_structure] using mul_le_pow_x h h'
lemma bounded_val_structure.growth_bound_finset_sum [Fintype ι] [Fintype α] (h : bounded_val_structure z c ι) (h' : bounded_val_structure z c' α) :
    bounded_val_structure z (c + c' + 1) (ι ⊕ α) := by simpa [bounded_val_structure] using add_le_pow_succ h h'
lemma bounded_val_structure.mono [Fintype ι] (h : bounded_val_structure z c ι) (h' : c ≤ c') : bounded_val_structure z c' ι := le_trans h (pow_le_pow_of_le_sorting_network_permutation_bounds h')

end
end sorting_network_permutation_bounds
