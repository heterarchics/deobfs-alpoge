import Proofs.pair_append_linear_indep

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

theorem pair_basis_norm_bound (hG : subadditive_monotone_functional) (hf : orthogonal_basis b ν f) (hf' : orthogonal_basis b ν' f') (hw0 : w ≠ 0)
    {A : Set (V × V')} (hA₁ : ∀ k, pair_append_scaled f f' w k ∈ A)
    (dense_in : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    orthogonal_basis b (norm_closure b A) (pair_append_scaled f f' w) := by
  refine (hG Ω (V × V') (V × V') (V × V') b A).2.1 (r + r) _ (pair_scaled_linear_independent hf hf' hw0) hA₁ ?_
  intro p hp
  obtain ⟨a, x, rfl, hx⟩ := dense_in p hp
  refine ⟨_, fun k => ?_, pair_scaled_spans_all_combinations f f' hw0 a x⟩
  induction k using Fin.addCases with
  | left i => simpa using (hx i).1
  | right i =>
    simp only [Fin.append_right, Valuation.map_div]
    exact div_le_one_of_le₀ (hx i).2 (by positivity)

theorem pair_span_product_decomposition (f : Fin r → V) (f' : Fin r → V') (hw0 : w ≠ 0) :
    Submodule.span Ω (Set.range (pair_append_scaled f f' w)) =
      (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left i =>
      simp only [pair_append_scaled, Fin.append_left]
      exact Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
    | right i =>
      simp only [pair_append_scaled, Fin.append_right]
      exact Submodule.mem_prod.mpr ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.zero_mem _⟩
  · rintro ⟨p₁, p₂⟩ hp
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
    rw [pair_scaled_spans_all_combinations f f' hw0 a x]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem pair_norm_two_sided_bound {μ : V × V' → ℝ≥0} (h_witness_3 : orthogonal_basis b μ (pair_append_scaled f f' w)) (hf : orthogonal_basis b ν f)
    (hf' : orthogonal_basis b ν' f') (hw : b w ≤ 1) (c : Fin (r + r) → Ω) :
    ν (∑ k, c k • pair_append_scaled f f' w k).1 ⊔ ν' (∑ k, c k • pair_append_scaled f f' w k).2 ≤
        μ (∑ k, c k • pair_append_scaled f f' w k) ∧
      b w * μ (∑ k, c k • pair_append_scaled f f' w k) ≤
        ν (∑ k, c k • pair_append_scaled f f' w k).1 ⊔ ν' (∑ k, c k • pair_append_scaled f f' w k).2 := by
  rw [h_witness_3 c, pair_scaled_linear_comb_formula]
  dsimp only
  rw [hf, hf', fin_sup_split (fun k => b (c k))]
  constructor
  · refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_left
    refine (b.map_add _ _).trans (max_le ?_ ?_)
    · exact le_sup_of_le_left (Finset.le_sup (f := fun i => b (c (Fin.castAdd r i))) (Finset.mem_univ i))
    · rw [map_mul]
      exact le_sup_of_le_right ((mul_le_of_le_one_right (by positivity) hw).trans
        (Finset.le_sup (f := fun i => b (c (Fin.natAdd r i))) (Finset.mem_univ i)))
  · have h1 : b w * (Finset.univ.sup fun i => b (c (Fin.castAdd r i))) ≤
        (Finset.univ.sup fun i => b (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w)) ⊔
          Finset.univ.sup fun i => b (c (Fin.castAdd r i)) :=
      le_sup_of_le_right (mul_le_of_le_one_left (by positivity) hw)
    have h2 : b w * (Finset.univ.sup fun i => b (c (Fin.natAdd r i))) ≤
        (Finset.univ.sup fun i => b (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w)) ⊔
          Finset.univ.sup fun i => b (c (Fin.castAdd r i)) := by
      rw [NNReal.mul_finset_sup]
      refine Finset.sup_le fun i _ => ?_
      have h : b w * b (c (Fin.natAdd r i)) =
          b ((c (Fin.castAdd r i) + c (Fin.natAdd r i) * w) - c (Fin.castAdd r i)) := by
        rw [add_sub_cancel_left, map_mul, mul_comm]
      rw [h]
      refine (b.map_sub _ _).trans (max_le ?_ ?_)
      · exact le_sup_of_le_left (Finset.le_sup
          (f := fun i => b (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w)) (Finset.mem_univ i))
      · exact le_sup_of_le_right (Finset.le_sup (f := fun i => b (c (Fin.castAdd r i))) (Finset.mem_univ i))
    rcases max_choice (Finset.univ.sup fun i => b (c (Fin.castAdd r i)))
      (Finset.univ.sup fun i => b (c (Fin.natAdd r i))) with h | h <;> rw [h]
    · exact h1
    · exact h2

end bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform
