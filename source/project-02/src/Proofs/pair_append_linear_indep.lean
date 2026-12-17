import Proofs.submodule_rank_pair_property
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ}

theorem fin_sup_split {m n : ℕ} (g : Fin (m + n) → ℝ≥0) :
    Finset.univ.sup g = (Finset.univ.sup fun i => g (Fin.castAdd n i)) ⊔
      Finset.univ.sup fun i => g (Fin.natAdd m i) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => g (Fin.castAdd n i)) (Finset.mem_univ i))
    | right i => exact le_sup_of_le_right (Finset.le_sup (f := fun i => g (Fin.natAdd m i)) (Finset.mem_univ i))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))

def pair_append_scaled (f : Fin r → V) (f' : Fin r → V') (w : Ω) : Fin (r + r) → V × V' :=
  Fin.append (fun i => (f i, f' i)) fun i => (w • f i, 0)

def pair_append_split (f : Fin r → V) (f' : Fin r → V') : Fin (r + r) → V × V' :=
  Fin.append (fun i => ((0 : V), f' i)) fun i => (f i, 0)

theorem pair_scaled_linear_comb_formula (f : Fin r → V) (f' : Fin r → V') (w : Ω) (c : Fin (r + r) → Ω) :
    ∑ k, c k • pair_append_scaled f f' w k =
      (∑ i, (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w) • f i, ∑ i, c (Fin.castAdd r i) • f' i) := by
  rw [Fin.sum_univ_add]
  simp only [pair_append_scaled, Fin.append_left, Fin.append_right]
  ext
  · simp [Prod.fst_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  · simp [Prod.snd_sum]

theorem pair_split_linear_comb_formula (f : Fin r → V) (f' : Fin r → V') (c : Fin (r + r) → Ω) :
    ∑ k, c k • pair_append_split f f' k = (∑ i, c (Fin.natAdd r i) • f i, ∑ i, c (Fin.castAdd r i) • f' i) := by
  rw [Fin.sum_univ_add]
  simp only [pair_append_split, Fin.append_left, Fin.append_right]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

theorem pair_split_preserves_norm_bound {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}
    (hf : orthogonal_basis b ν f) (hf' : orthogonal_basis b ν' f') :
    orthogonal_basis b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (pair_append_split f f') := by
  intro c
  simp only [pair_split_linear_comb_formula]
  rw [hf, hf', fin_sup_split (fun k => b (c k)), sup_comm]

theorem pair_scaled_spans_all_combinations (f : Fin r → V) (f' : Fin r → V') {w : Ω} (hw0 : w ≠ 0) (a x : Fin r → Ω) :
    ((∑ i, a i • f i, ∑ i, x i • f' i) : V × V') =
      ∑ k, Fin.append x (fun i => (a i - x i) / w) k • pair_append_scaled f f' w k := by
  rw [pair_scaled_linear_comb_formula]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_cancel₀ _ hw0, add_sub_cancel]

theorem pair_scaled_linear_independent {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}
    {w : Ω} (hf : orthogonal_basis b ν f) (hf' : orthogonal_basis b ν' f') (hw0 : w ≠ 0) :
    LinearIndependent Ω (pair_append_scaled f f' w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [pair_scaled_linear_comb_formula, Prod.mk_eq_zero] at hc
  have hx := Fintype.linearIndependent_iff.mp hf'.linear_independent_preserved _ hc.2
  have hy := Fintype.linearIndependent_iff.mp hf.linear_independent_preserved _ hc.1
  intro k
  induction k using Fin.addCases with
  | left i => exact hx i
  | right i =>
    have := hy i
    rw [hx i, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right hw0

end bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform
