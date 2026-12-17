module

public import Proofs.sieve_hypothesis_bundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.zmod_carry_fiber_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

theorem fiber_card_product_identity {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] (i : σ) (s : Finset (ZMod n)) :
    (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card * n = s.card * Fintype.card (σ → ZMod n) := by
  have h1 : (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card =
      s.card * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.funSplitAt i (ZMod n)).subtypeEquiv (p := fun a => a i ∈ s)
        (q := fun p => p.1 ∈ s) (fun a => Iff.rfl)),
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => x ∈ s)), Fintype.card_prod]
    simp
  have h2 : Fintype.card (σ → ZMod n) = n * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i (ZMod n)), Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

theorem zmod_large_value_bound {n : ℕ} [NeZero n] (v : ℕ) :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_coe] at hx
          have := ZMod.val_lt x
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_Ico, Finset.mem_coe]
          omega
        · intro x _ y _ h
          exact ZMod.val_injective n h
    _ = n - (n - v) := Nat.card_Ico _ _
    _ ≤ v := by omega

theorem carry_associativity {σ : Type} {Q select_dimension q₂ : ℕ} [NeZero Q] [NeZero select_dimension] [NeZero q₂]
    (x : σ → ZMod Q) (a : σ → ZMod select_dimension) (b : σ → ZMod q₂) (h : ∀ i, (a i).val + (b i).val < select_dimension) :
    zmod_shift_add (zmod_shift_add x a) b = zmod_shift_add x (zmod_shift_add a b) := by
  funext i
  have hi := h i
  have hbv : (((b i).val : ℕ) : ZMod select_dimension).val = (b i).val := ZMod.val_cast_of_lt (by omega)
  simp only [zmod_shift_add]
  rw [ZMod.val_add, hbv, Nat.mod_eq_of_lt hi]
  push_cast
  ring

theorem carry_nonassociativity_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Q select_dimension q₂ : ℕ} [NeZero Q] [NeZero select_dimension] [NeZero q₂] {t : ℝ}
    (ht : (q₂ : ℝ) ≤ t * select_dimension) :
    ((Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) × (canonical_submodule_pair.Box fun _ : σ => select_dimension) ×
        (canonical_submodule_pair.Box fun _ : σ => q₂) => zmod_shift_add (zmod_shift_add p.1 p.2.1) p.2.2 ≠ zmod_shift_add p.1 (zmod_shift_add p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * t) * (Fintype.card (canonical_submodule_pair.Box fun _ : σ => Q) * Fintype.card (canonical_submodule_pair.Box fun _ : σ => select_dimension) *
        Fintype.card (canonical_submodule_pair.Box fun _ : σ => q₂)) := by
  set valuation_integrality_criterion := Fintype.card (canonical_submodule_pair.Box fun _ : σ => Q)
  set analytic_approximation_on_closed_ball := Fintype.card (canonical_submodule_pair.Box fun _ : σ => select_dimension)
  set N2 := Fintype.card (canonical_submodule_pair.Box fun _ : σ => q₂)
  have h_surj_4 : ∀ i : σ, (Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) × (canonical_submodule_pair.Box fun _ : σ => select_dimension) ×
      (canonical_submodule_pair.Box fun _ : σ => q₂) => select_dimension ≤ (p.2.1 i).val + (p.2.2 i).val).card * select_dimension ≤ q₂ * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2) := by
    intro i
    have hinner : ∀ b : canonical_submodule_pair.Box fun _ : σ => q₂,
        (Finset.univ.filter fun a : canonical_submodule_pair.Box (fun _ : σ => select_dimension) => select_dimension ≤ (a i).val + (b i).val).card * select_dimension ≤
          q₂ * analytic_approximation_on_closed_ball := by
      intro b
      have hs := zmod_large_value_bound (n := select_dimension) (b i).val
      have hb : (b i).val < q₂ := ZMod.val_lt _
      have h1 := fiber_card_product_identity (σ := σ) (n := select_dimension) i (Finset.univ.filter fun x : ZMod select_dimension => select_dimension ≤ x.val + (b i).val)
      have heq : (Finset.univ.filter fun a : canonical_submodule_pair.Box (fun _ : σ => select_dimension) => select_dimension ≤ (a i).val + (b i).val) =
          Finset.univ.filter fun a : σ → ZMod select_dimension =>
            a i ∈ Finset.univ.filter fun x : ZMod select_dimension => select_dimension ≤ x.val + (b i).val := by
        ext a
        simp
      rw [heq, h1]
      exact Nat.mul_le_mul_right _ (hs.trans hb.le)
    have H_product_rule : (Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) × (canonical_submodule_pair.Box fun _ : σ => select_dimension) ×
        (canonical_submodule_pair.Box fun _ : σ => q₂) => select_dimension ≤ (p.2.1 i).val + (p.2.2 i).val) =
        (Finset.univ : Finset (canonical_submodule_pair.Box fun _ : σ => Q)) ×ˢ
          (Finset.univ.filter fun r : (canonical_submodule_pair.Box fun _ : σ => select_dimension) × (canonical_submodule_pair.Box fun _ : σ => q₂) =>
            select_dimension ≤ (r.1 i).val + (r.2 i).val) := by
      ext p
      simp
    have hsum : (Finset.univ.filter fun r : (canonical_submodule_pair.Box fun _ : σ => select_dimension) × (canonical_submodule_pair.Box fun _ : σ => q₂) =>
        select_dimension ≤ (r.1 i).val + (r.2 i).val).card =
        ∑ b : canonical_submodule_pair.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : canonical_submodule_pair.Box (fun _ : σ => select_dimension) => select_dimension ≤ (a i).val + (b i).val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    rw [H_product_rule, Finset.card_product, Finset.card_univ, hsum, mul_assoc, Finset.sum_mul]
    calc valuation_integrality_criterion * ∑ b : canonical_submodule_pair.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : canonical_submodule_pair.Box (fun _ : σ => select_dimension) => select_dimension ≤ (a i).val + (b i).val).card * select_dimension ≤
        valuation_integrality_criterion * ∑ _b : canonical_submodule_pair.Box (fun _ : σ => q₂), q₂ * analytic_approximation_on_closed_ball :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hinner b)
      _ = q₂ * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
  have hsub : (Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) × (canonical_submodule_pair.Box fun _ : σ => select_dimension) ×
      (canonical_submodule_pair.Box fun _ : σ => q₂) => zmod_shift_add (zmod_shift_add p.1 p.2.1) p.2.2 ≠ zmod_shift_add p.1 (zmod_shift_add p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun i : σ => Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) ×
        (canonical_submodule_pair.Box fun _ : σ => select_dimension) × (canonical_submodule_pair.Box fun _ : σ => q₂) => select_dimension ≤ (p.2.1 i).val + (p.2.2 i).val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra kernel_nonzero_2
    push_neg at kernel_nonzero_2
    exact hp (carry_associativity p.1 p.2.1 p.2.2 kernel_nonzero_2)
  have h_valuation_nonneg_3 : (0 : ℝ) < select_dimension := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne select_dimension)
  have hN : (0 : ℝ) ≤ (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2 : ℕ) := Nat.cast_nonneg _
  have hWr : ∀ i : σ, ((Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) × (canonical_submodule_pair.Box fun _ : σ => select_dimension) ×
      (canonical_submodule_pair.Box fun _ : σ => q₂) => select_dimension ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℝ) ≤
        t * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2 : ℕ) := by
    intro i
    have h := h_surj_4 i
    have hr : (((Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) × (canonical_submodule_pair.Box fun _ : σ => select_dimension) ×
        (canonical_submodule_pair.Box fun _ : σ => q₂) => select_dimension ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) * select_dimension ≤
          (q₂ : ℝ) * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2 : ℕ) := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ h_valuation_nonneg_3
    calc _ ≤ (q₂ : ℝ) * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2 : ℕ) := hr
      _ ≤ (t * select_dimension) * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2 : ℕ) := mul_le_mul_of_nonneg_right ht hN
      _ = t * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2 : ℕ) * select_dimension := by ring
  calc ((Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) × (canonical_submodule_pair.Box fun _ : σ => select_dimension) ×
        (canonical_submodule_pair.Box fun _ : σ => q₂) => zmod_shift_add (zmod_shift_add p.1 p.2.1) p.2.2 ≠ zmod_shift_add p.1 (zmod_shift_add p.2.1 p.2.2)).card : ℝ)
      ≤ ((∑ i : σ, (Finset.univ.filter fun p : (canonical_submodule_pair.Box fun _ : σ => Q) × (canonical_submodule_pair.Box fun _ : σ => select_dimension) ×
          (canonical_submodule_pair.Box fun _ : σ => q₂) => select_dimension ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : σ, t * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2 : ℕ) := by
        push_cast
        exact Finset.sum_le_sum fun i _ => by exact_mod_cast hWr i
    _ = (Fintype.card σ * t) * (valuation_integrality_criterion * analytic_approximation_on_closed_ball * N2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

end spectral_character_approximation.main_sieve_estimate.zmod_carry_fiber_bounds
