module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Computable

private theorem finite_sum_computable {α : Type} [Primcodable α] {f : α → ℕ → ℕ} {g : α → ℕ}
    (hf : Computable fun p : α × ℕ => f p.1 p.2) (hg : Computable g) :
    Computable fun a => ∑ i ∈ Finset.range (g a), f a i := by
  refine (nat_rec hg (const 0) (Primrec.nat_add.to_comp.comp (snd.comp snd)
    (hf.comp (pair fst (fst.comp snd)))).to₂).of_eq fun a => ?_
  induction g a with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem computability_of_transform_main : computability_of_transform := by
  intro A hA
  have h₄ : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      ∑ n ∈ Finset.range (x.1 + 1), A x.2.1 x.2.2.1 x.2.2.2 n :=
    finite_sum_computable (hA.comp (g := fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      (p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2)) (pair (fst.comp (snd.comp fst))
      (pair (fst.comp (snd.comp (snd.comp fst))) (pair (snd.comp (snd.comp (snd.comp fst))) snd))))
      (Primrec.succ.to_comp.comp fst)
  have h₃ : Computable fun x : ℕ × ℕ × ℕ =>
      ∑ d ∈ Finset.range (x.1 + 1), ∑ n ∈ Finset.range (x.1 + 1), A x.2.1 x.2.2 d n :=
    finite_sum_computable (h₄.comp (g := fun p : (ℕ × ℕ × ℕ) × ℕ =>
      (p.1.1, p.1.2.1, p.1.2.2, p.2)) (pair (fst.comp fst)
      (pair (fst.comp (snd.comp fst)) (pair (snd.comp (snd.comp fst)) snd))))
      (Primrec.succ.to_comp.comp fst)
  have h₂ : Computable fun x : ℕ × ℕ => ∑ H ∈ Finset.range (x.1 + 1),
      ∑ d ∈ Finset.range (x.1 + 1), ∑ n ∈ Finset.range (x.1 + 1), A x.2 H d n :=
    finite_sum_computable (h₃.comp (g := fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2, p.2))
      (pair (fst.comp fst) (pair (snd.comp fst) snd))) (Primrec.succ.to_comp.comp fst)
  have h₁ : Computable fun b : ℕ => ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
      ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n :=
    finite_sum_computable h₂ Primrec.succ.to_comp
  have h₀ : Computable fun b : ℕ => b + 2 := (Primrec.succ.comp Primrec.succ).to_comp
  have house_pow_le_pow_house : Computable fun b : ℕ => (b + 2) ^ (b + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp h₀ h₀
  exact (Primrec.nat_add.to_comp.comp house_pow_le_pow_house
    (Primrec.nat_mul.to_comp.comp Primrec.succ.to_comp h₁)).of_eq fun b => rfl

end valuation_height_bounds_4.algebraic_height_bounds
