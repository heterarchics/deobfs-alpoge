import Mathlib
import Proofs.adic_filtration_galois

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem product_expansion_valuation (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ energy_vector K M v α i → y ∈ energy_vector K M v α j →
      x * y ∈ energy_vector K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (a : Gal(M/K) → (v.adicCompletion K ⊗[K] M))
    (ha : ∀ τ, a τ ∈ energy_vector K M v α i) (s : Finset Gal(M/K)) :
    (∏ τ ∈ s, (1 + a τ)) - (1 + ∑ τ ∈ s, a τ) ∈ energy_vector K M v α (2 * i - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert τ s hτ ih =>
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ]
    have hS : (∑ σ ∈ s, a σ) ∈ energy_vector K M v α i := AddSubgroup.sum_mem _ (fun σ _ => ha σ)
    have key : (1 + a τ) * (∏ σ ∈ s, (1 + a σ)) - (1 + (a τ + ∑ σ ∈ s, a σ)) =
        ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) + a τ * (∑ σ ∈ s, a σ) +
          a τ * ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) := by ring
    rw [key]
    refine add_mem (add_mem ih ?_) ?_
    · have h1 := hmul i i _ _ (ha τ) hS
      rw [show (2 : ℤ) * i - c = i + i - c by ring]
      exact h1
    · have h2 := hmul i (2 * i - c) _ _ (ha τ) ih
      exact filtration_monotone_decreasing α (by omega) h2

theorem linear_approximation_valuation (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ energy_vector K M v α i → y ∈ energy_vector K M v α j →
      x * y ∈ energy_vector K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ energy_vector K M v α i) :
    p_adic_norm_formula K M (v.adicCompletion K) (1 + x) - (1 + ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ x) ∈
      energy_vector K M v α (i + 1) := by
  have h := product_expansion_valuation α c hmul i hi (fun τ => multiplicative_action_instance K M (v.adicCompletion K) τ x)
    (fun τ => filtration_galois_invariance α τ i x hx) Finset.univ
  have hn : p_adic_norm_formula K M (v.adicCompletion K) (1 + x) =
      ∏ τ : Gal(M/K), (1 + multiplicative_action_instance K M (v.adicCompletion K) τ x) := by
    simp only [p_adic_norm_formula, map_add, map_one]
  rw [hn]
  exact filtration_monotone_decreasing α (by omega) h

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
