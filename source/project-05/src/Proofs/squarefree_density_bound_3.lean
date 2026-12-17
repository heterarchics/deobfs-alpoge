module
public import Proofs.squarefree_polynomial_values
public import Proofs.squarefree_counting_bound

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial residue_field_derivations

def threshold_n0_def (K : ℕ → ℕ → ℕ → ℕ) (d H : ℕ) : ℕ :=
  2 * specialized_bound_at_zero K d H 2 + 4

def denominator_bound_formula (d H : ℕ) : ℕ := 16 * 4 ^ (2 * shifted_dimension_bound d H)

open scoped Classical in
def squarefree_value_density_2 (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) → ∀ N : ℕ, N₀ f.natDegree H ≤ N →
      (N : ℝ) / D f.natDegree H ≤
        ((Finset.Icc 1 N).filter fun n : ℕ ↦ k_th_power_free 2 (f.eval (n : ℤ))).card

def pairwise_nonsquare_subset (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
        (N : ℝ) / D f.natDegree H ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
          ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def pairwise_nonsquare_property_with_bounds : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, approximation_error_bound_local_density_root_counting (aux_with_k_parameter K) →
    no_kth_power_root_bound →
      pairwise_nonsquare_subset (threshold_n0_def K) fun d H ↦ d * denominator_bound_formula d H

def squarefree_density_property_with_bounds : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, approximation_error_bound_local_density_root_counting (aux_with_k_parameter K) →
    no_kth_power_root_bound →
      squarefree_value_density_2 (threshold_n0_def K) denominator_bound_formula

def density_implies_nonsquare : Prop :=
  ∀ N₀ D : ℕ → ℕ → ℕ, squarefree_value_density_2 N₀ D →
    pairwise_nonsquare_subset N₀ fun d H ↦ d * D d H

theorem combine_density_to_nonsquare (hL : squarefree_density_property_with_bounds)
    (hQ : density_implies_nonsquare) : pairwise_nonsquare_property_with_bounds :=
  fun K hI hD ↦ hQ _ _ (hL K hI hD)

end valuation_height_bounds_4
