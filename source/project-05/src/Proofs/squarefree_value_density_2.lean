module
public import Proofs.squarefree_sieve_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

def dirichlet_arithmetic_progression : Prop :=
  ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
    Filter.Tendsto (fun X : ℕ => ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % q = a % q}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (1 / (q.totient : ℝ)))

def local_density_ratio (f : ℤ[X]) (z : ℕ) : ℝ := ((good_residue_set f z).card : ℝ) / (primorial_squared z).totient

def coprime_nondivisor_count (f : ℤ[X]) (l : ℕ) : ℕ :=
  {a ∈ Finset.range (l ^ 2) | (a : ℕ).Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}.card

open scoped Classical in
def squarefree_value_prime_count (f : ℤ[X]) (X : ℕ) : ℕ :=
  {p ∈ Finset.range (X + 1) | p.Prime ∧ Squarefree (f.eval ((p : ℕ) : ℤ))}.card

def primorial_local_density : Prop :=
  ∀ (f : ℤ[X]) (z : ℕ),
    local_density_ratio f z = ∏ l ∈ Finset.range (z + 1) with l.Prime, (coprime_nondivisor_count f l : ℝ) / (l ^ 2).totient

def primorial_residue_partition : Prop :=
  dirichlet_arithmetic_progression → ∀ (f : ℤ[X]) (z : ℕ),
    Filter.Tendsto (fun X : ℕ =>
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorial_squared z ∈ good_residue_set f z}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (local_density_ratio f z))

def squarefree_density_convergence : Prop :=
  dirichlet_arithmetic_progression → ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (count_small_prime_square_divisors f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ c : ℝ, Filter.Tendsto (local_density_ratio f) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun X : ℕ => (squarefree_value_prime_count f X : ℝ) * Real.log X / X) Filter.atTop (nhds c)

end bounded_height_framework.squarefree_value_density_3
