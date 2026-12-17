module
public import Proofs.modular_data_recursive_lift

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace modular_data_structure

theorem exists_independent_rename (q₀ : Nat.Primes) (b b₀ b₁ n N : ℕ) (hb : 1 ≤ b) (h₁ : 2 * b * n ≤ b₁)
    (h₀ : b₁ + 2 * b * n + b ≤ b₀) (h₀' : 2 * b * n + n + 4 * b ≤ b₀) {Δ : Type} (Z₀ : product_finite_type → Δ) (zero_set_exists : Loc Z₀) :
    ∃ L : modular_data_structure, L.q₀ = q₀ ∧ L.b = b ∧ L.b₀ = b₀ ∧ L.b₁ = b₁ ∧ L.n = n ∧ L.N = N ∧
      Indep (fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.sign_order_encard_bounds j ω, L.polynomial_closure j ω)))
        Z₀ := by
  classical
  obtain ⟨E, hE, hi⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename
    (((k : Fin n) → ZMod ((q₀ : ℕ) ^ (b + 2 * b * (n - k - 1) + b₀))) × ZMod ((q₀ : ℕ) ^ b₀) ×
      ZMod ((q₀ : ℕ) ^ b₁) × (Fin N → ZMod ((q₀ : ℕ) ^ b₁) × ZMod ((q₀ : ℕ) ^ b₀))) zero_set_exists
  have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
      (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
        if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
    funext ω
    simp
  refine ⟨⟨q₀, b, b₀, b₁, n, N, hb, h₁, h₀, h₀', fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0,
    fun ω => (E ω).2.1, fun ω => (E ω).2.2.1, fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0,
    fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · convert hE using 1
  · convert hi using 1

end modular_data_structure
end additive_combinatorics_sieve
