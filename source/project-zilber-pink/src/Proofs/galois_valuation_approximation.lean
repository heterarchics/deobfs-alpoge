import Proofs.p_adic_valuation_approximation
import Proofs.frobenius_height_conjectures

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial
open frobenius_lift_framework (rule_entry map_int_to_rat Eqv dvd_map)
open diophantine_valuation_approximation (has_relatively_compact_range)
open Top (filtration_structure_filtration_weight_decomposition)

abbrev fixed_weight_structure := ℂ ≃+* ℂ
def stabilizer_of_coloring (k : filtration_structure_filtration_weight_decomposition) (σ : fixed_weight_structure) : Prop := ∀ a ∈ k, σ a = a
def One {p : ℕ} (v : rule_entry p) (k : filtration_structure_filtration_weight_decomposition) : Prop := has_relatively_compact_range v ∧ ∀ a ∈ k, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε
def valuation_power_approximation {p : ℕ} (v : rule_entry p) (e : ℕ) (τ : fixed_weight_structure) : Prop := 0 < e ∧ ∀ a, IsAlgebraic ℚ a → v.ν a ≤ 1 → v.ν (τ a - a ^ p ^ e) < 1
def norm_bounded_by_p_adic_valuation_galois_2 {n : ℕ} (M : ℕ) (α β : sq_matrix n ℚ) : Prop := ∃ (d : ℕ) (A : sq_matrix n ℤ), d.Coprime M ∧ (d : ℚ) • (α - β) = (M : ℚ) • map_int_to_rat A
abbrev scaling_factor_existence {n : ℕ} (δ : sq_matrix n ℚ) : Set ℂ := (minpoly ℚ δ).rootSet ℂ
def multiplicative_nonvanishing_on_set (R : Set ℂ) (P : ℚ[X]) : Prop := ∀ a ∈ R, aeval a P ≠ 0 ∧ ∀ b ∈ R, a * b ∈ R → aeval (a * b) P = aeval a P * aeval b P

def existence_of_coprime_valuation : Prop := ∀ (k E : filtration_structure_filtration_weight_decomposition) (τ : fixed_weight_structure) (r : ℕ), FiniteDimensional ℚ E → k ≤ E → stabilizer_of_coloring k τ → 0 < r →
  ∃ (p : ℕ) (v : rule_entry p), ¬ p ∣ r ∧ One v k ∧ ∀ a ∈ E, v.σ a = τ a
def implication_main_to_coprime_valuation_galois_descent_and_valuation_bounds_3 : Prop := E.arc_relation_property → diophantine_valuation_approximation.arith_frob_at_existence → existence_of_coprime_valuation
def finite_witness_existence_derivations_valuations_frobenius : Prop := ∀ (f : ℚ[X]) (F : ℂ → ℂ), (∀ σ : fixed_weight_structure, ∀ a ∈ f.rootSet ℂ, σ (F a) = F (σ a)) →
  ∃ P : ℚ[X], ∀ a ∈ f.rootSet ℂ, aeval a P = F a
def cocycle_vanishing : Prop := ∀ (K : filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ K] (θ : K) (m : ℕ), IsIntegral ℤ θ → 0 < m →
  (∀ q, q.Prime → q ≤ Module.finrank ℚ K → q ∣ m) → ∃ (a : K) (t : ℕ), IsIntegral ℤ ((a - θ) / m) ∧ 0 < t ∧
    ∏ φ : K →ₐ[ℚ] ℂ, φ a = t ∧ ∀ q, q.Prime → q ∣ t → ¬ q ∣ m → ∃ w : rule_entry q, One w K ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def extended_valuation_construction_2 : Prop := ∀ (k E : filtration_structure_filtration_weight_decomposition) (p e m : ℕ) (v : rule_entry p) (τ : fixed_weight_structure), FiniteDimensional ℚ E → k ≤ E → stabilizer_of_coloring k τ → valuation_power_approximation v e τ →
  0 < m → m.Coprime p → ∃ (K : filtration_structure_filtration_weight_decomposition) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ stabilizer_of_coloring E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    ∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : rule_entry q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def implication_integral_to_extended : Prop := cocycle_vanishing → extended_valuation_construction_2
def main_approximation_theorem_galois_descent_and_valuation_bounds : Prop := ∀ (n N : ℕ) (δ₀ : sq_matrix n ℚ) (wt : ℂ → ℤ) (k : filtration_structure_filtration_weight_decomposition) (u : fixed_weight_structure → ℕ → sq_matrix n ℤ), 0 < N → (minpoly ℚ δ₀).Separable →
  FiniteDimensional ℚ k → (∀ b ∈ scaling_factor_existence δ₀, b ∈ k ∧ ‖b‖ = 1 ∧ |wt b| ≤ 1 ∧ wt b⁻¹ = -wt b) →
  (∀ M, 0 < M → (∀ σ σ', stabilizer_of_coloring k σ → stabilizer_of_coloring k σ' → congruent_mod_n M (u (σ * σ') M) (u σ M * u σ' M)) ∧
    (∀ σ M', stabilizer_of_coloring k σ → M' ∣ M → congruent_mod_n M' (u σ M') (u σ M)) ∧ ∃ E : filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ E ∧ ∀ σ, stabilizer_of_coloring E σ → congruent_mod_n M (u σ M) 1) →
  (∀ q (w : rule_entry q), ¬ q ∣ N → One w k → ∃ P : ℚ[X], (∀ b ∈ scaling_factor_existence δ₀, ‖aeval b P‖ = 1 ∧ w.ν (aeval b P) = w.ν q ^ wt b) ∧
    ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ₀ P) (map_int_to_rat (u w.σ M))) →
  ∀ p e (v : rule_entry p) τ, stabilizer_of_coloring k τ → valuation_power_approximation v e τ → ∃ P : ℚ[X], (∀ b ∈ scaling_factor_existence δ₀, ‖aeval b P‖ = 1 ∧ IsIntegral ℤ (p ^ e * aeval b P)) ∧
    ∀ M, 0 < M → M.Coprime p → Eqv p M (aeval δ₀ P) (map_int_to_rat (u τ M))
def implication_chain_to_main : Prop := finite_witness_existence_derivations_valuations_frobenius → extended_valuation_construction_2 → main_approximation_theorem_galois_descent_and_valuation_bounds
def scaling_existence_property : Prop := ∀ (L : filtration_structure_filtration_weight_decomposition) (a : ℂ) (e : ℕ), Complex.I ∈ L → a ∈ L → FiniteDimensional ℚ L → 0 < e →
  (∀ σ, stabilizer_of_coloring L σ → ∃ b, b ^ e = a ∧ σ b = b) → ∃ b ∈ L, b ^ e = a
def local_to_global_polynomial : Prop := ∀ n, ∃ c, 0 < c ∧ ∀ (δ : sq_matrix n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : sq_matrix n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ multiplicative_nonvanishing_on_set (scaling_factor_existence δ) P
def implication_to_local_global : Prop := existence_of_coprime_valuation → finite_witness_existence_derivations_valuations_frobenius → scaling_existence_property → local_to_global_polynomial
def uniform_torsion_bound_p_adic : Prop := ∀ (n r : ℕ) [Fact r.Prime], ∃ c, 0 < c ∧ ∀ (ζ : sq_matrix n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
def submonoid_power_membership : Prop := ∀ (k : filtration_structure_filtration_weight_decomposition) (c N : ℕ), FiniteDimensional ℚ k → 0 < c → 0 < N → ∃ c', 0 < c' ∧
  ∀ (l : ℕ) (G : Submonoid fixed_weight_structure) (E : filtration_structure_filtration_weight_decomposition), l.Prime → FiniteDimensional ℚ E → (∀ σ, stabilizer_of_coloring E σ → σ ∈ G) →
    (∀ ρ, stabilizer_of_coloring k ρ → ∀ σ ∈ G, ρ * σ * ρ⁻¹ ∈ G) → (∀ p (v : rule_entry p), ¬ p ∣ N * l → One v k → v.σ ^ (c * dvd_map c p) ∈ G) →
    ∀ σ, stabilizer_of_coloring k σ → σ ^ c' ∈ G
def implies_submonoid_power_membership_galois_descent_and_valuation_bounds_3 : Prop := existence_of_coprime_valuation → submonoid_power_membership
def multivariate_polynomial_vanishing_periodic : Prop := ∀ (n m : ℕ) (δ : sq_matrix n ℚ) (F : Type) [Field F] [CharZero F] (Q : MvPolynomial (Fin n × Fin n) F), 0 < m →
  (minpoly ℚ δ).Separable → norm_bounded_by_p_adic_valuation_galois_2 3 δ 1 → (∀ j, MvPolynomial.eval (fun i => ((δ ^ (m * j)) i.1 i.2 : F)) Q = 0) →
    ∀ j, MvPolynomial.eval (fun i => ((δ ^ j) i.1 i.2 : F)) Q = 0
def finite_torsion_subsets_from_roots : Prop := ∀ n c : ℕ, Set.Finite {R : Set (Fin n → ℤ) | ∃ (p : ℕ) (f : ℚ[X]) (a : Fin n → ℂ), p.Prime ∧ f.natDegree ≤ n ∧
  (∀ b ∈ f.rootSet ℂ, ‖b‖ = 1 ∧ IsIntegral ℤ (p ^ c * b)) ∧ (∀ i, a i ∈ f.rootSet ℂ) ∧ R = {m | IsOfFinOrder (∏ i, a i ^ m i)}}

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
