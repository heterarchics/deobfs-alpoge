module
public import Proofs.elliptic_invariants_lattice
public import Proofs.weierstrass_poincare_system

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

def theta_modular_covariance : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = scaled_weierstrass_triple k p v τ

def existence_of_beta_sequence_valuation_height_bounds_5 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ teichmuller_ring p) ∧
      qparam_expansion_property p p (fun τ => power_of_twelve_p k p * scaled_weierstrass_triple k p v τ) β

def galois_compatibility_of_beta_valuation_height_bounds_5 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → IsUnit s → σ (std_add_char_zmod p) = std_add_char_zmod p ^ s.val →
    qparam_expansion_property p p (fun τ => power_of_twelve_p k p * scaled_weierstrass_triple k p v τ) β →
    qparam_expansion_property p p (fun τ => power_of_twelve_p k p * scaled_weierstrass_triple k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def eisenstein_relations : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (τ : ℍ),
    scaled_weierstrass_triple 0 p v τ ^ 2 = (modular_j_invariant_ratio τ - 1728) * scaled_weierstrass_triple 1 p v τ ∧
      scaled_weierstrass_triple 0 p v τ ^ 3 = modular_j_invariant_ratio τ * (modular_j_invariant_ratio τ - 1728) * scaled_weierstrass_triple 2 p v τ

def distinct_j_invariants_and_beta_pair : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, weierstrass_p_at_lattice_point p a τ ≠ weierstrass_p_at_lattice_point p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ teichmuller_ring p ∧ β' n ∈ teichmuller_ring p) ∧
      qparam_expansion_property p A (fun τ => p ^ m * eta_quotient_ratio p a b τ) β ∧
      qparam_expansion_property p A (fun τ => p ^ m / eta_quotient_ratio p a b τ) β'

def matrix_factorization_finite_set : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 37 ≤ p → μ.card ≤ 6 → matrix_pair_separation μ →
    IsUnit M'.det →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def sl2z_action_and_coefficient_expansion : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact (1 < p)], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), modular_polynomial_product k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (modular_polynomial_product k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ teichmuller_ring p, β n = l * c) ∧
      qparam_expansion_property p A (fun τ => (modular_polynomial_product k p l (g • τ)).coeff m) β

def weight_transform_law_mod_p : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    weierstrass_p_at_lattice_point p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * weierstrass_p_at_lattice_point p v τ

def beta_difference_divisibility_valuation_height_bounds_5 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      qparam_expansion_property p p (fun τ => power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p ![s, -1] τ) β →
      qparam_expansion_property p p (fun τ => power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (std_add_char_zmod p ^ s.val - std_add_char_zmod p ^ s'.val)

end valuation_height_bounds_3.iterate_bound_arithmetic
