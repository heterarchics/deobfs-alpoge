module
public import Proofs.height_spectrum_wronskian
public import Proofs.height_bound_conjecture_2

@[expose] public section

namespace valuation_height_bounds_4.derivation_fraction_ring_extension

open diophantine_approximation_height_bounds MvPolynomial Module

def dual_basis_exists_for_embedding : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K),
    surjective_quotient_presentation ⊥ ψ → ∃ shift_deriv : Basis (Fin 2) K (Derivation ℚ K K),
      ∀ a b, shift_deriv a (ψ (X b)) = if a = b then 1 else 0

def dual_basis_implication_chain : Prop :=
  derivation_extends_to_fraction_ring_derivation_fraction_ring_extension_3 → derivation_vanishes_on_adjoin_derivation_fraction_ring_extension_3 → variables_generate_field →
    dual_basis_exists_for_embedding

def pair_ratio_property : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → (∀ i, ∑ k, (l i k : Q.K) * Q.x k ≠ 0) →
    ∀ u : Fin Q.n → Fin q × Fin q, Q.decomposition_property 1 0 (Q.determinant_ratio fun a =>
      (∑ k, (l (u a).1 k : Q.K) * Q.x k) / ∑ k, (l (u a).2 k : Q.K) * Q.x k)

def pair_log_bound : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ) (y : Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → Nonempty (Fin Q.r) → y 0 ≠ 0 →
    Finset.univ.gcd y = 1 → (∀ i, ∑ k, l i k * y k ≠ 0) →
    Q.defect_sum (fun k => (y k : ℚ) / y 0) ≤ Real.log (radical_diophantine_approximation_height_bounds (∏ i, ∑ k, l i k * y k).natAbs)

def derivation_determinant_formula_derivation_fraction_ring_extension : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s t : K) (shift_deriv : Basis (Fin 2) K (Derivation ℚ K K)),
    (∀ a, shift_deriv a s = if a = 0 then 1 else 0) → (∀ a, shift_deriv a t = if a = 1 then 1 else 0) →
    ∀ a b c : Fin 3 → ℤ, (a 0 + a 1 * s + a 2 * t : K) ≠ 0 → (b 0 + b 1 * s + b 2 * t : K) ≠ 0 →
      (c 0 + c 1 * s + c 2 * t : K) ≠ 0 →
      wronskian_determinant_wronskian_derivations shift_deriv ![(b 0 + b 1 * s + b 2 * t : K) / (a 0 + a 1 * s + a 2 * t),
          (c 0 + c 1 * s + c 2 * t : K) / (a 0 + a 1 * s + a 2 * t)] id =
        ((Matrix.of ![a, b, c]).det : K) /
          ((a 0 + a 1 * s + a 2 * t) * (b 0 + b 1 * s + b 2 * t) * (c 0 + c 1 * s + c 2 * t))

def homogeneous_lift_nonvanishing : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 → ∃ (H : MvPolynomial (Fin 3) ℤ) (e : ℕ), H ≠ 0 ∧
    H.IsHomogeneous e ∧ ∀ x : Fin 3 → ℤ, x 0 ≠ 0 → eval x H ≠ 0 →
      eval ![(x 1 : ℚ) / x 0, (x 2 : ℚ) / x 0] G ≠ 0

def main_implication_chain_derivation_fraction_ring_extension : Prop :=
  prime_ideal_quotient_field_exists_derivation_fraction_ring_extension → variables_generate_field → finite_subalgebra_evaluation → dual_basis_exists_for_embedding →
    pair_ratio_property → pair_log_bound → derivation_determinant_formula_derivation_fraction_ring_extension → homogeneous_lift_nonvanishing →
    hensel_lift_transcendence.log_height_formula_height_bound_conjecture_chain_2 → hensel_lift_transcendence.hypothesis_implies_main_bound

end valuation_height_bounds_4.derivation_fraction_ring_extension
