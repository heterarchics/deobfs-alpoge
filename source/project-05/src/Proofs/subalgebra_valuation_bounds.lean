module
public import Proofs.adjoin_inverse_finitely_generated

@[expose] public section

namespace bounded_height_framework.V.bounded_height_number_field_structure

open diophantine_approximation_height_bounds MvPolynomial

def fg_subalgebra_nonvanishing_eval : Prop :=
  ∀ (P : Pair) (A : Subalgebra ℚ P.K), A.FG →
    ∃ g : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x g ≠ 0 ∧ A ≤ P.adjoin_inverse_eval g

def valuation_product_inequality_height_bounds_valuations : Prop :=
  ∀ (P : Pair) (g h : MvPolynomial (Fin (P.M + 1)) ℚ), aeval P.x (g * h) ≠ 0 → P.adjoin_inverse_eval g ≤ P.adjoin_inverse_eval (g * h)

def valuation_extension_uniqueness_height_bounds_valuations : Prop :=
  ∀ (P : Pair) (g : MvPolynomial (Fin (P.M + 1)) ℚ) (F : Type) [Field F] [CharZero F] (φ ψ : P.adjoin_inverse_eval g →ₐ[ℚ] F),
    (∀ i, φ ⟨P.x i, P.x_i_in_adjoin_inverse_eval g i⟩ = ψ ⟨P.x i, P.x_i_in_adjoin_inverse_eval g i⟩) → φ = ψ

def approximation_monotone_in_subalgebra : Prop :=
  ∀ (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) (U V : P.FinitelyGeneratedSubalgebra f), U.A ≤ V.A →
    ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.height_bound_property m k U d ε err → P.height_bound_property m k V d ε err

def algebraic_independence_implies_algebraicity_height_bounds_valuations_3 : Prop :=
  ∀ (P : Pair) (r : Fin P.n → P.K), AlgebraicIndependent ℚ r →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range r)) P.K

def bounded_degree_polynomial_representation_height_bounds_valuations : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (D : ℕ) (a : Fin (P.M + 1) → Fin (D + 1) → MvPolynomial (Fin N) ℚ),
      aeval P.x g ≠ 0 ∧ (∀ i, f i ∈ P.adjoin_inverse_eval g) ∧ (f 0)⁻¹ ∈ P.adjoin_inverse_eval g ∧
      (∀ i e, (a i e).totalDegree ≤ D) ∧
      (∀ i, (aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)))⁻¹ ∈ P.adjoin_inverse_eval g) ∧
      (∀ i, aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)) ≠ 0) ∧
      ∀ i, ∑ e : Fin (D + 1), aeval (fun j : Fin N => f j.succ / f 0) (a i e) * P.x i ^ (e : ℕ) = 0

end bounded_height_framework.V.bounded_height_number_field_structure
