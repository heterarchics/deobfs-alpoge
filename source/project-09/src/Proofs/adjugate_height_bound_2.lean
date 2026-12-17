import Proofs.growth_tower_bounds

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound

open NumberField Height MvPolynomial Module

def antidiagonal_finsupp (q D : ℕ) : Finset (Fin q →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple q D).map Finsupp.equivFunOnFinite.symm.toEmbedding

def antidiagonal_card_bound_prop : Prop :=
  ∀ q D : ℕ, (∀ μ : Fin q →₀ ℕ, μ ∈ antidiagonal_finsupp q D ↔ μ.degree = D) ∧ (0 < q → (antidiagonal_finsupp q D).card ≤ (D + 1) ^ (q - 1))

def homogeneous_span_prop : Prop :=
  homogeneous_ideal_membership_height_bound_growth_functions → ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (f : ι → MvPolynomial (Fin q) F),
    0 < q → (∀ a, (f a).IsHomogeneous m) →
    (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous (power_tower_base q m) →
      g ∈ Submodule.span F (Set.range fun p : antidiagonal_finsupp q (power_tower_base q m - m) × ι => monomial p.1.1 1 * f p.2)

def coefficient_extraction_linear_map : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F), (∀ b, (e b).IsHomogeneous D) →
    (∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) →
    ∃ if_then_pick : antidiagonal_finsupp q D → β, (Matrix.of fun μ ν : antidiagonal_finsupp q D => (e (if_then_pick μ)).coeff ν).det ≠ 0

def coeff_matrix_cramer_prop : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F) (if_then_pick : antidiagonal_finsupp q D → β),
    (∀ b, (e b).IsHomogeneous D) → ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D →
      C (Matrix.of fun μ ν : antidiagonal_finsupp q D => (e (if_then_pick μ)).coeff ν).det * g =
        ∑ μ, C (Matrix.vecMul (fun ν : antidiagonal_finsupp q D => g.coeff ν)
          (Matrix.of fun μ ν : antidiagonal_finsupp q D => (e (if_then_pick μ)).coeff ν).adjugate μ) * e (if_then_pick μ)

def adjugate_height_bound_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S κ : Type) [Fintype S] [DecidableEq S] [Fintype κ] (M : Matrix S S F)
    (c : κ → F), (∀ i j, M i j = 0 ∨ ∃ k, M i j = c k) → M.det ≠ 0 →
    logHeight (fun p : S × S => M.adjugate p.1 p.2) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) * logHeight c + 2 * finrank ℚ F * (Fintype.card S : ℝ) ^ 2

def monomial_eval_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q D : ℕ) (x : Fin q → F),
    logHeight (fun μ : antidiagonal_finsupp q D => eval x (monomial μ.1 (1 : F))) ≤ D * logHeight x

def monomial_eval_nonvanishing_and_degree_bounds : Prop :=
  homogeneous_ideal_membership_height_bound_growth_functions → antidiagonal_card_bound_prop → homogeneous_span_prop → coefficient_extraction_linear_map → coeff_matrix_cramer_prop → adjugate_height_bound_2 → monomial_eval_height_bound →
    homogeneous_evaluation_height_bound

end bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound
