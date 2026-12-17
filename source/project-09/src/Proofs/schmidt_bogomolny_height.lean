import Proofs.height_bound_statements
import Proofs.height_bound_growth
import Proofs.projective_nullstellensatz

namespace bounded_height_framework.height_bound_counting_lift
def ack_growth_function (g : ℕ) : ℕ := ack 12 (g + 5)
def scaled_ackermann_bound (n : ℕ) : ℕ := n * decomposition_data_divisor_weight_renamings.ratio_mod_p ack_growth_function n
def lifted_ackermann_bound (n d : ℕ) : ℕ := n * decomposition_data_divisor_weight_renamings.lift ack_growth_function (fun g d => ack_growth_function (g + d)) n d
end bounded_height_framework.height_bound_counting_lift

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open NumberField Height MvPolynomial Module effective_nullstellensatz_projective

def schmidt_bogomolny_height_bound (c : ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) (𝒟 : Set ℕ) : Prop :=
  ∀ (n r : ℕ) (k ι : Type) [Field k] [NumberField k] [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (g : MvPolynomial (Fin (r + 1)) k) (s : auxiliary_polynomial_data_height_bound_growth_functions ρ), s.auxiliary_system_proves_collinearity g → Fintype.card ι ≤ n → r + 1 ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → 2 * s.m + s.M ≤ n →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), finrank ℚ F ∈ 𝒟 →
      (∀ i, aeval z (ρ i) = 0) → aeval z g ≠ 0 →
        logHeight z ≤ A n * (finrank k F * (decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family ρ + c * decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family fun p : Fin s.N × Fin (r + 1) =>
          s.σ p.1 p.2) + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def jacobi_extension_height : Prop := ∀ zero_and_unit_vectors 𝒟 A B C,
  (decomposition_data_divisor_weight_renamings.main_height_inequality_hypothesis zero_and_unit_vectors 𝒟 A B C → schmidt_bogomolny_height_bound 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟) ∧
  (height_bound_statements.height_bounded_by zero_and_unit_vectors 𝒟 A B C → schmidt_bogomolny_height_bound 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟)
def height_bound_implies_roth_type_finiteness : Prop := ∀ c A B C, schmidt_bogomolny_height_bound c A B C Set.univ → projective_finiteness_of_solutions

def computability_and_bound_conjunction : Prop := Computable scaled_ackermann_bound ∧ Computable₂ lifted_ackermann_bound ∧
  schmidt_bogomolny_height_bound 1 scaled_ackermann_bound lifted_ackermann_bound lifted_ackermann_bound Set.univ

theorem bound_from_main_hypothesis (of : jacobi_extension_height) (named : decomposition_data_divisor_weight_renamings.equal_sums_powers_main) (bound : decomposition_data_divisor_weight_renamings.empty_set_weighted_determinant)
    (h : elimination_height_bounds.growth_valuation_discriminant_bounds ack_growth_function fun g d => ack_growth_function (g + d)) :
    schmidt_bogomolny_height_bound 1 scaled_ackermann_bound lifted_ackermann_bound lifted_ackermann_bound Set.univ :=
  (of _ _ _ _ _).1 (named _ _ _ _ _ (bound _ _ h)).1

end bounded_height_framework.height_bound_counting_lift
