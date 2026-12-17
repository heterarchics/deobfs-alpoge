import Proofs.auxiliary_polynomial_height
import Proofs.abc_bounded_height_conjecture

namespace bounded_height_framework.height_bound_statements
def tower_exponent_base (q n : ℕ) : ℕ := (2 * n + 4) ^ 4 ^ (q + 1)
def tower_exponent_specialized (n : ℕ) : ℕ := tower_exponent_base (2 * n + 1) (6 * n + 6) ^ 4
end bounded_height_framework.height_bound_statements

noncomputable section
namespace bounded_height_framework.height_bound_statements
open NumberField Height MvPolynomial Module derivation_interpolation_data

def good_section_condition_height_bound_statements {F ι τ : Type} [Field F] [Fintype τ] {Λ : Set τ} (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (ρ : ι → MvPolynomial τ F) : Prop :=
  ∀ x y : τ → AlgebraicClosure F, x ≠ 0 → (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) → busemann_retraction_structure ρ x y →
    (∀ a b c, x c ^ (s.W + s.k) * s.gen_element_of_index_schanuel_main_existence a b x y = x b ^ (s.W + s.k) * s.gen_element_of_index_schanuel_main_existence a c x y) ∧
      ∀ a b (t : AlgebraicClosure F), s.gen_element_of_index_schanuel_main_existence a b x (y + t • x) = s.gen_element_of_index_schanuel_main_existence a b x y

def height_bounded_by (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → zero_and_unit_vectors ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n → good_section_condition_height_bound_statements s ρ →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.auxiliary_polynomial_properties ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ chart_height (fun _ => ()) Λ z +
        A n * (polynomial_log_height ρ + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def bounded_height_for_all_epsilon : Prop := ∃ A C, height_bounded_by True Set.univ A C C
def adelic_transcendence_setup : Prop := ∀ d, ∃ A C, height_bounded_by True {d} A (fun _ _ => 1) C
def reduction_axioms : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧ height_bounded_by False Set.univ A C C
def algebraic_number_theory_minkowski : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), height_bounded_by True Set.univ A (fun n _ => B n) C

def coefficient_degree_bounds : Prop := ∀ (q n : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F]
  (f P : MvPolynomial (Fin (q + 1)) F) (ρ : ι → MvPolynomial (Fin (q + 1)) F) (H : ℝ),
  Fintype.card ι ≤ (n + 1) ^ (q + 1) → (finSuccEquiv F q f).Monic → f.totalDegree = (finSuccEquiv F q f).natDegree →
    f.totalDegree ≤ n → P.totalDegree ≤ n → (∀ i, (ρ i).totalDegree ≤ n) → (∀ α, diophantine_approximation_height_bounds.ht (f.coeff α) ≤ H) →
    (∀ i α, diophantine_approximation_height_bounds.ht ((ρ i).coeff α) ≤ H) →
    (∃ x : Fin (q + 1) → AlgebraicClosure F, aeval x f = 0 ∧ (∀ i, aeval x (ρ i) = 0) ∧ aeval x P ≠ 0) →
    ∃ (ρ' : Set (MvPolynomial (Fin q) F)) (P' : MvPolynomial (Fin q) F), P'.totalDegree ≤ 2 * n ^ 2 ∧
      (∀ g ∈ ρ', g.totalDegree ≤ 2 * n ^ 2 ∧ ∀ α, diophantine_approximation_height_bounds.ht (g.coeff α) ≤ (n + 2) ^ (2 * q + 8) * (H + 1)) ∧
      (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ', aeval x g = 0) ∧ aeval x P' ≠ 0) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] (x : Fin q → L), (∀ g ∈ ρ', aeval x g = 0) → aeval x P' ≠ 0 →
        ∃ ξ : L, aeval (Fin.cons ξ x : Fin (q + 1) → L) f = 0 ∧ (∀ i, aeval (Fin.cons ξ x : Fin (q + 1) → L) (ρ i) = 0) ∧
          aeval (Fin.cons ξ x : Fin (q + 1) → L) P ≠ 0

def height_bound_via_field_extension : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, diophantine_approximation_height_bounds.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (x : Fin q → L), finrank F L ≤ tower_exponent_base q n ∧
      IntermediateField.adjoin F (Set.range x) = ⊤ ∧ (∀ i, diophantine_approximation_height_bounds.ht (x i) ≤ tower_exponent_base q n * (H + 1)) ∧
      (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0
def main_implies_height_bound_extension : Prop := coefficient_degree_bounds → height_bound_via_field_extension

def linear_functional_height_bound : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, diophantine_approximation_height_bounds.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ φ : MvPolynomial (Fin q) F →ₗ[F] F, φ P ≠ 0 ∧
      (∀ α : Fin q →₀ ℕ, α.degree ≤ n → diophantine_approximation_height_bounds.ht (φ (monomial α 1)) ≤ (q + n + 1) * tower_exponent_base q n ^ 3 * (H + 1)) ∧
      ∀ Q, (∀ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) → aeval x Q = 0) → φ Q = 0
def height_bound_extension_implies_linear_functional : Prop := height_bound_via_field_extension → linear_functional_height_bound

def schanuel_step_sieve_bound : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ), Fintype.card τ ≤ n → (∀ i, (ρ i).totalDegree ≤ n) →
    s.m ≤ n → s.W ≤ n → s.k ≤ n → good_section_condition_height_bound_statements s ρ → ∃ s' : auxiliary_polynomial_data_height_bound_growth_functions F Λ, s'.m = s.m ∧ s'.W = s.W ∧ s'.k = s.k ∧
      good_section_condition_height_bound_statements s' ρ ∧ polynomial_log_height s'.σ ≤ tower_exponent_specialized n * (polynomial_log_height ρ + finrank ℚ F) ∧
      ∀ a, ∃ c : Fin s'.N → F, ∀ b, s.σ (a, b) = ∑ a', c a' • s'.σ (a', b)
def linear_functional_implies_sieve_bound : Prop := linear_functional_height_bound → schanuel_step_sieve_bound

def sieve_bound_implies_main_result_prop : Prop := schanuel_step_sieve_bound → ∀ zero_and_unit_vectors 𝒟 A B C, main_height_inequality_hypothesis zero_and_unit_vectors 𝒟 A B C →
  height_bounded_by zero_and_unit_vectors 𝒟 (fun n => A n * (tower_exponent_specialized n + 1)) B C

end bounded_height_framework.height_bound_statements
