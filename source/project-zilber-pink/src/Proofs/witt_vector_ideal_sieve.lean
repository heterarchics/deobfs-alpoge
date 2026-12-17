import Proofs.uniform_bounded_degree
import Proofs.witt_vector_approximation_8
import Proofs.specialization_height_bound
import Proofs.height_bound_growth

noncomputable section
namespace bounded_height_framework.independent_pair_structure
open entropy_decomposition_determinant MvPolynomial NumberField Height Module diophantine_approximation_height_bounds V V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (presentation_data_descent_data_frobenius_lifting)

def bounded_element_existence_witt_vector_approximation_framework_2 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def ideal_power_valuation_bounds : Prop := approximation_by_ring_integers → finite_place_valuation_property → bounded_element_existence_witt_vector_approximation_framework_2

def unit_and_place_construction : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B)
  (l D c W A : ℕ), 0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B), finrank ℚ F = d → (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → combinatorial_data_structure Φ B s) (b' : FinitePlace F → combinatorial_data_structure Φ B s),
      (∀ j, ht (u j : F) ≤ C * (1 + ∑ f, logHeight₁ (v f) + Real.log |(discr F : ℝ)|)) ∧
      (∀ w, (a' w).valid_params_structure l c W A ∧ ∀ i, w ((a' w).sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).valid_params_structure l c W A ∧ ∀ i, w ((b' w).sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      l * height_sum_diophantine_approximation_framework_2_2 (fun β => (v (𝓜.real_to_complex β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + 1) ≤
        logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a' b'
def main_implication_chain_witt_vector_approximation_framework : Prop :=
  height_bound_by_places_height_bound_assembly_2 → finite_place_valuation_property → bounded_element_existence_witt_vector_approximation_framework_2 → local_height_estimate → height_of_integer_bound_height_bound_assembly_2 → unit_and_place_construction

def ideal_sieve_bound : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e M : ℕ,
    ∀ (𝒞 : Set (combinatorial_data_structure Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → ideal_witt_vector_condition 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → combinatorial_data_structure Φ B s) (b : FinitePlace F → combinatorial_data_structure Φ B s),
          1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C' * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → eval_at_derivation c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 →
          (∀ f, eval_at_derivation c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).sub_fin_succ 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).sub_fin_succ 𝓜 v u i) ≤ 1) →
          d * J + M * Real.log |(discr F : ℝ)| ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a b →
          height_bound_exists_diophantine_approximation_framework_2 e (r * J) t
def implies_ideal_sieve_from_hypotheses : Prop :=
  graded_valuation_witt_vectors.combined_decomposition_perturbation_property → mv_polynomial_constructions → height_bound_by_places_height_bound_assembly_2 → (uniform_height_bound_witt_vector_approximation_framework fun _ _ _ => True) → ideal_sieve_bound

def ideal_sieve_simplified : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ, ∀ d : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 ≤ ρ * J →
          ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          eval_at_derivation c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 → (∀ f, eval_at_derivation c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            height_sum_diophantine_approximation_framework_2_2 (fun β => (v (𝓜.real_to_complex β))⁻¹) (fun β i => v (𝓜.fr β i)) a b → height_bound_exists_diophantine_approximation_framework_2 e (r * J) t
def implies_simplified_sieve_from_hypotheses : Prop :=
  existence_of_parameters_height_bound_assembly → ideal_sieve_bound → finiteness_of_valid_configurations → unit_and_place_construction → height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → ideal_sieve_simplified

def generalized_sieve_bound : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ,
      ∀ d : ℕ, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          height_bound_exists_diophantine_approximation_framework_2 e (c * J) fun i => z.val (X.T i)
def implies_generalized_sieve_from_hypotheses : Prop := integral_over_ideal.exists_presentation_x → ideal_sieve_simplified → generalized_sieve_bound

def pair_height_inequality_witt_vector_approximation_framework : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.determinant_ratio (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (M : ℕ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : valuation_data_diophantine_approximation_framework_2 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + M * Real.log |(discr F : ℝ)| + C
def implies_pair_height_from_hypotheses : Prop := dual_exists → gamma_sequence_quadratic_weight → generalized_sieve_bound → pair_height_inequality_witt_vector_approximation_framework

def pair_height_implies_final : Prop := pair_height_inequality_witt_vector_approximation_framework → uniform_bounded_degree_prop
def existence_of_approximation_data_witt_vector_approximation_framework : Prop := decomposition_data_divisor_weight_renamings.place_decomposition_height_bound_height_bound_growth_functions_2 → pair_height_inequality_witt_vector_approximation_framework →
  ∃ (e B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), decomposition_data_divisor_weight_renamings.main_height_bound_statement_height_bound_growth_functions_2 True Set.univ e (fun n _ => B n) C

end bounded_height_framework.independent_pair_structure
