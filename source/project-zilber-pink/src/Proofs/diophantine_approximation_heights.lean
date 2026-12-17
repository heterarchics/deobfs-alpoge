import Proofs.witt_filtration_axioms
import Proofs.height_bound_assembly
import Proofs.valuation_polynomial_eliminability
import Proofs.height_bound_algebraic_independence
import Proofs.specialization_height_bound
import Proofs.scaled_integral_points
import Proofs.bounded_error_growth

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open MvPolynomial NumberField Module Height bounded_height_framework.V height_bound_monomial_system
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.height_bound_implications.Core (presentation_data_descent_data_frobenius_lifting)
open bounded_height_framework.V.height_bound_assembly (combinatorial_data_structure ideal_witt_vector_condition)
open bounded_height_framework.V.height_bound_algebraic_independence (pair_nonvanishing_indexed_family scaling vanishing_with_nonvanishing_polynomial bounded_algebraic_independence_condition compactness_condition)

def height_bound_threshold (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + normalized_log_discriminant_algebraic_number_theory_minkowski F

def main_height_bound_statement_witt_vector_valuation_filtration_2 {γ σ ν ζ φ : Type} (𝒜 : group_action_separation_structure γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    height_bound_threshold B F ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → eval_at_derivation c t 𝒜.D ≠ 0 → poly_eval_via_split_hom c t ϑ 𝒜.W = 0 → (∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (poly_eval_via_split_hom c t ϑ (𝒜.z (b w) i) / eval_at_derivation c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (poly_eval_via_split_hom c t ϑ (𝒜.z (a v) i) / eval_at_derivation c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_at_derivation c t 𝒜.D) a b →
    height_bound_exists_diophantine_approximation_framework_2 e (r * J) fun l => t (.inl l)

def implies_approximation_for_degree (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : group_action_separation_structure γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.coordinate_complexity_bound I → 𝒜.frobenius_splitting_condition I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, main_height_bound_statement_witt_vector_valuation_filtration_2 𝒜 I e δ C

def pi_transcendence_via_valuation : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ log_house u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * height_bound_constant_def F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def infinite_place_height_bound_number_field_height_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * height_bound_constant_def F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def unit_group_approximation : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → combinatorial_data_structure Φ B s) (b' : FinitePlace F → combinatorial_data_structure Φ B s),
      (∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * height_bound_constant_def F) ∧
      (∀ w, (a' w).valid_params_structure l c W A ∧ ∀ i, w ((a' w).sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).valid_params_structure l c W A ∧ ∀ i, w ((b' w).sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      l * height_sum_diophantine_approximation_framework_2_2 (fun β => (v (𝓜.real_to_complex β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * (3 * (∑ f, logHeight₁ (v f)) / A + 3 * finrank ℚ F) ≤
        logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a' b'

def main_height_bound_witt : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (combinatorial_data_structure Φ B s)) (l D p₀ : ℕ) (C' : ℝ), 𝒞.Finite → ideal_witt_vector_condition 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → combinatorial_data_structure Φ B s) (b : FinitePlace F → combinatorial_data_structure Φ B s),
      height_bound_threshold B' F ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → eval_at_derivation c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 →
      (∀ f, eval_at_derivation c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).sub_fin_succ 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).sub_fin_succ 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a b → height_bound_exists_diophantine_approximation_framework_2 e (r * J) t

def simplified_approximation_property : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), height_bound_threshold B' F ≤ ρ * J →
      ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      eval_at_derivation c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 → (∀ f, eval_at_derivation c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => (v (𝓜.real_to_complex β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        height_bound_exists_diophantine_approximation_framework_2 e (r * J) t

def matrix_word_data : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → height_bound_threshold B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
        height_bound_exists_diophantine_approximation_framework_2 e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : diophantine_approximation_height_bounds.Pair} (𝒰 : pair_nonvanishing_indexed_family P)
def height_bound_condition_height_bound_generator_system (ε ρ : ℝ) (B : ℕ) {F : Type} [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) : Prop :=
  height_bound_threshold B F ≤ ρ * scaling P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
def ideal_height_property (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ) : Prop :=
  ∃ G : Finset P.K, ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) (c : γ → F),
    (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * scaling P z) → vanishing_with_nonvanishing_polynomial I h c (fun i => z.val (𝒰.gen i)) →
    ¬ height_bound_condition_height_bound_generator_system 𝒰 ε ρ B z
def ideal_degree_implication (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ),
    bounded_algebraic_independence_condition I h s → ideal_height_property 𝒰 ε I h
end Descent

def main_height_bound_statement_number_field_height_approximation : Prop := ∀ (P : diophantine_approximation_height_bounds.Pair) (𝒰 : pair_nonvanishing_indexed_family P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : transcendence_data_diophantine_approximation_framework_2) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (z₀ : valuation_data_diophantine_approximation_framework_2 P.K F) (z : valuation_data_diophantine_approximation_framework_2 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * scaling P z₀) → height_bound_condition_height_bound_generator_system 𝒰 ε ρ B z₀ →
          height_bound_exists_diophantine_approximation_framework_2 e (η * scaling P z₀) fun i => z.val (X.T i)
def inductive_step_property_number_field_height_approximation : Prop := ∀ (P : diophantine_approximation_height_bounds.Pair) (𝒰 : pair_nonvanishing_indexed_family P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  ideal_degree_implication 𝒰 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ), I.IsPrime → compactness_condition I 𝒰.gen → h ∉ I → bounded_algebraic_independence_condition I h (s + 1) →
      ∃ h' ∉ I, ideal_height_property 𝒰 ε I h'
def base_approximation_holds : Prop := ∀ (P : diophantine_approximation_height_bounds.Pair) (𝒰 : pair_nonvanishing_indexed_family P), ∀ ε > (0 : ℝ), ∀ s : ℕ, ideal_degree_implication 𝒰 ε s
def bounded_ratio_estimate : Prop := ∀ (P : diophantine_approximation_height_bounds.Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.determinant_ratio (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (B' : ℕ), ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * height_error_bound B' F

def degree_function_properties : Prop := ∀ (F : Type) [Field F] [NumberField F], height_bound_threshold 1 F = height_bound_constant_def F ∧
  ∀ B : ℕ, 1 ≤ height_bound_threshold B F ∧ height_error_bound B F = B * height_bound_threshold B F ∧ ∀ B', B ≤ B' → height_bound_threshold B F ≤ height_bound_threshold B' F
def triviality_implies_triviality : Prop := group_action_separation_structure.symmetric_polynomial_identity → group_action_separation_structure.infinite_place_bounds → group_action_separation_structure.uniform_witt_lift_bound → implies_approximation_for_degree (· = 1) →
  implies_approximation_for_degree fun _ => True
def approximation_constant_bounds : Prop := approximation_property_algebraic_number_theory_minkowski → pi_transcendence_via_valuation
def finite_place_integral_bound : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → infinite_place_height_bound_number_field_height_approximation
def combined_height_bound_implication_height_bound_assembly : Prop := height_bound_assembly.height_bound_by_places_height_bound_assembly_2 → height_bound_assembly.finite_place_valuation_property → height_bound_assembly.local_height_estimate → pi_transcendence_via_valuation → infinite_place_height_bound_number_field_height_approximation →
  unit_group_approximation
def formula_condition_prop : Prop := degree_function_properties → graded_valuation_witt_vectors.combined_decomposition_perturbation_property → height_bound_assembly.mv_polynomial_constructions → height_bound_assembly.height_bound_by_places_height_bound_assembly_2 →
  (implies_approximation_for_degree fun _ => True) → main_height_bound_witt
def combined_implication_3 : Prop := degree_function_properties → height_bound_assembly.existence_of_parameters_height_bound_assembly → main_height_bound_witt → height_bound_assembly.finiteness_of_valid_configurations → unit_group_approximation → simplified_approximation_property
def singleton_degree_approximation : Prop := degree_function_properties → integral_over_ideal.exists_presentation_x → simplified_approximation_property → matrix_word_data
def first_chain_implication : Prop := degree_function_properties → height_bound_algebraic_independence.adjoin_height_bound → height_bound_algebraic_independence.logheight_one_bound → height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence →
  gamma_sequence_quadratic_weight → matrix_word_data → main_height_bound_statement_number_field_height_approximation
def second_chain_implication : Prop := degree_function_properties → height_bound_algebraic_independence.specialization_extension_height_bound_algebraic_independence_3 → height_bound_algebraic_independence.algebraicity_preservation →
  height_bound_algebraic_independence.algebraic_dependence_transfer_height_bound_algebraic_independence → height_bound_algebraic_independence.prime_ideal_specialization → main_height_bound_statement_number_field_height_approximation → inductive_step_property_number_field_height_approximation
def third_chain_implication : Prop := degree_function_properties → inductive_step_property_number_field_height_approximation → base_approximation_holds
def prop_chain_1 : Prop := degree_function_properties → height_bound_algebraic_independence.adjoin_height_bound → height_bound_algebraic_independence.logheight_one_bound → height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → base_approximation_holds →
  bounded_ratio_estimate
def prop_chain_2 : Prop := properties_algebraic_number_theory_minkowski → height_bound_specialization.eval_ratio_polynomial_multiplicative → height_bound_specialization.specialization_height_bound_height_bound_specialization → height_bound_specialization.product_absolute_values →
  height_bound_specialization.bad_place_height_formula → bounded_ratio_estimate → bounded_error_with_log_growth_algebraic_number_theory_minkowski
def prop_chain_3 : Prop := bound_by_factorial_log_discriminant_algebraic_number_theory_minkowski_2 → bounded_error_with_log_growth_algebraic_number_theory_minkowski → bounded_error_with_linear_growth

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
