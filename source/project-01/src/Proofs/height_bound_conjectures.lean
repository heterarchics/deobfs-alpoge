import Proofs.derivative_height_bound
import Proofs.height_bound_statements
import Proofs.lattice_height_reduction
import Proofs.hilbert_iris_conj

noncomputable section
namespace bounded_height_framework_2.additive_point_functor
open MvPolynomial NumberField Module Height bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht is_scalar_tower_map)
open Fintype (card)

variable (E : ℕ → ℕ)

def polynomial_height_and_nat_abs_sum : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, bounded_height_number_field_conditions (2 ^ 2 ^ g) (ρ i)) → (∀ k, bounded_height_number_field_conditions g (p k) ∧ bounded_height_number_field_conditions g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      trivial_square_zero_spec ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      has_small_degree_annihilator (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, cauchy_determinant u v' (a w) ≠ 0) → (∀ w, cauchy_determinant u v' (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E g) F

def simple_derivative_bound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  bounded_height_number_field_conditions g Φ → ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
    aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ bounded_height_number_field_conditions (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E g) F

def pair_system_height_bound (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : diophantine_approximation_height_bounds.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), pair_good_condition g P T → pair_orthogonality_condition P T → card B ≤ g ^ 3 → (∀ β i, bounded_rational_expression g P.x (u β i)) →
  (∀ β, P.determinant_ratio (u β) ≠ 0) → ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F),
    all_polys_in_set (G g) P z → (has_small_degree_annihilator (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E g) F

def conjecture_A : Prop := degree_function_properties → ∀ E, auxiliary_height_bound_multivariable E → polynomial_height_and_nat_abs_sum fun g => E ((g + 1) ^ 3) + 1
def conjecture_B : Prop := degree_function_properties → ∀ E G, Monotone G → system_height_bound_height_bound_implication_chain G → polynomial_height_and_nat_abs_sum E →
  simple_derivative_bound fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def conjecture_C_diophantine_approximation_framework_2 : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → skew_product_data system_height_bound_height_bound_implication_chain → conjecture_A → conjecture_B →
  (height_growth_inequalities fun g => 2 ^ (10 * (g + 2) ^ 3)) → height_bound_conjunction_for_g →
  uniform_filtration_lift_structure.auxiliary_singularity_bound fun g => is_scalar_tower_map 3 (10 ^ 26 * (g + 1) ^ 30)
def conjecture_D : Prop := ∀ E a G G', matrix_reduction_relation a G G' → nondeg_jacobian_and_lift G → polynomial_height_and_nat_abs_sum E →
  pair_system_height_bound (fun g => E (2 * (g + 1) ^ 4)) G'
def conjecture_E : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → affine_cover_data_matrix_quadratic_forms.product_absolute_values → affine_cover_data_matrix_quadratic_forms.bad_place_height_formula → skew_product_data nondeg_jacobian_and_lift →
  skew_product_data growth_function_dominance → base_case_implication_number_field_approximation_and_witt_vectors → transfer_number_field_approximation_and_witt_vectors_3 → transfer_number_field_approximation_and_witt_vectors_4 → conjecture_D → conjecture_A → height_bound_conjunction_for_g →
  uniform_filtration_lift_structure.cover_height_bound_statement fun g => is_scalar_tower_map 3 (10 ^ 23 * (g + 1) ^ 60)
def conjecture_F : Prop := degree_function_properties → conjecture_A → height_bound_conjunction_for_g → uniform_filtration_lift_structure.auxiliary_height_bound_single fun g => is_scalar_tower_map 3 (10 ^ 26 * (g + 1) ^ 30)

end bounded_height_framework_2.additive_point_functor
