module
public import Proofs.cardinality_bound_propositions
public import Proofs.bounded_counting_height
public import Proofs.prime_ideal_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data bounded_height_framework.divisor_bound_lattice_geometry.pair_nonvanishing_indexed_family bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound

def pair_index_map_lattice_point_cardinality_bounds : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

def variable_type_map : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 10 :=
  ![![.inr 0, .inl 0, .inl 1], ![.inl 0, .inr 0, .inl 1], ![.inl 0, .inl 1, .inr 0]]

def polynomial_system (c : Fin 3) : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ :=
  let y : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun i => X (.inr (variable_type_map c i))
  let w : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun k => X (.inr (.inr k))
  let z : Fin 4 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun j => X (.inl j)
  ![y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - z 0,
    w 1 - y 0 + z 1, w 2 - y 1 + z 2, w 3 - y 2 + z 3,
    w 4 - y 0 - 1, w 5 - y 1 - 1, w 6 - y 2 - 1,
    w 7 - y 0 + z 1 - 1, w 8 - y 1 + z 2 - 1, w 9 - y 2 + z 3 - 1]

def parameter_vector (m : ℕ) (x₀ : Fin 3 → ℤ) : Fin 4 → ℚ := ![(m : ℚ), x₀ 0, x₀ 1, x₀ 2]

def evaluation_vector_lattice_point_cardinality_bounds (c : Fin 3) (x x₀ : Fin 3 → ℤ) : Fin 2 ⊕ Fin 10 → ℤ :=
  Sum.elim (fun a => x (pair_index_map_lattice_point_cardinality_bounds c a))
    ![x c, x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, x 0 + 1, x 1 + 1, x 2 + 1,
      x 0 - x₀ 0 + 1, x 1 - x₀ 1 + 1, x 2 - x₀ 2 + 1]

def existence_conjecture : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ), squared_norm x = m → x c ≠ 0 →
  ∃ v, implicit_point_condition (polynomial_system c) (parameter_vector m x₀) (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v

def evaluation_vector_indices : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ) (ρ : ℝ), 0 < m → 1 ≤ ρ → squared_norm x = m →
  vector_gcd x = 1 → (∀ i, |x i| ≤ |x c|) → (∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) →
    ∀ v, implicit_point_condition (polynomial_system c) (parameter_vector m x₀) (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v →
      ∃ (I : Fin 2 → Fin 2 ⊕ Fin 10) (b : Nat.Primes → Fin 2 → Fin 2 ⊕ Fin 10),
        cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v I ≠ 0 ∧
        (∀ q, cauchy_determinant (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v (b q) ≠ 0) ∧
        Real.log m / 2 - 2 * Real.log ρ - 1 ≤ height_bound_expression_height_bound_equivalence (parameter_vector m x₀) (fun l => (evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℚ)) v I b

def polynomial_degree_leading_coeff : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ)
  (y : Fin (2 + 10) → ℤ), ¬ has_nontrivial_univariate_representative (kernel_ideal (polynomial_system c) (parameter_vector m x₀) H) y

def sphere_polynomial_ideal : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ), H ≠ 0 →
  ringKrullDim (MvPolynomial (Fin (2 + 10)) ℚ ⧸ Ideal.span (kernel_ideal (polynomial_system c) (parameter_vector m x₀) H)) ≤ 1

def base_threshold (δ : ℝ) : ℕ := ⌈40 / min δ (1 / 4)⌉₊ + 40

def growth_bound_lattice_point_cardinality_bounds (G : ℕ → ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.exp ((4 + 4 * G (base_threshold δ + 1)) / min δ (1 / 4))⌉₊ +
    ⌈((6 * G (G (base_threshold δ) + base_threshold δ) + 6 : ℕ) : ℝ) ^ (2 / δ)⌉₊

def ball_containment_properties : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → unconditional_height_bound_implicit_height_bound_framework G → bounded_counting_function G → main_counting_proposition → existence_conjecture →
  evaluation_vector_indices → polynomial_degree_leading_coeff → sphere_polynomial_ideal → small_set_cardinality_bound (growth_bound_lattice_point_cardinality_bounds G)

def lift_bound_property : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ, ⌈threshold_function_definition (growth_bound_lattice_point_cardinality_bounds G) (1 / (n + 1))⌉₊ ≤ G' n

def monotone_property : Prop := ∀ K K' : ℕ → ℕ, (∀ n, K n ≤ K' n) → general_cardinality_bound K → general_cardinality_bound K'

def main_implication_lattice_point_cardinality_bounds : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → unconditional_height_bound_implicit_height_bound_framework G → bounded_counting_function G → general_cardinality_bound G'

theorem main_implication_proof (divisors : Pair.prime_power_epsilon_bounds) (finsupp_from_box : partition_into_bounded_classes) (eleven_fold_iterate_satisfies_approximation : main_implication_proposition_lattice_point_cardinality_bounds)
    (valuation_divisibility_criterion_valuation_membership_derivation : second_implication_proposition) (count : main_counting_proposition) (vertical : existence_conjecture) (score : evaluation_vector_indices)
    (forall_transfer : polynomial_degree_leading_coeff) (ker_eval_power_saturation : sphere_polynomial_ideal) (lower_bound_on_true_count : ball_containment_properties) (le : lift_bound_property)
    (mono : monotone_property) : main_implication_lattice_point_cardinality_bounds := fun G G' lift fibre to_multilinear_map =>
  mono _ G' (le G G' lift) (final_bound_theorem divisors finsupp_from_box (growth_bound_lattice_point_cardinality_bounds G)
    (lower_bound_on_true_count G lift.1 fibre to_multilinear_map count vertical score forall_transfer ker_eval_power_saturation) eleven_fold_iterate_satisfies_approximation valuation_divisibility_criterion_valuation_membership_derivation)

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
