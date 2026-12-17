module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
open scoped Polynomial

abbrev lie_adjoint_and_bilinear_forms : Type := MvPolynomial (Fin 2) ℚ

def ev (f : lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def val (f : lie_adjoint_and_bilinear_forms) (z : ℤ × ℤ) : ℚ := ev f ((z.1 : ℚ), (z.2 : ℚ))

def range_not_natural_numbers : Prop := ∀ f : lie_adjoint_and_bilinear_forms, Set.range (val f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def value_set_density_bound (f : lie_adjoint_and_bilinear_forms) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def bounded_below_implies_density_bound_hilbert_irreducibility_main_3 : Prop := ∀ f : lie_adjoint_and_bilinear_forms, BddBelow (Set.range (val f)) → value_set_density_bound f

def mv_poly_pairing_uniqueness_hilbert_irreducibility_main_3 : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def no_bivariate_polynomial_bijects_to_rationals : Prop := ∀ f : lie_adjoint_and_bilinear_forms, ¬ Set.BijOn (val f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

def S_bound (z : ℤ × ℤ) : ℝ := 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)|

def wronskian_subgrowth_bound : Prop := ∀ (g₁ g₂ : lie_adjoint_and_bilinear_forms) (ε : ℝ), 0 < ε → ∃ (H : lie_adjoint_and_bilinear_forms) (C : ℝ), H ≠ 0 ∧ ∀ z, val H z ≠ 0 →
  |(val (pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂) z : ℝ)| ≤ C * S_bound z ^ ε * |(val (g₁ * g₂) z : ℝ)|

def subvariety_point_count_bound : Prop := ∀ (H : lie_adjoint_and_bilinear_forms) (ε : ℝ), H ≠ 0 → 0 < ε → ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (ℤ × ℤ),
  (∀ z ∈ T, S_bound z ≤ Y ∧ val H z = 0 ∧ ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
    p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧ aeval ![p, q] H = 0) → (T.card : ℝ) ≤ C * Y ^ ε

def bounded_value_set_cardinality (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)) : Prop := ∃ (H : lie_adjoint_and_bilinear_forms) (δ C : ℝ), H ≠ 0 ∧ 0 < δ ∧ ∀ N : ℝ, 1 ≤ N →
  ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N ^ (1 - δ)

def equiv_structure (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)) : Prop := ∃ (M : ℤ) (b : ℚ), 0 < M ∧ ∀ z : ℤ × ℤ,
  ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → M ∣ z.1 → M ∣ z.2 → b ≤ val f z

def half_module (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) : ℚ × ℚ := (ev (σ (X 0)) z, ev (σ (X 1)) z)

def asymptotic_ray_in_set (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)) : Prop := ∃ (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (c₀ : ℚ), half_module σ 0 = 0 ∧
  (σ f).degreeOf 0 ≤ 1 ∧ ∀ c, c₀ < c → ∃ t₀ : ℚ, ∀ t, t₀ < t → half_module σ (t, c) ∈ S

def degenerate_or_pell_form (f : lie_adjoint_and_bilinear_forms) : Prop := (∃ (P : ℚ[X]) (Q : lie_adjoint_and_bilinear_forms), 2 ≤ P.natDegree ∧ f = Polynomial.aeval Q P) ∨
  ∃ (u v : lie_adjoint_and_bilinear_forms) (Δ : ℤ) (c e : ℚ), ¬ IsSquare Δ ∧ f = C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e

def quadratic_in_one_variable_form (f : lie_adjoint_and_bilinear_forms) : Prop := ∃ (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (c b : ℚ) (g : ℚ[X]), half_module σ 0 = 0 ∧
  σ f = C c * X 1 ^ 2 + C b * X 1 + Polynomial.aeval (X 0) g

def schneider_transcendence_height (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)) : Prop := asymptotic_ray_in_set f S ∨ degenerate_or_pell_form f ∨ (quadratic_in_one_variable_form f ∧ ¬ equiv_structure f S)

def single_map_equivalence_data (lam : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def approximate_power_region (lam : ℚ) (a κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def support_function_maximizer_membership (R : ℝ → ℝ → Set (ℚ × ℚ)) (P : Set (ℚ × ℚ) → Prop) : Prop := ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ P (R κ c)

def field_setup (S : Set (ℚ × ℚ)) : Prop := ∀ A : ℚ, ∃ c : ℚ, ∀ z : ℚ × ℚ, |z.1| ≤ A * z.2 → c < z.2 → z ∈ S

def wt (lam : ℚ) (m : Fin 2 →₀ ℕ) : ℚ := m 0 * lam + m 1

def good_configuration_coupling_entropy_bounds (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) : Prop := (∀ m ∈ f.support, wt lam m ≤ μ) ∧ ∃ m ∈ f.support, wt lam m = μ

def of_option (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) : ℚ[X] :=
  ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 0) (f.coeff m)

def summand_weight (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ) : ℕ := ((of_option f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a

def critical_set_definition (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) := {z | ∃ a : ℝ, 0 < a ∧ 0 < summand_weight f lam μ a ∧ z ∈ approximate_power_region lam a κ c}

def is_bounded_below (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)) : Prop := ∃ c : ℚ, 0 < c ∧ ∀ z ∈ S, ∀ m ∈ f.support,
  c * (|z.1| ^ m 0 * |z.2| ^ m 1) ≤ |ev f z|

def gowers_sphere_energy_bounds : Set (ℚ × ℚ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

def chain_of_boxes : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (ε : ℝ), 0 < ε → ∃ (H : lie_adjoint_and_bilinear_forms) (C : ℝ), H ≠ 0 ∧ 1 ≤ C ∧ ∀ z, val H z ≠ 0 → ∀ i j : ℕ,
  |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
    (C * S_bound z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|

def wronskian_bound_implies_admissible_path : Prop := wronskian_subgrowth_bound → chain_of_boxes

def filter_properties_axiom : Prop := ∀ f : lie_adjoint_and_bilinear_forms, (∀ S S', S ⊆ S' → bounded_value_set_cardinality f S' → bounded_value_set_cardinality f S) ∧
  (∀ S S', bounded_value_set_cardinality f S → bounded_value_set_cardinality f S' → bounded_value_set_cardinality f (S ∪ S')) ∧
  ∀ A : ℚ, bounded_value_set_cardinality f {z | |z.1| ≤ A} ∧ bounded_value_set_cardinality f {z | |z.2| ≤ A}

def counting_bound_implies_filter : Prop := ∀ (f H : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)) (δ C A : ℝ), H ≠ 0 → 0 < δ → (∀ z ∈ S, 1 ≤ z.2) →
  (∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 → (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A) →
  (∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧
    |(val f z : ℝ)| ≤ N ∧ B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ C * N ^ (1 - δ)) → bounded_value_set_cardinality f S

def integer_root_counting : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
  (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + (N / L) ^ (1 / k : ℝ))

def approximation_statement_hilbert_irreducibility_main : Prop := ∀ (g : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) (A η : ℝ), (∀ m ∈ g.support, wt lam m ≤ ν) → 0 < η →
  ∃ c : ℝ, 1 ≤ c ∧ ∀ u v : ℝ, |u| ≤ A * v ^ (lam : ℝ) → c < v →
    |aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (of_option g lam ν)| ≤ η * v ^ (ν : ℝ)

def derivative_lower_bound_statement : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam → 0 < a →
  ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
    e * v ^ ((μ : ℝ) - summand_weight f lam μ a * lam) ≤ |aeval ![u, v] ((pderiv 0)^[summand_weight f lam μ a] f)| ∧
    e * v ^ ((μ : ℝ) - summand_weight f lam μ a) ≤ |aeval ![u, v] ((pderiv 1)^[summand_weight f lam μ a] f)|

def main_implication_2_hilbert_irreducibility_main : Prop := approximation_statement_hilbert_irreducibility_main → derivative_lower_bound_statement

def bounded_below_on_region_difference : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (κ A : ℝ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam → 0 < κ → ∃ c : ℝ, 0 < c ∧
  is_bounded_below f (single_map_equivalence_data lam A c \ (single_map_equivalence_data lam κ c ∪ critical_set_definition f lam μ κ c))

def approximation_implies_bounded_below : Prop := approximation_statement_hilbert_irreducibility_main → bounded_below_on_region_difference

def lambda_mu_decomposition : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam →
  (∃ A : ℚ, support_function_maximizer_membership (single_map_equivalence_data lam) fun S => is_bounded_below f (S ∩ {z | A < z.1})) ∨
  ∃ h_poly_witness μ' : ℚ, 0 < h_poly_witness ∧ h_poly_witness < lam ∧ good_configuration_coupling_entropy_bounds f h_poly_witness μ' ∧
    (of_option f h_poly_witness μ').natDegree = (of_option f lam μ).natTrailingDegree ∧
    (of_option f h_poly_witness μ').natTrailingDegree < (of_option f lam μ).natTrailingDegree ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ κ' : ℝ, 0 < κ' → ∃ c : ℝ, 0 < c ∧
      is_bounded_below f (single_map_equivalence_data lam κ c \ (single_map_equivalence_data h_poly_witness κ' c ∪ critical_set_definition f h_poly_witness μ' κ' c))

def bounded_below_implies_lambda_mu_decomposition : Prop := bounded_below_on_region_difference → lambda_mu_decomposition

def degree_bound_positive_set : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), is_bounded_below f S → (∀ z ∈ S, 0 < z.1 ∧ 0 < z.2) →
  3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (2 ≤ f.degreeOf 0 ∨ ∃ A : ℚ, ∀ z ∈ S, z.1 ≤ A * z.2) → bounded_value_set_cardinality f S

def low_degree_trichotomy : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), f.totalDegree ≤ 2 → field_setup S →
  asymptotic_ray_in_set f S ∨ degenerate_or_pell_form f ∨ f.degreeOf 0 ≤ 1

def even_exponent_condition : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a κ c : ℝ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam → 0 < a → 0 < κ → 0 < c →
  equiv_structure f (approximate_power_region lam a κ c) → Even (summand_weight f lam μ a)

def approximation_implies_even_exponent_hilbert_irreducibility_main_3 : Prop := approximation_statement_hilbert_irreducibility_main → even_exponent_condition

def irrational_theta_cardinality_bound : Prop := ∀ (θ : ℝ) (e : ℕ), Irrational θ → (minpoly ℚ θ).natDegree = e + 1 → ∃ C : ℝ, ∀ (s t w l : ℝ)
  (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l → (∀ z ∈ T, |(z.1 : ℝ) - θ * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
    (T.card : ℝ) ≤ C * (1 + l * (w + w ^ (1 / e : ℝ)))

def good_hypothesis : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ summand_weight f lam μ a → lam + summand_weight f lam μ a * (1 + lam) < μ → support_function_maximizer_membership (approximate_power_region lam a) (bounded_value_set_cardinality f)

def chain_to_lambda_le_one : Prop := chain_of_boxes → counting_bound_implies_filter → integer_root_counting → derivative_lower_bound_statement → good_hypothesis

def exceptional_cases_lambda_mu : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ summand_weight f lam μ a → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  lam + summand_weight f lam μ a * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ summand_weight f lam μ a = 2) ∨
    (lam = 1 ∧ μ = 2 * summand_weight f lam μ a + 1 ∧ ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3)) ∨
    (lam = 1 ∧ μ = 2 * summand_weight f lam μ a ∧ 2 ≤ summand_weight f lam μ a ∧ (minpoly ℚ a).natDegree = 2) ∨
    (μ = 2 ∧ summand_weight f lam μ a = 1 ∧ (of_option f lam μ).natTrailingDegree = 0)

def lambda_two_thirds_tail_bound : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (a : ℝ), good_configuration_coupling_entropy_bounds f (2 / 3) 4 → 0 < a → summand_weight f (2 / 3) 4 a = 2 →
  support_function_maximizer_membership (approximate_power_region (2 / 3) a) (bounded_value_set_cardinality f)

def partial_derivative_factorization : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (a : ℝ), good_configuration_coupling_entropy_bounds f (2 / 3) 4 → 0 < a → summand_weight f (2 / 3) 4 a = 2 →
  ∃ (c r : ℚ) (g : lie_adjoint_and_bilinear_forms), c ≠ 0 ∧ 0 < r ∧ (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) ∧
    pderiv 1 f = C c * (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g)

def nonvanishing_on_lattice : Prop := ∀ (g : lie_adjoint_and_bilinear_forms) (r : ℚ) (e : ℝ), 0 < r → 0 < e → (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) →
  ∃ c Y₀ : ℝ, 0 < c ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
    (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ c * Y ^ (1 / 6 : ℝ)) →
    (∀ i, e * Y ≤ (z i).1 ∧ e * (z i).1 ≤ Y ∧ e * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧ e * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
    ∃ i, Y ^ (9 / 4 : ℝ) < |(val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) (z i) : ℝ)|

def chain_to_lambda_two_thirds : Prop := chain_of_boxes → counting_bound_implies_filter → integer_root_counting → derivative_lower_bound_statement → partial_derivative_factorization → nonvanishing_on_lattice → lambda_two_thirds_tail_bound

def lambda_one_tail_bound : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (a : ℝ), good_configuration_coupling_entropy_bounds f 1 (2 * k + 1) → 0 < a → Irrational a →
  ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3) → 1 ≤ k → summand_weight f 1 (2 * k + 1) a = k →
  support_function_maximizer_membership (approximate_power_region 1 a) (bounded_value_set_cardinality f)

def main_theorem_implication_hilbert_irreducibility_main : Prop := chain_of_boxes → counting_bound_implies_filter → derivative_lower_bound_statement → irrational_theta_cardinality_bound → lambda_one_tail_bound

def multivariate_poly_factorization_condition (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (a b : ℝ) : Prop := ∃ (F : MvPolynomial (Fin 2) ℝ) (a' b' : ℝ), a' ≠ a ∧
  map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F ∧
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1

def quadratic_irrational_factorization_case : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (a : ℝ), good_configuration_coupling_entropy_bounds f 1 (2 * k) → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  summand_weight f 1 (2 * k) a = k → degenerate_or_pell_form f ∨ ∃ b, multivariate_poly_factorization_condition f k a b

def diophantine_approximation_bound_hilbert_irreducibility_main : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (a b ε : ℝ), 2 ≤ k → 0 < ε → multivariate_poly_factorization_condition f k a b → ∃ (H : lie_adjoint_and_bilinear_forms) (C : ℝ), H ≠ 0 ∧
  support_function_maximizer_membership (approximate_power_region 1 a) fun S => ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
    (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) ∧
    |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ C * (1 + |(val f z : ℝ)|) ^ (1 + ε)

def approximation_from_hypotheses_hilbert_irreducibility_main : Prop := chain_of_boxes → diophantine_approximation_bound_hilbert_irreducibility_main

def irrational_exponent_conclusion : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (a b : ℝ), Irrational a → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  multivariate_poly_factorization_condition f k a b → support_function_maximizer_membership (approximate_power_region 1 a) (bounded_value_set_cardinality f)

def polynomial_coefficient_inequality_hilbert_irreducibility_main : Prop := ∀ (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e →
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) →
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
    G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧ e * B ≤ |t i| ∧
      e * |t i| ≤ B ∧ |eval ![s i, t i] ((pderiv 0)^[k - 2] F)| ≤ G) →
    |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B)

def final_implication_chain_hilbert_irreducibility_main : Prop := chain_of_boxes → counting_bound_implies_filter → irrational_theta_cardinality_bound → diophantine_approximation_bound_hilbert_irreducibility_main → polynomial_coefficient_inequality_hilbert_irreducibility_main → irrational_exponent_conclusion

def trailing_degree_zero_case : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam : ℚ), good_configuration_coupling_entropy_bounds f lam 2 → 0 < lam → (of_option f lam 2).natTrailingDegree = 0 →
  quadratic_in_one_variable_form f

def variable_swap_valuation_identity : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam → 0 < a →
  good_configuration_coupling_entropy_bounds (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) ∧
  summand_weight (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) (a ^ (-(1 / lam : ℝ))) = summand_weight f lam μ a

def parameter_inversion_subset : Prop := ∀ (lam : ℚ) (a κ c : ℝ), 0 < lam → 0 < a → 0 < κ →
  support_function_maximizer_membership (approximate_power_region lam a) (· ⊆ Prod.swap ⁻¹' approximate_power_region (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c)

def algebraic_equivariance_properties : Prop := ∀ (σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms) (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), half_module σ 0 = 0 →
  (∀ z, ev (σ f) z = ev f (half_module σ z)) ∧ Function.Bijective (half_module σ) ∧
  (∀ M : ℤ, 0 < M → ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
    half_module σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ))) ∧
  (degenerate_or_pell_form (σ f) → degenerate_or_pell_form f) ∧ (quadratic_in_one_variable_form (σ f) → quadratic_in_one_variable_form f) ∧ (schneider_transcendence_height (σ f) (half_module σ ⁻¹' S) → schneider_transcendence_height f S) ∧
  ((∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, half_module σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) →
    bounded_value_set_cardinality (σ f) S → bounded_value_set_cardinality f (half_module σ '' S))

def valuation_ge_one_trichotomy : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam → 0 < a → 1 ≤ summand_weight f lam μ a →
  ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r) → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  support_function_maximizer_membership (approximate_power_region lam a) (bounded_value_set_cardinality f) ∨ degenerate_or_pell_form f ∨ (quadratic_in_one_variable_form f ∧ summand_weight f lam μ a = 1)

def master_implication_chain : Prop := filter_properties_axiom → algebraic_equivariance_properties → variable_swap_valuation_identity → parameter_inversion_subset → exceptional_cases_lambda_mu → good_hypothesis → lambda_two_thirds_tail_bound → lambda_one_tail_bound →
  quadratic_irrational_factorization_case → irrational_exponent_conclusion → trailing_degree_zero_case → valuation_ge_one_trichotomy

def automorphism_normalization : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (n : ℕ) (μ a s : ℚ), good_configuration_coupling_entropy_bounds f n μ → 1 ≤ n → s ≠ 0 → ∃ σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms,
  (∀ z, half_module σ z = (s * z.1 + a * z.2 ^ n, z.2)) ∧ good_configuration_coupling_entropy_bounds (σ f) n μ ∧
  (of_option (σ f) n μ).natTrailingDegree = summand_weight f n μ a ∧ (σ f).degreeOf 0 = f.degreeOf 0 ∧
  (n = 1 → (σ f).totalDegree = f.totalDegree)

def degree_bound_for_rational_exponent : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (q : ℕ) (μ : ℚ) (a : ℝ), good_configuration_coupling_entropy_bounds f (1 / q) μ → 1 ≤ q → 0 < a →
  q * summand_weight f (1 / q) μ a ≤ (of_option f (1 / q) μ).natDegree

def base_case_inductive_step (f : lie_adjoint_and_bilinear_forms) (lam : ℚ) : Prop := ∀ S : Set (ℚ × ℚ), support_function_maximizer_membership (single_map_equivalence_data lam) (· ⊆ S) →
  ((3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ field_setup S) → support_function_maximizer_membership (single_map_equivalence_data lam) (bounded_value_set_cardinality f) ∨ schneider_transcendence_height f S ∨
    (¬ (3 ≤ f.totalDegree ∧ lam ≤ 1) ∧ f.degreeOf 0 ≤ 1)

def integer_degree_inductive_step : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (n : ℕ) (μ a : ℚ) (S : Set (ℚ × ℚ)), good_configuration_coupling_entropy_bounds f n μ → 1 ≤ n → support_function_maximizer_membership (approximate_power_region n a) (· ⊆ S) →
  3 ≤ f.totalDegree → (n = 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ g : lie_adjoint_and_bilinear_forms, good_configuration_coupling_entropy_bounds g n μ → (of_option g n μ).natTrailingDegree = summand_weight f n μ a → base_case_inductive_step g n) →
  support_function_maximizer_membership (approximate_power_region n a) (bounded_value_set_cardinality f) ∨ schneider_transcendence_height f S

def integer_degree_step_implication : Prop := filter_properties_axiom → algebraic_equivariance_properties → automorphism_normalization → integer_degree_inductive_step

def rational_degree_inductive_step : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ) (S : Set (ℚ × ℚ)), good_configuration_coupling_entropy_bounds f lam μ → 0 < lam → 0 < a →
  1 ≤ summand_weight f lam μ a → support_function_maximizer_membership (approximate_power_region lam a) (· ⊆ S) → 3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ (g : lie_adjoint_and_bilinear_forms) (n : ℕ) (ν : ℚ), good_configuration_coupling_entropy_bounds g n ν → 1 ≤ n → (of_option g n ν).natTrailingDegree = summand_weight f lam μ a →
    ((n : ℚ) = lam ∨ summand_weight f lam μ a < (of_option f lam μ).natDegree) → base_case_inductive_step g n) →
  support_function_maximizer_membership (approximate_power_region lam a) (bounded_value_set_cardinality f) ∨ schneider_transcendence_height f S

def rational_degree_step_implication : Prop := filter_properties_axiom → algebraic_equivariance_properties → even_exponent_condition → valuation_ge_one_trichotomy → integer_degree_inductive_step → variable_swap_valuation_identity → parameter_inversion_subset → degree_bound_for_rational_exponent →
  rational_degree_inductive_step

def galois_descent_data_galois_descent_heights : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (lam : ℚ), f ≠ 0 → 0 < lam → base_case_inductive_step f lam

def base_case_from_rational_step : Prop := filter_properties_axiom → lambda_mu_decomposition → degree_bound_positive_set → low_degree_trichotomy → rational_degree_inductive_step → galois_descent_data_galois_descent_heights

def field_galois_approximation : Prop := ∀ f : lie_adjoint_and_bilinear_forms, 3 ≤ f.totalDegree → bounded_value_set_cardinality f gowers_sphere_energy_bounds ∨ schneider_transcendence_height f gowers_sphere_energy_bounds

def total_degree_ge3_implication : Prop := filter_properties_axiom → bounded_below_on_region_difference → degree_bound_positive_set → algebraic_equivariance_properties → rational_degree_inductive_step → galois_descent_data_galois_descent_heights → field_galois_approximation

def univ_set_conclusion : Prop := ∀ f : lie_adjoint_and_bilinear_forms, bounded_value_set_cardinality f Set.univ ∨ schneider_transcendence_height f Set.univ

def univ_set_implication : Prop := filter_properties_axiom → algebraic_equivariance_properties → low_degree_trichotomy → field_galois_approximation → univ_set_conclusion

def bivariate_poly_equivalence : Prop := ∀ (G : lie_adjoint_and_bilinear_forms) (p q : ℚ[X]), Irreducible G → (0 < p.natDegree ∨ 0 < q.natDegree) →
  aeval ![p, q] G = 0 → ∃ (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ)), ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
    ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def height_bound_on_irreducible_curve : Prop := ∀ f G : lie_adjoint_and_bilinear_forms, Irreducible G → ∃ (E : Finset ℚ) (C : ℝ) (A : ℕ), ∀ z : ℤ × ℤ, val G z = 0 →
  val f z ∉ E → S_bound z ≤ C * (1 + |(val f z : ℝ)|) ^ A

def rational_value_counting_bound : Prop := ∀ f H : lie_adjoint_and_bilinear_forms, H ≠ 0 → ∃ (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ),
  (∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) ∧ ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val H z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) → (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

def geometry_implication : Prop := subvariety_point_count_bound → integer_root_counting → bivariate_poly_equivalence → height_bound_on_irreducible_curve → rational_value_counting_bound

def non_injectivity_on_fewpoints_set : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), asymptotic_ray_in_set f S →
  ¬ Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S}

def bounded_below_implies_representability : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), asymptotic_ray_in_set f S → BddBelow (Set.range (val f)) → degenerate_or_pell_form f

def property_implies_non_injective : Prop := ∀ f : lie_adjoint_and_bilinear_forms, quadratic_in_one_variable_form f → ¬ Function.Injective (val f)

def conjunction_of_three_properties_hilbert_irreducibility_main : Prop := algebraic_equivariance_properties → non_injectivity_on_fewpoints_set ∧ bounded_below_implies_representability ∧ property_implies_non_injective

def even_factorization_at_neg_character_primes {q : ℕ} (χ : DirichletCharacter ℤ q) (m : ℕ) : Prop :=
  0 < m ∧ ∀ l : ℕ, l.Prime → χ (l : ZMod q) = -1 → Even (m.factorization l)

def valuation_approximately_fixed : Prop := ∀ Δ : ℤ, ¬ IsSquare Δ → ∃ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q ∧ χ ≠ 1 ∧
  ∀ x y : ℤ, x ^ 2 - Δ * y ^ 2 ≠ 0 → even_factorization_at_neg_character_primes χ (x ^ 2 - Δ * y ^ 2).natAbs

def sum_of_reciprocals_bounded_by_sqrt_log : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, even_factorization_at_neg_character_primes χ m ∧ (m : ℝ) ≤ Y) → ∑ m ∈ T, (1 / m : ℝ) ≤ C * Real.sqrt (Real.log Y)

def count_bounded_by_Y_over_sqrt_log : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, even_factorization_at_neg_character_primes χ m ∧ (m : ℝ) ≤ Y) → (T.card : ℝ) ≤ C * Y / Real.sqrt (Real.log Y)

def reciprocal_bound_implies_count_bound : Prop := sum_of_reciprocals_bounded_by_sqrt_log → count_bounded_by_Y_over_sqrt_log

def representability_implies_density : Prop := ∀ f : lie_adjoint_and_bilinear_forms, degenerate_or_pell_form f → value_set_density_bound f

def number_theory_implies_density : Prop := integer_root_counting → valuation_approximately_fixed → count_bounded_by_Y_over_sqrt_log → representability_implies_density

def density_implies_missing_natural : Prop := ∀ f : lie_adjoint_and_bilinear_forms, value_set_density_bound f → ∃ n : ℕ, (n : ℚ) ∉ Set.range (val f)

def representability_chain_to_polynomial : Prop := bounded_below_implies_representability → univ_set_conclusion → rational_value_counting_bound → representability_implies_density → bounded_below_implies_density_bound_hilbert_irreducibility_main_3

def polynomial_to_coverage : Prop := bounded_below_implies_density_bound_hilbert_irreducibility_main_3 → density_implies_missing_natural → range_not_natural_numbers

def polynomial_interpolation_on_S : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (S : Set (ℚ × ℚ)), S = gowers_sphere_energy_bounds ∨ S = Set.univ → bounded_value_set_cardinality f S →
  (∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
      (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def hypothesis_implies_polynomial_interpolation : Prop := rational_value_counting_bound → polynomial_interpolation_on_S

def finite_polynomials_avoided : Prop := ∀ L : Finset (ℚ[X] × ℚ[X]), ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
  (l.1.eval r, l.2.eval r) ≠ ((x : ℚ), (y : ℚ))

def main_implication_chain_a_hilbert_irreducibility_main : Prop := univ_set_conclusion → polynomial_interpolation_on_S → finite_polynomials_avoided → non_injectivity_on_fewpoints_set → property_implies_non_injective → representability_implies_density → density_implies_missing_natural →
  no_bivariate_polynomial_bijects_to_rationals

def f_is_bijection_valued (f : lie_adjoint_and_bilinear_forms) : Prop := ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, val f ((x : ℤ), (y : ℤ)) = (e (x, y) : ℚ)

def bijections_have_degree_at_most_two : Prop := ∀ f : lie_adjoint_and_bilinear_forms, f_is_bijection_valued f → f.totalDegree ≤ 2

def main_implication_chain_b_hilbert_irreducibility_main : Prop := field_galois_approximation → polynomial_interpolation_on_S → finite_polynomials_avoided → non_injectivity_on_fewpoints_set → representability_implies_density → density_implies_missing_natural → bijections_have_degree_at_most_two

def degree_two_decomposition : Prop := ∀ f : lie_adjoint_and_bilinear_forms, f_is_bijection_valued f → f.totalDegree ≤ 2 →
  ∃ d e g : ℚ, 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def main_implication_chain_c_hilbert_irreducibility_main : Prop := non_injectivity_on_fewpoints_set → representability_implies_density → density_implies_missing_natural → degree_two_decomposition

def decomposition_coefficients_determined_hilbert_irreducibility_main_3 : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (d e g : ℚ), f_is_bijection_valued f → 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g →
  g = 0 ∧ ((d = 3 ∧ e = 1) ∨ (d = 1 ∧ e = 3))

def mv_poly_pairing_uniqueness_implication : Prop := bijections_have_degree_at_most_two → degree_two_decomposition → decomposition_coefficients_determined_hilbert_irreducibility_main_3 → mv_poly_pairing_uniqueness_hilbert_irreducibility_main_3

structure lift_structure_monic_lift_counting_bound : Prop where
  sequential_box_construction : wronskian_bound_implies_admissible_path
  bounded_value_set_cardinality_main : filter_properties_axiom
  counting_implies_filter_holds : counting_bound_implies_filter
  integer_root_counting_main : integer_root_counting
  main_approximation_result_hilbert_irreducibility_main : approximation_statement_hilbert_irreducibility_main
  approximation_implies_derivative_lower_bound : main_implication_2_hilbert_irreducibility_main
  approximation_implies_bounded_below_main : approximation_implies_bounded_below
  bounded_algebra_decomposition_instance : bounded_below_implies_lambda_mu_decomposition
  degree_bound_positive_set_holds : degree_bound_positive_set
  main_classification_theorem_hilbert_irreducibility_main : low_degree_trichotomy
  approximation_implies_even_exponent_hilbert_irreducibility_main_2 : approximation_implies_even_exponent_hilbert_irreducibility_main_3
  irrational_theta_lattice_point_cardinality_bound : irrational_theta_cardinality_bound
  main_result_46 : chain_to_lambda_le_one
  main_theorem_instance_from_exceptional_cases : exceptional_cases_lambda_mu
  partial_derivative_factorization_holds : partial_derivative_factorization
  nonvanishing_on_lattice_proof : nonvanishing_on_lattice
  chain_to_lambda_two_thirds_holds : chain_to_lambda_two_thirds
  main_theorem_implication_holds_hilbert_irreducibility_main : main_theorem_implication_hilbert_irreducibility_main
  quadratic_irrational_factorization_case_holds : quadratic_irrational_factorization_case
  approximation_from_hypotheses_instance : approximation_from_hypotheses_hilbert_irreducibility_main
  polynomial_coefficient_inequality_holds : polynomial_coefficient_inequality_hilbert_irreducibility_main
  final_implication_chain_instance : final_implication_chain_hilbert_irreducibility_main
  trailing_degree_zero_case_result : trailing_degree_zero_case
  variable_swap_valuation_identity_main : variable_swap_valuation_identity
  parameter_inversion_subset_holds : parameter_inversion_subset
  transport : algebraic_equivariance_properties
  master_implication_holds : master_implication_chain
  automorphism_normalization_holds : automorphism_normalization
  degree_bound_for_rational_exponent_instance : degree_bound_for_rational_exponent
  integer_degree_step_implication_holds : integer_degree_step_implication
  main_result : rational_degree_step_implication
  base_case_from_rational_step_holds : base_case_from_rational_step
  total_degree_ge3_implication_holds : total_degree_ge3_implication
  univ_set_implication_main : univ_set_implication
  parameter : bivariate_poly_equivalence
  height_bound_main_result_hilbert_irreducibility_main : height_bound_on_irreducible_curve
  geometry_implication_main : geometry_implication
  conjunction_of_three_valuation_properties : conjunction_of_three_properties_hilbert_irreducibility_main
  valuation_approximately_fixed_main : valuation_approximately_fixed
  sum_of_reciprocals_bounded_by_sqrt_log_instance : sum_of_reciprocals_bounded_by_sqrt_log
  reciprocal_bound_implies_count_bound_proof : reciprocal_bound_implies_count_bound
  number_theory_implies_density_instance : number_theory_implies_density
  density_implies_missing_natural_holds : density_implies_missing_natural
  valuation_main_result_instance : representability_chain_to_polynomial
  holds_hilbert_irreducibility_main : polynomial_to_coverage
  rational_counting_implies_polynomial_interpolation_main : hypothesis_implies_polynomial_interpolation
  conjecture_hypothesis_proved : finite_polynomials_avoided
  no_bijection_to_rationals_main : main_implication_chain_a_hilbert_irreducibility_main
  main_implication_chain_b_holds : main_implication_chain_b_hilbert_irreducibility_main
  trivial_modular_form_implication_chain : main_implication_chain_c_hilbert_irreducibility_main
  decomposition_coefficients_determined_hilbert_irreducibility_main_2 : decomposition_coefficients_determined_hilbert_irreducibility_main_3
  main_implication_chain_d_conclusion : mv_poly_pairing_uniqueness_implication

theorem lift_structure_monic_lift_counting_bound.extend_nnreal_function (h : lift_structure_monic_lift_counting_bound) (J : wronskian_subgrowth_bound) (K : subvariety_point_count_bound) :
    range_not_natural_numbers ∧ bounded_below_implies_density_bound_hilbert_irreducibility_main_3 ∧ mv_poly_pairing_uniqueness_hilbert_irreducibility_main_3 ∧ no_bivariate_polynomial_bijects_to_rationals := by
  have c := h.sequential_box_construction J
  have d := h.approximation_implies_derivative_lower_bound h.main_approximation_result_hilbert_irreducibility_main
  have a := h.approximation_implies_bounded_below_main h.main_approximation_result_hilbert_irreducibility_main
  have t := h.master_implication_holds h.bounded_value_set_cardinality_main h.transport h.variable_swap_valuation_identity_main h.parameter_inversion_subset_holds h.main_theorem_instance_from_exceptional_cases
    (h.main_result_46 c h.counting_implies_filter_holds h.integer_root_counting_main d) (h.chain_to_lambda_two_thirds_holds c h.counting_implies_filter_holds h.integer_root_counting_main d h.partial_derivative_factorization_holds h.nonvanishing_on_lattice_proof)
    (h.main_theorem_implication_holds_hilbert_irreducibility_main c h.counting_implies_filter_holds d h.irrational_theta_lattice_point_cardinality_bound) h.quadratic_irrational_factorization_case_holds
    (h.final_implication_chain_instance c h.counting_implies_filter_holds h.irrational_theta_lattice_point_cardinality_bound (h.approximation_from_hypotheses_instance c) h.polynomial_coefficient_inequality_holds) h.trailing_degree_zero_case_result
  have s := h.main_result h.bounded_value_set_cardinality_main h.transport (h.approximation_implies_even_exponent_hilbert_irreducibility_main_2 h.main_approximation_result_hilbert_irreducibility_main) t
    (h.integer_degree_step_implication_holds h.bounded_value_set_cardinality_main h.transport h.automorphism_normalization_holds) h.variable_swap_valuation_identity_main h.parameter_inversion_subset_holds h.degree_bound_for_rational_exponent_instance
  have m := h.total_degree_ge3_implication_holds h.bounded_value_set_cardinality_main a h.degree_bound_positive_set_holds h.transport s
    (h.base_case_from_rational_step_holds h.bounded_value_set_cardinality_main (h.bounded_algebra_decomposition_instance a) h.degree_bound_positive_set_holds h.main_classification_theorem_hilbert_irreducibility_main s)
  have w := h.univ_set_implication_main h.bounded_value_set_cardinality_main h.transport h.main_classification_theorem_hilbert_irreducibility_main m
  have v := h.geometry_implication_main K h.integer_root_counting_main h.parameter h.height_bound_main_result_hilbert_irreducibility_main
  obtain ⟨o₁, o₂, tolerance_epsilon⟩ := h.conjunction_of_three_valuation_properties h.transport
  have l := h.number_theory_implies_density_instance h.integer_root_counting_main h.valuation_approximately_fixed_main (h.reciprocal_bound_implies_count_bound_proof h.sum_of_reciprocals_bounded_by_sqrt_log_instance)
  have b := h.valuation_main_result_instance o₂ w v l
  exact ⟨h.holds_hilbert_irreducibility_main b h.density_implies_missing_natural_holds, b,
    h.main_implication_chain_d_conclusion (h.main_implication_chain_b_holds m (h.rational_counting_implies_polynomial_interpolation_main v) h.conjecture_hypothesis_proved o₁ l h.density_implies_missing_natural_holds)
      (h.trivial_modular_form_implication_chain o₁ l h.density_implies_missing_natural_holds) h.decomposition_coefficients_determined_hilbert_irreducibility_main_2,
    h.no_bijection_to_rationals_main w (h.rational_counting_implies_polynomial_interpolation_main v) h.conjecture_hypothesis_proved o₁ tolerance_epsilon l h.density_implies_missing_natural_holds⟩

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
