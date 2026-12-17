import Proofs.computable_nat_operations
import Proofs.height_axioms_conjunction
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

def submodule_dimension_bound_height_and_lattice_definitions : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), is_special_submodule L U → submodule_max_minors U ≤ (4 : ℝ) ^ n * n * (sup_height_over_rows L + n)

def number_field_solution_bound_polynomial_system_degree_bounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin
                        R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_infinite_place main_upper_bound_expression x ≤ height_product_height_and_lattice_definitions x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t :
          ℝ) * place_product_bound L T < degree_weight_finsupp x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), is_special_submodule L U ∧ x ∈ U

def main_conclusion_from_bounds : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ), diophantine_approximation_existence_polynomial_system_degree_bounds →
    log_product_bound_property C₃ → span_equality_bound C₇ → scaling_existence_polynomial_system_degree_bounds Cₛ →
        integral_scaling_existence_polynomial_system_degree_bounds w_complexity → subspace_theorem_bound_height_and_lattice_definitions_2 G →
    number_field_solution_bound_polynomial_system_degree_bounds (iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity)

def four_pow_n_times_n_plus_one_sq (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem final_bound_application {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : number_field_solution_bound_polynomial_system_degree_bounds A)
    (h_poly_identity : submodule_dimension_bound_height_and_lattice_definitions) (hN : orthogonal_vector_height_bound_polynomial_system_degree_bounds_2) (h_log_norm_identity : height_axioms_conjunction_height_and_lattice_definitions) :
    simplified_orthogonal_constant_pair A four_pow_n_times_n_plus_one_sq := by
  intro n R d t hn K _ _ hd L T h_infinite_place main_upper_bound_expression hF x hx hl hA
  have h7 : 0 ≤ sup_height_over_rows L := (h_log_norm_identity.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (four_pow_n_times_n_plus_one_sq n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold four_pow_n_times_n_plus_one_sq
    push_cast
    ring
  have h_odd_integer_exists : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T h_infinite_place main_upper_bound_expression hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := h_log_norm_identity.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := h_poly_identity n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (sup_height_over_rows L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + sup_height_over_rows L) := by
      nlinarith [mul_nonneg (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity) h7, mul_nonneg quadratic_form_real_part_nonnegativity h7]
    calc degree_weight_finsupp y ≤ submodule_max_minors U := hyh
      _ ≤ 4 ^ n * n * (sup_height_over_rows L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (sup_height_over_rows L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + sup_height_over_rows L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + sup_height_over_rows L) := by ring

theorem explicit_bound_from_heights {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {w_complexity : ℕ → ℕ} (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : main_theorem_part1_polynomial_system_degree_bounds) (h_param_6 : main_conclusion_from_bounds) (h₁ :
                  diophantine_approximation_existence_polynomial_system_degree_bounds)
    (h₃ : log_product_bound_property C₃) (h₄ : lattice_reduction_bound_property aux_param_fn) (hCB : determinant_multiplicative_property) (h_mult_jacobian :
        determinant_valuation_bound_polynomial_system_degree_bounds_2)
    (h_mul_le_7 : determinant_ultrametric_bound_polynomial_system_degree_bounds_2) (log_height_bound_4 : minor_orthogonality_existence) (h₇ : span_equality_bound C₇) (h_poly_identity :
        submodule_dimension_bound_height_and_lattice_definitions)
    (hN : orthogonal_vector_height_bound_polynomial_system_degree_bounds_2) (hS : scaling_existence_polynomial_system_degree_bounds Cₛ) (hP : integral_scaling_existence_polynomial_system_degree_bounds
        w_complexity) (h_log_norm_identity : height_axioms_conjunction_height_and_lattice_definitions) :
    simplified_orthogonal_constant_pair (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity) four_pow_n_times_n_plus_one_sq :=
  final_bound_application (h_param_6 _ C₃ C₇ Cₛ w_complexity h₁ h₃ h₇ hS hP (h_step_bound good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn hH h₃ h₄ hCB h_mult_jacobian h_mul_le_7 log_height_bound_4))
    h_poly_identity hN h_log_norm_identity

theorem computable_bound_existence_polynomial_system_degree_bounds {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {w_complexity : ℕ → ℕ}
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_3 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (computable_cs : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_5 : Computable w_complexity)
    (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : main_theorem_part1_polynomial_system_degree_bounds) (h_param_6 : main_conclusion_from_bounds) (h₁ : diophantine_approximation_existence_polynomial_system_degree_bounds)
    (h₃ : log_product_bound_property C₃) (h₄ : lattice_reduction_bound_property aux_param_fn) (hCB : determinant_multiplicative_property) (h_mult_jacobian :
        determinant_valuation_bound_polynomial_system_degree_bounds_2)
    (h_mul_le_7 : determinant_ultrametric_bound_polynomial_system_degree_bounds_2) (log_height_bound_4 : minor_orthogonality_existence) (h₇ : span_equality_bound C₇) (h_poly_identity :
        submodule_dimension_bound_height_and_lattice_definitions)
    (hN : orthogonal_vector_height_bound_polynomial_system_degree_bounds_2) (hS : scaling_existence_polynomial_system_degree_bounds Cₛ) (hP : integral_scaling_existence_polynomial_system_degree_bounds
        w_complexity) (h_log_norm_identity : height_axioms_conjunction_height_and_lattice_definitions) :
    computable_simplified_orthogonal_constants :=
  ⟨fun p => composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity p.1 p.2.1 p.2.2.1 p.2.2.2, four_pow_n_times_n_plus_one_sq,
    computable_composition_seven h_good_element c₃ h_computable_3 c7_nonneg computable_cs h_computable_5 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_const_nat_bounded_height_framework 4) Computable.id) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework Computable.id (computable_const_nat_bounded_height_framework 1)) (computable_const_nat_bounded_height_framework 2))).of_eq
      fun _ => rfl,
    explicit_bound_from_heights hH h_step_bound h_param_6 h₁ h₃ h₄ hCB h_mult_jacobian h_mul_le_7 log_height_bound_4 h₇ h_poly_identity hN hS hP h_log_norm_identity⟩

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
