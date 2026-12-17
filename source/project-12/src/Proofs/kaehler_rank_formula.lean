import Proofs.valuation_derivation_framework

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open Classical bounded_height_framework.derivation_valuation_complex Polynomial IntermediateField Module

section jacobian_height_bound
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def transcendental_degree_one_with_rational_algebraic : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def kaehler_differential_submodule_heights_valuations_kahler : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def kaehler_differential_rank : ℕ := finrank k (kaehler_differential_submodule_heights_valuations_kahler k K)
def upper_range_set : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
def symmetry_extension (f : k[X]) (t y : K) : Prop :=
  Transcendental k t ∧ k⟮t, y⟯ = ⊤ ∧ y ^ 2 = aeval t f ∧ finrank k⟮t⟯ K = 2
def uniform_bound_on_approximation_valuations : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], transcendental_degree_one_with_rational_algebraic F K → kaehler_differential_rank F K = g → (upper_range_set F K).encard ≤ B
def mordell_heights_and_laurent_derivatives : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → symmetry_extension f t y → kaehler_differential_rank k K = (f.natDegree - 1) / 2
def valuation_filter_rank_formula : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_degree_one_with_rational_algebraic k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + kaehler_differential_rank k K = n * finrank k⟮t⟯ K + 1
def homogeneous_polynomial_zero_divisor_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, MvPolynomial.eval x F = 0 → MvPolynomial.eval x G = 0
end jacobian_height_bound

def infinite_solution_extension_property (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (c : Fin 4 → k) (S : Set (Fin 4 → k)), 4 < N → (∀ i, c i ≠ 0) →
    S.Infinite → (∀ s ∈ S, s 0 = 1 ∧ ∑ i, c i * s i ^ N = 0) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), transcendental_degree_one_with_rational_algebraic k L ∧ Q k L ∧ a 0 = 1 ∧
      ∑ i, algebraMap k L (c i) * a i ^ N = 0 ∧
      {s ∈ S | ∃ O ∈ upper_range_set k L, ∀ i, O.valuation (a i - algebraMap k L (s i)) < 1}.Infinite
def order_ge_submodule (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := (∃ t : L, k⟮t⟯ = ⊤) ∨
  ∃ (f : k[X]) (t y : L), Squarefree f ∧ f.natDegree = 3 ∧ symmetry_extension f t y
def bounded_valuations_implies_structure_valuation_derivation_framework : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], transcendental_degree_one_with_rational_algebraic k L →
  kaehler_differential_rank k L ≤ 1 → (upper_range_set k L).Nonempty → order_ge_submodule k L
def finite_nonunit_valuations_valuation_derivation_framework : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], transcendental_degree_one_with_rational_algebraic k L →
  ∀ g : L, g ≠ 0 → {O ∈ upper_range_set k L | O.valuation g ≠ 1}.Finite

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] (D), P p F D

def valid_index_config : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, minimal_polynomial_condition_valuation_derivation_framework z c η Φ → ∃ H : valuation_family_structure D z c, H.tendsto_cubic_bound η
def derivation_element_implies_conclusion : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, minimal_polynomial_condition_valuation_derivation_framework z c η Φ → ∀ H : valuation_family_structure D z c, H.tendsto_cubic_bound η → valuation_algebraic_dependence_2 z c η
def main_implication_framework : Prop := Over fun p _ F _ _ D => ∀ l z c η Φ, log_approximation_properties p l → minimal_polynomial_condition_valuation_derivation_framework z c η Φ → ∀ H : valuation_family_structure D z c, H.tendsto_cubic_bound η →
  ∀ a ρ, good_sequence_properties c a ρ → ∃ δ : F → F, approximation_sequence p (H.v a ρ) δ ∧ δ (z - algebraMap _ F a) = 0 ∧
    ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t)
def height_bound_specialization : Prop := Over fun p _ _ _ _ D => ∀ l z c η Φ, log_approximation_properties p l → minimal_polynomial_condition_valuation_derivation_framework z c η Φ → D z ≠ 0 →
  ∃ H : extended_valuation_family l D z c, H.tovaluation_family_structure.tendsto_cubic_bound η ∧ valuation_algebraic_dependence_2 z c η
def germ_existence_with_valuation_bounds_valuation_derivation_framework_2 : Prop := Over fun p _ F _ _ D => ∀ l z c (H : extended_valuation_family l D z c) (b : Bool), (b = false → c ≠ 0) →
  ∃ w, H.Germ b w ∧ approximation_sequence p w (H.δ 0) ∧ (∀ g, ∃ t : PadicAlgCl p, log_cubed_bound (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1
def derivation_approximation_error_bound : Prop := Over fun p _ F _ _ D => ∀ z η Φ (w : Valuation F Γ) δ δ', minimal_polynomial_condition_valuation_derivation_framework z (0 : PadicAlgCl p) η Φ →
  valuation_algebraic_dependence_2 z (0 : PadicAlgCl p) η → D z ≠ 0 → (∀ g, valuation_int_part (w g) = 0) → (∀ t : PadicAlgCl p, log_cubed_bound (w (algebraMap _ F t)) = Real.log ‖t‖) →
  (∀ P : (PadicAlgCl p)[X], w (aeval z P) = P.support.sup fun n => w (algebraMap _ F (P.coeff n))) →
  (∀ g ∈ implies_loc z (0 : PadicAlgCl p) η, w g ≤ 1) → approximation_sequence p w δ → approximation_sequence p w δ' →
  (∀ t : PadicAlgCl p, δ (algebraMap _ F t) = δ' (algebraMap _ F t)) →
  ∃ φ : F, ∀ g, w (δ' g - δ g - φ * D g) ≤ w p * w g
def cubic_discriminant_nonzero_implies_property : Prop := Over fun _ _ _ _ _ D => ∀ α x y, elliptic_curve_data_valuation_derivation_framework D α x y → α ^ 3 ≠ 27 → derivation_kernel_condition D
def valuation_structure_valuation_core_properties : Prop := Over fun p _ _ _ _ D => ∀ l α x y, log_approximation_properties p l → elliptic_curve_data_valuation_derivation_framework D α x y → ‖α‖ ≤ 1 → ‖α ^ 3 - 27‖ = 1 →
  Nonempty (full_covering_structure l D)
def large_alpha_nonempty_structure : Prop := Over fun p _ _ _ _ D => ∀ l α x y, log_approximation_properties p l → elliptic_curve_data_valuation_derivation_framework D α x y → 1 < ‖α‖ → Nonempty (full_covering_structure l D)
def sc_good_map_lattice (p : ℕ) {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (closure_set : (F → F) → Set F), base.Finite → (∀ δ, (closure_set δ).Finite) →
    ∃ C : Complex p K F D base closure_set, Nonempty (Core C)
def arg_directional_derivative_foundation : Prop := Over fun p _ _ _ _ D => ∀ l, derivation_kernel_condition D → full_covering_structure l D → sc_good_map_lattice p D
def cubic_element_padic_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : PadicAlgCl p), p ≠ 3 →
  ∃ α, chain_and_tails_property α ∧ j * (α ^ 3 - 27) = α ^ 3 * (α ^ 3 - 24) ^ 3
def schanuel_constants (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (e : k →+* PadicAlgCl p)
    (f : k[X]) (t y : L), p ≠ 3 → Squarefree f → f.natDegree = 3 → symmetry_extension f t y →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (D : Derivation (PadicAlgCl p) F F) (j : L →+* F)
      (κ : PadicAlgCl p) (E : Derivation k L L), Q p F D ∧ (∀ c, j (algebraMap k L c) = algebraMap _ F (e c)) ∧
      κ ≠ 0 ∧ (∀ g, D (j g) = algebraMap _ F κ * j (E g)) ∧
      ∀ O ∈ upper_range_set k L, ∃ u, theory_with_continuous_lub (PadicAlgCl p) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O
def auxiliary_structure_system_frame : Prop := schanuel_constants fun _ _ _ _ _ D => ∃ α x y, chain_and_tails_property α ∧ elliptic_curve_data_valuation_derivation_framework D α x y
def cubic_dominated_by_u_cubic_dominated_bounds : Prop := schanuel_constants fun p _ _ _ _ D => derivation_kernel_condition D ∧ sc_good_map_lattice p D
def step_function_structure_matrix_step_filtration_foundations : Prop := infinite_solution_extension_property order_ge_submodule

def height_bound_to_roth : Prop := valid_index_config → derivation_element_implies_conclusion → main_implication_framework → height_bound_specialization
def derivation_factorization_implies_bound_property : Prop := height_bound_specialization → germ_existence_with_valuation_bounds_valuation_derivation_framework_2 → derivation_approximation_error_bound → cubic_discriminant_nonzero_implies_property → valuation_structure_valuation_core_properties
def derivation_factorization_implies_large_alpha_structure : Prop := height_bound_specialization → germ_existence_with_valuation_bounds_valuation_derivation_framework_2 → derivation_approximation_error_bound → cubic_discriminant_nonzero_implies_property → large_alpha_nonempty_structure
def cubic_implies_transfer_with_witness_valuation_derivation_framework_2 : Prop := cubic_element_padic_existence → auxiliary_structure_system_frame
def combined_implication_to_cubic_dominated_by_u : Prop := padic_logarithm_existence_derivation_valuation_complex_2 → auxiliary_structure_system_frame → cubic_discriminant_nonzero_implies_property → valuation_structure_valuation_core_properties → large_alpha_nonempty_structure → arg_directional_derivative_foundation → cubic_dominated_by_u_cubic_dominated_bounds
def ring_hom_extension_valuation : Prop := valuation_filter_rank_formula → mordell_heights_and_laurent_derivatives → bounded_valuations_implies_structure_valuation_derivation_framework
def trivial_transfer_with_period_constraint : Prop := homogeneous_polynomial_zero_divisor_property → infinite_solution_extension_property fun _ _ _ _ _ => True
def trivial_transfer_implies_auxiliary_structure : Prop := (infinite_solution_extension_property fun _ _ _ _ _ => True) → uniform_bound_on_approximation_valuations → bounded_valuations_implies_structure_valuation_derivation_framework → step_function_structure_matrix_step_filtration_foundations

theorem main_theorem_valuation_derivation_framework (h0 : padic_logarithm_existence_derivation_valuation_complex_2) (h1 : valid_index_config) (h2 : derivation_element_implies_conclusion) (h3 : main_implication_framework) (h4 : height_bound_to_roth) (h5 : germ_existence_with_valuation_bounds_valuation_derivation_framework_2) (reduction_coordinate_height_dichotomy : derivation_approximation_error_bound)
    (h7 : cubic_discriminant_nonzero_implies_property) (z_sub_x_ne_zero : derivation_factorization_implies_bound_property) (h_sub_ne_zero : derivation_factorization_implies_large_alpha_structure) (eval_sum_result : arg_directional_derivative_foundation) (hd_one_one : cubic_element_padic_existence) (h12 : cubic_implies_transfer_with_witness_valuation_derivation_framework_2) (h13 : combined_implication_to_cubic_dominated_by_u) : cubic_dominated_by_u_cubic_dominated_bounds :=
  h13 h0 (h12 hd_one_one) h7 (z_sub_x_ne_zero (h4 h1 h2 h3) h5 reduction_coordinate_height_dichotomy h7) (h_sub_ne_zero (h4 h1 h2 h3) h5 reduction_coordinate_height_dichotomy h7) eval_sum_result

theorem secondary_theorem_valuation_derivation_framework (choice_I2_lower_bound : homogeneous_polynomial_zero_divisor_property) (choice_alpha_exponential_bound : uniform_bound_on_approximation_valuations) (choice_lower_bound : valuation_filter_rank_formula) (choice_K_times_bound_choice_cardinality_bounds_2 : mordell_heights_and_laurent_derivatives) (h1 : ring_hom_extension_valuation) (h2 : trivial_transfer_with_period_constraint)
    (h3 : trivial_transfer_implies_auxiliary_structure) : step_function_structure_matrix_step_filtration_foundations := h3 (h2 choice_I2_lower_bound) choice_alpha_exponential_bound (h1 choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2)

end bounded_height_framework.valuation_derivation_framework
