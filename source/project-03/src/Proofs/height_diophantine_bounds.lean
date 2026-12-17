module
public import Proofs.brunn_minkowski_lattice_2
public import Proofs.multivariable_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.brunn_minkowski_lattice
open Finset NumberField IsDedekindDomain Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

def height_one_diophantine_bound (G : ℕ → ℕ) : Prop := ∀ (g k : ℕ) (f : MvPolynomial (Fin 2) ℤ), 3 * k + 2 ≤ g → main_estimates_and_descent g f →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g → ∀ (s a : K) (t : Fin k → K), aeval ![s, a] f = 0 →
    aeval ![s, a] (pderiv 1 f) ≠ 0 → s ≠ 0 → a ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) →
      (has_small_degree_annihilator (G g) fun o : Option (Fin k) => o.elim s t) ∨
        weighted_height_inequality s a t (log_height_sum s a t / (g + 1) + Real.log |(discr K : ℝ)| + G g)

def bounded_by_Q (G : ℕ → ℕ) : Prop := ∀ (e k : ℕ) (K : Type) [Field K] [CharZero K] (U : Finset K), k + 1 ≤ e → G e ≤ #U →
  (∃ s ∈ U, ∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ has_small_degree_annihilator e fun o : Option (Fin k) => o.elim s t) ∧
  ∀ a : K, (∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ has_small_degree_annihilator e fun o : Option (Fin k) => o.elim a t) ∨
    ∃ f : MvPolynomial (Fin 2) ℤ, main_estimates_and_descent (G e) f ∧ ∀ s : K, aeval ![s, a] f = 0 ∧ aeval ![s, a] (pderiv 1 f) ≠ 0

def bounded_polynomial_enumeration (G : ℕ → ℕ) : Prop := ∀ (e : ℕ) (σ : Type) [Fintype σ], Fintype.card σ ≤ e →
  ∃ T : Finset (MvPolynomial σ ℤ), #T ≤ G e ∧ ∀ f, main_estimates_and_descent e f → f ∈ T

def good_curve_structure : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ x : K, x ≠ 0 → ∃ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p, p ∈ Q ↔ p.valuation K x ≠ 1) ∧
    ∑ p ∈ Q, local_height_weight p ≤ 2 * logHeight₁ x) ∧
  ∀ (map_stab : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))), ∀ u ∈ (number_field_height_data map_stab Q).Γ,
    logHeight₁ u ≤ (number_field_height_data map_stab Q).size u

def integral_basis_discriminant_bound : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ u : K,
  (∀ v : InfinitePlace K, v u = 1) → (∀ q : ℚ, u ≠ q) → Real.log |(discr K : ℝ)| ≤ 2 * logHeight₁ u + 2

def height_bound_on_finite_set (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (H : ℕ) (U : Finset K),
  (∀ u ∈ U, (∀ v : InfinitePlace K, v u = 1) ∧ logHeight₁ u ≤ H) → #U ≤ G H

def height_sum_inequality_with_endomorphism : Prop := ∀ (K : Type) [Field K] [NumberField K] (map_stab : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K)))
  (S : Finset (number_field_height_data map_stab Q).P) (σ s : K) (k : ℕ) (u : Fin k → K) (E : ℝ), σ ≠ 0 → s ≠ 0 →
  (∀ j, u j ∈ (number_field_height_data map_stab Q).Γ) → weighted_height_inequality s (σ * map_stab σ) (fun j => u j / σ) E →
    ∑ j, (number_field_height_data map_stab Q).multivariate_eval S σ (u j) ≤
      E + ∑ p ∈ S, (number_field_height_data map_stab Q).w p + 2 * (logHeight₁ σ + logHeight₁ (map_stab σ) + logHeight₁ s)

def unit_sum_height_control : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (map_stab : K →+* K) (q : ℕ) (V : ℝ)
  (ι : Type) (τ : Finset ι) (z : ι → K) (σ : K), 1 ≤ q → 1 ≤ V → #τ ≤ q → σ = ∑ i ∈ τ, z i →
  (∀ i ∈ τ, z i * map_stab (z i) = 1 ∧ logHeight₁ (z i) ≤ 2 * V) → logHeight₁ σ ≤ 4 * q * V ∧
    logHeight₁ (map_stab σ) ≤ 4 * q * V ∧ logHeight₁ (σ * map_stab σ) ≤ 8 * q * V ∧ ∀ u : K, logHeight₁ u ≤ 2 * V →
      logHeight₁ (u / σ) ≤ 8 * q * V ∧ logHeight₁ (u / σ - 1) ≤ 8 * q * V ∧ logHeight₁ (u * map_stab σ - 1) ≤ 8 * q * V

def spectrum_covering_property (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
  ∀ (map_stab : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ), (number_field_height_data map_stab Q).bounded_family_operations q (G q)

def definite_quadratic_form_represents (S : Finset (ℤ × ℤ)) : Prop := ∃ A B C D E F : ℚ, B ^ 2 < 4 * A * C ∧
  ∀ ξ ∈ S, A * ξ.1 ^ 2 + B * ξ.1 * ξ.2 + C * ξ.2 ^ 2 + D * ξ.1 + E * ξ.2 + F = 0

def representable_implies_definite_conic : Prop := ∀ S, lattice_points_on_line S → definite_quadratic_form_represents S

def witt_vector_coeff_bounds : Prop := ∀ S, definite_quadratic_form_represents S → ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
  ∃ (map_stab : K →+* K) (φ : ℤ × ℤ →+ K) (c : K), Function.Injective φ ∧
    ∀ ξ ∈ S, (φ ξ - c) * map_stab (φ ξ - c) = 1 ∧ ∀ v : InfinitePlace K, v (φ ξ - c) = 1

def transcendence_height_bounds : Prop := ∀ (K : Type) [AddCommGroup K] (φ : ℤ × ℤ →+ K) (c : K) (S : Finset (ℤ × ℤ)) (A : Finset K)
  (l : ℕ) (L : ℝ), Function.Injective φ → (∀ ξ ∈ S, φ ξ - c ∈ A ∧ -(φ ξ - c) ∈ A) → height_bounded_by (2 * l) A L →
  ∀ b : ℤ × ℤ → ℝ, (∀ ξ, 0 ≤ b ξ) → sum_product_over_equal_sum_tuples l S b ≤ L * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def fourier_energy_identity : Prop := ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ), power_sum_x 2 (exponential_sum_on_lattice S a) = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 ∧
  ∀ l : ℕ, power_sum_x (2 * l) (exponential_sum_on_lattice S a) ≤ sum_product_over_equal_sum_tuples l S fun ξ => ‖a ξ‖

def periodic_function_support : Prop := ∀ (f : ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)), Continuous (Function.uncurry f) →
  (∀ x y, f (x + 1) y = f x y ∧ f x (y + 1) = f x y) → (∀ ξ ∉ S, fourier_coefficient_2d f ξ = 0) →
    f = exponential_sum_on_lattice S (fourier_coefficient_2d f)

def elliptic_integral_vanishing : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ F : ℂ → ℂ, ContDiff ℝ 1 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → ∀ v : ℂ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ F (x * ω₁ + y * ω₂) v = 0

open Laplacian in
def laplace_eigenfunction_finite_support : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
    ∃ S, lattice_points_on_line S ∧ ∀ ξ ∉ S, fourier_coefficient_2d (fun x y => F (x * ω₁ + y * ω₂)) ξ = 0

def implication_chain_a_brunn_minkowski_lattice : Prop := polynomial_l1_norm_height → ∀ G, height_bound_multivariable G G → height_one_diophantine_bound G
def implication_chain_b_brunn_minkowski_lattice : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_polynomial_enumeration G^[5]
def implication_chain_c_brunn_minkowski_lattice : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → polynomial_l1_norm_height → ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_polynomial_enumeration G^[5] → bounded_by_Q G^[9]
def implication_chain_d_brunn_minkowski_lattice : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → ∀ G, good_function_structure_probabilistic_independence_bounds G → height_bound_on_finite_set G^[9]
def height_basic_properties_imply_sum_inequality : Prop := good_curve_structure → height_sum_inequality_with_endomorphism
def implication_chain_f_brunn_minkowski_lattice : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → polynomial_l1_norm_height → good_curve_structure → integral_basis_discriminant_bound → height_sum_inequality_with_endomorphism → unit_sum_height_control →
  ∀ G, good_function_structure_probabilistic_independence_bounds G → height_one_diophantine_bound G → bounded_by_Q G^[9] → height_bound_on_finite_set G^[9] → spectrum_covering_property G^[50]
def implication_chain_g_brunn_minkowski_lattice : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → good_curve_structure → representable_implies_definite_conic → witt_vector_coeff_bounds → transcendence_height_bounds → approx_pair_approximation_spec_factorization →
  ∀ G, good_function_structure_probabilistic_independence_bounds G → spectrum_covering_property G^[50] → bilinear_sum_bound G^[90]
def growth_dominance : Prop := fourier_energy_identity → ∀ K K' : ℕ → ℕ, (∀ l, K l < K' l) → bilinear_sum_bound K → Lp_to_L2_interpolation_bound K'
def elliptic_to_laplace_implication : Prop := elliptic_integral_vanishing → laplace_eigenfunction_finite_support
def spectral_implication : Prop := fourier_energy_identity → periodic_function_support → laplace_eigenfunction_finite_support → ∀ K, Lp_to_L2_interpolation_bound K → elliptic_function_Lp_bound K

structure main_theorem_structure_entropy_axioms_and_sumset_bounds : Prop where
  cone_bound_implication : brunn_minkowski_conjecture
  minkowski_number_exists_2 : minkowski_number_exists
  square : brunn_minkowski_engmaier
  inductive_step_implication : implication_brunn_minkowski_to_inductive_step
  quadratic_energy_inequality_probabilistic_independence_bounds_2 : character_lifting_existence
  weighted_to_restricted : implication_weighted_to_restricted_discrepancy
  cover : abelian_variety_data
  triangle_inequality_preserved_by_linear_functional : valuation_approximation_existence_brunn_minkowski_lattice
  LT_no_boundary_negative_pair : no_extremal_valuation_pair
  no_extremal_valuation : implication_no_extremal_valuation_to_good_polynomial
  valuation_diff_subset : valuation_difference_subset_bound
  no_ext_to_powerset : implication_no_extremal_valuation_to_powerset_sum
  lift_preservation_f_holds_height_bound_roth_theorem : prop_lift_preservation_f
  brunn_minkowski_sparse : brunn_minkowski_implies_sparse_covering
  good_poly_implies_covering : brunn_minkowski_inductive_good_poly_implies_structured_covering
  trichotomy_implies : trichotomy_sparse_structured_implies_rho_weighted
  rho_implies_relaxed_rho : brunn_minkowski_inductive_rho_implies_relaxed_rho
  rho_val_subring : relaxed_rho_implies_valuation_subring
  lattice_bounds_conjunction : parameter_constraints_germ_weight_and_complexity_bounds
  cone_lift_preserves_val_reduction : long_chain_to_main_sqrt_bound
  ten_hypothesis_intermediate_implication_proof : minkowski_number_and_main_bound_implies_symmetric_set_bound
  main_result_wrapper_brunn_minkowski_lattice : implication_chain_a_brunn_minkowski_lattice
  chain_b : implication_chain_b_brunn_minkowski_lattice
  chain_c_lattice : implication_chain_c_brunn_minkowski_lattice
  height_basic_properties_hold : good_curve_structure
  cond_disc_bound : integral_basis_discriminant_bound
  implication_chain_d_2 : implication_chain_d_brunn_minkowski_lattice
  sum_inequality_2 : height_basic_properties_imply_sum_inequality
  unit_sum_height : unit_sum_height_control
  f_brunn_minkowski : implication_chain_f_brunn_minkowski_lattice
  representable_implies_conic : representable_implies_definite_conic
  embed : witt_vector_coeff_bounds
  transfer : transcendence_height_bounds
  implication_chain_4 : implication_chain_g_brunn_minkowski_lattice
  fourier_energy : fourier_energy_identity
  growth_dominance_2 : growth_dominance
  periodic_support : periodic_function_support
  elliptic_integral_vanishing_2 : elliptic_integral_vanishing
  elliptic_imp : elliptic_to_laplace_implication
  spectral_imp : spectral_implication

theorem main_theorem_structure_entropy_axioms_and_sumset_bounds.symmetric_set_bound_for_p_adic_transfer (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) : approx_pair_approximation_spec_factorization :=
  have d := s.inductive_step_implication s.square
  s.ten_hypothesis_intermediate_implication_proof s.minkowski_number_exists_2 (s.cone_lift_preserves_val_reduction s.cone_bound_implication d (s.weighted_to_restricted s.quadratic_energy_inequality_probabilistic_independence_bounds_2) s.cover s.triangle_inequality_preserved_by_linear_functional s.lattice_bounds_conjunction
    (s.rho_val_subring (s.rho_implies_relaxed_rho s.cone_bound_implication d (s.trichotomy_implies (s.lift_preservation_f_holds_height_bound_roth_theorem s.valuation_diff_subset (s.no_ext_to_powerset s.LT_no_boundary_negative_pair))
      (s.brunn_minkowski_sparse s.cone_bound_implication) (s.good_poly_implies_covering s.cone_bound_implication d (s.no_extremal_valuation s.LT_no_boundary_negative_pair))))))

theorem main_theorem_structure_entropy_axioms_and_sumset_bounds.conjunction_x (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) (sizes : polynomial_l1_norm_height) {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G)
    (frames : height_bound_multivariable G G) :
    bilinear_sum_bound (iterated_99_composition G) ∧ Lp_to_L2_interpolation_bound (iterated_99_composition G) ∧ elliptic_function_Lp_bound (iterated_99_composition G) := by
  have sum_product_over_equal_sum_tuples := s.implication_chain_4 f_is_additive s.height_basic_properties_hold s.representable_implies_conic s.embed s.transfer s.symmetric_set_bound_for_p_adic_transfer G h
    (s.f_brunn_minkowski f_is_additive sizes s.height_basic_properties_hold s.cond_disc_bound (s.sum_inequality_2 s.height_basic_properties_hold) s.unit_sum_height G h
      (s.main_result_wrapper_brunn_minkowski_lattice sizes G frames) (s.chain_c_lattice f_is_additive sizes G h (s.chain_b f_is_additive G h))
      (s.implication_chain_d_2 f_is_additive G h))
  obtain ⟨lt, -, -, mono, -, -, -, -, le, -⟩ := f_is_additive G h
  have hlt : ∀ l, G^[90] l < iterated_99_composition G l := fun l =>
    calc G^[90] l < G^[91] l := by rw [Function.iterate_succ_apply' G 90]; exact lt _
      _ ≤ G^[99 ^ 1] l := mono _ _ _ _ (by norm_num) le_rfl
      _ ≤ iterated_99_composition G l := le 1 (by norm_num) l
  have moment := s.growth_dominance_2 s.fourier_energy _ _ hlt sum_product_over_equal_sum_tuples
  refine ⟨fun l S hS b hb => (sum_product_over_equal_sum_tuples l S hS b hb).trans ?_, moment,
    s.spectral_imp s.fourier_energy s.periodic_support (s.elliptic_imp s.elliptic_integral_vanishing_2) _ moment⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hlt l).le) (by positivity)

end valuation_height_bounds_3.brunn_minkowski_lattice
