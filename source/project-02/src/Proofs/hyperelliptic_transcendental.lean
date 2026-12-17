import Proofs.subalgebra_dimension_formula
import Proofs.mordell_degree_bound

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

section
variable {k K Λ : Type} [Field k] [Field K] [Algebra k K] [CommRing Λ]

def degree_preservation_with_transcendental (g : ℕ) (G : k[X]) : Prop := (2 : k) ≠ 0 ∧ G.Separable ∧ G.natDegree = 2 * g + 2 ∧ IsSquare G.leadingCoeff

def cover_condition (g : ℕ) (G : ℤ[X]) (N : ℤ) : Prop :=
  ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → degree_preservation_with_transcendental g (G.map (Int.castRingHom κ))

def good_pair_transcendental_pair_hyperelliptic (G : k[X]) (x y : K) : Prop := Transcendental k x ∧ y ^ 2 = aeval x G ∧ adjoin k {x, y} = ⊤

def hahn_series_embedding_condition (j : K →ₐ[k] k⸨X⸩) (x y : K) (a b : k) : Prop :=
  j x = algebraMap k _ a + HahnSeries.single 1 1 ∧ (j y).order = 0 ∧ (j y).coeff 0 = b ∧ b ≠ 0

def kernel_vanishing_condition (R : Λ) (G : Λ[X]) : Prop := C R ∈ Ideal.span {G, derivative G}

def has_bounded_lift (O : ValuationSubring K) (D : Derivation ℤ K K) (x y η : K) : Prop :=
  ∃ u ∈ Subfield.closure {x, y}, O.valuation η ≤ O.valuation (D u / u)

def top_val (p G : ℂ[X]) : ℝ≥0∞ := ∫⁻ z : ℂ, ‖p.eval z‖ₑ ^ 2 / ‖G.eval z‖ₑ

def combined_field_map (t : Λ) : Λ[X] :=
  (4 * X ^ 2 - 4 * X + 3) * (C t * (X - 1) ^ 2 + X * (X + 2)) * (C t * ((X - 1) * (X - 3)) + X ^ 2)

def specific_quartic_polynomial : ℤ[X] := 25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62
end

def holds_for_all_ultraproducts (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], k[X] → K → K → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X]) (x y : K), (2 : k) ≠ 0 → G.Separable →
    0 < G.natDegree → good_pair_transcendental_pair_hyperelliptic G x y → P G x y

def hahn_series_statement_schema (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], (K →ₐ[k] k⸨X⸩) → k[X] → k[X] → k⸨X⸩ → k → Prop) :
    Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩), degree_preservation_with_transcendental g G → good_pair_transcendental_pair_hyperelliptic G x y → transcendental_growth_condition k K g → hahn_series_embedding_condition j x y a b → p.natDegree + 1 ≤ g →
    P j G p (j (aeval x p / y)) (p.eval a / b)

def existence_of_transcendental_pair : Prop := ∀ (k : Type) [Field k] (G : k[X]),
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x y : K), good_pair_transcendental_pair_hyperelliptic G x y

def sub_equiv_mapped_inductive : Prop := holds_for_all_ultraproducts fun {k K} _ _ _ _ x y => finrank k⟮x⟯ K = 2 ∧
  (∀ p q : k[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0) ∧ ∀ f : K,
    (∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y) ∧
    (IsIntegral (Algebra.adjoin k {x}) f ↔ ∃ p q : k[X], f = aeval x p + aeval x q * y)

def local_hahn_series_embedding_existence : Prop := holds_for_all_ultraproducts fun G x y => ∀ a b, b ≠ 0 → b ^ 2 = G.eval a → ∃ j, hahn_series_embedding_condition j x y a b

def reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G : k[X]), degree_preservation_with_transcendental g G →
  (reflect (2 * g + 2) G).Separable ∧ 0 < (reflect (2 * g + 2) G).natDegree ∧
    ∀ x y : K, good_pair_transcendental_pair_hyperelliptic G x y → good_pair_transcendental_pair_hyperelliptic (reflect (2 * g + 2) G) x⁻¹ (y / x ^ (g + 1))

def hahn_series_order_and_valuation_subring : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (G : k[X])
  (x y : K), degree_preservation_with_transcendental g G → good_pair_transcendental_pair_hyperelliptic G x y → transcendental_growth_condition k K g

def reduction_data_structure_perturbed_var_map_bounds : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), cover_condition g G N → w N = 1 → good_pair_transcendental_pair_hyperelliptic (G.map (Int.castRingHom F)) x y → local_growth_realization K g w.1

def laurent_series_derivative_as_derivation : Prop := ∀ (k : Type) [Field k], ∃ D : Derivation k k⸨X⸩ k⸨X⸩, ∀ f, D f = LaurentSeries.derivative k f

def finite_place_integrality : Prop := ∀ (Λ : Type) [CommRing Λ] (G : Λ[X]) (N : Λ),
  (∀ (κ : Type) [Field κ] (ρ : Λ →+* κ), ρ N ≠ 0 → (G.map ρ).Separable) → ∃ e : ℕ, kernel_vanishing_condition (N ^ e) G

def derivation_integral_point_decomposition : Prop := ∀ (Λ L M : Type) [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M] (D : Derivation Λ L M) (O : ValuationSubring L) (g : ℕ) (G p : Λ[X]) (R : Λ)
  (x y : L), (∀ c, algebraMap Λ L c ∈ O) → G.natDegree ≤ 2 * g + 2 → p.natDegree + 1 ≤ g → kernel_vanishing_condition R G →
  kernel_vanishing_condition R (reflect (2 * g + 2) G) → y ≠ 0 → y ^ 2 = aeval x G → ∃ a ∈ O, ∃ b ∈ O, ∃ u ∈ O, ∃ v ∈ O,
    u ∈ Subfield.closure {x, y} ∧ v ∈ Subfield.closure {x, y} ∧
      (algebraMap Λ L R * aeval x p / y) • D x = a • D u + b • D v

def coefficient_one_constant_term_property : Prop := hahn_series_statement_schema fun j _ _ η c => laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) η ∧ η.coeff 0 = c

def holomorphic_polynomial_eval : Prop := ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (h : ℂ → ℝ≥0∞), IsOpen U → DifferentiableOn ℂ Φ U → Measurable h →
  ∫⁻ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z ≤ ∫⁻ z in U, h z * ‖deriv Φ z‖ₑ ^ 2

def weight_sum_upper_bound : Prop := hahn_series_statement_schema fun j G p η _ => ∀ σ, 4 * top_val (p.map σ) (G.map σ) ≤ 1 → complex_integral_derivative_condition 1 (valuation_adjoin_subalgebra j) η σ

def eventual_valuation_bound : Prop := ∀ (g : ℕ) (G p : ℂ[X]), degree_preservation_with_transcendental g G → p.natDegree + 1 ≤ g →
  ∀ᶠ c : ℕ in Filter.atTop, 4 * top_val (C (c : ℂ)⁻¹ * p) G ≤ 1

def product_formula_finite_support : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : F) (e R : ℕ) (c : FinitePlace F → F), b ≠ 0 →
  R ≠ 0 → (∀ v, c v = R * (if v a < 1 then 1 else a ^ e) / b) → {v : FinitePlace F | v (c v) ≠ 1}.Finite ∧
    ∑ᶠ v : FinitePlace F, Real.log (v (c v)) = e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v b) - e * log⁺ (v a))

def finite_place_sum_bound_mordell_heights_and_laurent_derivatives : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 → ∃ S : Finset (FinitePlace F),
  (∀ w ∉ S, w n = 1) ∧ 0 ≤ sum_log_abs_norm_places (S : Set (FinitePlace F)) ∧
    sum_log_abs_norm_places (S : Set (FinitePlace F)) ≤ finrank ℚ F * Real.log |(n : ℝ)|

def height_bound_via_subalgebra : Prop := ∀ (F : Type) [Field F] [NumberField F] (e R : ℕ) (G : ℤ[X]) (N : ℤ) (a b : F)
  (p : InfinitePlace F → F[X]), N ≠ 0 → R ≠ 0 → cover_condition (e + 1) G N → b ≠ 0 → b ^ 2 = aeval a G →
  (∀ v, (p v).natDegree ≤ e ∧ (p v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
    4 * top_val ((p v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1) →
  (∀ (L : Type) [Field L] [Algebra F L] (D : Derivation ℤ L L) (O : ValuationSubring L) (x y : L), y ≠ 0 →
    y ^ 2 = aeval x G → has_bounded_lift O D x y (R * x ^ e / y * D x) ∧
      (O.valuation (algebraMap F L a) < 1 → has_bounded_lift O D x y (R / y * D x))) →
  ∃ A : Subalgebra F F⸨X⸩, smooth_subalgebra_with_pole_count (e + 1) A ∧
    (∀ w : FinitePlace F, w N = 1 → w (small (e + 1)) = 1 → height_bounds_product_formula (e + 1) A w.1) ∧
    ∀ h, height_bound_for_derivative_data 1 (cast_succ_2 A F) h → e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) ≤ h

def closed_point_data : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (G : ℤ[X]) (x y : L),
  x ∈ O → y ≠ 0 → y ^ 2 = aeval x G → O.valuation 2 = 1 → (∃ i ≤ 2, O.valuation (aeval x (derivative^[i] G)) = 1) →
    has_bounded_lift O D x y (1 / y * D x)

def specific_polynomial_genus_two_property : Prop := ∀ (κ : Type) [Field κ] (t : κ), (6 : κ) ≠ 0 →
  (t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 → degree_preservation_with_transcendental 2 (combined_field_map t)) ∧
  (∀ x, (∀ i ≤ 2, (derivative^[i] (combined_field_map t)).eval x = 0) → t = 0 ∧ x = 0) ∧
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (combined_field_map t))).eval 0 ≠ 0

def normal_form_local : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L), y ≠ 0 →
  y ^ 2 = aeval x (combined_field_map t) → O.valuation 6 = 1 → O.valuation t < 1 → O.valuation x < 1 → has_bounded_lift O D x y (x / y * D x)

def uniform_constant_mod12 : Prop := ∃ R : ℕ, R ≠ 0 ∧ ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
  (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (combined_field_map t) →
    has_bounded_lift O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → has_bounded_lift O D x y (R / y * D x))

def asymptotic_degree_bound : Prop := ∃ c t₀ : ℕ, c ≠ 0 ∧ ∀ t : ℕ, t₀ ≤ t → 4 * top_val (C (t / c : ℂ) * (X - 1)) (combined_field_map (t : ℂ)) ≤ 1

def rational_approximation_bounds_mordell_heights_and_laurent_derivatives_3 : Prop := ∀ (t : ℕ) (a : ℚ), 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  (∃ b : ℚ, b ≠ 0 ∧ b ^ 2 = aeval a (combined_field_map (t : ℤ))) ∧ |a| ≤ 1 ∧ 1 / 8 ≤ |a - 1| ∧ 2 * Real.log t - 5 ≤ logHeight₁ a

def number_field_height_discriminant : Prop := ∀ (e r : ℕ) (G : ℤ[X]) (N : ℤ) (α β B : ℝ), N ≠ 0 → cover_condition (e + 1) G N →
  bounded_degree_bound_property_mordell_heights_and_laurent_derivatives (e + 1) r α β B → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b : F), finrank ℚ F ≤ r →
    b ≠ 0 → b ^ 2 = aeval a G → e * logHeight₁ a ≤ β * Real.log |(NumberField.discr F : ℝ)| + c

def ratio_set_condition : Prop := cover_condition 2 (X ^ 6 - 2) 6 ∧ ∀ r : ℕ, 0 < r → cover_condition (2 * r - 1) (specific_quartic_polynomial.comp (X ^ r)) (930 * r)

def unbounded_height_cubic : Prop := ∀ M : ℝ, (∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧ M ≤ logHeight₁ u) ∧
  ∃ z v : ℚ, v ≠ 0 ∧ v ^ 2 = aeval z specific_quartic_polynomial ∧ M ≤ logHeight₁ z

def coprime_pair_height_bounds : Prop := ∀ (z : ℚ) (r : ℕ), 0 < r → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (θ : F),
  θ ^ r = z ∧ ℚ⟮θ⟯ = ⊤ ∧ finrank ℚ F ≤ r ∧ r * logHeight₁ θ = finrank ℚ F * logHeight₁ z

def factorial_bounds_and_discriminant_height : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F), ℚ⟮θ⟯ = ⊤ →
  Real.log |(NumberField.discr F : ℝ)| ≤ (2 * finrank ℚ F - 2) * logHeight₁ θ + finrank ℚ F ^ 2

def quadratic_discriminant_bound_mordell_heights_and_laurent_derivatives : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F) (u : ℚ), ℚ⟮θ⟯ = ⊤ → θ ^ 2 = u →
  IsSquare u.den → finrank ℚ F = 2 → Real.log |(NumberField.discr F : ℝ)| ≤ logHeight₁ u + 2

structure core_hypotheses_bundle : Prop where
  closure : frame_element_transcendence
  main_hypotheses_bundle : main_hypotheses_bundle_main_approximation_theorem
  has_neg_order_element : has_negative_order_element
  cardinality_delta_norm_bounds : is_integrally_closed_with_division
  conjunction_2 : extended_scheme_height_properties
  degree_plus_one_le_val_plus_bound : herbrand_dimension_formula_2.herbrand_dimension_formula

def implies_local_solution_existence : Prop := sub_equiv_mapped_inductive → local_hahn_series_embedding_existence
def chain_to_mordell_heights_and_laurent_derivatives_2 : Prop := core_hypotheses_bundle → sub_equiv_mapped_inductive → local_hahn_series_embedding_existence → reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2 → hahn_series_order_and_valuation_subring
def number_field_genus_place_bound_implication : Prop := existence_of_transcendental_pair → sub_equiv_mapped_inductive → hahn_series_order_and_valuation_subring → reduction_data_structure_perturbed_var_map_bounds
def chain_to_mordell_heights_and_laurent_derivatives_4 : Prop := core_hypotheses_bundle → laurent_series_derivative_as_derivation → reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2 → derivation_integral_point_decomposition → coefficient_one_constant_term_property
def chain_to_mordell_heights_and_laurent_derivatives_5 : Prop := core_hypotheses_bundle → laurent_series_derivative_as_derivation → sub_equiv_mapped_inductive → holomorphic_polynomial_eval → weight_sum_upper_bound
def main_hypothesis_chain_a_mordell_heights_and_laurent_derivatives : Prop :=
  core_hypotheses_bundle → existence_of_transcendental_pair → local_hahn_series_embedding_existence → hahn_series_order_and_valuation_subring → reduction_data_structure_perturbed_var_map_bounds → laurent_series_derivative_as_derivation → coefficient_one_constant_term_property → weight_sum_upper_bound → product_formula_finite_support → height_bound_via_subalgebra
def main_hypothesis_chain_b_mordell_heights_and_laurent_derivatives : Prop := reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2 → finite_place_integrality → derivation_integral_point_decomposition → closed_point_data → specific_polynomial_genus_two_property → normal_form_local → uniform_constant_mod12
def conjunction_of_hypotheses_chain_c : Prop := finite_place_sum_bound_mordell_heights_and_laurent_derivatives → height_bound_via_subalgebra → specific_polynomial_genus_two_property → uniform_constant_mod12 → asymptotic_degree_bound → rational_approximation_bounds_mordell_heights_and_laurent_derivatives_3 → binomial_factor
def conjunction_of_hypotheses_chain_d : Prop := reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2 → finite_place_integrality → derivation_integral_point_decomposition → eventual_valuation_bound → finite_place_sum_bound_mordell_heights_and_laurent_derivatives → height_bound_via_subalgebra → number_field_height_discriminant
def conjunction_of_hypotheses_chain_e : Prop :=
  number_field_height_discriminant → ratio_set_condition → unbounded_height_cubic → coprime_pair_height_bounds → factorial_bounds_and_discriminant_height → quadratic_discriminant_bound_mordell_heights_and_laurent_derivatives → neg_degree_bound_g2_r2_and_odd

theorem height_bound_triple_conclusion (e : core_hypotheses_bundle) (subfield_gen : existence_of_transcendental_pair) (alg_closed_filtration_parametrization : sub_equiv_mapped_inductive) (exp : implies_local_solution_existence) (rev : reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2)
    (gen : chain_to_mordell_heights_and_laurent_derivatives_2) (red : number_field_genus_place_bound_implication) (generalized_eigenspace_mul_pow : laurent_series_derivative_as_derivation) (max_distance : finite_place_integrality) (res : derivation_integral_point_decomposition) (nonvanishing_series_implies_property : chain_to_mordell_heights_and_laurent_derivatives_4)
    (holo_poly_eval : holomorphic_polynomial_eval) (conjecture_torsion_bound_via_field_extension : chain_to_mordell_heights_and_laurent_derivatives_5) (fin : eventual_valuation_bound) (sum : product_formula_finite_support) (power_series_ideal_generation_graded_ideal_power_series_valuatio : finite_place_sum_bound_mordell_heights_and_laurent_derivatives) (low : main_hypothesis_chain_a_mordell_heights_and_laurent_derivatives)
    (charpoly_transfer_corollary : closed_point_data) (h_genus_two_prop : specific_polynomial_genus_two_property) (uniform_bound_product_norm : normal_form_local) (log : main_hypothesis_chain_b_mordell_heights_and_laurent_derivatives) (flat_case_split : asymptotic_degree_bound) (poincare_series_poincare_series_automorphic_3 : rational_approximation_bounds_mordell_heights_and_laurent_derivatives_3)
    (one : conjunction_of_hypotheses_chain_c) (fix : conjunction_of_hypotheses_chain_d) (block_to_move_alt : ratio_set_condition) (h_unbounded_cubic : unbounded_height_cubic) (galois_ratio_value : coprime_pair_height_bounds)
    (and_subspace_intersection_trivial : factorial_bounds_and_discriminant_height) (exists_homogeneous_poly_eval_fourth_power : quadratic_discriminant_bound_mordell_heights_and_laurent_derivatives) (two : conjunction_of_hypotheses_chain_e) : binomial_factor ∧ neg_degree_bound_g2_r2_and_odd :=
  have g := gen e alg_closed_filtration_parametrization (exp alg_closed_filtration_parametrization) rev
  have h := low e subfield_gen (exp alg_closed_filtration_parametrization) g (red subfield_gen alg_closed_filtration_parametrization g) generalized_eigenspace_mul_pow (nonvanishing_series_implies_property e generalized_eigenspace_mul_pow rev res) (conjecture_torsion_bound_via_field_extension e generalized_eigenspace_mul_pow alg_closed_filtration_parametrization holo_poly_eval) sum
  ⟨one power_series_ideal_generation_graded_ideal_power_series_valuatio h h_genus_two_prop (log rev max_distance res charpoly_transfer_corollary h_genus_two_prop uniform_bound_product_norm) flat_case_split poincare_series_poincare_series_automorphic_3, two (fix rev max_distance res fin power_series_ideal_generation_graded_ideal_power_series_valuatio h) block_to_move_alt h_unbounded_cubic galois_ratio_value and_subspace_intersection_trivial exists_homogeneous_poly_eval_fourth_power⟩

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
