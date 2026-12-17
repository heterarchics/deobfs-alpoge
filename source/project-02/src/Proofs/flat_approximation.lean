import Proofs.witt_vector_cross_product
import Proofs.flat_solution_system
import Proofs.flat_height_symmetric_bound

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

section Defs
variable {F : Type} [Field F] [NumberField F]
def different_multiplicity (v : HeightOneSpectrum (𝓞 F)) : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
structure transcendental_extension_setup (x : F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : x * ((a + b : 𝓞 F) : F) = a ∧ a * b * (a + b) ≠ 0
  mem : a ∈ different_radical_ideal F ∧ b ∈ different_radical_ideal F
  le : log_house a ≤ θ ∧ log_house b ≤ θ ∧ log_house (a + b) ≤ θ ∧ m3_bound_coefficient 2 F ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 3) ≤ max (v a) (v b)
def flat_vector_construction {r : ℕ} (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : move_type r → 𝓞 F := Sum.elim ![a, b] fun x => t x.2
structure flat_auxiliary_condition {r : ℕ} (f : combinatorial_data_structure r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Prop where
  flat : t 3 = 1 ∧ ∀ i, approximation_by_surjective_eval 2 (t i) ∧ log_house (t i) ≤ f.masked_perturbed_ratio_flat_main_constructions i * θ
  rel : aeval (flat_vector_construction a b t) f.constraint_vector = 0
  form : ∀ s, aeval (flat_vector_construction a b t) (f.submodule_2 s) ≠ 0 ∧ log_house (aeval (flat_vector_construction a b t) (f.submodule_2 s)) ≤ f.weight_tuple s * θ
def flat_height_one_spectrum_eval {r : ℕ} (f : combinatorial_data_structure r) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (s : Fin 6) : ℝ :=
  to_fin_conversion v (aeval (flat_vector_construction a b t) (f.submodule_2 s))
def flat_infinite_place_defect {r : ℕ} (f : combinatorial_data_structure r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : InfinitePlace F) (s : Fin 6) : ℝ :=
  f.weight_tuple s * θ - Real.log (v ((aeval (flat_vector_construction a b t) (f.submodule_2 s) : 𝓞 F) : F))
end Defs
def tendsto_cubic_bound {r : ℕ} (f : combinatorial_data_structure r) (m δ y : ℕ) : Prop := f.isLeft ∧ δ + 1 ≤ f.e * y ∧ y ≤ max m (δ + 1) ∧
  if f.shift then m = 0 ∧ f.e = δ + 1 ∧ f.k = 1 ∧ y = 1 else f.k * y ≤ m
def lift_scale_factor {r : ℕ} (f : combinatorial_data_structure r) (m δ y : ℕ) : ℕ := if f.shift then δ else max (f.e * y) (δ + 1 + m - f.k * y)

def infinite_place_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ∃ a b, transcendental_extension_setup x (diophantine_approximation_height_bounds.ht x + m3_bound_coefficient 2 F) a b
def flat_parameter_existence : Prop := ∀ (r m δ : ℕ) (j : Fin 3), 2 ≤ r → ∃ (f : combinatorial_data_structure r) (y : ℕ), f.build_frame = j ∧ tendsto_cubic_bound f m δ y ∧
  r * lift_scale_factor f m δ y ≤ r * min m 1 + (r + 2) * δ + m
def approximate_element_in_ideal : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (c : HeightOneSpectrum (𝓞 F) → 𝓞 F) (e : HeightOneSpectrum (𝓞 F) → ℕ) (I : Ideal (𝓞 F)) (η : F) (ν : ℝ), I ≠ ⊥ →
  ∑ v ∈ S, e v * top_val v + Real.log (Ideal.absNorm I) + ∑ v : InfinitePlace F, v.mult * Real.posLog (v η) ≤ finrank ℚ F * ν →
  ∃ z : 𝓞 F, z ≠ 0 ∧ (∀ v ∈ S, z - c v ∈ v.asIdeal ^ e v) ∧ (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z ∈ v.asIdeal ^ j) ∧
    ∀ v : InfinitePlace F, v z * max 1 (v η) ≤ 3 * approximation_constant F * Real.exp ν
def flat_height_one_construction : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : combinatorial_data_structure r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m y : HeightOneSpectrum (𝓞 F) → ℕ), transcendental_extension_setup x θ a b → f.isLeft →
  (∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ to_fin_conversion v (![a, b, a + b] f.build_frame) = to_fin_conversion v (![b, a, a] f.build_frame) + m v ∧
    tendsto_cubic_bound f (m v) (different_multiplicity v) (y v)) → ∃ t, flat_auxiliary_condition f θ a b t ∧ ∀ v ∈ S,
    f.weight_constraint (flat_height_one_spectrum_eval f a b t v) (flat_height_one_spectrum_eval f a b t v 0 + flat_height_one_spectrum_eval f a b t v 1 - lift_scale_factor f (m v) (different_multiplicity v) (y v)) ∧
    ∑ s, flat_height_one_spectrum_eval f a b t v s ≤ 6 * to_fin_conversion v (a * b * (a + b)) + 3 * lift_scale_factor f (m v) (different_multiplicity v) (y v)
def flat_one_log_place_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3), 2 ≤ r →
  4 * r ≤ θ → transcendental_extension_setup x θ a b → ∃ t, flat_auxiliary_condition (.inr j : combinatorial_data_structure r) θ a b t ∧ ∀ v : InfinitePlace F,
    (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
    let o := flat_infinite_place_defect (.inr j : combinatorial_data_structure r) θ a b t v
    combinatorial_data_structure.weight_constraint (.inr j : combinatorial_data_structure r) o (o 0 + o 1 - (o 0 / r + 6 * r)) ∧ o 1 ≤ 4 ∧ ∑ s, o s ≤ 3 * o 0 + 20 * r
def flat_height_summation : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (m : HeightOneSpectrum (𝓞 F) → ℕ)
  (j' : InfinitePlace F → Fin 3), transcendental_extension_setup x θ a b → (∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal) →
  (∀ v ∈ S, (∀ i, to_fin_conversion v (![a, b, a + b] i) ≤ to_fin_conversion v (![a, b, a + b] (j v))) ∧
    to_fin_conversion v (![a, b, a + b] (j v)) = to_fin_conversion v (![b, a, a] (j v)) + m v) →
  (∀ (v : InfinitePlace F) i, v ((![a, b, a + b] (j' v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
  let P := ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((![a, b, a + b] (j' v) : 𝓞 F) : F)))
  finrank ℚ F * (θ - diophantine_approximation_height_bounds.ht x - 4) ≤ ∑ v ∈ S, to_fin_conversion v (![b, a, a] (j v)) * top_val v ∧
  finrank ℚ F * (3 * diophantine_approximation_height_bounds.ht x - 8) ≤ ∑ v ∈ S, m v * top_val v + P ∧
  ∑ v ∈ S, to_fin_conversion v (a * b * (a + b)) * top_val v + P ≤ finrank ℚ F * (3 * θ) ∧
  ∑ v ∈ S, (min (m v) 1 : ℕ) * top_val v ≤ finrank ℚ F * diophantine_approximation_height_bounds.normalized_varying_places_height x ∧
  ∑ v ∈ S, different_multiplicity v * top_val v ≤ finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F

def omega_tprod (r : ℕ) : ℕ := 10 ^ 5 * r
def flat_polynomial_degree (r : ℕ) : ℕ := (omega_tprod r * flat_degree_bound r + 1) ^ 6
def orderability_in_high_dim : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ), 10 ≤ r →
  transcendental_extension_setup x θ a b → θ ≤ 500 * diophantine_approximation_height_bounds.ht x → 40 * r ^ 2 ≤ diophantine_approximation_height_bounds.ht x →
  diophantine_approximation_height_bounds.normalized_varying_places_height x + (1 + 2 / r) * normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ (1 / 2 - 4 / r) * diophantine_approximation_height_bounds.ht x →
  ∃ c : abelian_data F 2 (flat_polynomial_degree r) (move_type r) (combinatorial_data_structure r) (combinatorial_data_structure r) (Fin 6 → Fin (omega_tprod r * flat_degree_bound r + 1)),
    c.θ = θ ∧ (∀ i, c.z (.inl i) = ![a, b] i ∧ c.w (.inl i) = 1) ∧ ∀ (p : ℕ) [Fact p.Prime], flat_polynomial_degree r < p →
      ∀ (B A : Fin 3 → MvPolynomial (Fin 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (P : combinatorial_structure_probabilistic_independence_bounds_2 p 2 (move_type r)), (∀ v, degree_constraint (B v) (A v)) →
      (∀ f : combinatorial_data_structure r, witt_bilinear_form (B f.build_frame) (A f.build_frame) (symbol p 2 f.fst_3) (symbol p 2 f.snd) = P) → c.good_prime_condition p (P ^ omega_tprod r)
def digit_weight (t : ℕ) : ℕ := 30 * (t + 1)
def flat_iteration_degree_bound (C : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := C (flat_polynomial_degree (digit_weight t)) (flat_polynomial_degree (digit_weight t)) + 40 * digit_weight t ^ 2

def flat_prop_bounded_approx_implies_main_existence : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → infinite_place_bounds
def flat_prop_approx_implies_approx_with_height_bound : Prop := approximation_property_algebraic_number_theory_minkowski → approximate_element_in_ideal
def valuation_height_bounds_6 : Prop := divisibility_ideal_closure_properties → kahler_zero_implies_two_div → kahler_differential_ideal_bound → approximate_element_in_ideal → flat_height_one_construction
def flat_prop_chain_to_flat_main_constructions_3 : Prop := divisibility_ideal_closure_properties → kahler_zero_implies_two_div → kahler_differential_ideal_bound → bounded_approximation_property_algebraic_number_theory_minkowski → flat_one_log_place_bounds
def flat_main_implication_chain : Prop := kahler_zero_implies_two_div → kahler_differential_ideal_bound → flat_parameter_existence → flat_height_one_construction → flat_one_log_place_bounds → flat_height_summation → weight_degree_coverage →
  cone_replacement_property → flat_filtration_submodules → orderability_in_high_dim
def flat_degree_bounds : Prop := witt_poly_evaluation → infinite_place_bounds → orderability_in_high_dim → construction_data_structure_matrix_quadratic_forms → ∀ (E : ℕ) (C : ℕ → ℕ → ℕ), 2 ≤ E →
  (∀ a, 3 ≤ a → main_existence_statement_flatness_system_polynomials_and_solution_existence E 2 a (C a)) → flat_symmetric_bound (flat_iteration_degree_bound C) E

end bounded_height_framework.Flat.paired_orthogonality
