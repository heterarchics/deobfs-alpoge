import Proofs.flat_height_bound_proposal
import Proofs.flat_approximation
import Proofs.height_bound_framework
import Proofs.witt_matrix_existence

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain
open bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.step_case
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

abbrev combinatorial_data_structure (r : ℕ) : Type := Fin 3 × Option (Fin (r ^ 2))
abbrev move_type (r : ℕ) : Type := Fin 2 ⊕ combinatorial_data_structure r × Fin 3
def punctured_nhdb_image_power : Fin 3 → ℤ := ![0, 1, -1]
def line_chart {R : Type} [CommRing R] (j : Fin 3) (a b : R) : R := b - punctured_nhdb_image_power j * a
namespace combinatorial_data_structure
variable {r : ℕ} (f : combinatorial_data_structure r)
def e : ℕ := f.2.elim r (· + 1)
def masked_perturbed_ratio_flat_main_constructions : Fin 3 → ℕ := f.2.elim ![1, 2, r + 1] fun _ => ![4, 8 * f.e + 9, 12 * f.e + 8]
def constraint_vector : MvPolynomial (move_type r) ℤ :=
  X (.inr (f, 2)) * line_chart f.1 (X (.inl 0)) (X (.inl 1)) - X (.inr (f, 0)) ^ f.e * X (.inr (f, 1))
def modified_energy_functional (s l m : ℕ) : ℕ := spectral_decomposition_core m * ((f.e - 1) * l - s * f.e) - (f.e + m + 1)
end combinatorial_data_structure
def masked_perturbed_ratio_flat_main_constructions (r : ℕ) : move_type r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.masked_perturbed_ratio_flat_main_constructions x.2
structure transcendental_extension_setup {F : Type} [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : 2 * x * b = (b - a : 𝓞 F) ∧ ∀ j, line_chart j a b ≠ 0
  mem : Δ ∣ a ∧ Δ ∣ b ∧ Δ ≠ 0 ∧ 32 * (log_house Δ + Real.log (3 * approximation_constant F)) ≤ θ
  le : log_house a ≤ θ ∧ ∀ j, log_house (line_chart j a b) ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)
def flat_auxiliary_condition {F : Type} [Field F] [NumberField F] {r : ℕ} (f : combinatorial_data_structure r) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (t : Fin 3 → 𝓞 F) :
    Prop := (∀ i, t i ≠ 0 ∧ Δ ∣ t i ∧ log_house (t i) ≤ f.masked_perturbed_ratio_flat_main_constructions i * θ) ∧ t 2 * line_chart f.1 a b = t 0 ^ f.e * t 1

def main_polar_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (f : combinatorial_data_structure r) (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))), 1 ≤ r →
  4 * (r ^ 2 + 2) * bound_m_times_base s l m + 1 ≤ k → P ∈ intersection_submodule_height_bound_framework_4 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (fun j => (punctured_nhdb_image_power j : witt_vector_over_Zp p)) (r ^ 2) l (spectral_decomposition_core m) s →
  compatible_extension p (m + 1) k combinatorial_data_structure.constraint_vector (masked_perturbed_ratio_flat_main_constructions r) (X (.inr (f, 2)) ^ bound_m_times_base s l m)
    (fun _ : Unit => X (.inr (f, 0)) ^ f.modified_energy_functional s l m) (fun _ => f.modified_energy_functional s l m * f.masked_perturbed_ratio_flat_main_constructions 0) Finset.univ
    (bound_s_l_m s l m + bound_m_times_base s l m * f.masked_perturbed_ratio_flat_main_constructions 2)
    (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (fun i => teichm_ller_lift p (fun _ : move_type r => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i)) P)
def infinite_place_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (ν : ℝ), x ≠ 0 → x ≠ 1 → Δ ≠ 0 →
  4 * (log_house Δ + Real.log (3 * approximation_constant F)) ≤ ν → 8 * ν ≤ diophantine_approximation_height_bounds.ht x → ∃ a b, transcendental_extension_setup x Δ (diophantine_approximation_height_bounds.ht x + ν) a b ∧
    Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * (ν + 1)
def flat_height_one_construction : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : combinatorial_data_structure r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HeightOneSpectrum (𝓞 F) → ℕ), transcendental_extension_setup x Δ θ a b → f.2.isSome →
  (∀ v ∈ S, 0 < y v ∧ to_fin_conversion v Δ ≤ y v ∧ f.e * y v ≤ to_fin_conversion v (line_chart f.1 a b)) →
  ∃ t, flat_auxiliary_condition f Δ θ a b t ∧ ∀ v ∈ S, to_fin_conversion v (t 0) = y v ∧ to_fin_conversion v (t 2) = to_fin_conversion v Δ
def flat_one_log_place_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3),
  2 ≤ r → 4 * r ≤ θ → transcendental_extension_setup x Δ θ a b → ∃ t, flat_auxiliary_condition ((j, none) : combinatorial_data_structure r) Δ θ a b t ∧ ∀ v : InfinitePlace F,
    r * Real.log (v (t 0)) ≤ (r - 1) * θ + Real.log (v ((line_chart j a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (t 2))
def flat_height_summation : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F), transcendental_extension_setup x Δ θ a b →
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (j' : InfinitePlace F → Fin 3),
    let G := ∑ v ∈ S, to_fin_conversion v (line_chart (j v) a b) * top_val v +
      ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((line_chart (j' v) a b : 𝓞 F) : F)))
    finrank ℚ F * (3 * diophantine_approximation_height_bounds.ht x - 20) ≤ G ∧ G ≤ finrank ℚ F * (3 * θ) ∧
    ∑ v ∈ S, top_val v ≤ finrank ℚ F * diophantine_approximation_height_bounds.normalized_varying_places_height x ∧ ∑ v ∈ S, to_fin_conversion v Δ * top_val v ≤ finrank ℚ F * log_house Δ

def digit_weight (t : ℕ) : ℕ := q_t_bound 3 t
def composite_bound_at_three_flat_one_main (t : ℕ) : ℕ := s_q_t_bound (shifted_composite_expr 3) 3 t
def order (t : ℕ) : ℕ := half_power_of_two 3 (composite_bound_at_three_flat_one_main t) + 1
def fiber_card (t : ℕ) : ℕ := max (10 * digit_weight t ^ 2) (order t)
def frame_degree (t : ℕ) : ℕ :=
  20 * digit_weight t ^ 2 * bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + bound_l 3 (composite_bound_at_three_flat_one_main t)
def ratio_def (t : ℕ) : ℕ := digit_weight t * (digit_weight t ^ 2 + order t)
def orderability_in_high_dim : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (t : ℕ), x ≠ 0 → x ≠ 1 →
  ratio_def t * m3_bound_coefficient (order t) F ≤ diophantine_approximation_height_bounds.ht x → diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - 1 / (t + 1)) * diophantine_approximation_height_bounds.ht x →
  ∃ c : abelian_data F (order t) (frame_degree t) (move_type (digit_weight t)) (combinatorial_data_structure (digit_weight t)) (combinatorial_data_structure (digit_weight t)) Unit,
    diophantine_approximation_height_bounds.ht x ≤ c.θ ∧ c.bijective_point_evaluation_structure .inl ∧ ∀ (p : ℕ) [Fact p.Prime], frame_degree t < p →
      ∃ (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ frame_degree t ∧
        map_stab p (fun _ : move_type (digit_weight t) => order t) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename .inl h) ∈
          Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {P | c.good_prime_condition p P} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (frame_degree t)
def iterated_degree_bound_function_flat_one_main (t : ℕ) : ℕ := 40 * order (t + 1) ^ 3 * ratio_def (t + 1)

def flat_prop_bounded_approx_implies_main_existence : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → infinite_place_bounds
def valuation_height_bounds_6 : Prop := paired_orthogonality.approximate_element_in_ideal → flat_height_one_construction
def flat_prop_chain_to_flat_main_constructions_3 : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → flat_one_log_place_bounds
def flat_main_implication_chain : Prop := flat_discriminant_bound_prop → infinite_place_bounds → flat_height_one_construction → flat_one_log_place_bounds → flat_height_summation → main_polar_statement →
  uniform_existence_property 3 (shifted_composite_expr 3) (half_power_of_two 3) (bound_l 3) → orderability_in_high_dim
def flat_one_condition_d : Prop := orderability_in_high_dim → ∀ (E : ℕ → ℕ) (C : ℕ → ℕ → ℕ), (∀ t, 2 ≤ E t) →
  (∀ t, flat_height_bound_statement (E t) (order (t + 1)) (fiber_card (t + 1)) (C t)) →
  flat_general_bound iterated_degree_bound_function_flat_one_main (fun t => C t (frame_degree (t + 1)) + iterated_degree_bound_function_flat_one_main t) E
def flat_one_order_formula : Prop := ∀ t, iterated_degree_bound_function_flat_one_main t ≤ 2 ^ (2 ^ 13 * (t + 2))

end bounded_height_framework.Flat.One
