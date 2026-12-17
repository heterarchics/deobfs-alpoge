import Proofs.adelic_cover_integral_basis
import Proofs.root_of_unity_weights

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.flatness_data
variable (D : flatness_data)

def single_element (R : Type) [CommRing R] (x x' : vec_2 D.n R) : vec_2 D.n R := ad D.L R x *ᵥ x'
def is_good_transform {R : Type} [CommRing R] (g : sq_matrix D.n R) : Prop := IsUnit g.det ∧ ∀ x, g * ad D.L R x = ad D.L R (g *ᵥ x) * g
def is_fixed_point_condition (g : sq_matrix D.n ℂ) (x y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ D.prime_subgroup y *ᵥ (aeval_comp_C_eq_algebraMap y - g *ᵥ aeval_comp_C_eq_algebraMap x) = aeval_comp_C_eq_algebraMap y - g *ᵥ aeval_comp_C_eq_algebraMap x
def coefficient_true_branch (y : vec_2 D.n ℝ) : sq_matrix D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2
abbrev expressible_with_equality_constraint (n : ℕ) := Fin n → Fin n → ℂ

def arc_relation_property : Prop := ∀ D : flatness_data, (∀ y₁ ∈ D.X, ContinuousOn (D.co y₁) D.X ∧ ∀ y ∈ D.X, D.pm y₁ *ᵥ D.co y₁ y = D.co y₁ y ∧
    D.periodicity_data_structure (D.co y₁ y) y₁ y ∧ (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 ∧
    ∀ O ∈ 𝓝[D.X] y, D.co y₁ '' O ∈ 𝓝[{ξ | D.pm y₁ *ᵥ ξ = ξ}] D.co y₁ y) ∧
  ∀ Z : vec_2 D.n ℝ, is_good_transform D (NormedSpace.exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, NormedSpace.exp (ad D.L ℝ Z) *ᵥ y ∈ D.X
def structural_axioms : Prop := ∀ D : flatness_data, (∀ Z, ad D.L ℂ Z ^ 3 = 0 → is_good_transform D (D.e2 Z)) ∧
  (∀ (a : D.cone_data_approximation_admissibility) z z', D.e2 (a.cone_vector (z + z')) = D.e2 (a.cone_vector z) * D.e2 (a.cone_vector z')) ∧ ∀ x ∈ D.X, is_good_transform D (coefficient_true_branch D x) ∧
    (∀ ξ, D.pm x *ᵥ ξ = ξ → ad D.L ℂ ξ ^ 3 = 0) ∧
    (∀ v : sq_matrix D.n ℝ, D.good_matrix_predicate (v.map ofReal) x → v * ad D.L ℝ x = ad D.L ℝ x * v) ∧ ∀ g y, is_good_transform D g → is_fixed_point_condition D g x y →
      (∀ y', is_fixed_point_condition D g x y' → y' = y) ∧ (∀ g' y', is_good_transform D g' → (is_fixed_point_condition D g' y y' ↔ is_fixed_point_condition D (g' * g) x y')) ∧
      ∀ v, D.good_matrix_predicate v y ↔ D.good_matrix_predicate (g⁻¹ * v * g) x
def spectral_data_statement : Prop := ∀ D : flatness_data, ∀ y₀ ∈ D.X, ∀ y₁ ∈ D.X, ∃ Φ : expressible_with_equality_constraint D.n → vec_2 D.n ℂ, AnalyticAt ℂ Φ (1 : sq_matrix D.n ℂ) ∧
  (∀ Z, y₀ = y₁ → fderiv ℂ Φ (1 : sq_matrix D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z) ∧ ∀ O ∈ 𝓝[D.X] y₁,
    ∀ᶠ g in 𝓝 (1 : sq_matrix D.n ℂ), is_good_transform D g → ∃ y ∈ O, is_fixed_point_condition D g y₁ y ∧ D.co y₀ y = Φ g
def main_implication_1_analytic_structural_axioms : Prop := arc_relation_property → structural_axioms → spectral_data_statement
def canonical_measure_fubini : Prop := ∀ (D : flatness_data) (a : D.cone_data_approximation_admissibility), ∀ x₀ ∈ D.X, ∃ (k : ℕ) (ξ : Fin k → vec_2 D.n ℂ), (∀ i, D.pm x₀ *ᵥ ξ i = ξ i) ∧
  (∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.X] x₀, ∃ p ∈ O,
    is_fixed_point_condition D (D.e2 (a.cone_vector p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x) ∧
  ∃ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ p ∈ O, ∀ p' ∈ O, ∀ x,
    is_fixed_point_condition D (D.e2 (a.cone_vector p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x → is_fixed_point_condition D (D.e2 (a.cone_vector p'.1) * D.e2 (∑ i, p'.2 i • ξ i)) x₀ x → p = p'
def main_implication_2_analytic_structural_axioms : Prop := arc_relation_property → structural_axioms → spectral_data_statement → canonical_measure_fubini
def bounded_orbit_set {D : flatness_data} (a : D.cone_data_approximation_admissibility) (B : ℝ) : Set (vec_2 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ a.K,
  D.periodicity_data_structure (a.cone_vector fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def orbit_boundedness : Prop := ∀ (D : flatness_data) (a : D.cone_data_approximation_admissibility), ∃ B, a.set ⊆ bounded_orbit_set a B
def analytic_continuation_bound_analytic_structural_axioms : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ a : D.cone_data_approximation_admissibility, ∀ x₀ ∈ a.K, ∃ η : ℝ, 0 < η ∧
  ∃ Θ : (Fin a.m → ℂ) × vec_2 D.n ℂ → κ → ℂ, AnalyticOnNhd ℂ Θ (Metric.ball 0 (Real.exp (Real.pi * η / M)) ×ˢ
    Metric.ball (D.co D.y₀ x₀) η) ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.periodicity_data_structure (a.cone_vector z) x y →
      matrix_quadratic_form_bounds.sieve_parameter_conditions (Θ (fun j => matrix_quadratic_form_bounds.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
def main_theorem_37 : Prop := matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.main_subspace_theorem_statement → matrix_quadratic_form_bounds.F.dimension_equals_height → structural_axioms → spectral_data_statement → canonical_measure_fubini → orbit_boundedness → analytic_continuation_bound_analytic_structural_axioms → countable_fields

def weight_graded_structure_theorem : Prop := ∀ (ι A : Type) [Fintype ι] (𝒰 : Ultrafilter A) (l : A → ι → ℝ), ∃ (a : ι → ℤ) (φ : A → ι → ℝ) (C : ℝ),
  (∀ᶠ y in (𝒰 : Filter A), ∀ i, |l y i - φ y i| ≤ C) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∀ y, ∑ i, m i * φ y i = 0) ∧
    (0 < ∑ i, m i * a i → Tendsto (fun y => ∑ i, m i * φ y i) (𝒰 : Filter A) atTop)
structure step_function_structure_entropy_decomposition_determinant (W : ℤ → rational_submodule D.n) : Prop where
  anti : Antitone W
  two_element_finset : ∃ b, W b = ⊥ ∧ W (-b) = ⊤
  single_element : ∀ b c, ∀ x ∈ W b, ∀ x' ∈ W c, single_element D ℚ x x' ∈ W (b + c)
  dual : ∀ b x, x ∈ W (-b) ↔ ∀ x' ∈ W (b + 1), x ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ x' = 0
structure weight_data_structure_analytic_structural_axioms (W : ℤ → rational_submodule D.n) (y H : vec_2 D.n ℝ) (f : ℤ →₀ vec_2 D.n ℝ) : Prop where
  mem : y ∈ D.X ∧ H ∈ D.pp y
  subring_of_pairs : ∀ b, ∀ x ∈ real_span_lie (W b), single_element D ℝ H x - (b : ℝ) • x ∈ real_span_lie (W (b + 1))
  cmp : (f.sum fun _ x => x) = y ∧ ∀ b, single_element D ℝ H (f b) = (b : ℝ) • f b
def jordan_decomposition_limit : Prop := ∀ (D : flatness_data) P (c : ℝ) (𝒰 : Ultrafilter (vec_2 D.n ℝ)), 0 < c → (∀ᶠ y in (𝒰 : Filter _), D.GoodValuationFamily P c y) →
  ∃ W y₁ H f, step_function_structure_entropy_decomposition_determinant D W ∧ weight_data_structure_analytic_structural_axioms D W y₁ H f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ y in (𝒰 : Filter _), ∃ Z ∈ real_span_lie (W 0), ‖Z‖ < ε ∧
    ∃ φ : ℤ → ℝ, MonotoneOn φ (insert 0 f.support) ∧ (∀ b, φ (-b) = -φ b) ∧
      y = NormedSpace.exp (ad D.L ℝ Z) *ᵥ f.sum fun b x => Real.exp (φ b) • x
def main_implication_4_analytic_structural_axioms : Prop := matrix_quadratic_form_bounds.valuation_matrix_bounds → arc_relation_property → structural_axioms → spectral_data_statement → weight_graded_structure_theorem → jordan_decomposition_limit
structure sl2_triple_structure_analytic_structural_axioms (y : vec_2 D.n ℝ) {ι : Type} [Fintype ι] (e : ι → vec_2 D.n ℝ) : Prop where
  double_commutator_map : ∀ i j, single_element D ℝ (e i) (e j) = 0 ∧ (i ≠ j → single_element D ℝ (e i) (coefficient_true_branch D y *ᵥ e j) = 0)
  epsilon_index : ∀ i, single_element D ℝ (y - ∑ j, (e j + coefficient_true_branch D y *ᵥ e j)) (e i) = 0
  sl2 : ∀ i, single_element D ℝ (single_element D ℝ (e i) (coefficient_true_branch D y *ᵥ e i)) (e i) = -(2 : ℝ)⁻¹ • e i
  nil : ∀ s t : Finset ι, Disjoint s t → ad D.L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, coefficient_true_branch D y *ᵥ e i) ^ 3 = 0
def galois_characterization : Prop := ∀ D : flatness_data, ∀ y ∈ D.X, ∀ H ∈ D.pp y, ∃ (r : ℕ) (e : Fin r → vec_2 D.n ℝ) (l : Fin r → ℝ), StrictAnti l ∧
  (∀ i, 0 < l i ∧ e i ≠ 0) ∧ sl2_triple_structure_analytic_structural_axioms D y e ∧ H = ∑ i, (-2 * l i) • single_element D ℝ (e i) (coefficient_true_branch D y *ᵥ e i)
def eigenvalue_integrality_condition : Prop := ∀ (D : flatness_data) (ι : Type) [Fintype ι] (e : ι → vec_2 D.n ℝ), ∀ y ∈ D.X, sl2_triple_structure_analytic_structural_axioms D y e →
  ∀ (m : ι → ℝ) x, x ≠ 0 → (∀ i, single_element D ℝ ((-4 : ℝ) • single_element D ℝ (e i) (coefficient_true_branch D y *ᵥ e i)) x = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, (∃ k : ℤ, m i = k) ∧ (m i < 0 → single_element D ℝ (e i) x ≠ 0)
def positive_coefficient_membership : Prop := ∀ (D : flatness_data) (ι : Type) [Fintype ι] (e : ι → vec_2 D.n ℝ) (t : ι → ℝ), ∀ y ∈ D.X, sl2_triple_structure_analytic_structural_axioms D y e →
  (∀ i, 0 < t i) → D.periodicity_data_structure (I • aeval_comp_C_eq_algebraMap (∑ i, (-2 * (t i - 1)) • e i)) y
    (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • coefficient_true_branch D y *ᵥ e i))
def top {D : flatness_data} (f : ℤ →₀ vec_2 D.n ℝ) (b : ℤ) : vec_2 D.n ℝ := f.sum fun c x => if b ≤ c then (-2 : ℝ) • x else 0
def antitone_cone_extension : Prop := ∀ (D : flatness_data) W y H f, step_function_structure_entropy_decomposition_determinant D W → weight_data_structure_analytic_structural_axioms D W y H f → ∃ (U : ℤ → rational_submodule D.n) (η : ℝ), 0 < η ∧ Antitone U ∧
  (∀ x ∈ U 1, ∀ x' ∈ U 1, single_element D ℚ x x' = 0 ∧ ∀ x'' ∈ U 1, ad D.L ℚ x * ad D.L ℚ x' * ad D.L ℚ x'' = 0) ∧
  (∀ b, 0 < b → top f b ∈ real_span_lie (U b) ∧ ∀ z ∈ W 0, ∀ x ∈ U b, single_element D ℚ z x ∈ U b) ∧ ∀ Y ∈ PointedCone.hull ℝ
    {N | ∃ b, 0 < b ∧ N ∈ real_span_lie (U b) ∧ ‖N - top f b‖ < η}, ∀ Y' ∈ real_span_lie (U 1), ‖Y'‖ < η → ∃ y', D.periodicity_data_structure (I • aeval_comp_C_eq_algebraMap (Y + Y')) y y'
def main_implication_group : Prop := structural_axioms → galois_characterization → eigenvalue_integrality_condition → positive_coefficient_membership → antitone_cone_extension
def finite_cover_under_hypotheses : Prop := arc_relation_property → structural_axioms → spectral_data_statement → jordan_decomposition_limit → galois_characterization → positive_coefficient_membership → antitone_cone_extension → ∀ (D : flatness_data) P (c : ℝ), 0 < c →
  ∃ (𝒞 : Set D.cone_data_approximation_admissibility) (B : ℝ), 𝒞.Finite ∧ ∀ y, D.GoodValuationFamily P c y → ∃ a ∈ 𝒞, y ∈ bounded_orbit_set a B

def field_extension_lift_root_data : Prop := ∀ (n : ℕ) (s : Set (Fin n)) (R : ℝ) (f : (Fin n → ℂ) → ℂ),
  DifferentiableOn ℂ f {q ∈ Metric.ball 0 R | ∀ j ∈ s, q j ≠ 0} →
  (∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → ∀ j ∈ s, Tendsto (fun w => w * f (Function.update q j w)) (𝓝[≠] 0) (𝓝 0)) →
  ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 R) ∧ ∀ q ∈ Metric.ball 0 R, (∀ j ∈ s, q j ≠ 0) → F q = f q

end almost_complex_lattice_automorphic.N
