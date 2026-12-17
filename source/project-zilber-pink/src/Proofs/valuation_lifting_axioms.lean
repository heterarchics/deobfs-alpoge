import Proofs.p_adic_galois_framework
import Proofs.adic_lift_axioms
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework
open Matrix MvPolynomial
open frobenius_lift_framework (rule_entry)

def forall_prime_instances (Q : ∀ {p : ℕ} [Fact p.Prime], p_adic_field_data p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : p_adic_field_data p), Q u
def fixes_algebraic_elements {O : Subring ℂ} (s : O →+* ℂ) : Prop := ∀ a : O, IsAlgebraic ℚ a.1 → s a = a
variable {p : ℕ} [Fact p.Prime]
def product_dimension_structure (u : p_adic_field_data p) (w : matrix_degree_bounded.transcendental_witness p) : Prop := ∀ x, x ∈ w.V ↔ u.v.ν x ≤ 1
def matroid_isomorphism (u u' : p_adic_field_data p) (τ : fixed_weight_structure) : Prop := (∀ a, u'.v.ν (τ a) = u.v.ν a) ∧ ∀ a, τ a ∈ u'.K ↔ a ∈ u.K
def base_axioms : Prop := (∀ (p : ℕ) [Fact p.Prime] (e : filtration_structure_module_map_teichmuller_2.Loc p), ∃ u : p_adic_field_data p, u.v = e.v ∧ u.K = e.K) ∧
  (forall_prime_instances fun {p _} u => (∀ τ : fixed_weight_structure, ∃ u', matroid_isomorphism u' u τ) ∧ ∃ w, product_dimension_structure u w ∧ IsAdicComplete (Ideal.span {(p : w.V)}) w.V) ∧
  (∀ s : ℂ →+* ℂ, ∃ τ : fixed_weight_structure, ∀ a, IsAlgebraic ℚ a → τ a = s a) ∧ ∀ V : ValuationSubring ℂ, (∀ q : ℚ, (q : ℂ) ∈ V) →
    ∃ s : V.toSubring →+* ℂ, fixes_algebraic_elements s ∧ ∀ a, s a = 0 ↔ V.valuation a.1 < 1
def power_series_axiom : Prop := forall_prime_instances fun u => ∃ (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (V : ValuationSubring ℂ) (l : O ≤ V.toSubring)
  (s : V.toSubring →+* ℂ), is_good_embedding_p_adic_galois_framework u e O ∧ fixes_algebraic_elements s ∧ (∀ f (a : V.toSubring), a.1 = e f → s a = (PowerSeries.constantCoeff f : u.W).1) ∧
    ∀ a, a ∈ V ↔ ∃ b c : O, s (Subring.inclusion l c) ≠ 0 ∧ a * c = b
def approximation_axiom : Prop := forall_prime_instances fun {p _} u => ∀ e (u' u'' : p_adic_field_data p) s' s'' (κ : Type) [Fintype κ] (a b : κ → ℂ), is_p_adic_valuation_cond u e u' s' → is_p_adic_valuation_cond u e u'' s'' →
  (∀ i, u'.v.ν (a i) ≤ 1 ∧ u''.v.ν (b i) ≤ 1) → (∀ h : MvPolynomial κ ℤ, u'.v.ν (aeval a h) < 1 ↔ u''.v.ν (aeval b h) < 1) →
  ∃ τ, matroid_isomorphism u' u'' τ ∧ ∀ i, u''.v.ν (τ (a i) - b i) < 1
def lifting_axiom : Prop := forall_prime_instances fun {p _} u => ∀ w, product_dimension_structure u w → ∀ m (R : Type) [CommRing R] (t : Fin m → R), filtration_structure_module_map_teichmuller_2.p_adic_complete_regular p R →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (X i) = Ideal.Quotient.mk _ (t i)) →
  (∀ x : R →+* IsLocalRing.ResidueField w.V, ∃ x' : R →+* w.V, (∀ f, (x' f).1 ∈ u.K) ∧ (IsLocalRing.residue w.V).comp x' = x) ∧
  ∀ x : R →+* u.W, ∃ F : R →+* PowerSeries u.W, PowerSeries.constantCoeff.comp F = x ∧
    ∀ f, (p : PowerSeries u.W) ∣ F f → (p : R) ∣ f

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
def is_invariant_element (D : data_bundle_almost_complex_lattice_automorphic) {F : Type} [Field F] [CharZero F] (g : sq_matrix D.n F) : Prop := ∀ Q, structure_involution_properties D Q → ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (f : F →+* A) (x : vec_2 D.n A), aeval (g.map f *ᵥ x) Q = aeval x Q
def rational_point_def (F : Subfield ℂ) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ C.ζ 3 ∈ F ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ F
def universal_quantifier_over_data (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic}, D.galois_descent_data_approximation_admissibility → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (p : ℕ) [Fact p.Prime], Q C p
def existence_axiom : Prop := universal_quantifier_over_data fun {D} C p _ => (∀ σ y y' w, C.is_Galois_equivariant_pair σ y y' w → ∃! a : sq_matrix D.n ℤ_[p], structure_special_element_closure_congruence C σ y y' a) ∧
  (∀ σ y y' (a : sq_matrix D.n ℤ_[p]), structure_special_element_closure_congruence C σ y y' a → Lie.is_good_transform D.L a) ∧ ∀ F y, rational_point_def C F y → ∃ ρ : fixed_weight_structure → sq_matrix D.n ℤ_[p],
    (∀ σ, (∀ z ∈ F, σ z = z) → structure_special_element_closure_congruence C σ y y (ρ σ)) ∧ lie_algebra_data {σ | ∀ z ∈ F, σ z = z} (fun b => ∀ a ∈ b, IsAlgebraic F a) ρ
def invariance_axiom : Prop := universal_quantifier_over_data fun {D} C p _ => (∀ γ ∈ D.tag_of 3, is_invariant_element D (matrix_degree_bounded.map_int_to_rat γ.1)) ∧ ∀ 𝔱 c, D.good_sequence_properties 𝔱 c →
  (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) → (∀ δ, D.matroid_isomorphism D δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → is_invariant_element D δ) ∧
    ∀ σ w y y' (a : sq_matrix D.n ℤ_[p]), C.is_Galois_equivariant_pair σ c c w → structure_special_element_closure_congruence C σ y y' a → is_invariant_element D (pos_sqrt_matrix a)
def commutation_axiom : Prop := universal_quantifier_over_data fun {D} C p _ => ∀ (V : ValuationSubring ℂ) (s : V.toSubring →+* ℂ) y y' i (r : Fin (C.r 3) → V.toSubring),
  fixes_algebraic_elements s → (∀ q : ℚ, (q : ℂ) ∈ V) → y ∈ D.X → y' ∈ D.X → (∀ j, C.θ 3 y j = r j * C.θ 3 y i ∧ C.θ 3 y' j = s (r j) * C.θ 3 y' i) →
  ∃ g : sq_matrix D.n ℤ_[p], (∀ j, ∃ γ ∈ D.tag_of 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])) ∧ ∀ (σ σ' : fixed_weight_structure) a a',
    (∀ z, σ z ∈ V ↔ z ∈ V) → (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → structure_special_element_closure_congruence C σ y y a → structure_special_element_closure_congruence C σ' y' y' a' → a' * g = g * a
def continuity_axiom : Prop := universal_quantifier_over_data fun {D} C p _ => ∀ (v : rule_entry p) y i (η : ℝ), y ∈ D.X → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' ∈ D.X,
  (∀ j, v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → ∃ γ ∈ D.tag_of 3, ∀ (σ : fixed_weight_structure) (a a' : sq_matrix D.n ℤ_[p]),
    (∀ z, v.ν (σ z) = v.ν z) → structure_special_element_closure_congruence C σ y y a → structure_special_element_closure_congruence C σ (multiplicative_action_instance γ y') (multiplicative_action_instance γ y') a' → ∀ k k', ‖(a' - a) k k'‖ < η
variable (S : p_adic_field_data p → (fixed_weight_structure → sq_matrix D.n ℤ_[p]) → sq_matrix D.n ℂ)
def Val (u : p_adic_field_data p) (y : vec_2 D.n ℝ) (θ : vec_2 D.n ℂ) : Prop := rational_point_def C u.K y ∧ ∃ ρ, (∀ σ ∈ u.G ∅, structure_special_element_closure_congruence C σ y y (ρ σ)) ∧ u.structure_lt_m ∅ ρ ∧
  S u ρ = ad D.L ℂ θ
def period_axiom : Prop := universal_quantifier_over_data fun {D} C p _ => ∀ S, is_axiomatic_p_adic_lfun S → (∀ (u : p_adic_field_data p) y, rational_point_def C u.K y → ∃! θ, Val C S u y θ) ∧ ∀ Q, structure_involution_properties D Q →
  (∀ (u u' : p_adic_field_data p) τ y y' θ θ' (a : sq_matrix D.n ℤ_[p]), matroid_isomorphism u u' τ → structure_special_element_closure_congruence C τ y y' a → is_invariant_element D (pos_sqrt_matrix a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)) ∧
  (∀ (u : p_adic_field_data p) j α y θ θ', matrix_degree_bounded.multiplier_structure D D (p ^ j) α → is_invariant_element D α → Val C S u y θ → Val C S u (matrix_degree_bounded.transpose_2 α y) θ' → aeval θ' Q = aeval θ Q) ∧
  ∀ (u : p_adic_field_data p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
def main_implication_p_adic_galois_framework : Prop := homomorphism_compatibility → transfer_structure_congruence.galois_analytic_division_framework → existence_axiom → invariance_axiom → continuity_axiom → period_axiom

variable {C} in
def Sub (u : p_adic_field_data p) (g : filtration_structure_module_map_teichmuller_2.local_data_structure_weight_decomposition_proximity D C) : Prop := (∀ a ∈ g.K₁, a ∈ u.j.range) ∧ ∀ i j, g.P₀ i j ∈ u.j.range
def uniform_bound_axiom (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {p : ℕ} [Fact p.Prime] (_ : p_adic_field_data p) (w : matrix_degree_bounded.transcendental_witness p) {s : matrix_degree_bounded.CoefficientData}
    (_ : ∀ M, Set (matrix_degree_bounded.refined_local_solution_data w C s M)) (_ : ∀ {M} (a : matrix_degree_bounded.refined_local_solution_data w C s M), (a.R →+* a.R) → sq_matrix s.N a.R), Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (g : filtration_structure_module_map_teichmuller_2.local_data_structure_weight_decomposition_proximity D C), ∃ c, ∀ (p : ℕ) [Fact p.Prime] (u : p_adic_field_data p) w δ 𝒜 Φ, c < p → product_dimension_structure u w → Sub u g →
    matrix_degree_bounded.span_condition_with_coprimality_and_red w C g.r 3 D.y₀ g.𝔱 δ → matrix_degree_bounded.main_structure_adic_valuation_splitting w C g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ → Q C u w 𝒜 Φ
def homogeneous_polynomial_nonvanishing_criterion_def (w : matrix_degree_bounded.transcendental_witness p) (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : vec_2 D.n ℝ) : Prop := matrix_degree_bounded.submodule_extension_structure w C (h.map (Int.castRingHom _)) y
def lie_ideal_nerette_bound : Prop := uniform_bound_axiom fun C p _ _ w _ 𝒜 _ => ∀ a ∈ 𝒜 3, ∀ i f, matrix_degree_bounded.total_variable_type a i f → ∀ k h, h.IsHomogeneous k →
  ((p : a.R) ∣ aeval f h ↔ ¬ ∃ y, homogeneous_polynomial_nonvanishing_criterion_def C w h y)
def existence_of_lift_and_specialization : Prop := uniform_bound_axiom fun {D} _ _ _ _ _ _ 𝒜 Φ => ∃ a ∈ 𝒜 3, ∃ φ x E, matrix_degree_bounded.Lift a φ ∧ matrix_degree_bounded.strict_weight_vanishing (Φ a φ) ∧ a.is_pull_family x D.y₀ E
def TransferData (w : matrix_degree_bounded.transcendental_witness p) (y : vec_2 D.n ℝ) : Prop := matrix_degree_bounded.has_good_index w C y ∧ ∀ k h, h.IsHomogeneous k → (∃ y', homogeneous_polynomial_nonvanishing_criterion_def C w h y') → homogeneous_polynomial_nonvanishing_criterion_def C w h y
def valuation_agreement_on_range : Prop := uniform_bound_axiom fun {D} C _ _ u w _ _ _ => ∀ S, is_axiomatic_p_adic_lfun S → ∀ Q y y' θ θ', structure_involution_properties D Q → TransferData C w y → matrix_degree_bounded.multiplicative_submultiplicative w C 3 0 y y' →
  Val C S u y θ → Val C S u y' θ' → aeval θ' Q = aeval θ Q ∧ aeval θ Q ∈ u.j.range
def main_implication_chain_one_p_adic_galois_framework : Prop := transfer_structure_congruence.galois_analytic_division_framework → is_p_adic_int_cond → lifting_axiom → existence_axiom → invariance_axiom → period_axiom → lie_ideal_nerette_bound → existence_of_lift_and_specialization → valuation_agreement_on_range
def unit_exponent_frobenius_condition : Prop := filtration_structure_module_map_teichmuller_2.uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D C p _} e _ => ∃ ε : ℤˣ, ∀ (u : p_adic_field_data p), u.v = e.v → u.K = e.K → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : sq_matrix D.n ℤ_[p]),
  acts_as_p_power_frobenius σ z → structure_special_element_closure_congruence C σ D.y₀ D.y₀ a → (pos_sqrt_matrix a).map u.j =
    1 + (u.j z.1.1 ^ ε.1 - 1) • D.filter_add_step D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀
def algebraic_point_with_lifts_and_valuations (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ (g : filtration_structure_module_map_teichmuller_2.local_data_structure_weight_decomposition_proximity D (S.C D)) (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime], c < p →
  (∀ v : rule_entry p, diophantine_valuation_approximation.has_relatively_compact_range v → v.σ ζ = ζ → ∃ e : filtration_structure_module_map_teichmuller_2.p_adic_data_structure D (S.C D) p, e.v = v ∧ e.tolocal_data_structure_weight_decomposition_proximity = g) ∧ ∀ (u : p_adic_field_data p) w, product_dimension_structure u w → ζ ∈ u.j.range →
    Sub u g ∧ ∃ δ 𝒜 Φ, matrix_degree_bounded.span_condition_with_coprimality_and_red w (S.C D) g.r 3 D.y₀ g.𝔱 δ ∧ matrix_degree_bounded.main_structure_adic_valuation_splitting w (S.C D) g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ
def stability_implies_membership (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (u : p_adic_field_data p) w good_parameters_condition Q y y' θ θ',
  c < p → diophantine_valuation_approximation.has_relatively_compact_range u.v → ζ ∈ u.j.range → product_dimension_structure u w → is_axiomatic_p_adic_lfun good_parameters_condition → structure_involution_properties D Q → matrix_degree_bounded.has_good_index w (S.C D) y → matrix_degree_bounded.has_good_index w (S.C D) y' →
    Val (S.C D) good_parameters_condition u y θ → Val (S.C D) good_parameters_condition u y' θ' → aeval θ' Q = aeval θ Q
def to_p_adic_l_function_existence_2 : Prop := transfer_structure_congruence.galois_analytic_division_framework → is_p_adic_int_cond → base_axioms → power_series_axiom → approximation_axiom → lifting_axiom → existence_axiom → invariance_axiom → commutation_axiom → period_axiom → lie_ideal_nerette_bound → valuation_agreement_on_range → ∀ S, algebraic_point_with_lifts_and_valuations S → stability_implies_membership S
def main_implication_chain_three_p_adic_galois_framework : Prop := expressible_by_small_shifted_circuit.existence_of_coprime_valuation → expressible_by_small_shifted_circuit.base_data_existence_prop → exists_axiomatic_p_adic_lfun → base_axioms → existence_axiom → period_axiom → unit_exponent_frobenius_condition → ∀ S, algebraic_point_with_lifts_and_valuations S → stability_implies_membership S → specialization_condition_p_adic_galois_framework S

end almost_complex_lattice_automorphic.p_adic_galois_framework
