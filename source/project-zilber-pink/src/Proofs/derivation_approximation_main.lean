module
public import Proofs.ultrafilter_height_axioms
public import Proofs.determinant_inequality_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection

def row_at_label {𝒮 : torsion_valuation_setup} (X : structure_quotient_projection_lift 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.valid_row_add_condition i w f then 𝒮.𝔸.val i (m f a) else 0

def valuation_subring_from_prime_ideal_valuation_galois_descent (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def derivation_log_map {𝒮 : torsion_valuation_setup} (X : structure_quotient_projection_lift 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def independent_pair_structure {𝒮 : torsion_valuation_setup} (X : structure_quotient_projection_lift 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def log_sum_over_places {𝒮 : torsion_valuation_setup} (X : structure_quotient_projection_lift 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (height_correction_term_height_correction_bilinear_congruence (valuation_subring_from_prime_ideal_valuation_galois_descent w) (row_at_label X Φ (derivation_log_map X v) i w))

def bound (𝒮 : torsion_valuation_setup) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

def derivations_dependent_mod_bound {𝒮 : torsion_valuation_setup} (X : structure_quotient_projection_lift 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k) ∧ weighted_norm_adelic_transcendence_setup w (c k) ≤ bound 𝒮 μ i w) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.log_derivatives v (f k) a)

def main_alternative : Prop := ∀ (𝒮 : torsion_valuation_setup) (X : structure_quotient_projection_lift 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.fiber_data_structure Φ → X.vertical_independent v → ∀ ε > (0 : ℝ), derivations_dependent_mod_bound X Φ v μ ∨ X.invertible_bounded Φ v (μ + ε)

def descent_property_height_bound_framework_3 : Prop := ∀ (𝒮 : torsion_valuation_setup) (X : structure_quotient_projection_lift 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.fiber_data_structure Φ → X.lie_closed v → derivations_dependent_mod_bound X Φ v μ →
    ∃ (X' : structure_quotient_projection_lift 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.fiber_data_structure Φ' ∧ X'.lie_closed v' ∧ X.defect_at_b Φ v + min μ (r * μ) ≤ X'.defect_at_b Φ' v'

def product_formula_axiom : Prop := (∀ w x, valuation_subring_from_prime_ideal_valuation_galois_descent w x = weighted_norm_adelic_transcendence_setup w x) ∧ (∀ q, IsNonarchimedean (valuation_subring_from_prime_ideal_valuation_galois_descent (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (weighted_norm_adelic_transcendence_setup w x)).Finite ∧ ∑ᶠ w, Real.log (weighted_norm_adelic_transcendence_setup w x) = 0 ∧
    ∑ᶠ w, |Real.log (weighted_norm_adelic_transcendence_setup w x)| ≤ 2 * ht x

def derivation_height_limit_existence : Prop := ∀ (𝒮 : torsion_valuation_setup) (X : structure_quotient_projection_lift 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.fiber_data_structure Φ → independent_pair_structure X u → X.vertical_independent v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < height_correction_term_height_correction_bilinear_congruence (valuation_subring_from_prime_ideal_valuation_galois_descent w) (row_at_label X Φ (derivation_log_map X u) i w)) ∧
      (Function.support fun w => Real.log (height_correction_term_height_correction_bilinear_congruence (valuation_subring_from_prime_ideal_valuation_galois_descent w) (row_at_label X Φ (derivation_log_map X u) i w))).Finite) ∧
    Tendsto (fun i => log_sum_over_places X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.atom_2 Φ (X.log_derivatives v)))

def bound_log_inequality : Prop := ∀ (𝒮 : torsion_valuation_setup) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i y) * a i w ≤ defect_term_definition (valuation_subring_from_prime_ideal_valuation_galois_descent w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'

structure derivation_submodule_compatibility {𝒮 : torsion_valuation_setup} (X X' : structure_quotient_projection_lift 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)

def rational_point_bound_property : Prop := ∀ (𝒮 : torsion_valuation_setup) (X : structure_quotient_projection_lift 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : structure_quotient_projection_lift 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0

def derivation_algebra : Prop := ∀ (𝒮 : torsion_valuation_setup) (X X' : structure_quotient_projection_lift 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.vertical_independent v → ∃ W, derivation_submodule_compatibility X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.lie_closed v → lie_subalgebra_adelic_transcendence_setup W)

def height_monotonicity_under_extension : Prop := ∀ (𝒮 : torsion_valuation_setup) (X X' : structure_quotient_projection_lift 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.fiber_data_structure Φ → X'.fiber_data_structure Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.vertical_independent v → X'.vertical_independent v' → derivation_submodule_compatibility X X' j v (Submodule.span X'.K (Set.range v')) →
    X.defect_at_b Φ v ≤ X'.defect_at_b Φ' v'

def bracket_height_bound : Prop := ∀ (𝒮 : torsion_valuation_setup) (X : structure_quotient_projection_lift 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.fiber_data_structure Φ → independent_pair_structure X b → X.vertical_independent v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → lie_subalgebra_adelic_transcendence_setup (Submodule.span X.K (Set.range b)) →
  (∀ x, log_deriv_pairing f₀ g₀ (b (.inl x)) = 0) → log_deriv_pairing f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, log_deriv_pairing f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, log_deriv_pairing p.1 p.2 (b x) = log_deriv_pairing f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.valid_row_add_condition i w (p.1 k) ∧
    weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.atom_2 Φ (X.log_derivatives fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.atom_2 Φ (X.log_derivatives v)

def main_implication_chain_1_derivation_approximation_main : Prop := ultrafilter_limit_field_axioms → product_formula_axiom → derivation_span_by_transcendence_basis → derivation_height_limit_existence
def main_implication_chain_2_derivation_approximation_main : Prop := ultrafilter_limit_field_axioms → product_formula_axiom → bound_log_inequality
def iteration_implies_main_result : Prop := field_generation_and_discriminant_condition → rational_point_bound_property
def derivation_lie_algebra : Prop := dual_exists → derivation_span_by_transcendence_basis → derivation_algebra
def main_implication_chain_5_derivation_approximation_main : Prop := ultrafilter_limit_field_axioms → field_generation_and_discriminant_condition → derivation_span_by_transcendence_basis → derivation_algebra → derivation_height_limit_existence → bound_log_inequality →
  submatrix_comparison_property → height_monotonicity_under_extension
def weight_valuation_wronskian : Prop := ultrafilter_limit_field_axioms → product_formula_axiom → derivation_height_limit_existence → bound_log_inequality → determinant_inequality_property → bilinear_determinant_inequality_property →
  commutator_log_deriv_identity → bracket_height_bound
def valuation_bound_implies_measure_monotone : Prop := height_monotonicity_under_extension → log_sum_monotonicity
def matrix_padic_norm_bounds : Prop := ultrafilter_limit_field_axioms → good_curve_structure → product_formula_axiom → derivation_height_limit_existence → simultaneous_approximation_property_adelic_transcendence_setup → main_alternative
def step_implies_descent_from_hypotheses : Prop := ultrafilter_limit_field_axioms → rational_point_bound_property → derivation_algebra → lie_algebra_decomposition_property_adelic_transcendence_setup → height_monotonicity_under_extension →
  bracket_height_bound → descent_property_height_bound_framework_3
def free_hypothesis_chain_implies_conclusion : Prop :=
  field_generation_and_discriminant_condition → main_alternative → log_sum_monotonicity → descent_property_height_bound_framework_3 → vanishing_implication_height_bound_framework_3 → main_assembly_and_implication_chain → bounded_degree_inequality

theorem local_to_free_main_theorem (values : ultrafilter_limit_field_axioms) (theta_bound_existence : good_curve_structure) (expansion : derivation_span_by_transcendence_basis) (dual : dual_exists)
    (lintegral_tsum_ite_eq_change_of_vars : field_generation_and_discriminant_condition) (recursive_finset : vanishing_implication_height_bound_framework_3) (space : main_assembly_and_implication_chain) (card_bound_option : product_formula_axiom) (pivot : block_decomposition_property)
    (round_gamma_bounds : matrix_side_implication) (transfer : seminorm_lattice) (lattice : integral_basis_property_adelic_transcendence_setup) (short : number_theory_side_implication)
    (bracket : commutator_log_deriv_identity) (rho_def : implies_prop) (limit : main_implication_chain_1_derivation_approximation_main) (sum : main_implication_chain_2_derivation_approximation_main)
    (adjoin : iteration_implies_main_result) (lie_algebra_derivation : derivation_lie_algebra) (defect_at_b : main_implication_chain_5_derivation_approximation_main) (power_param : weight_valuation_wronskian)
    (mono : valuation_bound_implies_measure_monotone) (dichotomy : matrix_padic_norm_bounds) (step : step_implies_descent_from_hypotheses) (free : free_hypothesis_chain_implies_conclusion) : bounded_degree_inequality :=
  let prop_lift_pres_b := limit values card_bound_option expansion
  let grow_function := defect_at_b values lintegral_tsum_ite_eq_change_of_vars expansion (lie_algebra_derivation dual expansion) prop_lift_pres_b (sum values card_bound_option) (round_gamma_bounds pivot).2.2
  free lintegral_tsum_ite_eq_change_of_vars (dichotomy values theta_bound_existence card_bound_option prop_lift_pres_b (short transfer lattice)) (mono grow_function)
    (step values (adjoin lintegral_tsum_ite_eq_change_of_vars) (lie_algebra_derivation dual expansion) (rho_def bracket) grow_function
      (power_param values card_bound_option prop_lift_pres_b (sum values card_bound_option) (round_gamma_bounds pivot).1 (round_gamma_bounds pivot).2.1 bracket)) recursive_finset space

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
