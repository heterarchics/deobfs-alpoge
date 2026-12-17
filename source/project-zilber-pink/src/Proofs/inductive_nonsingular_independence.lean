import Proofs.bounded_complex_properties
import Proofs.uniform_growth_lower_bound
import Proofs.integral_closure_eval
import Proofs.height_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H Matrix MvPolynomial Filter Topology Metric
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal proportional_entries_from)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties Indep)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)
section
variable {s : ℕ} {κ K : Type} [Field K] (R : ℕ)
def matrix_system_scalar (w : Fin s → K) (z : K) : Prop := ∃ Q : MvPolynomial (Option (Fin s)) ℤ, integer_matrix_properties Q R (2 ^ R) ∧
  aeval (fun o : Option _ => o.elim z w) Q = 0 ∧ aeval (fun o : Option _ => o.elim z w) (pderiv none Q) ≠ 0
variable (η : κ → ℂ) (I : Fin s → κ)
def main_hypothesis_bundle_derivation_property_equivalence : Prop := AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, matrix_system_scalar R (η ∘ I) (η j)
def lifting_data_pade_approximation_main (a b : MvPolynomial κ ℂ) (S : Set κ) (Q : Polynomial (MvPolynomial S ℂ)) : Prop := Q.Monic ∧
  ∀ y ∈ local_index_type η, eval y b ≠ 0 → Q.eval₂ (eval fun j : S => y j) (eval y a / eval y b) = 0
def analytic_bound_condition [Fintype κ] {ι : Type} (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (algebraic_element s → κ → ℂ) → algebraic_element s → ℂ) (m i e : ℕ) (C : ℝ), m + i + e ≤ R ∧ eval η h ≠ 0 ∧
    (∀ β w, poly_degree_bound_structure η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → iterated_derivative_norm_bound A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, poly_degree_bound_structure η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0
end
def property_holds_on_set (P : ∀ {s : ℕ} {κ : Type} [Fintype κ], (κ → ℂ) → (Fin s → κ) → ℕ → Prop) : Prop :=
  ∀ (s : ℕ) (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ) (R : ℕ), growth_param_conditions R → Fintype.card κ ≤ R → main_hypothesis_bundle_derivation_property_equivalence R η I → P η I R

def auxiliary_field_reduction : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (f : ℕ → ℕ) (R : ℕ), growth_param_conditions R → (∀ j, IsAlgebraic ℚ (x j)) → (∀ n, A 1 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card κ, ∃ (s : ℕ) (I : Fin s → κ) (η : κ → ℂ), main_hypothesis_bundle_derivation_property_equivalence (A 1 (f^[i] R)) η I ∧ x ∈ local_index_type η ∧ Indep (x ∘ I) (f^[i + 1] R)
def nonsingular_extension_property : Prop := property_holds_on_set fun η I R => ∀ z : ℂ, triangular_group_structure ℂ R η z → matrix_system_scalar (A 5 R) (η ∘ I) z
def main_spec_uniqueness : Prop := property_holds_on_set fun {s κ} _ η I R => ∀ (ι : Type) [Fintype ι] (π : ι → κ) (I' : Fin s → ι), π ∘ I' = I →
  ∀ x ∈ local_index_type (η ∘ π), Indep (x ∘ I') (A 1 R) → ∃ y ∈ local_index_type η, y ∘ π = x
def main_lie_classification_prop : Prop := property_holds_on_set fun η I R => ∀ x ∈ local_index_type η, Indep (x ∘ I) (A 9 R) → Eqv base_scale_factor R () x () η
def twist_bound_statement : Prop := property_holds_on_set fun η _ R => ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ algebraic_closure_Q_in_C, τ a = a) ∧ ∀ j, ‖τ (η j)‖ ≤ A 1 R
def ideal_generation_property_independence_tower : Prop := property_holds_on_set fun η _ R => coefficient_vanishing_ideal algebraic_closure_Q_in_C η = Ideal.span {f ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C η | analytic_path_structure (A 11 R) f}

def condition_B : Prop := property_holds_on_set fun η _ R => ∀ a b (C : ℝ), b ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C η →
  (∀ y ∈ local_index_type η, eval y b ≠ 0 → ‖eval y a / eval y b‖ ≤ C * (1 + ‖y‖) ^ R) →
  ∃ a' b', a'.totalDegree ≤ A 2 R ∧ b'.totalDegree ≤ A 2 R ∧ b' ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C η ∧ a * b' - a' * b ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C η
def degree_reduced_monic_polynomial : Prop := property_holds_on_set fun η _ R => ∀ a b S Q, a.totalDegree ≤ R → b.totalDegree ≤ R → lifting_data_pade_approximation_main η a b S Q →
  ∃ Q', lifting_data_pade_approximation_main η a b S Q' ∧ Q'.natDegree ≤ A 20 R ∧ ∀ i, (Q'.coeff i).totalDegree ≤ A 20 R
def simultaneous_degree_reduction_independence_tower : Prop := property_holds_on_set fun {_ κ} _ η _ R => ∀ (τ : Type) [Fintype τ] a b (g : τ → MvPolynomial κ ℂ) (S : τ → Set κ),
  Fintype.card τ ≤ R → a.totalDegree ≤ R → b.totalDegree ≤ R → a * b ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C η →
  (∀ t, analytic_path_structure R (g t) ∧ ∃ Q, lifting_data_pade_approximation_main η (a * g t) b (S t) Q) → ∃ a' b', analytic_path_structure (A 40 R) a' ∧ analytic_path_structure (A 40 R) b' ∧ a' * b' ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C η ∧
    ∀ t, ∃ Q, lifting_data_pade_approximation_main η (a' * g t) b' (S t) Q ∧ Q.natDegree ≤ A 40 R ∧ ∀ i, analytic_path_structure (A 40 R) (Q.coeff i)
def auxiliary_condition_e : Prop := ∀ (k : vector_field_and_frame_conditions) (σ : Type) [Fintype σ] (R : ℕ) (Q : Polynomial (MvPolynomial σ ℂ)) (v : AbsoluteValue k ℝ) (s : ℝ)
  (y : σ → k) (ω : k), growth_param_conditions R → Fintype.card σ ≤ R → (∀ z : ℂ, vanishing_ideal_cone_geometry R z → z ∈ k) → Q.Monic → Q.natDegree ≤ R → (∀ i, analytic_path_structure R (Q.coeff i)) →
  0 ≤ s → (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → (∀ j, v (y j) ≤ 1) → Q.eval₂ (eval fun j => (y j : ℂ)) ω = 0 →
    v (R.factorial * ω) ≤ Real.exp (A 1 R * s)
def derivation_lattice_bound : Prop := ∀ (K κ : Type) [Field K] [CharZero K] [Fintype κ] (s R : ℕ) (δ : Fin s → Derivation ℚ K K) (e : κ → K) (I : Fin s → κ),
  growth_param_conditions R → Fintype.card κ ≤ R → geometric_nullstellensatz_condition.good_tuple_structure_polynomial_representation_and_determinant_solvers δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) → (∀ j, matrix_system_scalar R (e ∘ I) (e j)) → ∀ n ≤ R,
  let L := geometric_nullstellensatz_condition.AuxiliaryDataStructure δ (Set.range e ∪ Set.range e⁻¹) n
  L.ncard ≤ A 1 R ∧ ∀ q ∈ L, ∃ a b : MvPolynomial κ ℤ, analytic_path_structure (A 1 R) a ∧ analytic_path_structure (A 1 R) b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
def induction_scheme_ultraproduct_convergence : Prop := property_holds_on_set fun {_ κ} _ η I R => ∀ (ι : Type) [Fintype ι] (J : ι → κ) (k : vector_field_and_frame_conditions) [NumberField k] (y : κ → k),
  Fintype.card ι ≤ R → (∀ a, I a ∈ Set.range J) → (∃ c, η (J c) = 1) → analytic_bound_condition R η I J → (fun j => (y j : ℂ)) ∈ local_index_type η →
  Indep (y ∘ I) (A 70 R) → (∀ z : ℂ, vanishing_ideal_cone_geometry (A 60 R) z → z ∈ k) → minimal_height_height_bounds_and_theta_series_approximation (fun c => (y (J c) : ℂ)) ≤ A 70 R * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + finrank ℚ k)
def hypothesis_chain_implies_induction_scheme : Prop := good_triples_height.H.number_field_height_bound_height_growth_bounds_2 (approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 20) → good_triples_height.H.height_bound_from_auxiliary_height_growth_bounds_2 → nonsingular_extension_property → main_spec_uniqueness → condition_B → simultaneous_degree_reduction_independence_tower → auxiliary_condition_e → derivation_lattice_bound → induction_scheme_ultraproduct_convergence

def adjoin_power_membership : Prop := ∀ (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ), Summable b → b i₀ ≠ 0 → ∑' i, ‖b i‖ ≤ S * ‖b i₀‖ →
  ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0
def analytic_independent_local_factorization : Prop := ∀ s N ρ (e : Fin ρ → algebraic_element s → ℂ) (z : algebraic_element s → algebraic_element N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : matrix_entries_in_subring_factorization_bound_matrix_iterates s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    taylor_determinant (constant_direction_field s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0
def determinant_vandermonde_identity : Prop := ∀ s i, ∃ m ≤ A 1 (s + i), ∀ (A : algebraic_element s → Fin s → algebraic_element s) (h : algebraic_element s → ℂ) (f : matrix_entries_in_subring_factorization_bound_matrix_iterates s i → algebraic_element s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    taylor_determinant A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) * taylor_determinant (constant_direction_field s) f p
def local_coordinate_bound_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : chart_data_structure D) U y₁, D.compatible_tau_lie U y₁ → ∃ ρ ≤ A 1 D.n, ∃ g : Fin ρ → sq_matrix D.n ℂ,
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.shifted_set U y₁, ∑ a, b a * D.twisted_determinant (g a) x = 0) → b = 0) ∧ ∀ y₂ ∈ D.shifted_set U y₁,
    ∀ s i ρ' (σ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i ≃ Fin ρ ⊕ Fin ρ') P, ∃ C : ℝ, ∃ e ≤ A 2 (s + i + D.n), ∀ y ∈ D.shifted_set U y₁, ∃ t, uniformly_expressible_family D t ∧ t * t = 1 ∧ t *ᵥ y₂ = y ∧
      ∀ z w A (x : ℝ), AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.shifted_set U y₁) → 1 ≤ x →
        (∀ j, iterated_derivative_norm_bound A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₂ j) w x) → ‖taylor_determinant A (row_at_label c g P σ z) w‖ ^ 2 ≤ C * inner_product_of_Z_up D y * x ^ e
section
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
def theta_pair_proportional_vectors (M M' : ℕ) (α : sq_matrix D.n ℚ) (u : (Fin (C.r M) → ℂ) × (Fin (C.r M') → ℂ)) : Prop :=
  ∃ x ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ M x) u.1 ∧ matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ M' (map_submodule_by_linear D α x)) u.2
structure algebraic_independence_data_independence_tower (b M : ℕ) {a : ℕ} (𝒜 : Fin (a + 1) → sq_matrix D.n ℚ) : Prop where
  lv : filtration_pair M 𝒜 ∧ 𝒜 0 = 1
  sz : M + a + C.r M + C.r 3 + D.n ≤ b ∧ vanishing_ideal_cone_geometry b (C.ζ M) ∧ vanishing_ideal_cone_geometry b (C.ζ 3)
  relation_monotone_zero_level : (∀ i, complex_invariance b (theta_pair_proportional_vectors C M 3 (𝒜 i))) ∧ ∀ γ ∈ D.tag_of 3, complex_invariance b (theta_pair_proportional_vectors C M M (int_vec_to_rat γ))
structure chart_growth_conditions (c : chart_data_structure D) (F : ℕ → ℕ) (R : ℕ) : Prop where
  sz : growth_param_conditions R ∧ D.n + C.r 3 ≤ R ∧ ∃ k ≤ R, ∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i
  con : ∀ y ∈ D.X, 1 ≤ R * (1 + ‖y‖) ^ R * inner_product_of_Z_up D y ∧ ∃ γ ∈ D.tag_of 3, product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) y * ‖multiplicative_action_instance γ y‖ ≤ R
  mul : ∃ e ≤ R, ∃ u : D.tag_of 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ R ∧ ∀ y ∈ D.X, ∀ γ : D.tag_of 3, inner_product_of_Z_up D (multiplicative_action_instance γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
  norm_determinant_invariance_under_action : ∃ v₁ ∈ c.Ω, ∃ ε > (0 : ℝ), ∃ e ≤ R, ∀ t r, uniformly_expressible_family D t → r = ε * product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) ^ e →
    ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
  dep : ∀ m, ∃ q ≤ F (R + m), ∃ a > (0 : ℝ), 0 < q ∧ ∀ y ∈ D.X, ∃ α, character_span_and_polynomial_separation D q α ∧
    a * product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) y ≤ product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) (map_submodule_by_linear D α y) ^ m
  fin : ∀ q, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → sq_matrix D.n ℚ), algebraic_independence_data_independence_tower C (F (R + q)) M 𝒜 ∧
    ∀ α, character_span_and_polynomial_separation D q α → ∃ i, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * 𝒜 i
end
def parametric_property_wrapper_independence_tower (P : ∀ {D : data_bundle_almost_complex_lattice_automorphic}, D.galois_descent_data_approximation_admissibility → chart_data_structure D → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) c F R, fast_growing_structure F → chart_growth_conditions C c F R → P C c F R
def iterated_bound_property_independence_tower : Prop := parametric_property_wrapper_independence_tower fun {D} C c F R => ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (B : ℝ), 0 < q ∧ q + e ≤ F^[3] (R + i + m) ∧ ∀ t, uniformly_expressible_family D t →
  ∃ (α : sq_matrix D.n ℚ) (i₀ : _), character_span_and_polynomial_separation D q α ∧ (∀ j, ‖proportional_entries_from (C.θ 3) i₀ (map_submodule_by_linear D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : algebraic_element s → Fin s → algebraic_element s) (v : algebraic_element s → algebraic_element c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, iterated_derivative_norm_bound A i (fun w' => proportional_entries_from (C.θ 3) i₀ (map_submodule_by_linear D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, iterated_derivative_norm_bound A i (fun w' => v w' j - v₁ j) w x') ∧ product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ e
def existence_of_interpolation_data : Prop := parametric_property_wrapper_independence_tower fun {D} C _ F R => ∀ p₁ ∈ D.X, ∀ (c₁ : _) (s X : ℕ) (I : Fin s → _), C.θ 3 p₁ c₁ ≠ 0 → ‖p₁‖ ≤ X →
  analytic_set_structure (proportional_entries_from (C.θ 3) c₁ p₁) I → ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ coefficient_vanishing_ideal algebraic_closure_Q_in_C (proportional_entries_from (C.θ 3) c₁ p) = coefficient_vanishing_ideal algebraic_closure_Q_in_C (proportional_entries_from (C.θ 3) c₁ p₁) ∧
    ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → sq_matrix D.n ℚ) (c₀ : _), algebraic_independence_data_independence_tower C (F^[9] R) M 𝒜 ∧ C.θ M p c₀ ≠ 0 ∧
      analytic_bound_condition (F^[9] (R + X)) (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def main_theorem_hypotheses_to_conclusion : Prop := adjoin_power_membership → analytic_independent_local_factorization → determinant_vandermonde_identity → local_coordinate_bound_statement → iterated_bound_property_independence_tower → existence_of_interpolation_data

def parametric_scheme (P : ∀ {D : data_bundle_almost_complex_lattice_automorphic} (_ : D.galois_descent_data_approximation_admissibility) (_ _ : ℕ) {a : ℕ}, (Fin (a + 1) → sq_matrix D.n ℚ) → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) b M a (𝒜 : Fin (a + 1) → sq_matrix D.n ℚ), growth_param_conditions b → algebraic_independence_data_independence_tower C b M 𝒜 → P C b M 𝒜
def bounded_le_260_statement : Prop := parametric_scheme fun {D} C b M _ 𝒜 => ∀ c₁, (complex_invariance (A 3 b) fun u => ∃ x ∈ D.X, C.θ 3 x c₁ ≠ 0 ∧ proportional_entries_from (C.θ 3) c₁ x = u) ∧
  ∀ p ∈ D.X, C.θ 3 p c₁ ≠ 0 → ∀ c₀ j, triangular_group_structure ℂ (A 7 b) (proportional_entries_from (C.θ 3) c₁ p) (inv_sq C M 𝒜 c₀ p j)
def valuation_transfer_property_independence_tower : Prop := parametric_scheme fun {D} C b M _ _ => Ab (A 30 b) fun _ O => ∀ x ∈ D.X, ∀ γ ∈ D.tag_of 3, ∀ c₀, ¬ diophantine_triple_conditions C x O → C.θ M x c₀ ≠ 0 →
  C.θ M (multiplicative_action_instance γ x) c₀ ≠ 0 → (∀ i, proportional_entries_from (C.θ M) c₀ x i ∈ O ∧ O.valuation (proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance γ x) i - proportional_entries_from (C.θ M) c₀ x i) < 1) → γ ∈ D.tag_of M
def bounded_field_extension_property_independence_tower : Prop := parametric_scheme fun {D} C b M _ 𝒜 => ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (r : ℝ), C.monotone_predicate_le k y → p_condition C k y r → ∀ x ∈ D.X,
  matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ 3 y) (C.θ 3 x) → ∀ c₀, ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k'), (∀ j, inv_sq C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, vanishing_ideal_cone_geometry b z → z ∈ k') ∧
    normalized_log_discriminant_height_bounds_and_theta_series_approximation k' + finrank ℚ k' ≤ (finrank ℚ k + 2) ^ A 33 b * (r + 1)
def degree_bound_from_log_prime : Prop := parametric_property_wrapper_independence_tower fun C _ F R => ∃ c ≤ one_le_pow_2 (iterate_99 F) R, ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (r : ℝ), C.monotone_predicate_le k y → p_condition C k y r →
  C.bounded_growth_embeddings k y ((finrank ℚ k + 2) ^ c * (r + 1))
def main_implication_independence_tower : Prop := auxiliary_field_reduction → nonsingular_extension_property → main_spec_uniqueness → main_lie_classification_prop → twist_bound_statement → induction_scheme_ultraproduct_convergence → existence_of_interpolation_data → bounded_le_260_statement → bounded_field_extension_property_independence_tower → degree_bound_from_log_prime
end fast_growing_bounds_algebraic.Z
