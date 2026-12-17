import Proofs.germ_ideal_height_bounds
import Proofs.theta_series_local_chart
import Proofs.uniformization_admissibility
import Proofs.valuation_height_bounds_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z
open Matrix MvPolynomial Filter Topology Metric
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
open theta_series_lie_algebra (Over limit_point_condition)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (number_field_growth_data minimal_height_height_bounds_and_theta_series_approximation)
variable {s : ℕ} {κ : Type}

abbrev algebraic_element (s : ℕ) := Fin s → ℂ
def downward_map (A : algebraic_element s → Fin s → algebraic_element s) : List (Fin s) → (algebraic_element s → ℂ) → algebraic_element s → ℂ
  | [], f => f
  | a :: l, f => fun p => fderiv ℂ (downward_map A l f) p (A p a)
def iterated_derivative_norm_bound (A : algebraic_element s → Fin s → algebraic_element s) (i : ℕ) (f : algebraic_element s → ℂ) (p : algebraic_element s) (x : ℝ) : Prop := ∀ l : List (Fin s), l.length ≤ i → ‖downward_map A l f p‖ ≤ x
abbrev matrix_entries_in_subring_factorization_bound_matrix_iterates (s i : ℕ) := {ν : Fin s → Fin (i + 1) // ∑ a, (ν a : ℕ) ≤ i}
def product_eval {i : ℕ} (ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν.1 a) a
def taylor_determinant {i : ℕ} (A : algebraic_element s → Fin s → algebraic_element s) (f : matrix_entries_in_subring_factorization_bound_matrix_iterates s i → algebraic_element s → ℂ) (p : algebraic_element s) : ℂ := (of fun ν μ => downward_map A (product_eval ν) (f μ) p).det
def constant_direction_field (s : ℕ) : algebraic_element s → Fin s → algebraic_element s := fun _ a => Pi.single a 1
abbrev local_index_type (η : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (coefficient_vanishing_ideal algebraic_closure_Q_in_C η)
def analytic_set_structure (η : κ → ℂ) (I : Fin s → κ) : Prop :=
  AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (η j)
variable [Fintype κ]
def poly_degree_bound_structure (η : κ → ℂ) (I : Fin s → κ) (β : algebraic_element s → κ → ℂ) (w : algebraic_element s) : Prop :=
  AnalyticAt ℂ β w ∧ ∀ᶠ w' in 𝓝 w, β w' ∈ local_index_type η ∧ β w' ∘ I = w'
def analytic_extension_bound_condition {ι : Type} (η : κ → ℂ) (I : Fin s → κ) (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (algebraic_element s → κ → ℂ) → algebraic_element s → ℂ) (m i e : ℕ) (C : ℝ), eval η h ≠ 0 ∧
    (∀ β w, poly_degree_bound_structure η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → iterated_derivative_norm_bound A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, poly_degree_bound_structure η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0

def determinant_power_analytic_identity : Prop := ∀ s i, ∃ m : ℕ, ∀ (A : algebraic_element s → Fin s → algebraic_element s) (h : algebraic_element s → ℂ) (f : matrix_entries_in_subring_factorization_bound_matrix_iterates s i → algebraic_element s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    taylor_determinant A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) * taylor_determinant (constant_direction_field s) f p
def analytic_composition_bound_zariski_closure_and_analytic_foundations : Prop := ∀ i N, ∃ c : ℕ, ∀ s (A : algebraic_element s → Fin s → algebraic_element s) p (z : algebraic_element s → algebraic_element N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : algebraic_element N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, iterated_derivative_norm_bound A i (fun w => z w j - z p j) p x) → iterated_derivative_norm_bound A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : algebraic_element N → algebraic_element N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, iterated_derivative_norm_bound A i (fun w => U (z w) j) p x) → ∀ j, iterated_derivative_norm_bound A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
def nonvanishing_jacobian_condition : Prop := ∀ s N ρ (e : Fin ρ → algebraic_element s → ℂ) (z : algebraic_element s → algebraic_element N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ (i ρ' : ℕ) (σ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    taylor_determinant (constant_direction_field s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) p ≠ 0
def def_covering_existence : Prop := ∀ s (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ), analytic_set_structure η I → ∃ h, eval η h ≠ 0 ∧
  ∀ y ∈ local_index_type η, eval y h ≠ 0 → ∃ β, poly_degree_bound_structure η I β (y ∘ I) ∧ (∀ᶠ y' in 𝓝 y, y' ∈ local_index_type η → y' = β (y' ∘ I)) ∧
    ∀ P, (∀ᶠ w in 𝓝 (y ∘ I), eval (β w) P = 0) → P ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C η
def rational_function_representation_zariski_closure_and_analytic_foundations : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ), P.IsPrime →
  h ∉ P → (∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
    ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ zeroLocus ℂ P → f y' = F y') →
  ∃ a b, b ∉ P ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → eval y h ≠ 0 ∧ f y = eval y a / eval y b
def nullstellensatz_closure : Prop := ∀ (κ : Type) [Fintype κ], (∀ (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
    zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}) ∧ ∀ E : Set (κ → ℂ), IsClosed E →
  (∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), eval z h ≠ 0 → z ∈ E) →
    zeroLocus ℂ (vanishingIdeal ℂ E) ⊆ E
def galois_invariant_ideal_membership_zariski_closure_and_analytic_foundations : Prop := ∀ (κ : Type) [Fintype κ] (η : κ → ℂ) P,
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ algebraic_closure_Q_in_C, σ a = a) → eval (fun j => σ (η j)) P = 0) → P ∈ coefficient_vanishing_ideal algebraic_closure_Q_in_C η
def valuation_integrality_criterion : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (E : Set (κ → ℂ)) (f : ι → MvPolynomial κ ℤ),
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ algebraic_closure_Q_in_C, σ a = a) → ∀ e ∈ E, (fun j => σ (e j)) ∈ E) →
  (∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), ∃ i, aeval z (f i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring ℂ,
    O.valuation (N : ℂ) = 1 → ∀ e ∈ E, (∀ j, e j ∈ O) → ∃ i, O.valuation (aeval e (f i)) = 1
def ramified_prime_divides_discriminant : Prop := ∀ (k : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions) [NumberField k] (p : ℕ) (O : ValuationSubring ℂ) σ, p.Prime → O.valuation (p : ℂ) < 1 →
  matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_ring_contraction O σ → (∃ a ∈ k, σ a ≠ a) → (p : ℤ) ∣ NumberField.discr k
def integral_dependence_bounded_ratio : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) → ‖eval y a / eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R => y j) (eval y a / eval y b) = 0
def subfield_integral_element : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (η : κ → ℂ) a b (g : τ → MvPolynomial κ ℚ) (R : τ → Set κ),
  a ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C η → b ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C η → (∀ t, ∃ Q : Polynomial (MvPolynomial (R t) ℂ), Q.Monic ∧ ∀ y ∈ local_index_type η, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R t => y j) (eval y a * aeval y (g t) / eval y b) = 0) →
  ∃ x ∈ Subfield.closure (Set.range η), x ≠ 0 ∧ ∃ r, 0 < r ∧ ∀ t, IsIntegral (Algebra.adjoin ℚ (η '' R t)) (x * aeval η (g t) ^ r)
def induction_scheme_ultraproduct_convergence : Prop := ∀ (S : number_field_growth_data) s (κ ι : Type) [Fintype κ] [Fintype ι] (ξ : κ → ∀ m, S.k m) (η : κ → ℂ) (I : Fin s → κ)
  (J : ι → κ), (∀ a, S.gl_int_to_matrix_R (ξ (I a)) ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2) → limit_point_condition algebraic_closure_Q_in_C S.𝒰 (fun m j => (ξ j m : ℂ)) η → analytic_set_structure η I → (∃ c, η (J c) = 1) → analytic_extension_bound_condition η I J →
    ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), minimal_height_height_bounds_and_theta_series_approximation (fun c => (ξ (J c) m : ℂ)) ≤ ε * S.h m
def hypothesis_chain_implies_induction_scheme : Prop := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.schanuel_type_inequality_height_bounds_and_theta_series_approximation → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.beta_representation_prop → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range → matrix_quadratic_form_bounds.F.poly_q → def_covering_existence → rational_function_representation_zariski_closure_and_analytic_foundations → integral_dependence_bounded_ratio → subfield_integral_element → induction_scheme_ultraproduct_convergence
def analytic_nullstellensatz_local : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ) p,
  (∀ i, AnalyticAt ℂ (f i) p) → AnalyticAt ℂ h p → (∀ᶠ x in 𝓝 p, (∀ i, f i x = 0) → h x = 0) →
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p, ‖h x‖ ^ N ≤ C * ∑ i, ‖f i x‖

end almost_complex_lattice_automorphic.Z
