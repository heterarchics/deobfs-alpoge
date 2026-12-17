import Mathlib
import Proofs.bounded_degree_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness

open Metric Polynomial abc_analytic_foundation abc_analytic_foundation.H

noncomputable section

def field_containment_structure (z : ℂ) : Prop := 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖
def vanishing_propagation : Prop :=
  (∀ z : ℂ, 2 ≤ z.im → 2 * Real.pi * z.im - 10 ≤ Real.log ‖upper_half_part z‖) ∧
  (∀ z : ℂ, 2 ≤ z.im → ‖upper_half_part z‖ ≤ ‖deriv upper_half_part z‖) ∧
  (∀ z ∈ bounded_coefficient_condition_bounded_growth_radical, upper_half_part z ≠ 0 → upper_half_part z ≠ 1728 → deriv upper_half_part z ≠ 0) ∧
  (∀ x : ℂ, ∃ z, field_containment_structure z ∧ upper_half_part z = x) ∧
  (∀ z ∈ bounded_coefficient_condition_bounded_growth_radical, discriminant_of_z z ≠ 0) ∧ DifferentiableOn ℂ discriminant_of_z bounded_coefficient_condition_bounded_growth_radical ∧ ∀ z ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ e : ℤ, discriminant_of_z (z + e) = discriminant_of_z z
def structure_morphism (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
def eval_to_mv_polynomial {n : ℕ} (i k : Fin n) (G : ℂ[X][X]) : MvPolynomial (Fin n) ℂ :=
  G.eval₂ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).toRingHom (MvPolynomial.X k)
def ax_schining_main : Prop :=
  ∀ (n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i k : Fin n), p.IsPrime → bounded_field_degree δ p → i ≠ k →
    (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) →
      ∃ (G : ℂ[X][X]) (S : Finset ℂ), bounded_degree_polynomial δ G ∧ eval_to_mv_polynomial i k G ∈ p ∧ S.card ≤ 5 * (δ + 1) ^ 2 ∧
        structure_morphism G S ∧ ∀ t : ℂ, G.map (evalRingHom t) ≠ 0
def matrix_determinant_diophantine_approximation : Prop :=
  ∀ (Ω : Set ℂ) (Z : ℂ → ℂ → Prop), IsOpen Ω → Convex ℝ Ω →
    (∀ a ∈ Ω, ∃ r > 0, ball a r ⊆ Ω ∧ ∀ u ∈ ball a r, ∀ v, Z u v →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s u = v ∧ ∀ w ∈ ball a r, Z w (s w)) →
    (∀ (O : Set ℂ) (s s' : ℂ → ℂ), IsOpen O → IsPreconnected O → O ⊆ Ω →
      DifferentiableOn ℂ s O → DifferentiableOn ℂ s' O → (∀ w ∈ O, Z w (s w)) →
      (∀ w ∈ O, Z w (s' w)) → (∃ u ∈ O, s u = s' u) → ∀ w ∈ O, s w = s' w) →
    ∀ u ∈ Ω, ∀ v, Z u v → ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ s u = v ∧ ∀ w ∈ Ω, Z w (s w)
def analytic_continuation_uniqueness_bounded_height_finiteness : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (bounded_degree_condition_witness_weighted_valuation : ℂ → ℂ) (Ω : Set ℂ) (β β' : ℂ → ℂ), structure_morphism G S → IsOpen Ω →
    IsPreconnected Ω → DifferentiableOn ℂ bounded_degree_condition_witness_weighted_valuation Ω → (∀ u ∈ Ω, bounded_degree_condition_witness_weighted_valuation u ∉ S) → polynomial_annihilated_by_j_invariant G bounded_degree_condition_witness_weighted_valuation Ω β →
    polynomial_annihilated_by_j_invariant G bounded_degree_condition_witness_weighted_valuation Ω β' →
      ((∃ u ∈ Ω, β u = β' u) → ∀ u ∈ Ω, β u = β' u) ∧
      ((∃ u ∈ Ω, upper_half_part (β u) = upper_half_part (β' u)) →
        ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ u ∈ Ω, β' u = gamma_order_equiv γ (β u))
def local_section_existence_bounded_height_finiteness : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (bounded_degree_condition_witness_weighted_valuation : ℂ → ℂ) (Ω : Set ℂ), structure_morphism G S → IsOpen Ω → Convex ℝ Ω →
    DifferentiableOn ℂ bounded_degree_condition_witness_weighted_valuation Ω → (∀ u ∈ Ω, bounded_degree_condition_witness_weighted_valuation u ∉ S) → ∀ u ∈ Ω, ∀ z ∈ bounded_coefficient_condition_bounded_growth_radical,
      evalEval (bounded_degree_condition_witness_weighted_valuation u) (upper_half_part z) G = 0 → ∃ β, polynomial_annihilated_by_j_invariant G bounded_degree_condition_witness_weighted_valuation Ω β ∧ β u = z
def smoothness_elimination_density : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (G : Fin n → ℂ[X][X]) (Ω : Set ℂ)
    (x : ℂ → Fin n → ℂ) (u₀ : ℂ), p.IsPrime → (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ k, k ≠ i → eval_to_mv_polynomial i k (G k) ∈ p) → IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k, k ≠ i → ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ≠ i → evalEval (x u₀ i) (x u₀ k) (derivative (G k)) ≠ 0) → x u₀ ∈ complex_affine_variety p →
      ∀ u ∈ Ω, x u ∈ complex_affine_variety p
def derivative_and_log_bounds : Prop :=
  (∀ (β : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ β (ball c R) →
    (∀ u ∈ ball c R, β u ∈ bounded_coefficient_condition_bounded_growth_radical) → ‖deriv β c‖ ≤ 2 * (β c).im / R ∧
      ∀ u, ‖u - c‖ ≤ R / 2 → ‖β u - β c‖ ≤ 4 * (‖u - c‖ / R) * (β c).im) ∧
  (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ), field_containment_structure z → ‖gamma_order_equiv γ z - z‖ ≤ z.im / 100 →
    ∃ e : ℤ, ∀ w ∈ bounded_coefficient_condition_bounded_growth_radical, gamma_order_equiv (γ ^ 12) w = w + e) ∧
  ∀ (m : ℕ) (s u₀ : ℂ), 1 ≤ m → ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L (ball (s + exp_decay_factor (m * u₀)) (‖exp_decay_factor (m * u₀)‖ / 2)) ∧
    (∀ t ∈ ball (s + exp_decay_factor (m * u₀)) (‖exp_decay_factor (m * u₀)‖ / 2), s + exp_decay_factor (m * L t) = t ∧
      ‖L t - u₀‖ ≤ ‖t - (s + exp_decay_factor (m * u₀))‖ / ‖exp_decay_factor (m * u₀)‖ / (4 * m)) ∧
    ∀ u, ‖u - u₀‖ ≤ 1 / (64 * m) → L (s + exp_decay_factor (m * u)) = u ∧
      ‖exp_decay_factor (m * u) - exp_decay_factor (m * u₀)‖ ≤ ‖exp_decay_factor (m * u₀)‖ / 4
def narrow_strip_condition (M : ℕ) (z : ℂ) : Prop := 1 / 2 ≤ z.im ∧ |z.re| ≤ T 3 M
def strip_propagation_from_point : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (c : ℂ) (ρ : ℝ) (β : ℂ → ℂ), growth_param_conditions M → bounded_degree_polynomial M G → structure_morphism G S →
    0 < ρ → (∀ t ∈ ball c ρ, t ∉ S) → polynomial_annihilated_by_j_invariant G id (ball c ρ) β →
    (∃ t ∈ ball c (ρ / T 3 M), field_containment_structure (β t)) → ∀ t ∈ ball c (ρ / T 3 M), narrow_strip_condition M (β t)
def shifted_lattice_map (M : ℕ) (s : ℂ) (u : ℂ) : ℂ := s + exp_decay_factor (((12 * M.factorial : ℕ) : ℂ) * u)
def periodicity_of_branch : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ), growth_param_conditions M → bounded_degree_polynomial M G → structure_morphism G S →
    (∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers a b, shifted_lattice_map M s u ∉ S) → polynomial_annihilated_by_j_invariant G (shifted_lattice_map M s) (good_tuple_structure_polynomial_representation_and_determinant_solvers a b) β →
    (∃ u ∈ fundamental_strip a b 100, field_containment_structure (β u)) → ∃ e : ℤ, ∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers a b, β (u + 1) = β u + e
def periodic_branch_in_strip : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ) (e : ℤ), growth_param_conditions M → bounded_degree_polynomial M G →
    structure_morphism G S → (∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers a b, shifted_lattice_map M s u ∉ S) → polynomial_annihilated_by_j_invariant G (shifted_lattice_map M s) (good_tuple_structure_polynomial_representation_and_determinant_solvers a b) β →
    (∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers a b, β (u + 1) = β u + e) → (∃ u ∈ fundamental_strip a b ((M : ℝ) ^ 4), field_containment_structure (β u)) →
      ∀ u ∈ fundamental_strip a b ((M : ℝ) ^ 4), narrow_strip_condition M (β u)
def polynomial_growth_bound : Prop :=
  ∀ (M : ℕ) (S pure_shimura_bounds_composite_structure : Finset ℂ), growth_param_conditions M → S.Nonempty → S.card ≤ M → (∀ t ∈ pure_shimura_bounds_composite_structure, t ∉ S) →
    ∃ (D : Finset (ℂ × ℝ)) (A : Finset (ℂ × ℝ × ℝ)), D.card ≤ M ^ 7 ∧ A.card ≤ M ^ 7 ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∀ t ∈ ball d.1 d.2, t ∉ S) ∧
      (∀ a ∈ A, 0 < a.2.1 ∧ ∀ t, a.2.1 < ‖t - a.1‖ → ‖t - a.1‖ < a.2.2 → t ∉ S) ∧
      ∀ t ∈ pure_shimura_bounds_composite_structure, (∃ d ∈ D, t ∈ ball d.1 (d.2 / M)) ∨
        ∃ a ∈ A, a.2.1 * Real.exp M ≤ ‖t - a.1‖ ∧ ‖t - a.1‖ * Real.exp M ≤ a.2.2
def bounded_multivariate_approximation_property (M : ℕ) {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  ∀ (M' : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
    (Q : ∀ a, J a → MvPolynomial S₀ ℂ) (r η : ℝ), M ≤ M' → Fintype.card ι ≤ M' →
    (∀ a, Fintype.card (J a) ≤ M') → (∀ a α s, (Q a α).degreeOf s ≤ M') → (∀ a, ∃ α, Q a α ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      auxiliary_structure_for_height_bound (fun a u α => MvPolynomial.eval (fun s : S₀ => β u s) (Q a α)) r η U
        (T 22 M' * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)
def nonvanishing_on_set_bounded_height_finiteness {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ Q : MvPolynomial S₀ ℂ, Q ≠ 0 → ∃ u ∈ Ω, MvPolynomial.eval (fun s : S₀ => β u s) Q ≠ 0
def ball_nonvanishing_implies_approximation : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (c : ℂ) (ρ : ℝ),
    growth_param_conditions M → S₀.card ≤ 4 → 0 < ρ → (∀ k ∈ S₀, bounded_degree_polynomial M (G k)) →
    (∀ k ∈ S₀, polynomial_annihilated_by_j_invariant (G k) id (ball c ρ) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ ball c ρ, upper_half_part (β u k) ≠ 0 ∧ upper_half_part (β u k) ≠ 1728) → nonvanishing_on_set_bounded_height_finiteness S₀ β (ball c ρ) →
      bounded_multivariate_approximation_property M S₀ β (ball c (ρ / 16))
def periodic_strip_nonvanishing_implies_approximation : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (s : ℂ) (a b : ℝ)
    (e : Fin n → ℤ), growth_param_conditions M → S₀.card ≤ 4 → (∀ k ∈ S₀, bounded_degree_polynomial M (G k)) →
    (∀ k ∈ S₀, polynomial_annihilated_by_j_invariant (G k) (shifted_lattice_map M s) (good_tuple_structure_polynomial_representation_and_determinant_solvers a b) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers a b, β (u + 1) k = β u k + e k) →
    (∀ k ∈ S₀, ∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers a b, upper_half_part (β u k) ≠ 0 ∧ upper_half_part (β u k) ≠ 1728) → nonvanishing_on_set_bounded_height_finiteness S₀ β (good_tuple_structure_polynomial_representation_and_determinant_solvers a b) →
      bounded_multivariate_approximation_property M S₀ β (fundamental_strip a b 2)
def ideal_theory_prime : Prop :=
  ∀ (n : ℕ) (C : step_function_structure_matrix_step_filtration_foundations n) (S₀ : Finset (Fin n)) (Ω : Set ℂ) (β : ℂ → Fin n → ℂ) (i : Fin n),
    (∀ P : analytic_data_structure n, Over P C → Indep P S₀) → IsOpen Ω → IsPreconnected Ω →
    (∀ k, DifferentiableOn ℂ (fun u => β u k) Ω) → (∀ u ∈ Ω, ∀ k, β u k ∈ bounded_coefficient_condition_bounded_growth_radical) →
    (∀ u ∈ Ω, componentwise_lift (β u) ∈ C.V) → (∀ k, k ∉ C.S → ∃ w, ∀ u ∈ Ω, β u k = w) →
    (∃ u ∈ Ω, ∃ u' ∈ Ω, upper_half_part (β u i) ≠ upper_half_part (β u' i)) → nonvanishing_on_set_bounded_height_finiteness S₀ β Ω
structure presentation_data_descent_data_frobenius_lifting (M : ℕ) {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  lie_subalgebra_carrier_condition : G i = X - Polynomial.C X
  h_bounded_degree_poly : ∀ k ∈ C.S, bounded_degree_polynomial M (G k)
  reg : ∀ k ∈ C.S, structure_morphism (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  transcendence_condition : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def existence_of_specialized_system : Prop :=
  ∀ (M n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (C : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n), growth_param_conditions M → n ≤ M →
    δ ≤ M → p.IsPrime → bounded_field_degree δ p → C.V = complex_affine_variety p →
    (∀ k, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) → i ∈ C.S →
      ∃ G S, presentation_data_descent_data_frobenius_lifting M C i G S
def finite_covering_family_existence : Prop :=
  ∀ (M n : ℕ) (C : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (bounded_degree_condition_witness_weighted_valuation : ℂ → ℂ)
    (Ω U : Set ℂ), growth_param_conditions M → n ≤ M → presentation_data_descent_data_frobenius_lifting M C i G S → IsOpen Ω → Convex ℝ Ω → U ⊆ Ω →
    DifferentiableOn ℂ bounded_degree_condition_witness_weighted_valuation Ω → (∀ u ∈ Ω, bounded_degree_condition_witness_weighted_valuation u ∉ S) →
      ∃ cartan_matrix_condition : Finset (ℂ → Fin n → ℂ), cartan_matrix_condition.card ≤ M ^ M ∧
        (∀ β ∈ cartan_matrix_condition, (∀ k ∈ C.S, polynomial_annihilated_by_j_invariant (G k) bounded_degree_condition_witness_weighted_valuation Ω (fun u => β u k)) ∧
          (∀ k, k ∉ C.S → ∃ w, ∀ u, β u k = w) ∧ (∀ u ∈ Ω, componentwise_lift (β u) ∈ C.V) ∧
          ∃ u ∈ U, ∀ k, field_containment_structure (β u k)) ∧
        ∀ x ∈ C.V, ∀ u ∈ U, x i = bounded_degree_condition_witness_weighted_valuation u → ∃ β ∈ cartan_matrix_condition, x = componentwise_lift (β u)
def constrained_approximation_property (M : ℕ) {n : ℕ} (S S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  (∀ u ∈ U, ∀ k, narrow_strip_condition M (β u k)) ∧ (∀ k, k ∉ S → ∃ w, ∀ u ∈ U, β u k = w) ∧ bounded_multivariate_approximation_property M S₀ β U
def ideal_theory_prime_homogeneous : Prop :=
  ∀ (M n : ℕ) (C : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (S₀ : Finset (Fin n))
    (pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ)), growth_param_conditions M → n ≤ M → presentation_data_descent_data_frobenius_lifting M C i G S → S₀ ⊆ C.S → S₀.card ≤ 4 →
    (∀ P : analytic_data_structure n, Over P C → Indep P S₀) → (∀ x ∈ pure_shimura_bounds_composite_structure, x ∈ C.V) →
      ∃ (kernel_vanishes_on_range_complement : Finset (Fin n → ℂ)) (Ps : Finset ((ℂ → Fin n → ℂ) × Set ℂ)),
        kernel_vanishes_on_range_complement.card ≤ iterated_power_tower_bounded_height_finiteness 5 M ∧ Ps.card ≤ iterated_power_tower_bounded_height_finiteness 5 M ∧ (∀ P ∈ Ps, constrained_approximation_property M C.S S₀ P.1 P.2) ∧
        ∀ x ∈ pure_shimura_bounds_composite_structure, x ∈ kernel_vanishes_on_range_complement ∨ ∃ P ∈ Ps, ∃ u ∈ P.2, x = componentwise_lift (P.1 u)

def auxiliary_polynomial_vanishing_bounded_height_finiteness : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (pure_shimura_bounds_composite_structure : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ pure_shimura_bounds_composite_structure, τ u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (∀ u ∈ pure_shimura_bounds_composite_structure, ∀ k₀, 0 < (τ u k₀).im) →
    (∀ u ∈ pure_shimura_bounds_composite_structure, mobius_fixed_point (extract_2x2_block 0 (x u)) (τ u i) (τ u k)) →
    (∀ u ∈ pure_shimura_bounds_composite_structure, mobius_fixed_point (extract_2x2_block 1 (x u)) (τ u i') (τ u k')) →
    (i = k → ∀ u ∈ pure_shimura_bounds_composite_structure, is_nonscalar_matrix (extract_2x2_block 0 (x u))) → (i' = k' → ∀ u ∈ pure_shimura_bounds_composite_structure, is_nonscalar_matrix (extract_2x2_block 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → galois_descent_data_galois_descent_heights z δ (pure_shimura_bounds_composite_structure : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (root_set_union S i k i' k') ℂ,
        (∃ α ∈ supported_antidiagonal_tuple J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ pure_shimura_bounds_composite_structure, ∑ α ∈ supported_antidiagonal_tuple J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : root_set_union S i k i' k' => τ u s) (Q α) * monomial_product_monomial_span_quadratic_relation (x u) α = 0
def inductive_vanishing_step : Prop :=
  ∀ (M δ' m : ℕ) (ε : ℝ), growth_param_conditions M → 1 ≤ δ' → δ' ≤ M → m ≤ M → 1 / (M : ℝ) ≤ ε →
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T₀ : ℕ) (U : Set ℂ)
      (c : (J' : size_m_subsets (z - 1)) → ℂ → supported_antidiagonal_subtype J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : size_m_subsets (z - 1), Fintype.card (supported_antidiagonal_subtype J'.1 δ') ≤ m) → iterated_power_tower_bounded_height_finiteness 4 M ≤ T₀ →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T₀ : ℝ)) → vanishing_sum_condition z δ' c x U →
      combinatorial_data_structure c ((T₀ : ℝ) ^ (-ε) / T 3 M) ((T₀ : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation δ' ε : ℝ) + 2))) U →
        galois_descent_data_galois_descent_heights (z - 1) (scaled_degree_bound_monomial_span_quadratic_relation δ' ε) U x
def matrix_entry_bound_bounded_height_finiteness : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → mobius_fixed_point g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def cardinality_bound_via_matrix : Prop :=
  ∀ (M n h : ℕ) (β : ℂ → Fin n → ℂ) (U : Set ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    growth_param_conditions M → 1 ≤ h → h ≤ M → constrained_approximation_property M S (root_set_union S i k i' k') β U →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ X : ℝ, 1 ≤ X → ∀ pure_shimura_bounds_composite_structure : Finset ℂ, (∀ u ∈ pure_shimura_bounds_composite_structure, u ∈ U ∧
      ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
        mobius_fixed_point g (β u i) (β u k) ∧ mobius_fixed_point g' (β u i') (β u k') ∧
        (i = k → is_nonscalar_matrix g) ∧ (i' = k' → is_nonscalar_matrix g')) →
      (pure_shimura_bounds_composite_structure.card : ℝ) ≤ T 30 M * X ^ ((1 : ℝ) / h)
def main_theorem_implication_bounded_height_finiteness : Prop := existence_of_specialized_system → ideal_theory_prime_homogeneous → cardinality_bound_via_matrix → counting_bound_for_prime_ideal

def iterated_exponential_bounds : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) x → IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) y →
          (minpoly (abc_analytic_foundation.C.equivariance_data t) x).natDegree ≤ m → (minpoly (abc_analytic_foundation.C.equivariance_data t) y).natDegree ≤ m →
            ¬ j_invariant_of_algebraic_tau x → j_related_by_hecke N x y → (N : ℝ) ≤ (2 * A * m) ^ entropy_bound_function B) ∧
        ∀ x : ℂ, IsAlgebraic (abc_analytic_foundation.C.equivariance_data t) x → (minpoly (abc_analytic_foundation.C.equivariance_data t) x).natDegree ≤ m → j_invariant_of_algebraic_tau x →
          bounded_quadratic_algebraic_number ((2 * A * m) ^ entropy_bound_function B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ entropy_bound_function B ∧ j_related_by_hecke N x x
def differential_matrix_data : Prop := counting_bound_for_prime_ideal → iterated_exponential_bounds → instantiated_finiteness_property ∧ coordinate_pair_finiteness_statement

end

end bounded_height_finiteness
