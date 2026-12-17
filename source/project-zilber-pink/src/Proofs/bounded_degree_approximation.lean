import Mathlib
import Proofs.bounded_height_finiteness
import Proofs.abc_approximation_bounds
import Proofs.monomial_span_vanishing
import Proofs.variety_coordinate_decomposition
import Proofs.hecke_algebraicity_finiteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness

open Metric Polynomial abc_analytic_foundation

noncomputable section

def growth_param_conditions (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (iterated_power_tower_bounded_height_finiteness k M : ℝ)

def bounded_degree_polynomial (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def polynomial_data_structure (e : ℕ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
    ∃ P, bounded_degree_polynomial e P ∧ ∀ t ∈ ball (0 : ℂ) 1, evalEval t (g t) P = 0
def degree_bound_exponential_bounded_height_finiteness (e : ℕ) : ℝ := 2 ^ (10 * (e + 1) ^ 3)
def support_function_maximizer_membership (S : Finset ℂ) (d : ℝ) (t : ℂ) : Prop := ∀ s ∈ S, d ≤ ‖t - s‖

def ideal_chain_property : Prop :=
  (∀ e e' g, e ≤ e' → polynomial_data_structure e g → polynomial_data_structure e' g) ∧
  (∀ e g g', (∀ t ∈ ball (0 : ℂ) 1, g' t = g t) → polynomial_data_structure e g → polynomial_data_structure e g') ∧
  (∀ c : ℂ, polynomial_data_structure 1 (fun _ => c)) ∧
  (∀ e g (c : ℂ), 1 ≤ e → polynomial_data_structure e g → polynomial_data_structure e (fun t => c * g t)) ∧
  (∀ e g, polynomial_data_structure e g → (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0) → polynomial_data_structure e (fun t => (g t)⁻¹)) ∧
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ → bounded_degree_polynomial e P →
    DifferentiableOn ℂ g (ball c ρ) → (∀ t ∈ ball c ρ, evalEval t (g t) P = 0) →
      polynomial_data_structure e (fun t => g (c + ρ * t))
def approximable_class_algebra_closure : Prop :=
  ∀ e f g, 2 ≤ e → polynomial_data_structure e f → polynomial_data_structure e g →
    polynomial_data_structure (e ^ 7) (fun t => f t + g t) ∧ polynomial_data_structure (e ^ 7) (fun t => f t - g t) ∧
      polynomial_data_structure (e ^ 7) (fun t => f t * g t) ∧ polynomial_data_structure (e ^ 7) (deriv f)
def derivative_bound_via_polynomial : Prop :=
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (t : ℂ) (d : ℝ), 0 < d → bounded_degree_polynomial e P →
    DifferentiableOn ℂ g (ball t d) → (∀ w ∈ ball t d, evalEval w (g w) P = 0) →
    (∀ l, P.coeff l ≠ 0 → ∀ w ∈ ball t d, (P.coeff l).eval w ≠ 0) →
      ‖deriv g t‖ ≤ degree_bound_exponential_bounded_height_finiteness e / d * ‖g t‖
def derivative_bound_outside_finite_set : Prop :=
  ∀ e g, polynomial_data_structure e g → ∃ S : Finset ℂ, S.card ≤ e * (e + 1) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → support_function_maximizer_membership S d t → ‖deriv g t‖ ≤ degree_bound_exponential_bounded_height_finiteness e / d * ‖g t‖

def matrix_minor {ι κ : Type} (U : ι → κ → ℂ → ℂ) (i : ι) (j : κ) : ι → κ → ℂ → ℂ :=
  fun a b t => U a b t * U i j t - U a j t * U i b t
def good_reduction_at_v_height_valuation_decomposition {ι κ : Type} (C : ℝ) (t : ℂ) : ℕ → (ι → κ → ℂ → ℂ) → Prop
  | 0, U => ∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖
  | k + 1, U => (∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖) ∧
      ∀ i j, good_reduction_at_v_height_valuation_decomposition C t k (matrix_minor U i j)
def factorization_of_derivative : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k : ℕ) (C : ℝ) (t : ℂ) (U : ι → κ → ℂ → ℂ) (d : ι → ℂ),
    0 ≤ C → Fintype.card ι ≤ k → Fintype.card κ ≤ n → good_reduction_at_v_height_valuation_decomposition C t k U →
      ∃ (B₁ : ι → ι → ℂ) (B₂ : κ → κ → ℂ),
        (∀ a, ∑ a', ‖B₁ a a'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        (∀ b, ∑ b', ‖B₂ b b'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        ∀ a b, d a * deriv (U a b) t =
          ∑ a', B₁ a a' * (d a' * U a' b t) + ∑ b', d a * U a b' t * B₂ b' b
def linear_dependence_coefficient_bound : Prop :=
  ∀ (κ : Type) [Fintype κ] (n r : ℕ) (v : ℕ → κ → ℂ → ℂ) (N : κ → κ → ℂ) (t : ℂ) (C : ℝ)
    (h : Fin r → ℂ), Fintype.card κ ≤ n → r ≤ n → 1 ≤ C → (∀ a b, ‖N a b‖ ≤ C) →
    (∀ i < r, ∀ b, v (i + 1) b t = deriv (v i b) t + ∑ a, v i a t * N a b) →
    good_reduction_at_v_height_valuation_decomposition C t r (fun i : Fin r => v i) →
    LinearIndependent ℂ (fun i : Fin r => fun b => v i b t) →
    (∀ b, v r b t = ∑ i, h i * v i b t) →
      ∀ i, ‖h i‖ ≤ (2 ^ (10 * (n + 1) ^ 2) * C) ^ n
def exceptional_set_for_matrix_functions : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k e : ℕ) (U : ι → κ → ℂ → ℂ), 2 ≤ e →
    Fintype.card ι ≤ n → Fintype.card κ ≤ n → (∀ a b, polynomial_data_structure e (U a b)) →
      ∃ S : Finset ℂ, S.card ≤ (n ^ 2 + 1) ^ (k + 1) * (e ^ 49 ^ k + 1) ^ 2 ∧
        ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → support_function_maximizer_membership S d t →
          good_reduction_at_v_height_valuation_decomposition (degree_bound_exponential_bounded_height_finiteness (e ^ 49 ^ k) / d) t k U
def sub_equiv_inductive {κ : Type} [Fintype κ] (N : κ → κ → ℂ → ℂ) (Y : κ → ℂ → ℂ) : Prop :=
  ∀ a, DifferentiableOn ℂ (Y a) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, deriv (Y a) t = ∑ b, N a b t * Y b t
def iterated_deriv_bound_on_avoiding_set (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 3 / 4 → support_function_maximizer_membership S d t →
    ‖iteratedDeriv r f t‖ ≤ ((M : ℝ) / d) ^ M * ∑ i ∈ Finset.range r, ‖iteratedDeriv i f t‖
def system_avoiding_set_condition {κ : Type} [Fintype κ] (M : ℕ) (N : κ → κ → ℂ → ℂ) : Prop :=
  Fintype.card κ ≤ M ∧ (∀ a b, polynomial_data_structure M (N a b)) ∧ ∃ S : Finset ℂ, S.card ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → support_function_maximizer_membership S d t → ∀ a b, ‖N a b t‖ ≤ M / d
def cardinality_degree_inequality : Prop :=
  ∀ (M : ℕ) (κ : Type) [Fintype κ] (N : κ → κ → ℂ → ℂ) (a₀ : κ), growth_param_conditions M → system_avoiding_set_condition M N →
    ∃ (r : ℕ) (S : Finset ℂ), 1 ≤ r ∧ r ≤ M ∧ S.card ≤ iterated_power_tower_bounded_height_finiteness 6 M ∧
      ∀ Y, sub_equiv_inductive N Y → iterated_deriv_bound_on_avoiding_set (iterated_power_tower_bounded_height_finiteness 6 M) r S (Y a₀)
def ball_sup_bound_amplification (K q : ℝ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ m : ℝ, (∀ t ∈ closedBall c (ρ / q), ‖f t‖ ≤ m) → ∀ t ∈ closedBall c ρ, ‖f t‖ ≤ K * m
def primitive_element : Prop :=
  ∀ (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ), growth_param_conditions M → 1 ≤ r → r ≤ M → S.card ≤ M →
    DifferentiableOn ℂ f (ball 0 1) → iterated_deriv_bound_on_avoiding_set M r S f → ball_sup_bound_amplification (T 3 M) 32 f 0 (1 / 2)
def discriminant_of_z (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def range_el_three_inr (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
def existence_of_modular_form_solutions : Prop :=
  ∀ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, β t ∈ bounded_coefficient_condition_bounded_growth_radical) →
    (∀ t ∈ ball (0 : ℂ) 1, upper_half_part (β t) ≠ 0 ∧ upper_half_part (β t) ≠ 1728) →
      ∃ Y Y' : Fin 2 → ℂ → ℂ,
        sub_equiv_inductive (fun a b t => range_el_three_inr (deriv (fun s => upper_half_part (β s)) t / upper_half_part (β t))
          (deriv (fun s => upper_half_part (β s)) t / (upper_half_part (β t) - 1728)) a b) Y ∧
        sub_equiv_inductive (fun a b t => range_el_three_inr (deriv (fun s => upper_half_part (β s)) t / upper_half_part (β t))
          (deriv (fun s => upper_half_part (β s)) t / (upper_half_part (β t) - 1728)) a b) Y' ∧
        ∀ t ∈ ball (0 : ℂ) 1, Y 0 t ^ 12 = discriminant_of_z (β t) ∧ Y' 0 t = β t * Y 0 t
def product_system_avoiding_set : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ι → Fin 2 → Fin 2 → ℂ → ℂ), growth_param_conditions M →
    Fintype.card ι ≤ M → (∀ j, system_avoiding_set_condition M (N j)) →
      ∃ N' : (ι → Fin 2) → (ι → Fin 2) → ℂ → ℂ, system_avoiding_set_condition (iterated_power_tower_bounded_height_finiteness 3 M) N' ∧
        ∀ Y : ι → Fin 2 → ℂ → ℂ, (∀ j, sub_equiv_inductive (N j) (Y j)) → sub_equiv_inductive N' (fun a t => ∏ j, Y j (a j) t)
def polynomial_annihilated_by_j_invariant (G : ℂ[X][X]) (bounded_degree_condition_witness_weighted_valuation : ℂ → ℂ) (Ω : Set ℂ) (β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ β Ω ∧ (∀ u ∈ Ω, β u ∈ bounded_coefficient_condition_bounded_growth_radical) ∧ ∀ u ∈ Ω, evalEval (bounded_degree_condition_witness_weighted_valuation u) (upper_half_part (β u)) G = 0
def eval_mv_poly_times_discriminant_power {ι : Type} [Fintype ι] (E : ℕ) (Q : MvPolynomial ι ℂ) (β : ι → ℂ → ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun k => β k u) Q * ∏ k, discriminant_of_z (β k u) ^ E
def iterate_growth_properties : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (G : ι → ℂ[X][X]) (β : ι → ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (Q : MvPolynomial ι ℂ), growth_param_conditions M → Fintype.card ι ≤ 4 → 0 < ρ → (∀ k, bounded_degree_polynomial M (G k)) →
    (∀ k, polynomial_annihilated_by_j_invariant (G k) id (ball c ρ) (β k)) →
    (∀ k, ∀ t ∈ ball c ρ, upper_half_part (β k t) ≠ 0 ∧ upper_half_part (β k t) ≠ 1728) → (∀ k, Q.degreeOf k ≤ M) →
      ball_sup_bound_amplification (T 14 M) 32 (eval_mv_poly_times_discriminant_power M Q β) c (ρ / 2)
def state_sequence_bound : Prop :=
  ∀ (M : ℕ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ), growth_param_conditions M → 0 < ρ → DifferentiableOn ℂ f (ball c (2 * ρ)) →
    (∃ t ∈ closedBall c ρ, f t ≠ 0) → ball_sup_bound_amplification M 4 f c ρ → abc_analytic_foundation.A.rank_bound_inequality M ((M : ℝ) ^ 3) ρ f c

def eval_subst_valuation : Prop :=
  ∀ (M μ : ℕ) (κ : ℝ), growth_param_conditions M → μ ≤ M → 1 ≤ κ → κ ≤ M →
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (obtain_laurent : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball obtain_laurent (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball obtain_laurent (abc_analytic_foundation.A.scaled_length μ κ * ρ), abc_analytic_foundation.A.rank_bound_inequality μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball obtain_laurent (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      auxiliary_structure_for_height_bound c r η (ball obtain_laurent (abc_analytic_foundation.A.scaled_length μ κ * ρ / 2)) (T 3 M * r⁻¹ ^ 2 * Real.log (1 / η))
def gl_lift_valuation_cover : Prop :=
  (∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (P : ∀ a, J a → ℂ[X])
      (R r η : ℝ), growth_param_conditions M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
      (∀ a α, (P a α).natDegree ≤ M) → (∀ a, ∃ α, P a α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      auxiliary_structure_for_height_bound (fun a u α => (P a α).eval u) r η (ball 0 R) (T 4 M * r⁻¹ ^ 2 * Real.log (1 / η))) ∧
  (∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), r ≤ 1 / 4 → 0 ≤ η → η ≤ 1 / 4 →
      (∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - F a u‖ ≤ η / 8 * ‖F a u‖) →
      auxiliary_structure_for_height_bound F r (η / 2) U N → auxiliary_structure_for_height_bound c r η U N) ∧
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), (∀ u ∈ U, ∀ a, ∃ l : ℂ, F a u = l • c a u) →
      auxiliary_structure_for_height_bound F r η U N → auxiliary_structure_for_height_bound c r η U N
def good_tuple_structure_polynomial_representation_and_determinant_solvers (α β : ℝ) : Set ℂ := {u | α < u.im ∧ u.im < β}
def fundamental_strip (α β L : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ α + L ≤ u.im ∧ u.im ≤ β - L}
def equivariant_projection (α β : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (good_tuple_structure_polynomial_representation_and_determinant_solvers α β) ∧ ∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers α β, φ (u + 1) = φ u
def A_factorial_bound (φ : ℂ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, φ (x + y * Complex.I) * exp_decay_factor (-(k : ℂ) * (x + y * Complex.I))
def fourier_series_properties : Prop :=
  ∀ (α β : ℝ) (φ : ℂ → ℂ), equivariant_projection α β φ → ∀ y, α < y → y < β →
    (∀ y', α < y' → y' < β → ∀ k, A_factorial_bound φ y' k = A_factorial_bound φ y k) ∧
    (∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers α β, HasSum (fun k : ℤ => A_factorial_bound φ y k * exp_decay_factor ((k : ℂ) * u)) (φ u)) ∧
    ∀ (k : ℤ) (w : ℂ) (m : ℝ), (k ≠ 0 ∨ w = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖φ (x + y * Complex.I) - w‖ ≤ m) →
        ‖A_factorial_bound φ y k‖ * Real.exp (-2 * Real.pi * k * y) ≤ m
def polynomial_decomposition_bounded_height_finiteness (d : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ φ : Fin (d + 1) → ℂ → ℂ, (∀ i, equivariant_projection α β (φ i)) ∧ ∀ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers α β, f u = ∑ i : Fin (d + 1), u ^ (i : ℕ) * φ i u
def smoothness_on_shifted_strip (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, α + 1 ≤ u.im → u.im ≤ β - 1 → ball_sup_bound_amplification M 4 f u ρ
def index_range_bounded_height_finiteness (M : ℕ) : Finset ℤ := Finset.Icc (-((M : ℤ) ^ 3)) ((M : ℤ) ^ 3)
def truncated_fourier_sum (M : ℕ) (P : ℤ → ℂ[X]) (u : ℂ) : ℂ := ∑ k ∈ index_range_bounded_height_finiteness M, (P k).eval u * exp_decay_factor ((k : ℂ) * u)
def polynomial_approximation_existence_bounded_height_finiteness : Prop :=
  ∀ (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ), growth_param_conditions M → 1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → polynomial_decomposition_bounded_height_finiteness M α β f →
    smoothness_on_shifted_strip M α β ρ f → ∃ P : ℤ → ℂ[X], (∀ k, (P k).natDegree ≤ M) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ u ∈ fundamental_strip α β ((M : ℝ) ^ 5 + Real.log (1 / η)), ∀ m : ℝ,
        (∀ w ∈ closedBall u (ρ / 4), ‖f w‖ ≤ m) →
          ∀ w ∈ closedBall u (ρ / 4), ‖f w - truncated_fourier_sum M P w‖ ≤ η * m
def nonvanishing_dominant_term : Prop :=
  ∀ (M : ℕ) (J : Type) [Fintype J] (P : J → ℤ → ℂ[X]) (η : ℝ), growth_param_conditions M → Fintype.card J ≤ M →
    (∀ α k, (P α k).natDegree ≤ M) → (∃ α, ∃ k ∈ index_range_bounded_height_finiteness M, P α k ≠ 0) → 0 < η → η ≤ 1 →
      ∃ Y : Finset ℝ, Y.card ≤ M ^ 8 ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        (∀ y ∈ Y, (M : ℝ) ^ 5 + Real.log (1 / η) ≤ |u.im - y|) →
          ∃ k ∈ index_range_bounded_height_finiteness M, (fun α => (P α k).eval u) ≠ 0 ∧
            (∀ α, ‖truncated_fourier_sum M (P α) u - (P α k).eval u * exp_decay_factor ((k : ℂ) * u)‖ ≤
              η * (‖fun α => (P α k).eval u‖ * ‖exp_decay_factor ((k : ℂ) * u)‖)) ∧
            ∀ α, ∀ w ∈ closedBall u 1, ‖truncated_fourier_sum M (P α) w‖ ≤
              Real.exp ((M : ℝ) ^ 4) * (‖fun α => (P α k).eval u‖ * ‖exp_decay_factor ((k : ℂ) * u)‖)
def zero_counting_open_domain : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (Ω U : Set ℂ) (z : ℂ) (R ρ r η : ℝ), growth_param_conditions M → Fintype.card ι ≤ M →
    (∀ a, Fintype.card (J a) ≤ M) → IsOpen Ω → IsPreconnected Ω → 0 < ρ → 0 ≤ R →
    (∀ a α, DifferentiableOn ℂ (fun u => c a u α) Ω) → (∀ a, ∃ α, ∃ u ∈ Ω, c a u α ≠ 0) →
    U ⊆ closedBall z R → (∀ u ∈ U, ball u (3 * ρ) ⊆ Ω) →
    (∀ u ∈ U, ∀ ζ ∈ ball u ρ, ∀ a α, ball_sup_bound_amplification M 4 (fun w => c a w α) ζ ρ) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      auxiliary_structure_for_height_bound c r η U ((R / ρ + 1) ^ 2 * T 5 M * r⁻¹ ^ 2 * Real.log (1 / η))
def zero_counting_strip : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (α β ρ r η : ℝ), growth_param_conditions M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
    1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → (∀ a i, polynomial_decomposition_bounded_height_finiteness M α β (fun u => c a u i)) →
    (∀ a i, smoothness_on_shifted_strip M α β ρ (fun u => c a u i)) → (∀ a, ∃ i, ∃ u ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers α β, c a u i ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      auxiliary_structure_for_height_bound c r η (fundamental_strip α β 2) (T 7 M * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)

end

end bounded_height_finiteness
