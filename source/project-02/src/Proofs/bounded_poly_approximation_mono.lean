module
public import Proofs.scaled_height_bounds
public import Proofs.admissible_family

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

def approximable_by_bounded_polys (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) (x y : K)
    (n : ℕ) (w : K) : Prop :=
  ∃ P Q : F[X][Y], (make_size_from_height_scaled F J).half_module.size P ≤ n ∧ (make_size_from_height_scaled F J).half_module.size Q ≤ n ∧
    aevalAeval x y Q ≠ 0 ∧ w * aevalAeval x y Q = aevalAeval x y P

structure geometric_setup_linear_recurrence_and_polynomial_bounds.membership_with_approximation {g d c : ℕ} (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) (J : ℝ) (e : Fin (basis_count_formula g d) → X.K)
    (la : Fin 3 → Fin (basis_count_formula g d) → Fin (c + 1)) (k n : ℕ) (t : X.K) : Prop where
  mem : t ∈ X.core_K_indexed k
  small : approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) n
    (t / dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ^ k)

variable {s : graph_data_with_weight_condition} {d : ℕ} {Ω Ω' : Type}

structure admissible_family_structure.model_bounded (V : admissible_family_structure s d Ω) (n : ℕ) : Prop where
  poly : ∀ o, (make_size_from_height_scaled (V.X o).F (V.J o)).product_ball.size (V.C o).π ≤ n
  value : ∀ o a, (make_size_from_height_scaled (V.X o).F (V.J o)).size ((V.C o).a a) ≤ n

structure reduced_family_structure.model_bounded {hT : combined_properties_bundle_structure} (V : reduced_family_structure hT s d Ω) (n : ℕ) : Prop where
  model_bounded_2 : V.toadmissible_family_structure.model_bounded n
  basis : ∀ o a, (V.X o).membership_with_approximation (V.J o) (V.e o) (V.clamped_quantized_step s.σ.base_point_of_sigma) a.1.1 n (V.f o a)
  lift_scale_factor : V.lift_scale_factor ≤ n
  lift_to_QD : V.lift_to_QD ≤ n

variable {m n : ℕ}

theorem approximable_by_bounded_polys.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ}
    {x y w : K} (h : approximable_by_bounded_polys F J x y m w) (hm : m ≤ n) : approximable_by_bounded_polys F J x y n w :=
  let ⟨P, Q, hP, hQ, h⟩ := h
  ⟨P, Q, hP.trans hm, hQ.trans hm, h⟩

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.membership_with_approximation.mono {g c k : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : ℝ} {e : Fin (basis_count_formula g d) → X.K}
    {la : Fin 3 → Fin (basis_count_formula g d) → Fin (c + 1)} {t : X.K} (h : X.membership_with_approximation J e la k m t) (hm : m ≤ n) :
    X.membership_with_approximation J e la k n t :=
  ⟨h.mem, h.small.mono hm⟩

theorem admissible_family_structure.model_bounded.mono {V : admissible_family_structure s d Ω} (h : V.model_bounded m) (hm : m ≤ n) : V.model_bounded n :=
  ⟨fun o => (h.poly o).trans hm, fun o a => (h.value o a).trans hm⟩

theorem reduced_family_structure.model_bounded.mono {hT : combined_properties_bundle_structure} {V : reduced_family_structure hT s d Ω} (h : V.model_bounded m) (hm : m ≤ n) :
    V.model_bounded n :=
  ⟨h.model_bounded_2.mono hm, fun o a => (h.basis o a).mono hm, h.lift_scale_factor.trans hm, h.lift_to_QD.trans (Nat.cast_le.2 hm)⟩

def growth_bound_condition_linear_recurrence_and_polynomial_bounds (Γ : ℕ → ℕ) : Prop :=
  ∀ g d m b : ℕ, 2 ≤ g → 0 < m → g ≤ b → d ≤ b → m ≤ b → ∀ X : geometric_setup_linear_recurrence_and_polynomial_bounds g d, X.coprime_to_exceptional_primes (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g) →
    ∀ (J : ℝ) (e : Fin (basis_count_formula g d) → X.K), X.generating_condition_with_local J e → Γ b * X.size ≤ J → X.integrality_condition_matrix_quadratic_forms_3 (J / m)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
