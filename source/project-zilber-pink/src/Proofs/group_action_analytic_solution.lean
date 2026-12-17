import Proofs.analytic_section_surjectivity
import Proofs.good_uniformization_hypotheses
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

structure main_structure_unitary_approximation_setup where
  κ : Type
  n : Type
  Γ : Type
  [h_fintype_kappa : Fintype κ]
  [h_decidable_eq_4 : DecidableEq κ]
  [fn : Fintype n]
  [bounded_of_succ : DecidableEq n]
  [to_onnf_abbrev : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  auxiliary_element_data : Matrix n n (MvPolynomial κ ℂ)
  bounded_degree_condition_witness_weighted_valuation : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : bounded_degree_condition_witness_weighted_valuation * auxiliary_element_data = 1 ∧ E * E = E
attribute [instance] main_structure_unitary_approximation_setup.h_fintype_kappa main_structure_unitary_approximation_setup.h_decidable_eq_4 main_structure_unitary_approximation_setup.fn main_structure_unitary_approximation_setup.bounded_of_succ main_structure_unitary_approximation_setup.to_onnf_abbrev
abbrev finset_inr_univ (g : main_structure_unitary_approximation_setup) := g.κ
abbrev topologically_generates (g : main_structure_unitary_approximation_setup) := g.n
abbrev multiplicative_submultiplicative (g : main_structure_unitary_approximation_setup) := g.Γ
abbrev upper_triangle_function (g : main_structure_unitary_approximation_setup) := finset_inr_univ g → ℂ
abbrev matrix_over (g : main_structure_unitary_approximation_setup) (R : Type) := Matrix (topologically_generates g) (topologically_generates g) R
variable {g : main_structure_unitary_approximation_setup}
open Classical in
def extend_action (γ : multiplicative_submultiplicative g) (v : upper_triangle_function g) : upper_triangle_function g := if v ∈ g.X then g.a γ v else v
theorem extend_action_on_domain (γ : multiplicative_submultiplicative g) {v : upper_triangle_function g} (h : v ∈ g.X) : extend_action γ v = g.a γ v := if_pos h
def integral_at_top (_ : multiplicative_submultiplicative g) (v : upper_triangle_function g) : Prop := v ∈ g.X
def coord_is_special (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) : matrix_over g R := (g.ρ γ).map (Int.cast : ℤ → R)
def conjugate_by_gamma_group_action_analytic_solution (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) (b : matrix_over g R) : matrix_over g R := coord_is_special R γ * b * coord_is_special R γ⁻¹
def sieve_equidistribution (v : upper_triangle_function g) (y : matrix_over g ℂ) : Prop := (1 - g.E) * g.bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v) * y * g.E = 0
def ev (v : upper_triangle_function g) (a : matrix_over g ℂ) : matrix_over g ℂ :=
  (1 - g.E) * g.bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v) * a * g.auxiliary_element_data.map (MvPolynomial.eval v) * g.E
def group_action_analytic_cocycle : Prop := ∀ (g : main_structure_unitary_approximation_setup) (v : upper_triangle_function g), extend_action 1 v = v ∧ ∀ γ : multiplicative_submultiplicative g, integral_at_top γ v → AnalyticAt ℂ (extend_action γ) v ∧ True ∧ True ∧
  ∀ γ' : multiplicative_submultiplicative g, integral_at_top γ' (extend_action γ v) ∧ extend_action (γ' * γ) v = extend_action γ' (extend_action γ v)
theorem prove_group_action_analyticity : group_action_analytic_cocycle := fun g v => ⟨by
  by_cases h : v ∈ g.X
  exacts [(extend_action_on_domain 1 h).trans (g.law v h).1, if_neg h], fun γ h => by
  obtain ⟨h1, h2, h3⟩ := (g.law v h).2 γ
  exact ⟨h2.congr ((g.op.eventually_mem h).mono fun _ hy => (extend_action_on_domain γ hy).symm), trivial, trivial,
    fun δ => by rw [extend_action_on_domain γ h, extend_action_on_domain _ h, extend_action_on_domain δ h1]; exact ⟨h1, h3 δ⟩⟩⟩
structure proper_analytic_action_data (g : main_structure_unitary_approximation_setup) (m : Type) [Fintype m] where
  Γ : Subgroup (multiplicative_submultiplicative g)
  Ω : Set (upper_triangle_function g)
  x : upper_triangle_function g → m → ℂ
  isOpen : IsOpen Ω
  unit_sum_preservation_hypothesis_r3 : ∀ γ ∈ Γ, ∀ v ∈ Ω, integral_at_top γ v
  u_range_countable : ∀ γ ∈ Γ, ∀ v ∈ Ω, extend_action γ v ∈ Ω ∧ x (extend_action γ v) = x v
  analytic : AnalyticOnNhd ℂ x Ω
  derivative_injectivity : ∀ v ∈ Ω, ∃ f : finset_inr_univ g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, extend_action γ v ∈ K'
structure analytic_connection_data {m : Type} [Fintype m] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) where
  tower_fixed_subgroup : upper_triangle_function g → matrix_over g ℂ
  μ : upper_triangle_function g → ℂ
  f : finset_inr_univ g → m
  W : Set (upper_triangle_function g)
  B : finset_inr_univ g → upper_triangle_function g → matrix_over g ℂ
  matrix_analytic : matrix_analytic_on ℂ tower_fixed_subgroup U.Ω
  r_equivariance_under_sl2z : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ tower_fixed_subgroup (extend_action γ v) = κ • (coord_is_special ℂ γ * tower_fixed_subgroup v)
  flag : ∀ v ∈ U.Ω, sieve_equidistribution v (tower_fixed_subgroup v)
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  p_adic_lift_bound : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  analytic_on_nhd_2 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (tower_fixed_subgroup v).det ≠ 0
  matrix_analytic_on_2 : ∀ k, matrix_analytic_on ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, matrix_fderiv ℂ (fun y => (μ y)⁻¹ • tower_fixed_subgroup y) v w =
    ((μ v)⁻¹ • tower_fixed_subgroup v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  etale_nonvanishing_coefficient : ∀ j, algebraic_dependence_symmetric_matrix_foundation W (fun v p => U.x v (f p)) (fun v => U.x v j)
  alg_dependence : ∀ k i j, algebraic_dependence_symmetric_matrix_foundation W (fun v p => U.x v (f p)) (fun v => B k v i j)
abbrev approximation_structure_probabilistic_independence_bounds (g : main_structure_unitary_approximation_setup) (e : Type) := upper_triangle_function g × (e → ℂ)
abbrev full_point (g : main_structure_unitary_approximation_setup) (d e : Type) := (d → ℂ) × approximation_structure_probabilistic_independence_bounds g e
def fiber_action_on_point {e : Type} (γ : multiplicative_submultiplicative g) (q : approximation_structure_probabilistic_independence_bounds g e) : approximation_structure_probabilistic_independence_bounds g e := (extend_action γ q.1, q.2)
section
variable {G : main_structure_unitary_approximation_setup} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def sub_equiv_inductive (U : proper_analytic_action_data g m) (Q : bezout_coprime_data d (m ⊕ e)) (w : d → ℂ) (q : approximation_structure_probabilistic_independence_bounds g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, eval_mod_p (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def analytic_solution_set (U : proper_analytic_action_data g m) (Q : bezout_coprime_data d (m ⊕ e)) : Set (full_point g d e) :=
  {p | ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, sub_equiv_inductive U Q w (σ w)}
structure good_set_conditions (h : MvPolynomial d ℂ) (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, integral_at_top γ p.2.1
  u_range_countable : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, fiber_action_on_point γ p.2) ∈ S
  loc : ∀ w_is_grade_zero, MvPolynomial.eval w_is_grade_zero h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → approximation_structure_probabilistic_independence_bounds g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w_is_grade_zero r) ∧ ∀ w ∈ Metric.ball w_is_grade_zero r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w_is_grade_zero r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = fiber_action_on_point γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
def is_admissible_parametrization (U : proper_analytic_action_data G m) (β : ℂ → upper_triangle_function G) : Prop := AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical ∧ Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def chain_and_tails_property (U : proper_analytic_action_data G m) (φ : upper_triangle_function G → ℂ) : Prop := ∀ β, is_admissible_parametrization U β → has_exponential_bound fun u => φ (β u)
def ideal_is_prime_zero_locus (U : proper_analytic_action_data G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def good_element_structure_valuation_integral_closure_convergence (U : proper_analytic_action_data G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = extend_action γ v
end
structure Lift {G : main_structure_unitary_approximation_setup} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
    (β : ℂ → full_point G d e) : Prop where
  analytic : AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical
  mem : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β u ∈ S
  to_witness : ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : proper_analytic_action_data g m} {v1 : upper_triangle_function g}
def analytic_connection_data.G (C : analytic_connection_data U v1) (v : upper_triangle_function g) : matrix_over g ℂ := (C.μ v)⁻¹ • C.tower_fixed_subgroup v
structure main_hypothesis_bundle_derivation_property_equivalence (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  analytic_on_ball : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  analytic_at_coefficient : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : algebraically_independent_symmetric_matrix_foundation (ball 0 ρ) a
  ne : Nonempty d1
  alg_dependence_2 : ∀ p, algebraic_dependence_symmetric_matrix_foundation (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  etale_nonvanishing_coefficient : ∀ j, algebraic_dependence_symmetric_matrix_foundation (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  algebraic_dependence_g : ∀ i j, algebraic_dependence_symmetric_matrix_foundation (ball 0 ρ) a (fun u => C.G (α u) i j)
structure local_solution_data_group_action_analytic_solution (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : bezout_coprime_data (d1 ⊕ d2) (m ⊕ topologically_generates g × topologically_generates g)
  σ : (d1 ⊕ d2 → ℂ) → upper_triangle_function g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  gl_int_to_matrix_R : (d1 ⊕ d2 → ℂ) → matrix_over g ℂ
  perturbed_matrix : good_analytic_map_structure a Δ D
  sub : Δ ⊆ ball 0 ρ
  co_exp_ad_eq_xi : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  analytic_on_domain_2 : AnalyticOnNhd ℂ σ D
  analytic_on_domain : AnalyticOnNhd ℂ ξ D
  triple_near_orthogonality_bound : matrix_analytic_on ℂ gl_int_to_matrix_R D
  alg_dep_id : ∀ p, algebraic_dependence_identity D fun w => σ w p
  lt_def_2 : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, eval_mod_p (Q.P j) w (Sum.elim (ξ w) (fun e : topologically_generates g × topologically_generates g => gl_int_to_matrix_R w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ gl_int_to_matrix_R (a u) = C.G (α u)
structure refined_local_solution_data (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends local_solution_data_group_action_analytic_solution C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → upper_triangle_function g
  integer_nullstellensatz_bound : AnalyticOnNhd ℂ s D
  eventually_finite_set_in_reduction : ∀ w ∈ D, s w ∈ C.W ∧ (gl_int_to_matrix_R w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  fiber_image_set_finite_branch_covering : ∀ u ∈ Δ, s (a u) = α u
def refined_local_solution_data.c {C : analytic_connection_data U v1} {α : ℂ → upper_triangle_function g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : refined_local_solution_data C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : matrix_over g ℂ := X.gl_int_to_matrix_R w * (C.G (X.s w))⁻¹
end
def field_ring_hom_injective_nonsingular_lift : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data g m)
  (Q : bezout_coprime_data d (m ⊕ e)) (w_is_grade_zero : d → ℂ) (q0 : approximation_structure_probabilistic_independence_bounds g e), sub_equiv_inductive U Q w_is_grade_zero q0 → ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e,
    AnalyticAt ℂ σ w_is_grade_zero ∧ σ w_is_grade_zero = q0 ∧ ∀ᶠ p in 𝓝 (w_is_grade_zero, q0), sub_equiv_inductive U Q p.1 p.2 → p.2 = σ p.1
def local_solution_from_hypotheses : Prop := eigenvalue_bound_set → analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → field_ring_hom_injective_nonsingular_lift
def compact_solution_covering : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data g m)
  (Q : bezout_coprime_data d (m ⊕ e)) (w_is_grade_zero : d → ℂ), MvPolynomial.eval w_is_grade_zero Q.h ≠ 0 → ∃ K : Set (approximation_structure_probabilistic_independence_bounds g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 w_is_grade_zero, ∀ q, sub_equiv_inductive U Q w q → ∃ γ ∈ U.Γ, fiber_action_on_point γ q ∈ K
def finite_analytic_covering : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data g m)
  (Q : bezout_coprime_data d (m ⊕ e)) (w_is_grade_zero : d → ℂ), MvPolynomial.eval w_is_grade_zero Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → approximation_structure_probabilistic_independence_bounds g e) × Set (approximation_structure_probabilistic_independence_bounds g e)), 𝓑.Finite ∧
      (∀ w ∈ ball w_is_grade_zero r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball w_is_grade_zero r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball w_is_grade_zero r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, sub_equiv_inductive U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball w_is_grade_zero r, ∀ q, sub_equiv_inductive U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, fiber_action_on_point γ q ∈ b.2
def branch_covering_from_local_solution : Prop := field_ring_hom_injective_nonsingular_lift → compact_solution_covering → finite_analytic_covering
def zero_sum_existence : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data g m)
  (Q : bezout_coprime_data d (m ⊕ e)), good_set_conditions Q.h (analytic_solution_set U Q) U.Γ
def irreducibility_from_hypotheses_group_action_analytic_solution_2 : Prop := group_action_analytic_cocycle → field_ring_hom_injective_nonsingular_lift → finite_analytic_covering → zero_sum_existence
def connected_component_subgroup : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ p ∈ S,
    ∃ h_adjoin_result ≤ Γ, good_set_conditions h (connectedComponentIn S p) h_adjoin_result
def connected_component_from_hypothesis_group_action_analytic_solution : Prop := group_action_analytic_cocycle → connected_component_subgroup
def galois_module_decomposition : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def fiber_nonempty_from_hypothesis_group_action_analytic_solution : Prop := nonvanishing_set_connected_symmetric_matrix_foundation → galois_module_decomposition
def lattice_fundamental_domain_bound : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsPreconnected S → ∀ F : full_point g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ w_is_grade_zero σ, ContinuousAt σ w_is_grade_zero ∧ ∀ᶠ w in 𝓝 w_is_grade_zero, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def main_hypothesis_implies_covering_group_action_analytic_solution : Prop := group_action_analytic_cocycle → lattice_fundamental_domain_bound
def projection_is_covering_map : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def hypothesis_implies_covering_group_action_analytic_solution : Prop := group_action_analytic_cocycle → projection_is_covering_map
def analytic_lift_along_path : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f bounded_coefficient_condition_bounded_growth_radical →
    (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → approximation_structure_probabilistic_independence_bounds g e, AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical ∧ β u0 = q ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (f u, β u) ∈ S
def hypotheses_implies_analytic_extension : Prop := group_action_analytic_cocycle → projection_is_covering_map → analytic_lift_along_path
def identity_principle_on_preconnected : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsPreconnected S → ∀ F F' : full_point g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def main_implication_symmetric_matrix_foundation : Prop := lattice_fundamental_domain_bound → identity_principle_on_preconnected
def uniform_scaling_bound : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d : Type) [Fintype m] [Fintype d] (U : proper_analytic_action_data g m) (Q : bezout_coprime_data d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, eval_mod_p (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (w_is_grade_zero : d → ℂ) (σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g Empty), AnalyticAt ℂ σ w_is_grade_zero ∧
      ∀ᶠ w in 𝓝 w_is_grade_zero, sub_equiv_inductive U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def analytic_section_implication : Prop := nonvanishing_set_connected_symmetric_matrix_foundation → finite_analytic_covering → uniform_scaling_bound
def surjectivity_from_section : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (full_point g (Fin n) Empty)) (Γ : Subgroup (multiplicative_submultiplicative g)), P.IsPrime →
    algebraically_independent_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, algebraic_dependence_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → good_set_conditions h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def hypotheses_implies_prime_surjection : Prop := matrix_quadratic_form_bounds.analytic_zariski_dense_extension → zmod_two → surjectivity_from_section
def prime_ideal_zero_locus_covering : Prop := ∀ (G : main_structure_unitary_approximation_setup) (m : Type) [Fintype m] (U : proper_analytic_action_data G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : bezout_coprime_data (Fin n) (m ⊕ Empty))
    (S : Set (full_point G (Fin n) Empty)) (Γ : Subgroup (multiplicative_submultiplicative G)), Γ ≤ U.Γ ∧ good_set_conditions Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, sub_equiv_inductive U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def hypothesis_chain_for_ideal_covering : Prop := finite_algebraic_independence_extraction_symmetric_matrix_foundation_2 → common_multiple_existence_symmetric_matrix_foundation_3 → zero_sum_existence → connected_component_subgroup → lattice_fundamental_domain_bound → solve_linear_system → uniform_scaling_bound → surjectivity_from_section → prime_ideal_zero_locus_covering
def prime_ideal_divisibility_tools : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) (α : ℂ → upper_triangle_function g) (C : analytic_connection_data U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (finset_inr_univ g ⊕ finset_inr_univ g)) (t : Finset (topologically_generates g × topologically_generates g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), main_hypothesis_bundle_derivation_property_equivalence C α ρ a ∧
      generic_point_condition_symmetric_matrix_foundation 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def hypotheses_implies_blowup_group_action_analytic_solution : Prop := height_bound_implications → poincare_function_statement → algebraic_dependence_criterion_symmetric_matrix_foundation → finite_algebraic_independence_extraction_symmetric_matrix_foundation_2 → prime_ideal_divisibility_tools
def nonempty_extension_existence_symmetric_matrix_foundation : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g)
  (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), main_hypothesis_bundle_derivation_property_equivalence C α ρ a → Nonempty (local_solution_data_group_action_analytic_solution C α ρ a)
def hypotheses_implies_blowup_nonempty : Prop := eigenvalue_bound_set → height_bound_implications → common_multiple_existence_symmetric_matrix_foundation_3 → nonempty_extension_existence_symmetric_matrix_foundation
def nonempty_second_extension_existence : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g)
  (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), main_hypothesis_bundle_derivation_property_equivalence C α ρ a → local_solution_data_group_action_analytic_solution C α ρ a → Nonempty (refined_local_solution_data C α ρ a)
def base_hypotheses_a : Prop := beta_representation_prop → analytic_inverse_function_theorem_symmetric_matrix_foundation_3 → nonempty_second_extension_existence
def solution_properties : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g)
  (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), main_hypothesis_bundle_derivation_property_equivalence C α ρ a → ∀ X : refined_local_solution_data C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ sieve_equidistribution (X.σ w) (X.gl_int_to_matrix_R w) ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def main_hypotheses_a : Prop := triangular_action_conditions → height_bound_implications → poincare_function_statement → algebraic_dependence_criterion_symmetric_matrix_foundation → bilinear_trace_bound → solution_properties
def field_extension_ideal_transfer : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : refined_local_solution_data C α ρ a),
    matrix_analytic_on ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, algebraic_dependence_identity X.D fun w => alternating_bilinear_form_siegel_parabolic_covering X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      alternating_bilinear_form_siegel_parabolic_covering X.c i w = matrix_fderiv ℂ X.gl_int_to_matrix_R w (Pi.single i 1) * (X.gl_int_to_matrix_R w)⁻¹
def main_hypotheses_chain_one : Prop := beta_representation_prop → derivation_integrality → triangular_action_conditions → poincare_function_statement → algebraic_dependence_criterion_symmetric_matrix_foundation → bilinear_trace_bound → field_extension_ideal_transfer
def analytic_derivative_vanishing : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d : Type) [Fintype d] (gl_int_to_matrix_R : (d → ℂ) → matrix_over g ℂ) (σ : (d → ℂ) → upper_triangle_function g) (w z : d → ℂ),
  matrix_analytic_on ℂ gl_int_to_matrix_R {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, sieve_equidistribution (σ y) (gl_int_to_matrix_R y)) →
    (gl_int_to_matrix_R w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (σ w) (matrix_fderiv ℂ gl_int_to_matrix_R w z * (gl_int_to_matrix_R w)⁻¹) = 0
def hypothesis_for_derivative_vanishing : Prop := beta_representation_prop → analytic_derivative_vanishing
def norm_slice_decomposition : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : upper_triangle_function g) (ω : d1 ⊕ d2 → matrix_over g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (matrix_over g ℂ), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def analytic_diophantine_approximation : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d : Type) [Fintype m] [Fintype d] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) (C : analytic_connection_data U v1)
  (h : MvPolynomial d ℂ) (S : Set (full_point g d (topologically_generates g × topologically_generates g))) (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔥 : Submodule ℂ (matrix_over g ℂ))
  (s : (d → ℂ) → upper_triangle_function g) (gl_int_to_matrix_R : (d → ℂ) → matrix_over g ℂ) (w_is_grade_zero : d → ℂ), good_set_conditions h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s w_is_grade_zero → matrix_analytic_on ℂ gl_int_to_matrix_R {w_is_grade_zero} → gl_int_to_matrix_R w_is_grade_zero = C.G (s w_is_grade_zero) →
    (∀ᶠ w in 𝓝 w_is_grade_zero, (w, s w, fun e : topologically_generates g × topologically_generates g => gl_int_to_matrix_R w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ gl_int_to_matrix_R w * (C.G (s w))⁻¹ ∈ rational_bounded_by 𝔥) →
    ∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)
def hypotheses_for_monodromy : Prop := beta_representation_prop → lattice_fundamental_domain_bound → analytic_diophantine_approximation
def reduction_and_galois_descent : Prop := ∀ (g : main_structure_unitary_approximation_setup) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) (C : analytic_connection_data U v1) (α : ℂ → upper_triangle_function g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    main_hypothesis_bundle_derivation_property_equivalence C α ρ a → ∀ X : refined_local_solution_data C α ρ a, ∃ double_submodule_via_product ∈ X.Δ, ∃ (S : Set (full_point g (d1 ⊕ d2) (topologically_generates g × topologically_generates g)))
      (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔥 : Submodule ℂ (matrix_over g ℂ)) (E : Submodule ℂ (matrix_over g ℂ)),
      Γ ≤ U.Γ ∧ good_set_conditions X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : topologically_generates g × topologically_generates g => X.gl_int_to_matrix_R w e.1 e.2) ∈ S ∧ ∀ j, alternating_bilinear_form_siegel_parabolic_covering X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering X.c i (a double_submodule_via_product)) ∧ submodule_is_closed_under_commutator 𝔥 ∧ (∀ γ ∈ Γ, inner_derivation_mod 𝔥 (conjugate_by_gamma_group_action_analytic_solution ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (α double_submodule_via_product) b ∈ E
def main_implication_chain_two_group_action_analytic_solution : Prop := zero_sum_existence → connected_component_subgroup → solution_properties → field_extension_ideal_transfer → germ_valuation_axioms → etale_lifting → analytic_derivative_vanishing → norm_slice_decomposition → analytic_diophantine_approximation → reduction_and_galois_descent
def finite_basis_property : Prop := ∀ (G : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f bounded_coefficient_condition_bounded_growth_radical →
    (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → approximation_structure_probabilistic_independence_bounds G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (f u, β u) ∈ S) ∧
      ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = fiber_action_on_point γ (β u)
def hypotheses_for_branch_cover : Prop := group_action_analytic_cocycle → analytic_lift_along_path → finite_basis_property
def invariant_function_constancy_good_uniformization_hypotheses : Prop := ∀ (G : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsPreconnected S → ∀ φ : full_point G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, fiber_action_on_point γ p.2) = φ p) →
    (∀ (β : ℂ → full_point G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ real_laplacian_complex (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → is_negligible fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def hypotheses_for_constancy : Prop := galois_module_decomposition → lattice_fundamental_domain_bound → subharmonic_constancy → finite_basis_property → invariant_function_constancy_good_uniformization_hypotheses
def combined_property_def : Prop := ∀ (G : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsPreconnected S → ∀ φ : full_point G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → full_point G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def analytic_constant_implication : Prop := lattice_fundamental_domain_bound → combined_property_def
def lift_decomposition_property : Prop := ∀ (G : main_structure_unitary_approximation_setup) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : proper_analytic_action_data G m) (Q : bezout_coprime_data d (m ⊕ e))
  (S : Set (full_point G d e)) β, (∀ p ∈ S, sub_equiv_inductive U Q p.1 p.2) → Lift Q.h S β →
    is_admissible_parametrization U (fun u => (β u).2.1) ∧ ∀ j, has_exponential_bound fun u => (β u).2.2 j

end almost_complex_lattice_automorphic.group_action_analytic_solution
