import Mathlib
import Proofs.symplectic_modular_forms

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev topologically_generates (g : ℕ) := Fin g ⊕ Fin g
abbrev finset_inr_univ (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev upper_triangle_function (g : ℕ) := finset_inr_univ g → ℂ
def sym (v : upper_triangle_function g) : triplet_structure g :=
  of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
def restrict_upper (τ : triplet_structure g) : upper_triangle_function g := fun p => τ p.1.1 p.1.2
def transcendence_flatness_framework (g : ℕ) : Set (upper_triangle_function g) := {v | sym v ∈ symm_implies g}
def extend_action (γ : multiplicative_submultiplicative g) (v : upper_triangle_function g) : upper_triangle_function g := restrict_upper (multiplicative_action_instance γ.1 (sym v))
def to_real_block_matrix (τ : triplet_structure g) : matrix_over g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def upper_to_real_block (v : upper_triangle_function g) : matrix_over g ℝ := to_real_block_matrix (sym v)
def anti_commuting_with_J {R : Type} [CommRing R] (a : matrix_over g R) : Prop :=
  aᵀ * Matrix.J (Fin g) R + Matrix.J (Fin g) R * a = 0
def coord_is_special (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) : matrix_over g R := γ.1.map (Int.cast : ℤ → R)
def conjugate_by_gamma_group_action_analytic_solution (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) (b : matrix_over g R) : matrix_over g R := coord_is_special R γ * b * coord_is_special R γ⁻¹
def pp (J : matrix_over g ℝ) : Submodule ℝ (matrix_over g ℝ) :=
  LinearMap.ker (LinearMap.mulRight ℝ J + LinearMap.mulLeft ℝ J)
def ev (τ : triplet_structure g) (a : matrix_over g ℂ) : triplet_structure g := fromCols (1 : triplet_structure g) (-τ) * a * fromRows τ (1 : triplet_structure g)
def complex_structure_condition_symmetric_matrix_foundation (J : matrix_over g ℝ) : Prop :=
  J * J = -1 ∧ anti_commuting_with_J J ∧ (-(Matrix.J (Fin g) ℝ * J)).PosDef
def sub_equiv_mapped_inductive (J : matrix_over g ℝ) (U : Submodule ℝ (matrix_over g ℝ)) : Prop := ∀ a ∈ U, J * a - a * J ∈ U
def commutator_span {R n : Type} [CommRing R] [Fintype n] (U : Set (Matrix n n R)) : Submodule R (Matrix n n R) :=
  Submodule.span R {c | ∃ a ∈ U, ∃ b ∈ U, c = a * b - b * a}
def rational_commutator_condition (R : Type) [Field R] [CharZero R] (Γ : Subgroup (multiplicative_submultiplicative g)) (a : matrix_over g ℚ) : Prop :=
  ∃ (s : Finset (multiplicative_submultiplicative g)) (c : multiplicative_submultiplicative g → ℚ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b : matrix_over g R,
    a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R) = ∑ γ ∈ s, (c γ : R) • (conjugate_by_gamma_group_action_analytic_solution R γ b - b)

section
variable (𝕜 : Type) [RCLike 𝕜] {E m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def matrix_analytic_on (f : E → Matrix m n 𝕜) (s : Set E) : Prop := ∀ i j, AnalyticOnNhd 𝕜 (fun x => f x i j) s
def matrix_fderiv (f : E → Matrix m n 𝕜) (x v : E) : Matrix m n 𝕜 := of fun i j => fderiv 𝕜 (fun y => f y i j) x v
end
def real_laplacian_complex (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) u 1 + fderiv ℝ (fun z => fderiv ℝ f z I) u I
def bounded_coefficient_condition_bounded_growth_radical : Set ℂ := {u | 0 < u.im}
def entropy_bound_function (u : ℂ) : ℝ := ‖u + I‖ ^ 2 / u.im

def generic_lower_right_block {p : Type} (Hp : p → p → MvPolynomial (topologically_generates g × topologically_generates g) ℝ) (J : matrix_over g ℝ) : Matrix p p ℝ :=
  of fun i j => MvPolynomial.eval (fun e => J e.1 e.2) (Hp i j)
structure positive_definite_rep_data (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : multiplicative_submultiplicative g →* Matrix p p ℤ
  to_matrix_map : matrix_over g ℝ →ₗ[ℝ] Matrix p p ℝ
  Hp : p → p → MvPolynomial (topologically_generates g × topologically_generates g) ℝ
  pos : ∀ v ∈ transcendence_flatness_framework g, (generic_lower_right_block Hp (upper_to_real_block v)).PosDef
  inv : ∀ γ, ∀ v ∈ transcendence_flatness_framework g, ((ρ γ).map (Int.cast : ℤ → ℝ))ᵀ * generic_lower_right_block Hp (upper_to_real_block (extend_action γ v)) *
    (ρ γ).map (Int.cast : ℤ → ℝ) = generic_lower_right_block Hp (upper_to_real_block v)
  shift_deriv : ∀ v ∈ transcendence_flatness_framework g, ∀ w : upper_triangle_function g, matrix_fderiv ℝ (fun y => generic_lower_right_block Hp (upper_to_real_block y)) v w = generic_lower_right_block Hp (upper_to_real_block v) * to_matrix_map (matrix_fderiv ℝ upper_to_real_block v (I • w))

structure proper_analytic_action_data (g : ℕ) (m : Type) [Fintype m] where
  Γ : Subgroup (multiplicative_submultiplicative g)
  Ω : Set (upper_triangle_function g)
  x : upper_triangle_function g → m → ℂ
  isOpen : IsOpen Ω
  unit_sum_preservation_hypothesis_r3 : ∀ γ ∈ Γ, ∀ v ∈ Ω, (den γ.1 (sym v)).det ≠ 0
  u_range_countable : ∀ γ ∈ Γ, ∀ v ∈ Ω, extend_action γ v ∈ Ω ∧ x (extend_action γ v) = x v
  analytic : AnalyticOnNhd ℂ x Ω
  derivative_injectivity : ∀ v ∈ Ω, ∃ f : finset_inr_univ g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, extend_action γ v ∈ K'

def eval_mod_p {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ :=
  (P.map (MvPolynomial.eval w)).eval y
def algebraic_dependence_symmetric_matrix_foundation {E d : Type} (D : Set E) (ξ : E → d → ℂ) (φ : E → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w ∈ D, eval_mod_p P (ξ w) (φ w) = 0
def algebraic_dependence_identity {d : Type} (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) : Prop := algebraic_dependence_symmetric_matrix_foundation D id φ
def generic_point_condition_symmetric_matrix_foundation {d : Type} (u0 : ℂ) (a : ℂ → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ᶠ u in 𝓝 u0, MvPolynomial.eval (a u) P = 0) → P = 0

structure analytic_connection_data {m : Type} [Fintype m] (U : proper_analytic_action_data g m) (v1 : upper_triangle_function g) where
  tower_fixed_subgroup : upper_triangle_function g → matrix_over g ℂ
  μ : upper_triangle_function g → ℂ
  f : finset_inr_univ g → m
  W : Set (upper_triangle_function g)
  B : finset_inr_univ g → upper_triangle_function g → matrix_over g ℂ
  matrix_analytic : matrix_analytic_on ℂ tower_fixed_subgroup U.Ω
  r_equivariance_under_sl2z : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ tower_fixed_subgroup (extend_action γ v) = κ • (coord_is_special ℂ γ * tower_fixed_subgroup v)
  flag : ∀ v ∈ U.Ω, (tower_fixed_subgroup v).toBlocks₁₂ = sym v * (tower_fixed_subgroup v).toBlocks₂₂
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

structure bezout_coprime_data (d ι : Type) where
  P : ι → Polynomial (MvPolynomial d ℂ)
  h : MvPolynomial d ℂ
  ne : h ≠ 0
  lc : ∀ j, (P j).leadingCoeff ∣ h
  sep : ∀ j, ∃ u v, u * P j + v * Polynomial.derivative (P j) = Polynomial.C h

abbrev approximation_structure_probabilistic_independence_bounds (g : ℕ) (e : Type) := upper_triangle_function g × (e → ℂ)
abbrev full_point (g : ℕ) (d e : Type) := (d → ℂ) × approximation_structure_probabilistic_independence_bounds g e
def fiber_action_on_point {e : Type} (γ : multiplicative_submultiplicative g) (q : approximation_structure_probabilistic_independence_bounds g e) : approximation_structure_probabilistic_independence_bounds g e := (extend_action γ q.1, q.2)
section
variable {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def sub_equiv_inductive (U : proper_analytic_action_data g m) (Q : bezout_coprime_data d (m ⊕ e)) (w : d → ℂ) (q : approximation_structure_probabilistic_independence_bounds g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, eval_mod_p (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def analytic_solution_set (U : proper_analytic_action_data g m) (Q : bezout_coprime_data d (m ⊕ e)) : Set (full_point g d e) :=
  {p | ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, sub_equiv_inductive U Q w (σ w)}
structure good_set_conditions (h : MvPolynomial d ℂ) (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, (den γ.1 (sym p.2.1)).det ≠ 0
  u_range_countable : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, fiber_action_on_point γ p.2) ∈ S
  loc : ∀ w_is_grade_zero, MvPolynomial.eval w_is_grade_zero h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → approximation_structure_probabilistic_independence_bounds g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w_is_grade_zero r) ∧ ∀ w ∈ Metric.ball w_is_grade_zero r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w_is_grade_zero r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = fiber_action_on_point γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
structure equivariant_projection (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) (g' : ℕ) where
  pr : upper_triangle_function g → upper_triangle_function g'
  π : Γ →* multiplicative_submultiplicative g'
  analytic : ∀ p ∈ S, AnalyticAt ℂ pr p.2.1 ∧ pr p.2.1 ∈ transcendence_flatness_framework g'
  r_equivariance_under_sl2z : ∀ γ : Γ, ∀ p ∈ S, pr (extend_action γ.1 p.2.1) = extend_action (π γ) (pr p.2.1)
structure minimal_lie_subalgebra_condition (S : Set (upper_triangle_function g)) (Γ : Subgroup (multiplicative_submultiplicative g)) (𝔫 : LieSubalgebra ℚ (matrix_over g ℚ)) : Prop where
  sp : ∀ a ∈ 𝔫, anti_commuting_with_J a
  diff : ∀ v ∈ S, ∀ v' ∈ S, upper_to_real_block v - upper_to_real_block v' ∈ real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ))
  least : ∀ 𝔪 : LieSubalgebra ℚ (matrix_over g ℚ),
    (∀ v ∈ S, ∀ v' ∈ S, upper_to_real_block v - upper_to_real_block v' ∈ real_span_of_rational_set (𝔪 : Set (matrix_over g ℚ))) → 𝔫 ≤ 𝔪
  normal : ∀ v ∈ S, sub_equiv_mapped_inductive (upper_to_real_block v) (real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ)))
  span : ∀ a ∈ 𝔫, rational_commutator_condition ℚ Γ a
def alternating_bilinear_form_siegel_parabolic_covering {n : Type} [Fintype n] [DecidableEq n] [DecidableEq d] (c : (d → ℂ) → Matrix n n ℂ) (i : d)
    (w : d → ℂ) : Matrix n n ℂ := matrix_fderiv ℂ c w (Pi.single i 1) * (c w)⁻¹
end
def p_adic_norm_formula {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {b | ∀ a ∈ 𝔥, b * a - a * b ∈ 𝔥}
def inner_derivation_mod {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (V : Submodule ℂ (Matrix n n ℂ)) (b : Matrix n n ℂ), (∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) →
    (∀ a ∈ 𝔥, a * b - b * a ∈ V) → T b - b ∈ V
def rational_bounded_by {n : Type} [Fintype n] [DecidableEq n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {c | c.det ≠ 0 ∧ inner_derivation_mod 𝔥 fun b => c * b * c⁻¹}

def rank_bound_condition_symmetric_matrix_foundation {ι : Type} (α : ℂ → upper_triangle_function g) (y : ℂ → ι → ℂ) : Prop :=
  ∃ 𝔫 : LieSubalgebra ℚ (matrix_over g ℚ), (∀ a ∈ 𝔫, anti_commuting_with_J a) ∧
    sub_equiv_mapped_inductive (upper_to_real_block (α 0)) (real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ))) ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), upper_to_real_block (α u) - upper_to_real_block (α 0) ∈ real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ))) ∧
    ∃ s : Finset (finset_inr_univ g ⊕ ι), generic_point_condition_symmetric_matrix_foundation 0 (fun u (i : s) => Sum.elim (α u) (y u) i.1) ∧
      Module.finrank ℝ ↥(real_span_of_rational_set (𝔫 : Set (matrix_over g ℚ)) ⊓ pp (upper_to_real_block (α 0))) + 2 ≤ 2 * s.card

def main_rank_bound_statement : Prop :=
  ∀ (g : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) (α : ℂ → upper_triangle_function g) (C : analytic_connection_data U (α 0)), U.Ω ⊆ transcendence_flatness_framework g →
    AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) → rank_bound_condition_symmetric_matrix_foundation α (fun u p => U.x (α u) (C.f p))
def analytic_selection_on_convex_set : Prop :=
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
    (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsConnected S → ∀ (g' : ℕ) (X : equivariant_projection S Γ g'),
      ∃ 𝔫, minimal_lie_subalgebra_condition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
end matrix_quadratic_form_bounds.good_uniformization_hypotheses
