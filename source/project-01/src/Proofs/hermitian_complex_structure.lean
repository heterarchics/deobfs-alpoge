import Mathlib

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def e_anticommutation (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def sigma_ratio (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def squared_norm_vector (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := sigma_ratio E (J *ᵥ x) x
def evaluate_over_D (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def adjugate_matrix_from_b (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure hermitian_complex_structure (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  perm_congr_left_right : Eᵀ = -E
  teichm_ller_lift : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, sigma_ratio E (J *ᵥ x) y = sigma_ratio E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < squared_norm_vector E J x

def periodicity_data_structure (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => e_anticommutation (sigma_ratio E y p / 2) * f (p + y)
def cons_bit (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure structure_differentiable_at_zero (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  zero_adjoined_range : ∀ q w, Differentiable ℂ fun t : ℂ =>
    periodicity_data_structure E q f (cons_bit J t w) * exp ((Real.pi * ‖t‖ ^ 2 * squared_norm_vector E J w / 2 : ℝ) : ℂ)

structure relation_data_fast_growing_bounds_algebraic (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  map_aeval_2 : hermitian_complex_structure E J
  c_prime_is_valid : structure_differentiable_at_zero E J θ
  affine_transform : ∀ a : ι → ℤ, periodicity_data_structure E (evaluate_over_D a) θ = θ ∨ periodicity_data_structure E (evaluate_over_D a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def pair_of_fin2 (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def four_theta_identity_degree_g (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (periodicity_data_structure E (pair_of_fin2 c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * periodicity_data_structure E (pair_of_fin2 c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        periodicity_data_structure E (pair_of_fin2 c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * periodicity_data_structure E (pair_of_fin2 c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure bounded_integral_family_bilinear_form_shift_operator (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (adjugate_matrix_from_b N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (adjugate_matrix_from_b N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (adjugate_matrix_from_b 2 a) ∈ k
  ne : ∃ a, θ (adjugate_matrix_from_b 2 a) ≠ 0

def all_four_evals_vanish (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (adjugate_matrix_from_b N a)) = κ * periodicity_data_structure E (adjugate_matrix_from_b 2 e) θ (adjugate_matrix_from_b N (u *ᵥ a))) ∧
  ∀ a b, σ (e_anticommutation (sigma_ratio E (adjugate_matrix_from_b N a) (adjugate_matrix_from_b N b) / 2)) = e_anticommutation (sigma_ratio E (adjugate_matrix_from_b N (u *ᵥ a)) (adjugate_matrix_from_b N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = evaluate_over_D a}
def dual_vector_structure (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, sigma_ratio E y (evaluate_over_D a) = z

def int_matrix_to_rat_bilinear_form_shift_operator (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def rational_to_real_matrix (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def real_span_of_rat_set (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (rational_to_real_matrix '' U)
structure projection_structure_step_filtration_projection (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  greedy_orthogonal_outside : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def is_dense_orbit_condition (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, projection_structure_step_filtration_projection U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (int_matrix_to_rat_bilinear_form_shift_operator z) = int_matrix_to_rat_bilinear_form_shift_operator z'
def choice_admissibility (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = int_matrix_to_rat_bilinear_form_shift_operator z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def anti_commuting_with_J (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * int_matrix_to_rat_bilinear_form_shift_operator E + int_matrix_to_rat_bilinear_form_shift_operator E * x = 0
def commutator_in_span (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * rational_to_real_matrix x - rational_to_real_matrix x * J ∈ real_span_of_rat_set U
def in_every_lie_subalgebra_containing_J (J : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) : Prop :=
  ∀ 𝔪 : LieSubalgebra ℚ (Matrix ι ι ℚ), J ∈ real_span_of_rat_set (𝔪 : Set (Matrix ι ι ℚ)) → x ∈ 𝔪
def closed_under_commutators (U : Set (Matrix ι ι ℚ)) : Prop :=
  U ⊆ Submodule.span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, z = x * y - y * x}
structure good_sequence_properties (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (𝔥 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  sp : ∀ x ∈ 𝔥, anti_commuting_with_J E x
  mem : J ∈ real_span_of_rat_set (𝔥 : Set (Matrix ι ι ℚ))
  shift_deriv : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, in_every_lie_subalgebra_containing_J J (x * y - y * x)
def approx_mod_integer (N : ℤ) (x y : Matrix ι ι ℤ) : Prop := ∀ i j, N ∣ (x - y) i j
def commuting_intertwiner_property (J : Matrix ι ι ℝ) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ ψ : Matrix ι ι ℤ, J * rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator ψ) = rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator ψ) * J → approx_mod_integer N (u * ψ) (ψ * u)
def setwise_intertwiner_property (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, int_matrix_to_rat_bilinear_form_shift_operator x ∈ U → ∃ x' : Matrix ι ι ℤ, int_matrix_to_rat_bilinear_form_shift_operator x' ∈ U ∧ approx_mod_integer N (u * x) (x' * u)
structure LieSubalgebra_intertwiner_structure (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  residue_field_is_perfect : closed_under_commutators (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, in_every_lie_subalgebra_containing_J J x
  single_element : ∀ x y, in_every_lie_subalgebra_containing_J J x → in_every_lie_subalgebra_containing_J J y → x * y - y * x ∈ 𝔫

end bilinear_form_shift_operator
