import Mathlib

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def exp_decay_factor (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def alternating_bilinear_form_siegel_parabolic_covering (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def norm_sq_of_bounded_degree (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := alternating_bilinear_form_siegel_parabolic_covering E (J *ᵥ x) x
def evaluate_over_D (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def apply_group_element_at_index (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure hermitian_complex_structure (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  ad_L_anticommutes_with : Eᵀ = -E
  teichm_ller_lift : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, alternating_bilinear_form_siegel_parabolic_covering E (J *ᵥ x) y = alternating_bilinear_form_siegel_parabolic_covering E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < norm_sq_of_bounded_degree E J x

def structure_morphism_data (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E y p / 2) * f (p + y)
def cons_bit (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure smooth_decay_condition (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  matrix_eq_entrywise : ∀ q w, Differentiable ℂ fun t : ℂ =>
    structure_morphism_data E q f (cons_bit J t w) * exp ((Real.pi * ‖t‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2 : ℝ) : ℂ)

structure section_retraction_structure (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  to_mvpolynomial : hermitian_complex_structure E J
  jet_implies : smooth_decay_condition E J θ
  affine_transform : ∀ a : ι → ℤ, structure_morphism_data E (evaluate_over_D a) θ = θ ∨ structure_morphism_data E (evaluate_over_D a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def unit_factor_two (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def four_theta_identity_degree_g (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (structure_morphism_data E (unit_factor_two c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * structure_morphism_data E (unit_factor_two c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        structure_morphism_data E (unit_factor_two c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * structure_morphism_data E (unit_factor_two c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure structure_ambient_group_axioms (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (apply_group_element_at_index N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (apply_group_element_at_index N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (apply_group_element_at_index 2 a) ∈ k
  ne : ∃ a, θ (apply_group_element_at_index 2 a) ≠ 0

def all_four_evals_vanish (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (apply_group_element_at_index N a)) = κ * structure_morphism_data E (apply_group_element_at_index 2 e) θ (apply_group_element_at_index N (u *ᵥ a))) ∧
  ∀ a b, σ (exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N b) / 2)) = exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N (u *ᵥ a)) (apply_group_element_at_index N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = evaluate_over_D a}
def extremal_vector_structure (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, alternating_bilinear_form_siegel_parabolic_covering E y (evaluate_over_D a) = z

def map_int_to_rat (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def map_to_real_x (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def real_span_of_rat_set (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (map_to_real_x '' U)
structure projection_structure_step_filtration_projection (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  multidim_character_sum : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def valuation_divisibility_property_bounded_integer_matrix_constructions (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, projection_structure_step_filtration_projection U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (map_int_to_rat z) = map_int_to_rat z'
def choice_admissibility (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = map_int_to_rat z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def anti_commuting_with_J (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * map_int_to_rat E + map_int_to_rat E * x = 0
def commutator_in_span (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * map_to_real_x x - map_to_real_x x * J ∈ real_span_of_rat_set U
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
  ∀ ψ : Matrix ι ι ℤ, J * map_to_real_x (map_int_to_rat ψ) = map_to_real_x (map_int_to_rat ψ) * J → approx_mod_integer N (u * ψ) (ψ * u)
def setwise_intertwiner_property (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, map_int_to_rat x ∈ U → ∃ x' : Matrix ι ι ℤ, map_int_to_rat x' ∈ U ∧ approx_mod_integer N (u * x) (x' * u)
structure LieSubalgebra_intertwiner_structure (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  lift_uniqueness_mod_p : closed_under_commutators (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, in_every_lie_subalgebra_containing_J J x
  commutator_x : ∀ x y, in_every_lie_subalgebra_containing_J J x → in_every_lie_subalgebra_containing_J J y → x * y - y * x ∈ 𝔫

end bilinear_form_shift_operator
