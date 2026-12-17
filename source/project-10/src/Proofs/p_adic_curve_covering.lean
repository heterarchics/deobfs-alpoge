module
public import Proofs.conductor_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

section h_section_9

variable {p : ℕ} [Fact p.Prime]

def is_in_formal_neighborhood (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧ ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1

theorem nonsingular_point_complement (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ non_nonsingular_reduction_points W ↔ ¬ is_in_formal_neighborhood W x y := by
  refine ⟨fun hP => hP x y h rfl, fun hP x' y' h' q_exists => ?_⟩
  obtain ⟨rfl, rfl⟩ := Affine.Point.some.inj q_exists
  exact hP

theorem zero_in_set_valuation_height_bounds_5 (W : WeierstrassCurve ℤ_[p]) : 0 ∈ non_nonsingular_reduction_points W :=
  fun _ _ _ h => nomatch h

def is_reduction_mod_p_point (W : WeierstrassCurve ℤ_[p]) (x y : ℤ_[p]) : Prop :=
  W.toAffine.Equation x y ∧ (p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y

theorem zero_curve_origin_mod_p : is_reduction_mod_p_point (⟨0, 0, 0, p, 0⟩ : WeierstrassCurve ℤ_[p]) 0 0 :=
  ⟨by simp [Affine.equation_iff], dvd_zero _, dvd_zero _⟩

def pair_sum_divisibility_condition (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℤ_[p], is_reduction_mod_p_point W x₁ y₁ → is_reduction_mod_p_point W x₂ y₂ → x₁ ∈ A → x₂ ∈ A →
    ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ y₁ + y₂ + W.a₁ * x₁ + W.a₃ ∧
      ¬ (p : ℤ_[p]) ^ (k + 1) ∣
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂

def uniform_x_divisibility_condition (W : WeierstrassCurve ℤ_[p]) (B : Set ℤ_[p]) : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ_[p], is_reduction_mod_p_point W x y → x ∈ B →
    (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ 2 * y + W.a₁ * x + W.a₃

def bounded_cover_exists (W : WeierstrassCurve ℤ_[p]) (m : ℕ) : Prop :=
  ∃ S T : List (Set ℤ_[p]), (∀ A ∈ S, pair_sum_divisibility_condition W A) ∧ (∀ B ∈ T, uniform_x_divisibility_condition W B) ∧
    (∀ x y : ℤ_[p], is_reduction_mod_p_point W x y → (∃ A ∈ S, x ∈ A) ∨ ∃ B ∈ T, x ∈ B) ∧
    S.length + 2 * T.length ≤ m

def reduction_type_condition (W : WeierstrassCurve ℤ_[p]) : Prop :=
  IsUnit W.b₂ ∧ W.b₈ ∣ W.b₄ ∧ W.b₈ ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ ∧ W.b₈ ≠ 0

theorem example_curve_satisfies_condition : reduction_type_condition (⟨1, 0, 0, 0, p⟩ : WeierstrassCurve ℤ_[p]) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [reduction_type_condition, b₂, b₄, b₆, b₈, hp]

end h_section_9

def subgroup_index_bound_valuation_height_bounds_5 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (H : AddSubgroup G) (S T : List (Set G)),
    (∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, x - y ∈ H) → (∀ B ∈ T, ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H ∨ x + y ∈ H) →
    (∀ g : G, g ∈ H ∨ (∃ A ∈ S, g ∈ A) ∨ ∃ B ∈ T, g ∈ B) →
    1 ≤ H.index ∧ H.index ≤ 1 + S.length + 2 * T.length

def p_adic_divisibility_lemma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (y c : ℤ_[p]) (k : ℕ), (p : ℤ_[p]) ^ (k + 1) ∣ c →
    (p : ℤ_[p]) ^ (2 * k + 1) ∣ y * (y + c) → (p : ℤ_[p]) ^ (k + 1) ∣ y

def norm_preservation_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₀ y₀ x y : ℚ_[p]),
    (W.baseChange ℚ_[p]).toAffine.Equation x₀ y₀ → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    is_in_formal_neighborhood W x₀ y₀ → ‖x - x₀‖ < 1 → is_in_formal_neighborhood W x y

open Classical in
def coset_complement_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point),
    P ∉ non_nonsingular_reduction_points W → Q ∈ non_nonsingular_reduction_points W → P + Q ∉ non_nonsingular_reduction_points W

def implication_norm_to_coset : Prop := norm_preservation_property → coset_complement_property

def coset_complement_implies_tate_curve_closure : Prop := coset_complement_property → tate_curve_group_is_closed_valuation_height_bounds_5_2

def variable_change_invariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (x y X Y : ℚ_[p]), X = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * x + C.r →
    Y = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 3 * y + ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * C.s * x + C.t →
    (((C • W).baseChange ℚ_[p]).toAffine.Equation x y ↔
      (W.baseChange ℚ_[p]).toAffine.Equation X Y) ∧
    (is_in_formal_neighborhood (C • W) x y ↔ is_in_formal_neighborhood W X Y)

def variable_change_invariance_chain : Prop :=
  variable_change_x_scaling → norm_preservation_property → variable_change_invariance → invariant_under_variable_change_valuation_height_bounds_5_3

def conductor_one_when_nonsingular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), ¬ (p : ℤ_[p]) ∣ W.Δ → conductor_exponent_at_p W = 1

def reduction_to_special_form : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), kodaira_type_classification W κ →
    (∀ n, κ ≠ .kodaira_type_n n) → ∃ C : VariableChange ℤ_[p],
      divisibility_conditions (C • W) 1 1 1 1 1 ∧ kodaira_type_classification (C • W) κ

def unit_disk_membership_valuation_height_bounds_5_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]),
    divisibility_conditions W 1 1 1 1 1 → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    is_in_formal_neighborhood W x y → ‖x‖ < 1 ∧ ‖y‖ < 1

def impl_a_impl_b : Prop := unit_disk_membership_valuation_height_bounds_5_3 → points_in_tate_subgroup_via_norm_condition

def conductor_bound_from_conditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (m : ℕ),
    divisibility_conditions W 1 1 1 1 1 → bounded_cover_exists W m →
    1 ≤ conductor_exponent_at_p W ∧ conductor_exponent_at_p W ≤ m + 1

def chain_to_conductor_bound : Prop := subgroup_index_bound_valuation_height_bounds_5 → unit_disk_membership_valuation_height_bounds_5_3 → points_in_tate_subgroup_via_norm_condition → conductor_bound_from_conditions

def reduction_type_to_conductor_small : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), divisibility_conditions W 1 1 1 1 1 →
    (kodaira_type_classification W .ctor_kodaira_type → bounded_cover_exists W 0) ∧ (kodaira_type_classification W .kodaira_type_2 → bounded_cover_exists W 1) ∧
      (kodaira_type_classification W .ctor_variant → bounded_cover_exists W 2)

def reduction_type_to_conductor_small_rev : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (kodaira_type_classification W .kodaira_type_ctor → bounded_cover_exists W 2) ∧
      (kodaira_type_classification W .kodaira_type_intro → bounded_cover_exists W 1) ∧
      (kodaira_type_classification W .kodaira_type_variant → bounded_cover_exists W 0)

def implies_reduction_conductor_rev : Prop := p_adic_divisibility_lemma → reduction_type_to_conductor_small_rev

def specific_reduction_implies_conductor_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    kodaira_type_classification W (.kodaira_type_n_2 0) → bounded_cover_exists W 3

def implies_conductor_3_specific : Prop := p_adic_divisibility_lemma → specific_reduction_implies_conductor_3

def divisibility_on_points : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → type_n_condition W n →
    ∀ x y : ℤ_[p], is_reduction_mod_p_point W x y → (p : ℤ_[p]) ^ 2 ∣ y ∧
      ((p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ ((n + 3) / 2) ∣ x)

def implies_divisibility_on_points : Prop := p_adic_divisibility_lemma → divisibility_on_points

def set_inclusion_from_divisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → type_n_condition W n →
    pair_sum_divisibility_condition W {x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}

def divisibility_implies_set_inclusion : Prop := divisibility_on_points → set_inclusion_from_divisibility

def odd_reduction_implies_conductor_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Odd n →
    kodaira_type_classification W (.kodaira_type_n_2 n) → bounded_cover_exists W 3

def chain_to_odd_conductor_3 : Prop := divisibility_on_points → set_inclusion_from_divisibility → odd_reduction_implies_conductor_3

def even_reduction_implies_conductor_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Even n → 1 ≤ n →
    kodaira_type_classification W (.kodaira_type_n_2 n) → bounded_cover_exists W 3

def chain_to_even_conductor_3 : Prop := p_adic_divisibility_lemma → divisibility_on_points → set_inclusion_from_divisibility → even_reduction_implies_conductor_3

def minimal_model_reduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 → (p : ℤ_[p]) ∣ W.Δ →
    ¬ (p : ℤ_[p]) ∣ W.c₄ → ∃ C : VariableChange ℤ_[p],
      reduction_type_condition (C • W) ∧ Associated (C • W).b₈ W.Δ

def x_coord_norm_lt_one : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), reduction_type_condition W →
    (W.baseChange ℚ_[p]).toAffine.Equation x y → is_in_formal_neighborhood W x y → ‖x‖ < 1

def b8_valuation_odd_x_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), reduction_type_condition W →
    Odd W.b₈.valuation → (W.baseChange ℚ_[p]).toAffine.Equation x y → ‖W.b₈‖ < ‖x‖ ^ 2

def x_bound_from_odd_valuation : Prop := p_adic_divisibility_lemma → b8_valuation_odd_x_bound

open Classical in
def point_group_structure_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point), reduction_type_condition W →
    (‖P.xRep 0‖ = ‖Q.xRep 0‖ → P - Q ∈ non_nonsingular_reduction_points W ∨ P + Q ∈ non_nonsingular_reduction_points W) ∧
      (‖P.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → ‖Q.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → P - Q ∈ non_nonsingular_reduction_points W)

def point_structure_chain : Prop := local_height_addition_formula → x_coord_norm_lt_one → point_group_structure_property

def conductor_b8_valuation_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), reduction_type_condition W →
    1 ≤ conductor_exponent_at_p W ∧ conductor_exponent_at_p W ≤ W.b₈.valuation

def conductor_bound_chain_valuation_height_bounds_5_3 : Prop := subgroup_index_bound_valuation_height_bounds_5 → x_coord_norm_lt_one → b8_valuation_odd_x_bound → point_group_structure_property → conductor_b8_valuation_bound

def specific_curve_conductor_eq_5 : Prop := conductor_product (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

def conductor_5_chain : Prop := tate_curve_group_is_closed_valuation_height_bounds_5_2 → bounded_by_special_index → specific_curve_conductor_eq_5

end valuation_height_bounds_4
