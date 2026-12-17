import Proofs.canonical_height_abelian_scheme
set_option autoImplicit false

namespace theta_abelian_variety_heights.Poly
open Module bounded_height_framework_2.gaussian_theta_transformations

def holds_free_lattice_evaluation (T : ∀ {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {m : ℕ}, cover_data_theta_abelian_variety_heights A m → ℕ → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (m : ℕ) (c : cover_data_theta_abelian_variety_heights A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def poly_bound_single_element_poly_main_theorems_and_height_properties_2 : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, is_denominator {P} → equiv_structure A (B * c.callahan_height P)

def poly_bound_threshold_element_poly_main_theorems_and_height_properties_2 : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, is_denominator {P | c.callahan_height P ≤ t} → equiv_structure A (B * t)

def exp_dominance_condition : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.callahan_height P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (ratio_in_submodule A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.callahan_height P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def poly_bound_linear_independence_poly_main_theorems_and_height_properties_2 : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → ratio_in_submodule A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.algebraic_elements_are_base P ∧ (A.dim ≠ 0 → is_denominator (Set.range P) → equiv_structure A ((B * r) ^ r * c.algebraic_elements_are_base P))

end theta_abelian_variety_heights.Poly
