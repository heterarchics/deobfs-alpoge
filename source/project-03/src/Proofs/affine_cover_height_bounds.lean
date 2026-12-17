import Proofs.divisor_class_pigeonhole

namespace matrix_quadratic_forms

open galois_stabilizer_spec AlgebraicGeometry CategoryTheory NumberField Height

structure affine_cover_data_matrix_quadratic_forms {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  chosen_section_at_j_is_one : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → ev P (domain j) (ratio j k) = ev P (domain j) (ratio j i) * ev P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : spec e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      ev P.left (domain j) s = p.eval₂ e fun i => ev P.left (domain j) (ratio j i)

def affine_cover_data_matrix_quadratic_forms.lifts_to {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : affine_cover_data_matrix_quadratic_forms X ι) {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * ev P (c.domain j) (c.ratio j i)

def bounded_height_and_integer_relation (H : ℕ) (R : List (List ℤ)) {K : Type} [Field K] [NumberField K] (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

def parametrized_solution_set_condition (H : ℕ) {K : intermediate_field_Q_galois_stabilizer_arithmetic} (p : K → Prop) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.lifts_to (0 : main_structure_unitary_approximation_setup A).additive_spec_hom_left_component (fun i => o i) ∧ (∀ i, p (o i)) ∧ (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic, (∃ P : main_structure_unitary_approximation_setup A, c.lifts_to P.additive_spec_hom_left_component y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : algebraic_closure_Q_galois_stabilizer_arithmetic) * ∏ j, y (μ j) = 0

def computable_height_bound_property_matrix_quadratic_forms (β : ℕ → ℕ) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K), Module.finrank ℚ K ≤ β n → dim A ≤ β n →
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → (∀ (w : rule_entry K) (E : padic_data w), n < E.p → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds A w) →
      parametrized_solution_set_condition (H n) (bounded_height_and_integer_relation (H n) (R n)) A

def solution_set_equivalence_implies_morphism : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (A B : proper_integral_group_object_galois_stabilizer_arithmetic K) (ι : Type) (c : affine_cover_data_matrix_quadratic_forms A.X ι) (c' : affine_cover_data_matrix_quadratic_forms B.X ι) (o : ι → algebraic_closure_Q_galois_stabilizer_arithmetic),
  (∀ y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic, (∃ P : main_structure_unitary_approximation_setup A, c.lifts_to P.additive_spec_hom_left_component y) ↔ ∃ Q : main_structure_unitary_approximation_setup B, c'.lifts_to Q.additive_spec_hom_left_component y) →
    c.lifts_to (0 : main_structure_unitary_approximation_setup A).additive_spec_hom_left_component o → c'.lifts_to (0 : main_structure_unitary_approximation_setup B).additive_spec_hom_left_component o → isomorphic_divisor_classes A B

def conjunction_of_three_conditions_matrix_quadratic_forms : Prop :=
  (elimination_height_bounds.height_bound_system → ∀ b, computable_height_bound_property_matrix_quadratic_forms fun _ => b) ∧ (elimination_height_bounds.exists_computable_pair_relation_with_computability → computable_height_bound_property_matrix_quadratic_forms id) ∧ solution_set_equivalence_implies_morphism

end matrix_quadratic_forms
