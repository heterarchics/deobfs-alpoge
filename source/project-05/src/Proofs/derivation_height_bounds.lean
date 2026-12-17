module
public import Proofs.projective_aeval_jacobian
public import Proofs.derivation_basis_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Module MvPolynomial

section Defs
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g : ℕ}

def determinant_height_bound (w : Derivation E K K → Fin g → K) (D : Derivation E K K) : Prop :=
  ∀ u, ∃ s, (fun a => D (w u a)) = w s

def derivation_image_spanned_by_finite_data (w : Derivation E K K → Fin g → K) (p : Derivation E K K → Prop) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin g → E), ∀ t : Fin g → K,
    (∃ D, p D ∧ w D = t) ↔ t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a))

def specialization_preserves_nonvanishing_and_ideals {k : Type} [Field k] [Algebra k E] (F : IntermediateField k E) {n : Type} (ξ : n → K) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q ≠ 0 → ∃ x : n → E, (∀ l, x l ∈ F) ∧ eval x q ≠ 0 ∧
    ∀ q' : MvPolynomial n E, aeval ξ q' = 0 → eval x q' = 0
end Defs

def auxiliary_height_bound_no_degree_split_transfer : Prop :=
  ∀ G G' : ℕ → ℕ, bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G' → bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.entropy_admissibility →
    bounded_height_framework.V.algebraic_independence_bounding.Field.jacobian_determinant_nonvanishing → bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G) →
    height_upper_bound_statement G' (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G')

def tensor_product_transcendence_degree : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.pointed_stalk_hom K), ω.base_point_condition o ξ → P.compatibility_condition_extension_data_boundedness ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    derivation_image_spanned_by_finite_data (fun (D : Derivation E K K) a => ω.gen_element_of_index_schanuel_main_existence a o ξ D) (fun _ => True) →
    ∀ p q s : G.pointed_stalk_hom E, P.structure_equivalence_under_substitution E p → P.structure_equivalence_under_substitution E q → P.structure_equivalence_under_substitution E s → P.structure_equivalence_under_substitution E (p - q + s)

def nondegeneracy_and_valuation_extension : Prop := tensor_product_transcendence_degree → ∀ A B, height_upper_bound_statement A B → height_bound_with_group_statement A B

def uniform_height_bound_from_group_relation : Prop := ∀ A B, height_bound_with_group_statement A B → uniform_height_bound_existence_derivation_height_main

def valuation_derivation_transcendence : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (E K : Type) [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.base_point_condition o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ (s : K) (μ : Fin ω.g → E), (∀ v : Derivation E K K, v s = ∑ a, μ a • ω.gen_element_of_index_schanuel_main_existence a o ξ v) →
    ∀ v : Derivation E K K, v s = 0

def derivation_kernel_is_intermediate_field : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
  ∀ ω : gluing_data_structure_derivation_height_main ρ, ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.base_point_condition o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    let w := fun (D : Derivation E K K) a => ω.gen_element_of_index_schanuel_main_existence a o ξ D
    derivation_image_spanned_by_finite_data w (determinant_height_bound w) ∧ ∃ C : IntermediateField E K,
      (∀ D, determinant_height_bound w D ↔ ∀ f ∈ C, D f = 0) ∧ ∀ f, (∀ D, determinant_height_bound w D → D f = 0) → f ∈ C

def derivation_coefficient_map : Prop := valuation_derivation_transcendence → derivation_kernel_is_intermediate_field

def derivation_decomposition : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (_ : ω.group_structure_data), ω.ring_like_structure_on_relation →
  ∀ (E C K : Type) [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.base_point_condition o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E), (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ v = 0) →
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.base_point_condition o' y ∧
      ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' y D') = n • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ D

def no_nontrivial_intermediate_field : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
  ∀ ω : gluing_data_structure_derivation_height_main ρ, (∀ b, ω.Λ b = ∅) →
  ∀ (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] (o : Fin (r + 1)) (y : Fin (r + 1) → C), ω.base_point_condition o y →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E),
    let w := fun (D : Derivation E C C) i => ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o y D
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, determinant_height_bound w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ¬ specialization_preserves_nonvanishing_and_ideals F y

def jacobian_criterion_and_field_adjoin_construction : Prop := diophantine_approximation_height_bounds.algebraic_independent_lower_bound → no_nontrivial_intermediate_field

def derivation_surjectivity_over_alg_closure : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (_ : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation → (∀ b, ω.Λ b = ∅) →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.base_point_condition o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ F : IntermediateField k E, FiniteDimensional k F → specialization_preserves_nonvanishing_and_ideals F ξ →
    derivation_image_spanned_by_finite_data (fun (D : Derivation E K K) a => ω.gen_element_of_index_schanuel_main_existence a o ξ D) fun _ => True

def main_implications_chain : Prop := derivation_kernel_is_intermediate_field → derivation_decomposition → no_nontrivial_intermediate_field → derivation_surjectivity_over_alg_closure

def derivation_to_final_implication : Prop := derivation_surjectivity_over_alg_closure → tensor_product_transcendence_degree → all_values_empty_derivation_height_main

end valuation_height_bounds_4.derivation_height_main
