module
public import Proofs.algebraic_independence_bounding_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.primcodable_structure.dual_extension_main_theorem
open diophantine_approximation_height_bounds NumberField MvPolynomial Module

def main_sieve_estimate : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), jacobian_nondegeneracy_algebraic_independence_bounding T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    jacobian_nondegeneracy_algebraic_independence_bounding (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def bounded_by_iterate_transcendence_lift_instances (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : galois_descent_data_galois_descent_heights σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_conditions g (ρ i)) → S.size_bound_class g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), trivial_square_zero_spec ρ x v → S.tale_point_data c (x ∘ .inl) → height_bound_condition_height_bound_generator_system g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        has_small_degree_annihilator (G g) (x ∘ .inl) ∨ ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G g) ∧ S'.tale_point_data c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def prop_as_pderiv_to_main_implication : Prop := main_sieve_estimate → main_implication_short
def graph_property_transfer_growth_bounds_diophantine : Prop := ∀ G G', level_relation 1 G G' → iterative_reduction_property G → elimination_bound_property G → bounded_by_iterate_transcendence_lift_instances G'
def relation_one_preserves_parametrized_height_bounds_3_3 : Prop := ∀ G G', level_relation 1 G G' → bounded_by_iterate_transcendence_lift_instances G → direct_vanishing_property G'

theorem main_combination_theorem_height_reduction_main_theorem (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) (level : graph_property_transfer_growth_bounds_diophantine) (final : relation_one_preserves_parametrized_height_bounds_3_3) : double_lift_direct_vanishing :=
  fun G _ h next step => final _ _ ((f_is_additive G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end bounded_height_framework_2.V.primcodable_structure.dual_extension_main_theorem
