import Proofs.valuation_ring_integral_closure

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

def subalgebra_admissibility {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (A : Subalgebra k k⸨X⸩) : Prop :=
  A ≤ j.range ∧ ∀ f, ∃ c ∈ A, c ≠ 0 ∧ c * j f ∈ A

def power_condition : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → ∃ c : ℤ, ∀ m : ℕ, |(finrank k (integral_submodule_height_bound_conjectures_3 k φ m) : ℤ) - m * finrank k⟮φ⟯ K| ≤ c

def dimension_formula_conjecture : Prop := ∀ (k : Type) [Field k] (g d : ℕ) (A : Subalgebra k k⸨X⸩) (I : Ideal A) (W : Submodule k A),
  order_gap_property g A → I ≠ ⊥ → (∀ f, f ∈ W ↔ f ∈ I ∧ -(d : ℤ) ≤ f.1.order) → finrank k (A ⧸ I) + 3 * g ≤ d →
    finrank k W + g + finrank k (A ⧸ I) = d + 1

def herbrand_dimension_formula : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩)
  (A : Subalgebra k k⸨X⸩), order_gap_property g A → IsIntegrallyClosed A → subalgebra_admissibility j A →
    transcendental_growth_condition k K g ∧ (∃ t, (j t).order = 1) ∧ valuation_adjoin_subalgebra j = A

def number_field_construction : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g → smooth_subalgebra_with_pole_count g A →
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (j : K →ₐ[F] F⸨X⸩), transcendental_growth_condition F K g ∧ (∃ t, (j t).order = 1) ∧
    valuation_adjoin_subalgebra j = A ∧ ∀ w : FinitePlace F, height_bounds_product_formula g A w.1 → local_growth_realization K g w.1

def base_implies_global_bound : Prop := frame_element_transcendence → power_condition

def main_implies_dimension_formula : Prop := pair_with_step_bound → dimension_formula_conjecture

def full_chain_implies_construction : Prop := pair_with_step_bound → frame_element_transcendence → main_hypotheses_bundle_main_approximation_theorem → power_condition → dimension_formula_conjecture → herbrand_dimension_formula

structure valuation_subring_axioms : Prop where
  slope : base_implies_global_bound
  dimension_formula_conjecture_2 : main_implies_dimension_formula
  degree_plus_one_le_val_plus_bound : full_chain_implies_construction

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (c : pair_with_step_bound) (l : frame_element_transcendence) (p : main_hypotheses_bundle_main_approximation_theorem) :
    herbrand_dimension_formula := by
  have slope := s.slope l
  have dimension_formula_conjecture_2 := s.dimension_formula_conjecture_2 c
  have degree_plus_one_le_val_plus_bound := s.degree_plus_one_le_val_plus_bound c l p slope dimension_formula_conjecture_2
  exact degree_plus_one_le_val_plus_bound

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
