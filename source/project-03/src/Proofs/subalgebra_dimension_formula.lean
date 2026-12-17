import Proofs.valuation_ring_integral_closure

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.jacobian_chart_compatibility_lifting
open subalgebra_extension_existence (subalgebra_order_gap_count)

def subalgebra_admissibility {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (A : Subalgebra k k⸨X⸩) : Prop :=
  A ≤ j.range ∧ ∀ f, ∃ c ∈ A, c ≠ 0 ∧ c * j f ∈ A

def weighted_potential_structure : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → ∃ c : ℤ, ∀ m : ℕ, |(finrank k (integral_pair_set k φ m) : ℤ) - m * finrank k⟮φ⟯ K| ≤ c

def dimension_formula_conjecture : Prop := ∀ (k : Type) [Field k] (g d : ℕ) (A : Subalgebra k k⸨X⸩) (I : Ideal A) (W : Submodule k A),
  subalgebra_order_gap_count g A → I ≠ ⊥ → (∀ f, f ∈ W ↔ f ∈ I ∧ -(d : ℤ) ≤ f.1.order) → finrank k (A ⧸ I) + 3 * g ≤ d →
    finrank k W + g + finrank k (A ⧸ I) = d + 1

def herbrand_dimension_formula : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩)
  (A : Subalgebra k k⸨X⸩), subalgebra_order_gap_count g A → IsIntegrallyClosed A → subalgebra_admissibility j A →
    transcendental_growth_condition k K g ∧ (∃ t, (j t).order = 1) ∧ valuation_adjoin_subalgebra j = A

def number_field_construction : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g → smooth_subalgebra_with_pole_count g A →
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (j : K →ₐ[F] F⸨X⸩), transcendental_growth_condition F K g ∧ (∃ t, (j t).order = 1) ∧
    valuation_adjoin_subalgebra j = A ∧ ∀ w : FinitePlace F, height_bounds_product_formula g A w.1 → local_growth_realization K g w.1

def slope_implies_bounded_growth : Prop := integral_span → weighted_potential_structure

def main_implies_dimension_formula : Prop := pair_with_step_bound → dimension_formula_conjecture

def full_chain_implies_construction : Prop := pair_with_step_bound → integral_span → is_valuation_ring → weighted_potential_structure → dimension_formula_conjecture → herbrand_dimension_formula

structure main_theorem_structure_entropy_axioms_and_sumset_bounds : Prop where
  slope : slope_implies_bounded_growth
  dimension_formula_conjecture_2 : main_implies_dimension_formula
  degree_plus_one_le_val_plus_bound : full_chain_implies_construction

theorem main_theorem_structure_entropy_axioms_and_sumset_bounds.top (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) (c : pair_with_step_bound) (l : integral_span) (p : is_valuation_ring) :
    herbrand_dimension_formula := by
  have slope := s.slope l
  have dimension_formula_conjecture_2 := s.dimension_formula_conjecture_2 c
  have degree_plus_one_le_val_plus_bound := s.degree_plus_one_le_val_plus_bound c l p slope dimension_formula_conjecture_2
  exact degree_plus_one_le_val_plus_bound

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
