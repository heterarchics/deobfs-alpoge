module
public import Proofs.fiber_graph_weight_data

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

def valuation_subring_structure.step_5a17_reduction (g : ℕ) (hg : 2 ≤ g) : valuation_subring_structure g := ⟨4, by simp only [Finset.mem_Icc]; omega⟩

abbrev graph_data_with_weight_condition.pivot_as_sum_inl (s : graph_data_with_weight_condition) (c : Fin (fiber_dim_formula s.σ.g 4)) : extended_fiber_index s.σ.g :=
  .inl ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, c⟩

structure cell_data (s : graph_data_with_weight_condition) (φ : Type) extends covering_data_linear_recurrence_and_polynomial_bounds s φ where
  pivot : Fin (fiber_dim_formula s.σ.g 4)
  line : φ → Fin (fiber_dim_formula s.σ.g 4) → s.extended_vertex_type
  weighted_cone_sum_is_cone_element : ∀ f l, line f l ∈ lines f
  poly_implies_tower_bound : φ → Fin (fiber_dim_formula s.σ.g 4) → extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types
  bump_function : φ → Fin (fiber_dim_formula s.σ.g 4) → Fin (fiber_dim_formula s.σ.g 4) → extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types
  bump_fn_eq_coeff_plus_pivot : ∀ f l c i, (bump_function f l c i : ℕ) = poly_implies_tower_bound f l i + if i = s.pivot_as_sum_inl c then 1 else 0
  index : φ → Fin (fiber_dim_formula s.σ.g 4) → ℕ

structure cell_solution_data (s : graph_data_with_weight_condition) (φ : Type) (R : Type) [CommRing R] where
  base : coefficient_data s R
  classes : table_data s φ R
  θ : φ → Fin (fiber_dim_formula s.σ.g 4) → R
  M : φ → Fin (fiber_dim_formula s.σ.g 4) → R

namespace cell_solution_data

variable {s : graph_data_with_weight_condition} {φ R S : Type} [CommRing R] [CommRing S] (t : cell_solution_data s φ R)

def pair_data_map (f : R →+* S) : cell_solution_data s φ S where
  base := t.base.pair_data_map f
  classes := t.classes.pair_data_map f
  θ c i := f (t.θ c i)
  M c i := f (t.M c i)

structure validity_conditions_ring_homomorphism_compatibility (c : cell_data s φ) : Prop where
  base : t.base.validity_conditions_ring_homomorphism_compatibility
  classes : t.classes.validity_conditions_ring_homomorphism_compatibility c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base
  scale_inr_true_eq_one : ∀ f, t.classes.scale f (.inr true) = 1
  theta_scale_eq : ∀ f a, t.θ f a * t.classes.scale f (s.pivot_as_sum_inl a) = t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f)
  fiber_index_bound : ∀ f (i : fiber_index_type s.σ.g), 6 ≤ i.1.1 → i.1.1 ≤ 9 →
    t.classes.scale f (.inl i) = t.base.computable_inv_computable_function_closure_2 ^ (c.A * c.ε f)
  dual : ∀ f a, ∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.bump_function f l a)).coeff (c.index f l) =
    if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.pivot_as_sum_inl a) else 0

def curry_at_pair (c : cell_data s φ) (f : φ) : Set R :=
  t.classes.curry_at_pair c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base f ∪ Set.range (t.θ f) ∪ Set.range (t.M f)

def summand_weight (c : cell_data s φ) (f : φ) : R := t.base.h_coefficient_2 * t.base.computable_inv_computable_function_closure_2 ^ c.ε f

end cell_solution_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
