import Proofs.vieta_pointing_properties

set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.galois_height_and_weighted_combinations
open Filter Set MvPolynomial analytic_box_measure_dynamics.A Matrix
section feasible_set_def
variable {ι κ M : Type}
abbrev galois_setting (κ ι : Type) (e c : ℕ) := (Fin e → κ) × (Fin c → Option ι)
def product_powers {e c : ℕ} (s : κ → ℂ) (y : ι → ℂ) (w : galois_setting κ ι e c) : ℂ := (∏ i, s (w.1 i)) * ∏ i, (w.2 i).elim 1 y
def bounded_finite_sum [Fintype M] (a : M → ℤ) (m : M → ℂ) : ℂ := ∑ w, a w * m w
def edge_length [Fintype M] (a : M → ℤ) : ℕ := ∑ w, (a w).natAbs
def vanishing_ideal_cone_geometry (p : Ideal (place_type_measure_minkowski_constructions ι)) : Prop := (range fun τ => map_ideal_by_equiv τ p).Finite
def real_span_condition (s : κ → place_type_measure_minkowski_constructions ι) : Prop := ∀ τ, iterated_power_tower_bounded_height_finiteness τ s = s
def orbit_action (S : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ τ : is_good_transform, τ ∘ y ∈ S}
def structure_involution_properties (A : mass_structure) : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (τ : is_good_transform), (∀ k, IsAlgebraic ℚ (x k)) → A.h (τ ∘ x) = A.h x
def poly_degree_bound_structure [Fintype M] {X : Type} (S : Set X) (m : X → M → ℂ) (T : ℕ) (a b : M → ℤ) (q : ℕ) : Prop := 0 < q ∧ T * edge_length b ≤ q ∧ ∀ x ∈ S, q * bounded_finite_sum a (m x) = bounded_finite_sum b (m x)
end feasible_set_def

def subgroup_order_bound : Prop := ∀ (A : admissible_data_complex_height_admissible_measure) (M : Type) [Fintype M] (m : M → ℂ) (a b : M → ℤ), bounded_finite_sum a m ≠ 0 → (∀ T q, poly_degree_bound_structure univ (fun _ : Unit => m) T a b q → Real.log T ≤ A.h m) ∧
  ∀ z : ℂ, z * bounded_finite_sum a m = bounded_finite_sum b m → A.h ![1, z] ≤ A.h m + (edge_length a + edge_length b)
def height_bound_period : Prop := ∀ (A : admissible_data_complex_height_admissible_measure) (ι κ : Type) [Fintype ι] [Fintype κ] e c (s : κ → ℂ) (y : ι → ℂ), s ≠ 0 → (product_powers s y : galois_setting κ ι e c → ℂ) ≠ 0 ∧
  A.h (product_powers s y : galois_setting κ ι e c → ℂ) = e * A.h s + c * A.h (ev (regular_add_scalar ι) y)

def unique_fixed_point_nearby : Prop := (∀ a : ℂ, (∀ τ : is_good_transform, τ a = a) → a ∈ range ((↑) : ℚ → ℂ)) ∧ ∀ a : ℂ, (range fun τ : is_good_transform => τ a).Finite ↔ IsAlgebraic ℚ a
def main_invariance_theorem : Prop := ∃ A, structure_involution_properties A
def hypothesis_b_height_bound_dynamical_systems : Prop := ∀ (ι : Type) [Fintype ι] (y : ι → ℂ), ∃ p : Ideal (place_type_measure_minkowski_constructions ι), p.IsPrime ∧ vanishing_ideal_cone_geometry p ∧ ∃ᶠ x in gen p, x ∈ orbit_action {y}
def homomorphism_height_bound : Prop := ∀ (M : Type) [Fintype M] (W : Submodule ℂ (M → ℂ)), (∀ τ : is_good_transform, ∀ w ∈ W, τ ∘ w ∈ W) → W ≤ .span ℂ {w ∈ W | ∃ a : M → ℤ, w = fun k => (a k : ℂ)}
def linear_form_shift {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs
def bounded_degree_polynomial_factorization_bound : Prop := ∀ n (P : MvPolynomial (Fin n) ℤ) (δ T : ℕ), P ≠ 0 → 0 < T → (∀ i, P.degreeOf i ≤ δ) → ∃ (a w : MvPolynomial (Fin n) ℤ) (q : ℕ), 0 < q ∧ T * linear_form_shift w ≤ q ∧
  linear_form_shift w ≤ (T * (2 * δ + 1) ^ n + 2) ^ 2 ^ n ∧ (∀ i, a.degreeOf i ≤ 2 * δ ∧ w.degreeOf i ≤ 2 * δ) ∧ P ∣ q • a - w ∧ (P ∣ a → w ≠ 0)
def polynomial_root_height_log_bound : Prop := ∀ (A : admissible_data_complex_height_admissible_measure) (w : Polynomial ℂ) (L : ℝ), w ≠ 0 → (∀ i, IsIntegral ℤ (w.coeff i)) → (∀ τ : is_good_transform, ∑ i ∈ w.support, ‖τ (w.coeff i)‖ ≤ L) →
  (w.roots.map fun z => A.h ![1, z]).sum ≤ Real.log L
def cofinite_evaluation_bound_or_integer_witness : Prop := ∀ r, ∃ c : ℝ, ∀ (ι : Type) [Fintype ι] (p : Ideal (place_type_measure_minkowski_constructions ι)) (s : Fin (r + 1) → Fin 2 → place_type_measure_minkowski_constructions ι) A (Λ : ℕ), tree_node_tree_pullback_submodule p r → structure_involution_properties A → vanishing_ideal_cone_geometry p → (∀ i, real_span_condition (s i) ∧ s i 1 ∉ p) →
  (growth_param_conditions p fun k : Fin (r + 1) → Fin 2 => ∏ i, s i (k i)) → (∃ᶠ y in gen p, ∑ i, A.h (ev (s i) y) ≤ c * (Λ + 1)) ∨
    ∃ (e : ℕ) (a b : galois_setting (Fin (r + 1) → Fin 2) ι e 0 → ℤ) (q : ℕ), let m := fun y => product_powers (fun k => ∏ i, ev (s i) y (k i)) y
      poly_degree_bound_structure (zero_set_of_ideal p) m (3 ^ (Λ * (e + 1))) a b q ∧ ∃ y ∈ zero_set_of_ideal p, bounded_finite_sum a (m y) ≠ 0
def sub_ideal_integer_coefficient_relation : Prop := inductive_property_on_zero_sets fun ι _ p _ => ∀ (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι) (u v : ℕ), vanishing_ideal_cone_geometry p → real_span_condition s → Sub (card_product_bound_T p (regular_add_scalar ι) ^ v) (card_product_bound_T p s ^ u) → ∃ c, ∀ j i, ∃ a b : galois_setting κ ι (u * j) c → ℤ,
  (∀ y ∈ zero_set_of_ideal p, y i ^ (v * j) * bounded_finite_sum a (product_powers (ev s y) y) = bounded_finite_sum b (product_powers (ev s y) y)) ∧ ∃ y ∈ zero_set_of_ideal p, bounded_finite_sum a (product_powers (ev s y) y) ≠ 0

end arithmetical_definability.galois_height_and_weighted_combinations
