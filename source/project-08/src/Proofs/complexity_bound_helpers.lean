module
public import Proofs.quadratic_field_height_bounds_4
public import Proofs.discriminant_height_bound_2

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField Module Real diophantine_approximation_height_bounds Height
open valuation_height_bounds_4.mordell_heights_and_laurent_derivatives valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.collinear_cospherical_decomposition valuation_height_bounds_4.matrix_filtration_data bounded_height_framework.V.algebraic_independence_bounding

def offset_bound_quadratic_field_height_bounds (B : ℕ) : ℕ := B + 10200

def scaled_quadratic_bound_quadratic_field_height_bounds (B : ℕ) : ℕ := 136 * (2 * offset_bound_quadratic_field_height_bounds B ^ 2 + 10)

def composite_complexity_bound (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  bound_expression_mrc (offset_bound_quadratic_field_height_bounds B ^ 2) (R (offset_bound_quadratic_field_height_bounds B ^ 2) (scaled_quadratic_bound_quadratic_field_height_bounds B))
      (C (offset_bound_quadratic_field_height_bounds B ^ 2) (scaled_quadratic_bound_quadratic_field_height_bounds B) + 10) +
    2 * (2 * offset_bound_quadratic_field_height_bounds B) *
      (B + explicit_bound_formula_quadratic_field_height_bounds (2 * offset_bound_quadratic_field_height_bounds B) (U (4 * (4 * (2 * offset_bound_quadratic_field_height_bounds B) + 1) ^ 3))) + 1

def auxiliary_complexity_bound (R C : ℕ → ℕ → ℕ) (U : ℕ → ℕ) (B : ℕ) : ℕ :=
  B + 2 + composite_complexity_bound R C U (B + 2) + 1

def quadratic_in_m_t (M t : ℕ) : ℕ := (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2)

def composed_bound_via_G (G : ℕ → ℕ) : ℕ :=
  auxiliary_complexity_bound (fun M t => G (quadratic_in_m_t M t) + M) (fun M t => G (quadratic_in_m_t M t) + 1)
    (fun c => G (c + 2)) (G 7)

def difference_map_on_sum_type {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) :
    (Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M) → K :=
  Sum.elim (Sum.elim e e') (Sum.elim (fun p => e p.1 - e p.2) fun p => e' p.1 - e' p.2)

def shifted_vector_map {K : Type} [Field K] {M : ℕ} (e : Fin M → K) (x : K) : Unit ⊕ Fin M → K :=
  Sum.elim (fun _ => x) fun a => x - e a

def existence_of_good_point_quadratic_field_height_bounds : Prop :=
  ∀ (G : ℕ → ℕ) (g M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K),
    degree_constrained_height_bound G → 2 * M ^ 2 + 3 * M + 2 ≤ g → finrank ℚ K ≤ g → (G g + M : ℕ) < T.encard →
      ∃ x ∈ T, (∀ a, x ≠ e a) ∧ height_bound_condition_implicit_height_bound_framework (difference_map_on_sum_type e e') (shifted_vector_map e x) (fun _ _ => 1)
        (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (difference_map_on_sum_type e e' j) +
          ∑ l, logHeight₁ (shifted_vector_map e x l)) + (log |(discr K : ℝ)| / (g + 1) + G g))

def height_lower_bound_statement : Prop :=
  ∀ (M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (x : K) (E : ℝ), 0 < M →
    distinct_nonzero_tuple e → distinct_nonzero_tuple e' → (∀ a, x ≠ e a) →
      height_bound_condition_implicit_height_bound_framework (difference_map_on_sum_type e e') (shifted_vector_map e x) (fun _ _ => 1) E →
        finrank ℚ K * defect_at_b e e' x ≤ E

def growth_condition_point_existence : Prop :=
  ∀ (G : ℕ → ℕ) (M t : ℕ), 0 < M → degree_constrained_height_bound G →
    element_separation_bound M 2 t (G (quadratic_in_m_t M t) + M) (G (quadratic_in_m_t M t) + 1)

def main_hypothesis_conjunction_quadratic_field_height_bounds_3 : Prop := existence_of_good_point_quadratic_field_height_bounds → height_lower_bound_statement → growth_condition_point_existence

def main_theorem_implication_chain_quadratic_field_height_bounds : Prop :=
  existence_of_special_pair → quadratic_extension_genus_formula → ∀ G : ℕ → ℕ, zero_set_cardinality_bound_heights_valuations_kahler G → squarefree_degree6_root_bound (G 7)

end valuation_height_bounds_4.quadratic_field_height_bounds
