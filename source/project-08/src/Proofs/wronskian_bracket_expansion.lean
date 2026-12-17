module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def witt_polynomial_data.basis_eval_none_gives_one (𝓑 : witt_polynomial_data k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.D (𝓑.ω l)

def witt_polynomial_data.basis_scaled_eval (𝓑 : witt_polynomial_data k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)

def triple_product_heights_valuations_kahler {ι : Type} (v : ι → K) (i : ι × ι × ι) : K := v i.1 * v i.2.1 * v i.2.2

def witt_polynomial_data.bracket_of_sections (𝓑 : witt_polynomial_data k K) (a b : 𝓑.witt_polynomial_data_index_type) : K := 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)
end Defs

section section_ctx_4
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def witt_polynomial_data.representable_with_height_bound (𝓑 : witt_polynomial_data F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i

def witt_polynomial_data.representable_with_inverse_eval (𝓑 : witt_polynomial_data F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i
end section_ctx_4

def transcendental_extension_degree : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  kaehler_differential_condition_heights_valuations_kahler k t s → ∃ c : Fin (m + 1) → Option (Fin (m + 1)) → k[X],
    s = ∑ l, ∑ i, aeval t (c l i) * ω l * i.elim 1 fun l' => D (ω l')

def wronskian_expansion_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s s' : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  kaehler_differential_condition_heights_valuations_kahler k t s → kaehler_differential_condition_heights_valuations_kahler k t s' →
    ∃ c : Fin (m + 1) → Option (Fin (m + 1)) × Option (Fin (m + 1)) × Option (Fin (m + 1)) → k[X],
      s * D s' - s' * D s = ∑ l, ∑ i, aeval t (c l i) * ω l *
        triple_product_heights_valuations_kahler (fun j : Option (Fin (m + 1)) => j.elim 1 fun l' => D (ω l')) i

def diophantine_approximation_property_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), basis_structure 𝓑 P y g H → ∀ a b,
    (∃ n H', 𝓑.representable_with_height_bound n H' 𝓑.basis_eval_none_gives_one (𝓑.s a)) ∧
    (∃ n H', 𝓑.representable_with_inverse_eval n H' 𝓑.basis_scaled_eval (𝓑.t ^ 2 * 𝓑.s a)) ∧
    (∃ n H', 𝓑.representable_with_height_bound n H' (triple_product_heights_valuations_kahler 𝓑.basis_eval_none_gives_one) (𝓑.bracket_of_sections a b)) ∧
    ∃ n H', 𝓑.representable_with_inverse_eval n H' (triple_product_heights_valuations_kahler 𝓑.basis_scaled_eval) (𝓑.t ^ 6 * 𝓑.bracket_of_sections a b)

def linear_system_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (p q : ℕ) (A : Matrix (Fin p) (Fin q) F)
  (b : Fin p → F) (H : ℝ), 0 ≤ H → (∀ i j, ht (A i j) ≤ H) → (∀ i, ht (b i) ≤ H) → (∃ x, A.mulVec x = b) →
    ∃ x, A.mulVec x = b ∧ ∀ j, ht (x j) ≤ (p + q + 2) ^ (p + q + 2) * (1 + H)

def auxiliary_polynomial_existence_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), basis_structure 𝓑 P y g H →
    ∃ q q' : F[X], q ≠ 0 ∧ q' ≠ 0 ∧ q.natDegree ≤ G g ∧ q'.natDegree ≤ G g ∧
      (∀ j, ht (q.coeff j) ≤ G g * (1 + H) ∧ ht (q'.coeff j) ≤ G g * (1 + H)) ∧
      (∀ i, 𝓑.representable_with_height_bound (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.basis_eval_none_gives_one i) ∧
        𝓑.representable_with_inverse_eval (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * 𝓑.basis_scaled_eval i)) ∧
      ∀ a, 𝓑.representable_with_height_bound (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.s a) ∧
        𝓑.representable_with_inverse_eval (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * (𝓑.t ^ 2 * 𝓑.s a))

def bounded_height_approximation (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), basis_structure 𝓑 P y g H → ∀ a b,
    𝓑.representable_with_height_bound (G g) (G g * (1 + H)) 𝓑.basis_eval_none_gives_one (𝓑.s a) ∧
    𝓑.representable_with_inverse_eval (G g) (G g * (1 + H)) 𝓑.basis_scaled_eval (𝓑.t ^ 2 * 𝓑.s a) ∧
    𝓑.representable_with_height_bound (G g) (G g * (1 + H)) (triple_product_heights_valuations_kahler 𝓑.basis_eval_none_gives_one) (𝓑.bracket_of_sections a b) ∧
    𝓑.representable_with_inverse_eval (G g) (G g * (1 + H)) (triple_product_heights_valuations_kahler 𝓑.basis_scaled_eval) (𝓑.t ^ 6 * 𝓑.bracket_of_sections a b)

def absolute_value_bound_property_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), basis_structure 𝓑 P y g H → ∀ (O : upper_range_set F K)
  (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ ν) → 𝓑.t ∈ O.1 →
    (∀ l, 𝓑.ω l ∈ O.1) →
      (w (valuation_apply_x O 𝓑.t) ≤ 1 → ∀ l, absolute_value_bound_heights_valuations_kahler w (G g) (valuation_apply_x O (𝓑.ω l)) (ν ^ G g)) ∧
      (1 ≤ w (valuation_apply_x O 𝓑.t) → ∀ l, absolute_value_bound_heights_valuations_kahler w (G g) (valuation_apply_x O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (ν ^ G g))

def main_hypotheses_combined : Prop := transcendental_extension_degree → wronskian_expansion_property → diophantine_approximation_property_heights_valuations_kahler

def triple_iteration_auxiliary : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → ∀ G, good_function_structure_probabilistic_independence_bounds G → auxiliary_polynomial_existence_heights_valuations_kahler G^[3]

def triple_iteration_bounded_approximation : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → diophantine_approximation_property_heights_valuations_kahler → linear_system_height_bound → ∀ G, good_function_structure_probabilistic_independence_bounds G →
  auxiliary_polynomial_existence_heights_valuations_kahler G → bounded_height_approximation G^[3]

def triple_iteration_absolute_value : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → ultrafilter_limit_field_axioms → ∀ G, good_function_structure_probabilistic_independence_bounds G → absolute_value_bound_property_heights_valuations_kahler G^[3]

def final_conclusion_heights_valuations_kahler : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → ultrafilter_limit_field_axioms → basis_properties_conjecture → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G →
  bounded_height_approximation G^[9] → absolute_value_bound_property_heights_valuations_kahler G^[3] → valuation_inequality_statement G'

def master_proposition_heights_valuations_kahler_3 : Prop := transcendental_extension_degree → wronskian_expansion_property → main_hypotheses_combined → linear_system_height_bound →
  triple_iteration_auxiliary → triple_iteration_bounded_approximation → triple_iteration_absolute_value → final_conclusion_heights_valuations_kahler → growth_hierarchy_axioms_algebraic_independence_bounding → integrality_degree_monotone

end valuation_height_bounds_4.heights_valuations_kahler
