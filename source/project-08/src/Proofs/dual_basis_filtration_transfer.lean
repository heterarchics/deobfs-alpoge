module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset

section Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def dual_basis_coefficient (𝓑 : witt_polynomial_data k K) (e : ℕ) (a b : Fin (𝓑.m + 1)) : K :=
  (∑ l, 𝓑.dual l * algebraMap k K ((𝓑.table l b a).eval (e : k))) / (algebraMap k K (e : k) - 𝓑.t)

end Table

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def inverse_basis_transition_matrix (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type F :=
  (Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b))⁻¹

def basis_sum_coefficient (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (j : 𝓑.witt_polynomial_data_index_type) : K :=
  ∑ a, algebraMap F K (inverse_basis_transition_matrix 𝓑 q a j) * 𝓑.s a

def dual_basis_ratio (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (j : 𝓑.witt_polynomial_data_index_type) : K :=
  (∑ l, algebraMap F K (valuation_apply_x (q j) (𝓑.dual l)) * 𝓑.ω l) / (𝓑.t - algebraMap F K (valuation_apply_x (q j) 𝓑.t))

def critical_value_set (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (c : F) : Prop :=
  (∃ j f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∃ a b, f = dual_basis_coefficient 𝓑 e a b) ∧ c = valuation_apply_x (q j) f) ∨
    (∃ a j, c = inverse_basis_transition_matrix 𝓑 q a j) ∨
    ∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, (∃ j, c = ((e : F) - valuation_apply_x (q j) 𝓑.t)⁻¹) ∨
      c = ∏ j, ((e : F) - valuation_apply_x (q j) 𝓑.t) ∨ c = (∏ j, ((e : F) - valuation_apply_x (q j) 𝓑.t))⁻¹

def closure_finset_property (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (Γ : Finset K) : Prop :=
  𝓑.t ∈ Γ ∧ (∀ l, 𝓑.ω l ∈ Γ ∧ 𝓑.dual l ∈ Γ) ∧ (∀ a, 𝓑.s a ∈ Γ) ∧
    (∀ j, basis_sum_coefficient 𝓑 q j ∈ Γ ∧ dual_basis_ratio 𝓑 q j ∈ Γ) ∧
    (∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ a b, dual_basis_coefficient 𝓑 e a b ∈ Γ) ∧
    ∀ c, critical_value_set 𝓑 q c → algebraMap F K c ∈ Γ

end Defs

def valuation_ring_hom_basic : Prop := ∀ (L F M : Type) [Field L] [CharZero L] [Field F] [CharZero F] (N : ℕ)
  (S : subadditive_monotone_functional F M N) (z : valuation_data_diophantine_approximation_framework_2 L F), (∀ j : ℕ, j ≤ N → (j : L)⁻¹ ∈ z.A ∧ z.val (j : L)⁻¹ = (j : F)⁻¹) →
    ∃ S' : subadditive_monotone_functional L M N, ∀ α ρ l a, a ∈ S'.V α ρ l ↔ a ∈ z.A ∧ z.val a ∈ S.V α ρ l

def coefficient_matching_under_extension : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type) [Fintype M] [DecidableEq M] (x : M → upper_range_set F K)
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (z : valuation_data_diophantine_approximation_framework_2 P.L F) (P' : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (z' : valuation_data_diophantine_approximation_framework_2 P'.L F),
    prolongation_embedding_compatibility → (∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) → separating_valuations_heights_valuations_kahler 𝓑 q → (∀ j b, 𝓑.s b ∈ (q j).1) →
      (∀ i a, 𝓑.s a ∈ (x i).1) →
      derivation_valuation_ring P z (Sum.elim q Empty.elim) → derivation_valuation_ring P' z' (Sum.elim q x) → ∀ (e D : ℕ) (β : M →₀ ℕ),
        (edge_point (fun i => one_point_coords P' (.inr i)) (normalized_derivation_polynomial P' e D)).coeff β ∈ z'.A ∧
          z'.val ((edge_point (fun i => one_point_coords P' (.inr i)) (normalized_derivation_polynomial P' e D)).coeff β) =
            (edge_point (fun i a => valuation_apply_x (x i) (𝓑.s a)) (one_point_to_dual z (normalized_derivation_polynomial P e D))).coeff β

def bounded_finset_existence_heights_valuations_kahler_2 : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K),
    basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → ∃ Γ : Finset K, Γ.card ≤ G g ∧
      (∀ f ∈ Γ, homogeneous_eval_membership_relation F 𝓑.t y (G (G g)) (G (G g) * (1 + H)) f) ∧ closure_finset_property 𝓑 q Γ ∧ 𝓑.m ≤ G g

def valuation_filtration_derivatives : Prop := ultrafilter_limit_field_axioms → valuation_sum_and_det_property → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → upper_range_set F K) (L : ℕ) (S : subadditive_monotone_functional F M L) (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (z : valuation_data_diophantine_approximation_framework_2 P.L F)
  (Y : ramification_data_heights_valuations_kahler P) (𝒪 : ramification_filtration Y), (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → closure_finset_property 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → derivation_valuation_ring P z (Sum.elim q x) → derivation_bound_structure_heights_valuations_kahler 𝓑 q x Γ S →
      ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.corrected_derivative l n i) ∈ z.A ∧
        z.val (𝒪.coeff (.inr i) j (Y.corrected_derivative l n i)) ∈
          S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.witt_polynomial_data_index_type + n + j + 4))

def kernel_factorization_existence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι : Type) [DecidableEq ι] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P) (e : ℕ),
    ∃ Φ : matrix_filtration_data Y e, ∀ p a b, Φ.matrix_of_element (Y.kernel p) a b = P.x p (dual_basis_coefficient 𝓑 e a b)

def kernel_element_valuation_bound : Prop := ultrafilter_limit_field_axioms → valuation_sum_and_det_property → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → upper_range_set F K) (L : ℕ) (S : subadditive_monotone_functional F M L) (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (z : valuation_data_diophantine_approximation_framework_2 P.L F)
  (Y : ramification_data_heights_valuations_kahler P) (e : ℕ) (Φ : matrix_filtration_data Y e), (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → closure_finset_property 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → derivation_valuation_ring P z (Sum.elim q x) → derivation_bound_structure_heights_valuations_kahler 𝓑 q x Γ S →
    e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type → (∀ p a b, Φ.matrix_of_element (Y.kernel p) a b = P.x p (dual_basis_coefficient 𝓑 e a b)) →
      ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrix_of_element (Y.derivative_element l n) a b ∈ z.A ∧
        z.val (Φ.matrix_of_element (Y.derivative_element l n) a b) ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.witt_polynomial_data_index_type + n + 4))

def main_coefficient_valuation_estimate : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → valuation_power_series_pursuit_property G → valuation_power_series_division_property → valuation_sum_and_det_property → valuation_polynomial_extension_property →
  existence_of_solution_triple_with_factorization → determinant_divisibility_condition → coefficientwise_derivations → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (𝓑 : witt_polynomial_data k K) (M : Type) [Fintype M] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (Y : ramification_data_heights_valuations_kahler P)
  (𝒪 : ramification_filtration Y) (e : ℕ) (Φ : matrix_filtration_data Y e) (Φ₀ : matrix_filtration_data Y 0) (c k' D L : ℕ) (S : subadditive_monotone_functional P.L M L),
    G^[2] (Fintype.card M + 𝓑.m + k') ≤ D → 4 * D ≤ L →
    (∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.corrected_derivative l n i) ∈
      S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j))) →
    (∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrix_of_element (Y.derivative_element l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.matrix_of_element (Y.derivative_element l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n)) →
    (∀ i, (P.x (.inr i) 𝓑.t - (e : P.L))⁻¹ ∈ S.V (Pi.single i 1) 0 0 ∧
      (P.x (.inr i) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 0) →
    characteristic_polynomial_value P e / characteristic_polynomial_value P 0 ∈ S.V 0 2 c → characteristic_polynomial_value P 0 / characteristic_polynomial_value P e ∈ S.V 0 2 c → ∀ β : M →₀ ℕ,
      (edge_point (fun i => one_point_coords P (.inr i)) (normalized_derivation_polynomial P e D)).coeff β ∈
        S.V (fun i => β i) ((D : ℝ) ^ 2 / (k' + 1)) (G^[3] (c + Fintype.card M + 𝓑.m + D))

def valuation_ring_hom_properties_2_3 : Prop := ultrafilter_limit_field_axioms → valuation_ring_hom_basic → coefficient_matching_under_extension → bounded_finset_existence_heights_valuations_kahler_2 →
  valuation_filtration_derivatives → kernel_factorization_existence → kernel_element_valuation_bound → main_coefficient_valuation_estimate → lift_implies_property_f

end valuation_height_bounds_4.heights_valuations_kahler
