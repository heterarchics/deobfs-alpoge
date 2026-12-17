module
public import Proofs.height_valuation_lift_bounds
public import Proofs.dual_basis_filtration_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset

section h_section_5
variable (G : ℕ → ℕ)

def schwarz_lemma_type_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M), basis_structure 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, witt_vector_construction 𝓑 y H (q b)) →
    separating_valuations_heights_valuations_kahler 𝓑 q → Nonempty 𝓑.witt_polynomial_data_index_type → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (Λ : Finset K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L)
      (h : M → P.L) (r N : ℕ) (B : Set (upper_range_set F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, homogeneous_eval_membership_relation F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      Λ.card ≤ G g ∧ (∀ f ∈ Λ, (∃ f', Φ f' = f) ∧ homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ bounded_rational_expression (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.sub_2 {.inr i}) ∧
      (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F), (∀ i, x i ∉ B ∧ witt_vector_construction 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        derivation_valuation_ring P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        ∃ (c : 𝓑.witt_polynomial_data_index_type → F) (m : 𝓑.witt_polynomial_data_index_type → ℕ) (e : 𝓑.witt_polynomial_data_index_type → 𝓑.witt_polynomial_data_index_type → ℕ),
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * m a) ∧ ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ f ∈ Λ, w (valuation_apply_x (x i) f) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (matrix_vector_product_heights_valuations_kahler P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (one_point_coords P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrix_entry_inverse P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

end h_section_5

def main_theorem_implication_heights_valuations_kahler : Prop := valuation_bound_existence_heights_valuations_kahler_2 → bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_natural_number → growth_hierarchy_axioms_algebraic_independence_bounding → derivation_prolongation_exists → derivation_subring_existence_heights_valuations_kahler →
  coefficientwise_derivations → basis_properties_conjecture → prolongation_matrix_nonsingular → valuation_sum_and_det_property → valuation_polynomial_extension_property → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G →
    valuation_inequality_statement G → nonvanishing_statement G → coefficient_height_bound_heights_valuations_kahler G → derivative_coefficient_bound_heights_valuations_kahler G → valuation_ax_schanuel_property G → schwarz_lemma_type_heights_valuations_kahler G'

def final_conclusion_lift_implies_property_heights_valuations_kahler_2 : Prop := bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_element →
  bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_natural_number → bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.normalized_surplus_bounds → bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.max_zero_difference_bound →
  bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.weighted_sum_inequality_2 → bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.nonarchimedean_determinant_bound_derivation_height_bounds → bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.derivation_height_bound_existence → auxiliary_set_construction → valuation_bound_existence_heights_valuations_kahler_2 → lift_preserves_main_existence → main_theorem_implication_heights_valuations_kahler →
    lift_preserves_height_bound_heights_valuations_kahler → lift_implies_property_h


section section_name_33
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K}

open Classical in
def auxiliary_polynomial_finset (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (z : valuation_data_diophantine_approximation_framework_2 P.L F) (D₀ D₁ : ℕ) :
    Finset (MvPolynomial 𝓑.witt_polynomial_data_index_type F) :=
  ((Finset.range (Fintype.card 𝓑.witt_polynomial_data_index_type + 1)) ×ˢ (Finset.Icc D₀ D₁)).image fun p =>
    one_point_to_dual z (normalized_derivation_polynomial P p.1 p.2) ^ (D₁.factorial ^ 2 / p.2 ^ 2)
end section_name_33

def factorial_divisibility_type (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K)
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (z : valuation_data_diophantine_approximation_framework_2 P.L F), basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) →
    separating_valuations_heights_valuations_kahler 𝓑 q → derivation_valuation_ring P z (Sum.elim q Empty.elim) → 1 ≤ D₀ →
      invariant_ideal_zeros_condition ⊥ ((G (g + D₀)).factorial ^ 2) (auxiliary_polynomial_finset P z D₀ (G (g + D₀)))

def factorial_divisibility_implication : Prop := coefficientwise_derivations → ∀ G : ℕ → ℕ, nonvanishing_statement G → factorial_divisibility_type G

def valuation_coefficient_bound_heights_valuations_kahler_2 : Prop := valuation_sum_and_det_property → valuation_polynomial_extension_property → ∀ (F M J A : Type) [Field F] [CharZero F]
  [Fintype J] (L : ℕ) (S : subadditive_monotone_functional F M L) (wt : J → M → ℤ) (u : J → A → F) (H : MvPolynomial A F) (ρ : ℝ)
  (l n p : ℕ), (edge_point u H).support.card ≤ 2 ^ n →
    (∀ β, (edge_point u H).coeff β ∈ S.V (β.sum fun j k => k • wt j) ρ l) →
      ∀ β, (edge_point u (H ^ p)).coeff β ∈ S.V (β.sum fun j k => k • wt j) (p * ρ) (p * (l + n))

def auxiliary_valuation_bound_under_separation : Prop := ultrafilter_limit_field_axioms → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type) [DecidableEq M] [Fintype M] (x : M → upper_range_set F K)
  (Γ : Finset K) (L : ℕ) (S : subadditive_monotone_functional F M L) (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν θ : ℝ),
    (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) →
    (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (valuation_apply_x (x i) f) ≤ ν ∧ ∀ m < L, 𝓑.D^[m] f ≠ 0 →
      valuation_apply_x (x i) (𝓑.D^[m] f) ≠ 0 ∧ w (valuation_apply_x (x i) (𝓑.D^[m + 1] f) / valuation_apply_x (x i) (𝓑.D^[m] f)) ≤ μ i) →
    (∀ i (c : F), (∃ l ≠ i, c = valuation_apply_x (x l) 𝓑.t) ∨ (∃ j, c = valuation_apply_x (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, c = (e : ℕ)) → valuation_apply_x (x i) 𝓑.t ≠ c ∧ w (valuation_apply_x (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
      derivation_bound_structure_heights_valuations_kahler 𝓑 q x Γ S

def theta_bound_existence_heights_valuations_kahler : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (L l : ℕ),
  (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → ∃ θ : ℝ, 1 ≤ θ ∧ (IsNonarchimedean w ∨ 2 ≤ θ) ∧
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) ∧
      θ ^ l ≤ max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)) * max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)⁻¹)

def basis_representation_type : Prop := ultrafilter_limit_field_axioms → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F),
    (∀ i, witt_vector_construction 𝓑 y H (x i)) → derivation_valuation_ring P z (Sum.elim q x) →
    (Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b)).det ≠ 0 →
      ∃ v : Basis 𝓑.witt_polynomial_data_index_type F (𝓑.witt_polynomial_data_index_type → F), (∀ b, v b = fun a => valuation_apply_x (x (j b)) (𝓑.s a)) ∧
        (∀ a b, matrix_entry_inverse P j a b ∈ z.A ∧ z.val (matrix_entry_inverse P j a b) = v.repr (Pi.single b 1) a) ∧
        ∀ a i, matrix_vector_product_heights_valuations_kahler P j a i ∈ z.A ∧ z.val (matrix_vector_product_heights_valuations_kahler P j a i) = v.repr (fun b => valuation_apply_x (x i) (𝓑.s b)) a

def nonvanishing_polynomial_type (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type)
  [Fintype M] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (i : M), basis_structure 𝓑 P₀ y g H →
    (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → Nonempty 𝓑.witt_polynomial_data_index_type → 1 ≤ D₀ → ∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∃ D, D₀ ≤ D ∧
      D ≤ G (g + D₀) ∧ MvPolynomial.aeval (fun a => one_point_coords P (.inr i) a) (normalized_derivation_polynomial P e D) ≠ 0

def nonvanishing_implication_heights_valuations_kahler_2 : Prop := ultrafilter_limit_field_axioms → coefficientwise_derivations → derivation_subring_existence_heights_valuations_kahler → derivation_prolongation_exists → prolongation_embedding_compatibility →
  coefficient_matching_under_extension → ∀ G : ℕ → ℕ, nonvanishing_statement G → nonvanishing_polynomial_type G

def nonvanishing_empty_case_type (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K)
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (z : valuation_data_diophantine_approximation_framework_2 P.L F), basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) →
    separating_valuations_heights_valuations_kahler 𝓑 q → derivation_valuation_ring P z (Sum.elim q Empty.elim) → Nonempty 𝓑.witt_polynomial_data_index_type → 1 ≤ D₀ →
      ∃ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∃ D, D₀ ≤ D ∧ D ≤ G (g + D₀) ∧
        MvPolynomial.aeval 𝓑.s (one_point_to_dual z (normalized_derivation_polynomial P e D)) ≠ 0

def nonvanishing_empty_implication_heights_valuations_kahler_2 : Prop := ultrafilter_limit_field_axioms → coefficientwise_derivations → ∀ G : ℕ → ℕ, nonvanishing_statement G →
  nonvanishing_empty_case_type G

def coefficient_integrality_type (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K)
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (z : valuation_data_diophantine_approximation_framework_2 P.L F), basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) →
    separating_valuations_heights_valuations_kahler 𝓑 q → derivation_valuation_ring P z (Sum.elim q Empty.elim) →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ (w : AbsoluteValue F ℝ) (L : ℕ), IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          w (L.factorial : F) = 1 → ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ (D : ℕ) β, 4 * D ≤ L →
            w ((one_point_to_dual z (normalized_derivation_polynomial P e D)).coeff β) ≤ 1

def lift_preserves_property_heights_valuations_kahler : Prop := ultrafilter_limit_field_axioms → coefficientwise_derivations → ∀ G G' : ℕ → ℕ, Lift G G' → main_theorem_statement_heights_valuations_kahler G →
  coefficient_integrality_type G'

def main_implication_chain_heights_valuations_kahler_2 : Prop := ultrafilter_limit_field_axioms → prolongation_embedding_compatibility → coefficient_matching_under_extension → factorial_divisibility_implication →
  valuation_coefficient_bound_heights_valuations_kahler_2 → auxiliary_valuation_bound_under_separation → theta_bound_existence_heights_valuations_kahler → basis_representation_type → nonvanishing_implication_heights_valuations_kahler_2 →
    lift_preserves_property_heights_valuations_kahler → main_theorem_implication_heights_valuations_kahler

end valuation_height_bounds_4.heights_valuations_kahler
