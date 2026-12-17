module
public import Proofs.integral_lift_descent_bounds
public import Proofs.weighted_bilinear_bounds
public import Proofs.derivation_height_basis
public import Proofs.number_field_product_formula_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset

open Classical in
def auxiliary_set_construction : Prop := nondegeneracy_conditions_heights_valuations_kahler → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → ∀ 𝓑 : witt_polynomial_data k K, 𝓑.basis_twist_valuation_condition → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type), o ∉ Set.range j → a₀ ≠ a₁ →
    ∀ (h_choice_fn : M → Finset P.L) (finite_subset_k0 orthogonal_pair_2 : Finset K),
    (∀ i, ∀ u ∈ h_choice_fn i, u ∈ P.sub_2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ finite_subset_k0, 𝓑.D u ≠ 0) → (∀ u ∈ orthogonal_pair_2, 𝓑.D u ≠ 0) → ∃ Ξ h_dense_subspace : M → Finset P.L,
      triangularizable_derivations (P.pd ∘ Sum.inr) Ξ ∧ triangularizable_derivations (P.pd ∘ Sum.inr) h_dense_subspace ∧
      (∀ i, h_choice_fn i ∪ (finite_subset_k0 ∪ orthogonal_pair_2).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ h_dense_subspace i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_dense_subspace i) ∧
      (∀ i ∉ insert o (Set.range j), ratio_def P j o a₀ a₁ i ∈ Ξ i) ∧
      ∀ i, ∀ u ∈ Ξ i ∪ h_dense_subspace i, u ∈ h_choice_fn i ∨ (∃ f ∈ finite_subset_k0 ∪ orthogonal_pair_2, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨
          (i ∉ insert o (Set.range j) ∧ u = ratio_def P j o a₀ a₁ i)

def valuation_bound_existence_heights_valuations_kahler_2 : Prop := ∀ (F M : Type) [Field F] [CharZero F] [Fintype M] (L : ℕ) (w : AbsoluteValue F ℝ)
  (μ : M → ℝ) (ν θ : ℝ), (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (IsNonarchimedean w ∨ 2 ≤ θ) →
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) →
      ∃ S : subadditive_monotone_functional F M L, ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ

variable (G : ℕ → ℕ)

def main_existence_statement_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type), basis_structure 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, witt_vector_construction 𝓑 y H (q b)) → separating_valuations_heights_valuations_kahler 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (B : Set (upper_range_set F K)),
      n + 𝒰.card ≤ G g ∧ (∀ f, homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ bounded_rational_expression (G g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧ B.encard ≤ G g ∧
      ∀ (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F), (∀ i, x i ∉ B ∧ witt_vector_construction 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        derivation_valuation_ring P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (matrix_vector_product_heights_valuations_kahler P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ≠ 0 ∧ z.val (ratio_mod_p P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (ratio_def P j o a₀ a₁ i) ≠ z.val (ratio_def P j o a₀ a₁ i')

def main_existence_with_valuation_bounds_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M), basis_structure 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, witt_vector_construction 𝓑 y H (q b)) →
    separating_valuations_heights_valuations_kahler 𝓑 q → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L) (c : 𝓑.witt_polynomial_data_index_type → F)
      (h : M → P.L) (m : 𝓑.witt_polynomial_data_index_type → ℕ) (e : 𝓑.witt_polynomial_data_index_type → 𝓑.witt_polynomial_data_index_type → ℕ) (r N : ℕ) (B : Set (upper_range_set F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, homogeneous_eval_membership_relation F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ bounded_rational_expression (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.sub_2 {.inr i}) ∧
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * m a) ∧ (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F), (∀ i, x i ∉ B ∧ witt_vector_construction 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        derivation_valuation_ring P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (matrix_vector_product_heights_valuations_kahler P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (one_point_coords P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrix_entry_inverse P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

def height_bound_via_derivations_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ : ℝ), basis_structure 𝓑 P₀ y g H₀ → 2 ≤ kaehler_differential_rank F K →
    ∃ (finite_subset_k0 : Finset K) (S₀ : Finset F) (B : Set (upper_range_set F K)), finite_subset_k0.card + S₀.card ≤ G g ∧
      (∀ u ∈ finite_subset_k0, 𝓑.D u ≠ 0 ∧ homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H₀)) u) ∧ (∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G g * (1 + H₀)) ∧
      B.encard ≤ G g ∧ ∀ (L : Type) [Field L] [Algebra F L] (D : Derivation F L L) (ι : K →ₐ[F] L)
        (z : valuation_data_diophantine_approximation_framework_2 L F) (O : upper_range_set F K) (S : Finset L) (E : ℝ), O ∉ B →
        (∀ f ∈ O.1, ι f ∈ z.A ∧ z.val (ι f) = valuation_apply_x O f) →
        (∀ s : F, algebraMap F L s ∈ z.A ∧ z.val (algebraMap F L s) = s) → (∀ f, D (ι f) = ι (𝓑.D f)) →
        (∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) → (∀ u ∈ finite_subset_k0, u ∈ O.1 ∧ 𝓑.D u ∈ O.1 ∧ valuation_apply_x O u ≠ 0) →
        (∀ s ∈ S₀, algebraMap F L s ∈ S) → 0 ≤ E →
        choice_admissibility (fun _ : Unit => D) z S (fun _ => finite_subset_k0.map ⟨ι, ι.injective⟩) E →
          ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y) ≤ G g * (1 + H₀ + E)

def lift_preserves_main_existence : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → polynomial_l1_norm_height → ultrafilter_limit_field_axioms → prolongation_matrix_nonsingular → nondegeneracy_conditions_heights_valuations_kahler →
  ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → main_existence_statement_heights_valuations_kahler G'

def lift_preserves_valuation_bounds : Prop := valuation_bound_existence_heights_valuations_kahler_2 → bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_natural_number → growth_hierarchy_axioms_algebraic_independence_bounding → derivation_prolongation_exists → derivation_subring_existence_heights_valuations_kahler →
  coefficientwise_derivations → basis_properties_conjecture → prolongation_matrix_nonsingular → valuation_sum_and_det_property → valuation_polynomial_extension_property → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G →
    valuation_inequality_statement G → nonvanishing_statement G → coefficient_height_bound_heights_valuations_kahler G → derivative_coefficient_bound_heights_valuations_kahler G → valuation_ax_schanuel_property G → main_existence_with_valuation_bounds_heights_valuations_kahler G'

def lift_preserves_height_bound_heights_valuations_kahler : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → ultrafilter_limit_field_axioms → basis_properties_conjecture → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → valuation_inequality_statement G →
  height_bound_via_derivations_heights_valuations_kahler G'

def main_theorem_assembly_heights_valuations_kahler : Prop := bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_element →
  bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_natural_number → bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.normalized_surplus_bounds → bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.max_zero_difference_bound →
  bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.weighted_sum_inequality_2 → bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.nonarchimedean_determinant_bound_derivation_height_bounds → bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.derivation_height_bound_existence → auxiliary_set_construction → valuation_bound_existence_heights_valuations_kahler_2 → lift_preserves_main_existence → lift_preserves_valuation_bounds →
    lift_preserves_height_bound_heights_valuations_kahler → lift_implies_property_h

end valuation_height_bounds_4.heights_valuations_kahler
