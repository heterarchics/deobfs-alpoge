module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

def derivation_matrix_determinant_identity_heights_valuations_kahler_2 : Prop := ∀ (k L F M : Type) [Field k] [Field L] [Algebra k L] [Field F] [Fintype M]
  [DecidableEq M] (D : M → Derivation k L L) (Ξ : M → Finset L) (z : valuation_data_diophantine_approximation_framework_2 L F) (a : M → L), triangularizable_derivations D Ξ →
  (∀ i, a i ∈ Ξ i) → (∀ i, a i ∈ z.A ∧ (a i)⁻¹ ∈ z.A ∧ ∀ s, D s (a i) ∈ z.A) →
    (Matrix.of fun s i => z.val (D s (a i)) / z.val (a i)).det = ∏ i, z.val (D i (a i) / a i)

def derivation_valuation_transfer_heights_valuations_kahler : Prop := ∀ (k F L Z M ν : Type) [Field k] [Field F] [NumberField F] [Field L] [Algebra k L]
  [Fintype M] [DecidableEq M] [Fintype ν] [DecidableEq ν] (D : M → Derivation k L L) (z : valuation_data_diophantine_approximation_framework_2 L F)
  (𝒰 : Finset L) (co : L → ν) (S : Finset L) (Ξ : M → Finset L) (c : Z → F) (p : M ⊕ ν → F)
  (v : M → M ⊕ ν → F) (E : ℝ),
  (∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
    ∀ s, D s u ∈ z.A ∧ v s (.inr (co u)) = z.val (D s u)) →
  (∀ b ∈ S, z.val b ≠ 0 ∧ ∃ j, c j = z.val b) → triangularizable_derivations D Ξ → (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ D i u ∈ 𝒰) →
    height_bound_condition_implicit_height_bound_framework c p v E → choice_admissibility D z S Ξ (E / finrank ℚ F)

def derivation_matrix_implies_transfer : Prop := derivation_matrix_determinant_identity_heights_valuations_kahler_2 → derivation_valuation_transfer_heights_valuations_kahler

def multivariate_height_bound_heights_valuations_kahler : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (g : ℕ) (a : MvPolynomial σ ℤ)
  (x : σ → F), main_estimates_and_descent g a → ht (MvPolynomial.aeval x a) ≤ g * (1 + ∑ s, ht (x s))

def auxiliary_growth_bound_G40 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M]
  [Fintype φ] [DecidableEq A] [DecidableEq M] (P : derivation_extension_data D (A ⊕ M)) (q : A → upper_range_set F K) (Φ : φ → K)
  (𝒰 : Finset P.L) (S : Finset F), entropy_axioms_full P₀ t y → D t = 1 → bounded_bivariate_polynomial P₀ g → bounded_level_bound P₀ ≤ H →
  Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, homogeneous_eval_membership_relation F t y g H (Φ f)) →
  (∀ u ∈ 𝒰, u ≠ 0 ∧ bounded_rational_expression g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    ∃ (Z ν : Type) (_ : Fintype Z) (_ : Fintype ν) (_ : DecidableEq ν) (ρ : ν → MvPolynomial (Z ⊕ M ⊕ ν) ℤ)
      (c : Z → F) (co : P.L → ν) (𝒲 : Finset (MvPolynomial (M × φ) F)) (B : Set (upper_range_set F K)),
      Fintype.card (Z ⊕ M ⊕ ν) ≤ G g ∧ (∀ i, main_estimates_and_descent (G g) (ρ i)) ∧ (∀ b ∈ S, ∃ j, c j = b) ∧
      ∑ j, ht (c j) ≤ G g * (1 + H) ∧ 𝒲.card ≤ G g ∧
      (∀ h ∈ 𝒲, h.totalDegree ≤ G g ∧ MvPolynomial.aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) h ≠ 0) ∧
      B.encard ≤ G g ∧ (∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f, Φ f ∈ O.1) ∧ ∀ f ∈ O.1, D f ∈ O.1) ∧
      ∀ (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F), (∀ i, x i ∉ B) → derivation_valuation_ring P z (Sum.elim q x) →
        (∀ h ∈ 𝒲, MvPolynomial.eval (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) h ≠ 0) →
        (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧ ∃ (p : M ⊕ ν → F) (v : M → M ⊕ ν → F), implicit_point_condition ρ c p v ∧
          (∀ i, p (.inl i) = valuation_apply_x (x i) t) ∧
          (∀ u ∈ 𝒰, p (.inr (co u)) = z.val u ∧ ∀ s, v s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
          ∑ l, ht (p l) ≤ G g * (1 + H + ∑ i, (ht (valuation_apply_x (x i) t) + ht (valuation_apply_x (x i) y)))

def nonvanishing_polynomial_G40 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (D : Derivation F K K) (g N : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M]
  [Fintype φ] [DecidableEq A] [DecidableEq M] (P : derivation_extension_data D (A ⊕ M)) (Φ : φ → K)
  (𝒲 : Finset (MvPolynomial (M × φ) F)) (R : MvPolynomial M F) (T : Set (upper_range_set F K)), entropy_axioms_full P₀ t y →
  bounded_bivariate_polynomial P₀ g → Fintype.card M + Fintype.card φ + 𝒲.card ≤ g → (∀ f, homogeneous_eval_membership_relation F t y g H (Φ f)) →
  (∀ O ∈ T, t ∈ O.1 ∧ ∀ f, Φ f ∈ O.1) →
  (∀ h ∈ 𝒲, h.totalDegree ≤ g ∧ MvPolynomial.aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) h ≠ 0) →
  R ≠ 0 → R.totalDegree ≤ N → G (g + N) < T.encard →
    ∃ x : M → upper_range_set F K, (∀ i, x i ∈ T) ∧
      (∀ h ∈ 𝒲, MvPolynomial.eval (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) h ≠ 0) ∧
      MvPolynomial.eval (fun i => valuation_apply_x (x i) t) R ≠ 0

def main_theorem_part_one_heights_valuations_kahler : Prop := ultrafilter_limit_field_axioms → growth_hierarchy_axioms_algebraic_independence_bounding → polynomial_l1_norm_height → multivariate_height_bound_heights_valuations_kahler →
  ∀ G, good_function_structure_probabilistic_independence_bounds G → main_theorem_statement_heights_valuations_kahler G → auxiliary_growth_bound_G40 G^[40]

def main_theorem_part_two_heights_valuations_kahler : Prop := ultrafilter_limit_field_axioms → growth_hierarchy_axioms_algebraic_independence_bounding → ∀ G, good_function_structure_probabilistic_independence_bounds G → main_theorem_statement_heights_valuations_kahler G → nonvanishing_polynomial_G40 G^[40]

def final_assembly_of_all_preliminary_results : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → derivation_matrix_determinant_identity_heights_valuations_kahler_2 → derivation_matrix_implies_transfer → multivariate_height_bound_heights_valuations_kahler → main_theorem_part_one_heights_valuations_kahler →
  main_theorem_part_two_heights_valuations_kahler → lift_implies_property_g

end valuation_height_bounds_4.heights_valuations_kahler
