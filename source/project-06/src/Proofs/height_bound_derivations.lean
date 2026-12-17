module
public import Proofs.germ_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial Matrix Height bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility)
open Fintype (card)

def valuation_and_derivation_properties : Prop := germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_implicit_function → ∀ (𝒢 : Germ ℚ) (a X L : ℕ)
  (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β] (f : ι → 𝒢.K)
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 2 →
  𝒢.lifting_hypotheses a X L f → 𝒢.is_t_function_of_n X L v u → (∀ i l, v i (f l) = 0) →
  LinearIndependent ℚ (𝒢.row_at_label u f).row →
    ∃ (I : β → ι) (P : ι → MvPolynomial (Option β) ℤ), Function.Injective I ∧
      (Matrix.of fun b c => 𝒢.row_at_label u f b (I c)).det ≠ 0 ∧ AlgebraicIndependent ℚ (f ∘ I) ∧
      ∀ l, choice_admissibility X (size (L + threshold_power a 2)) (P l) ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) (P l) = 0 ∧
        aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
          (pderiv none (P l)) ≠ 0 ∧
        ∀ b, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv none (P l)) * 𝒢.row_at_label u f b l +
          ∑ c, aeval (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I))
            (pderiv (some c) (P l)) * 𝒢.row_at_label u f b (I c) = 0

def variable_rename_invariance : Prop := ∀ K k g κ m T : ℕ, One.auxiliary_height_bound_property_hensel_lift_main_2 K k g κ m T →
  ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (X : ℕ)
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (V : Matrix σ (σ ⊕ ν) ℚ) (J : ℝ),
  0 < card σ → 0 < card ν → card σ + card ν ≤ K → 2 ≤ X →
  (∀ i, choice_admissibility X g (ρ i) ∧ aeval x (ρ i) = 0) → aeval x (bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant ρ) ≠ 0 →
  (∀ l, x l ≠ 0) → (∀ a b, V a (.inl b) = if a = b then 1 else 0) →
  (∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0) → (T : ℝ) * Real.log X ≤ J →
  ∑ l, logHeight₁ (x l) ≤ K * J → One.green_function_bound x V (J / k) →
    bounded_height_framework.height_bound_implications.Core.uniform_shift_bound_section_bundle_quotient κ m J (x ∘ Sum.inl)

def polynomial_renaming_construction : Prop := One.main_statement_specialized → submatrix_bound_and_trivial_cases → variable_rename_invariance → ∀ (a X L m : ℕ) (J : ℝ)
  (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β] (x : ι → ℚ) (U : Matrix β ι ℚ) (I : β → ι)
  (P : ι → MvPolynomial (Option β) ℤ), 0 < a → a ≤ 2 ^ L → card ι ≤ a → 2 ≤ X → 0 ≤ J →
  (∀ l, x l ≠ 0) → ∑ l, logHeight₁ (x l) ≤ a * J → Function.Injective I →
  (Matrix.of fun b c => U b (I c)).det ≠ 0 →
  (∀ l, choice_admissibility X (size L) (P l) ∧ aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (P l) = 0 ∧
    aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0 ∧
    ∀ b, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) * U b l +
      ∑ c, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv (some c) (P l)) * U b (I c) =
        0) →
  (((m + 2) ^ 2 ^ 2 ^ One.threshold_parameter (2 * a + 1) a L : ℕ) : ℝ) * Real.log X ≤ J →
  witt_vector_bound x (empty_index_matrix ι) U (J / a) → bounded_height_framework.height_bound_implications.Core.uniform_shift_bound_section_bundle_quotient (size (One.threshold_parameter (2 * a + 1) a L)) m J (x ∘ I)

def germ_vanishing_polynomial : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (g : 𝒢.K),
  g ∈ 𝒢.z.A → g ≠ 0 → 𝒢.z.val g = 0 → field_extension_data X L 𝒢.T g →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ p.totalDegree ≤ size L ∧
      (∀ e, (p.coeff e).natAbs ≤ X ^ size L) ∧ aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def logarithmic_coefficient_bounds : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_vanishing_polynomial → ∀ (𝒢 : Germ ℚ) (a X L n L' m : ℕ)
  (J : ℝ) (β : Type) [Fintype β] (y : β → 𝒢.K) (H : MvPolynomial β ℤ), 𝒢.s ≤ a → card β ≤ a →
  a ≤ L → L ≤ n → n + threshold_power a 1 ≤ L' → 2 ≤ X → (∀ b, 𝒢.constrained_simplex X L (y b)) →
  AlgebraicIndependent ℚ y → H ≠ 0 → bounded_height_framework.height_bound_algebraic_independence (size n) (2 * (m + 1) * size (n + threshold_power a 1)) J H →
  aeval (𝒢.z.val ∘ y) H = 0 →
  ((m * size (n + threshold_power a 1) : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2 →
    ∃ p : MvPolynomial (Fin 𝒢.s) ℤ, p ≠ 0 ∧ bounded_height_framework.height_bound_algebraic_independence (size L') m J p ∧
      aeval (𝒢.z.val ∘ 𝒢.T) p = 0

def parameter_inequality_chain_height_bound_roth_theorem : Prop := ∀ (a L m X : ℕ) (J : ℝ), 0 < a → a ≤ L → 2 ≤ X →
  (((m + 2) ^ size (threshold_power a 9 * L) : ℕ) : ℝ) * Real.log X ≤ J →
  One.threshold_parameter (2 * a + 1) a (L + threshold_power a 2) + threshold_power a 1 ≤ threshold_power a 9 * L ∧
  L + threshold_power a 2 ≤ One.threshold_parameter (2 * a + 1) a (L + threshold_power a 2) ∧ a ≤ 2 ^ (L + threshold_power a 2) ∧
  (((2 * (m + 1) * size (One.threshold_parameter (2 * a + 1) a (L + threshold_power a 2) + threshold_power a 1) + 2) ^
    2 ^ 2 ^ One.threshold_parameter (2 * a + 1) a (L + threshold_power a 2) : ℕ) : ℝ) * Real.log X ≤ J ∧
  ((m * size (One.threshold_parameter (2 * a + 1) a (L + threshold_power a 2) + threshold_power a 1) : ℕ) : ℝ) *
    (Real.log X + a * 2 ^ (One.threshold_parameter (2 * a + 1) a (L + threshold_power a 2) + 1)) ≤ J / 2

end bounded_height_framework.V.height_bound_roth_theorem
