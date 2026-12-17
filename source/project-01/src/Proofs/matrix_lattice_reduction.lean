import Proofs.monomial_elimination_data

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField Module entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.primcodable_structure number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (lead matrix_reduction_existence_hensel_lift_main_2_2)
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def scaled_matrix_by_vector {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def place_transition_matrix (κ : monomial_kind ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def bounded_matrix_family_condition (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → padic_valuation_condition w x v

def reduction_data_condition {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = scaled_matrix_by_vector x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (scaled_matrix_by_vector x V l b) + 2 * height_bound_constant_def F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * height_bound_constant_def F)

def auxiliary_height_condition_witt_vector_valuation_filtration_3 (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
    (κ₁ : FinitePlace F → monomial_kind ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (infinite_place_coefficient_data w).monomial_kind_bounded W ∧ (infinite_place_coefficient_data w).real = true ∧ (infinite_place_coefficient_data w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(infinite_place_coefficient_data w).e l)) ≤ 1 ∧ w (u true ^ ((infinite_place_coefficient_data w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).monomial_kind_bounded W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (infinite_place_coefficient_data w).valuation_log_sup D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).valuation_log_sup D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def cubic_lower_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.size_bound_class g → s + r ≤ g →
  tale_point_data 𝓛 c x V A → ∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def column_update_matrix_identities : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
  (κ₁ : FinitePlace F → monomial_kind ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S → bounded_matrix_family_condition x (fun w => place_transition_matrix (κ₁ w) (u false)) S

def matrix_extension_exists : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  bounded_matrix_family_condition x Φ S → ¬ small_linear_combination_exists x V (J / k) →
  ∃ ν L, reduction_data_condition x V Φ ν L ∧ ∀ a, J / k < L a

def covering_family_exists : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → monomial_kind (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).monomial_kind_bounded W) ∧
      ∀ κ' : monomial_kind (Fin s ⊕ Fin r), κ'.monomial_kind_bounded W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def height_bound_inequality_witt_vector_valuation_filtration_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (step_three 0 2 g : ℝ) * (conductor_sum c + height_bound_constant_def F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * height_bound_constant_def F ≤ J

def main_constructive_bound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → monomial_kind (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.size_bound_class g → tale_point_data 𝓛 c x V A → G g * (conductor_sum c + height_bound_constant_def F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ small_linear_combination_exists x V (J / k) → (∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S → reduction_data_condition x V (fun w => place_transition_matrix (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.parameter_constraints_germ_weight_and_complexity_bounds W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : subadditive_bound_class s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.tendsto_cubic_bound z D W T e (G g) ∧ P.lifting_hypotheses z (· ≠ 0) ∧
      P.elimination_full_membership z (ht · ≤ G g * J) ∧ (∀ i, kernel_eval_hom (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.indicator_map z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.indicator_map z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (z.β j) a b

def matrix_vector_injectivity : Prop := matrix_reduction_statement → matrix_extension_exists
def impl_hypothesis_to_witt_vector_valuation_filtration_3_3 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → height_bound_inequality_witt_vector_valuation_filtration_3
def main_implication_chain_witt_vector_valuation_filtration_3_3 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → height_bound_from_witness (step_three 0 1) → matrix_reduction_existence_hensel_lift_main_2_2 →
  irreducible_decomposition → covering_family_exists → main_constructive_bound (step_three 0 2)

end bounded_height_framework_2.witt_vector_valuation_filtration
