import Proofs.roth_theorem_height_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open MvPolynomial NumberField Module Matrix Height bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_roth_theorem
open Fintype (card)

def germ_card_bound : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (σ : Type) [Fintype σ] (d a : ℕ)
  (c : σ × Fin d → 𝒢.K), card σ + d ≤ a → (∀ k, 𝒢.T k ∈ Set.range c) → 𝒢.s ≤ a ^ 2 ∧ card σ * d ≤ a ^ 2

def germ_linear_independence : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (κ γ : Type) (e : κ → Fin 𝒢.s) (y : γ → 𝒢.K),
  Function.Injective e → (∀ k, 𝒢.T (e k) ∈ Set.range y) → LinearIndependent F (𝒢.row_at_label (𝒢.D ∘ e) y).row

def germ_extension_property : Prop := germ_closure_properties_height_bound_roth_theorem_2 → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
  (ε : 𝒢.structure_embedding 𝒢') (X L : ℕ), Function.Surjective ε.e → 2 ≤ X →
    𝒢'.is_t_function_of_n X L (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def germ_morphism_compatibility : Prop := germ_closure_properties_height_bound_roth_theorem_2 → ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F₀] [Algebra F₀ F]
  (𝒢 : Germ F₀) (𝒢' : Germ F) (ε : 𝒢.structure_embedding 𝒢') (a X L : ℕ) (ι : Type) (g : ι → 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 2 →
  (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (g l)) → (∀ l, 𝒢'.z.val (ε.j (g l)) = algebraMap F₀ F (𝒢.z.val (g l))) ∧
    𝒢'.row_at_label (𝒢'.D ∘ ε.e) (ε.j ∘ g) = (𝒢.row_at_label 𝒢.D g).map (algebraMap F₀ F)

def aeval_commutes_with_ring_hom_germ_extension_and_height_bounds : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (γ : Type) (c : γ → 𝒢.K) (P : MvPolynomial γ ℤ),
  (∀ k, c k ∈ 𝒢.z.A) → aeval c P ∈ 𝒢.z.A ∧ 𝒢.z.val (aeval c P) = aeval (𝒢.z.val ∘ c) P ∧
    ∀ (K' : Type) [Field K'] (j : 𝒢.K →+* K'), j (aeval c P) = aeval (j ∘ c) P

def height_sum_bound : Prop := rational_multiplicative_height_bound → ∀ (γ : Type) [Fintype γ] (N g A : ℕ) (τ : Fin N → MvPolynomial γ ℤ)
  (y : γ → ℚ) (J : ℝ), (∀ l, bounded_height_number_field_conditions g (τ l)) → (∀ k, logHeight₁ (y k) ≤ 2 * J) → 1 ≤ J → N ≤ 2 * g →
    2 * g * g * (1 + 2 * card γ) ≤ A → ∑ l, logHeight₁ (aeval y (τ l)) ≤ A * J

def total_cost_bound : Prop := germ_closure_properties_height_bound_roth_theorem_2 → growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → ∀ (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ), 𝒢.s ≤ a ^ 2 →
  𝒢.fundamental_strip (iterate_Q a β) X L (depth a β * L) J →
    𝒢.valuation_compatibility_state_machine_expansion (iterate_Q a β) X (L + threshold_power (iterate_Q a β) 1) 6 ∧ 𝒢.valuation_compatibility_state_machine_expansion (iterate_Q a β) X (L + threshold_power (iterate_Q a β) 1) 2

def germ_extension_auxiliary : Prop := germ_linear_independent_polynomials → germ_transfer_property → germ_closure_properties_height_bound_roth_theorem_2 → germ_base_case_and_morphism_compatibility → germ_linear_independence → germ_extension_property →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.structure_embedding 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K), 2 ≤ X →
  𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → 𝒢.valuation_compatibility_state_machine_expansion (iterate_Q a β) X (L + threshold_power (iterate_Q a β) 1) 6 →
  (∀ k, 𝒢.T k ∈ Set.range c) → (∀ k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (c k)) → Function.Surjective ε.e →
  𝒢'.lifting_hypotheses (exponential_bound_height_bound_roth_theorem a β) X (L + threshold_power (iterate_Q a β) 1) ξ →
  algebraic_over_adjoined (exponential_bound_height_bound_roth_theorem a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ), let f := fun l => aeval (ε.j ∘ c) (τ l)
      (∀ l, bounded_height_number_field_conditions (tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β)) (τ l)) ∧
      𝒢'.lifting_hypotheses (2 * tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β)) X (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 1) f ∧
      LinearIndependent F (𝒢'.row_at_label (𝒢'.D ∘ ε.e) f).row ∧
      𝒢'.schanuel_constants (iterate_Q a β) (X ^ size (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 6)) ξ f
        (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)

def germ_pullback_auxiliary : Prop := germ_closure_properties_height_bound_roth_theorem_2 → height_sum_bound → germ_morphism_compatibility → aeval_commutes_with_ring_hom_germ_extension_and_height_bounds →
  ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L N : ℕ) (J : ℝ) (𝒢 : Germ ℚ) (𝒢' : Germ F)
  (ε : 𝒢.structure_embedding 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (τ : Fin N → MvPolynomial (σ × Fin (finrank ℚ F)) ℤ),
  rational_multiplicative_height_bound → 1 ≤ J → 𝒢.s ≤ a ^ 2 → card σ * finrank ℚ F ≤ a ^ 2 → iterate_Q a β ≤ L →
  𝒢.valuation_compatibility_state_machine_expansion (iterate_Q a β) X (L + threshold_power (iterate_Q a β) 1) 2 →
  (∀ k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) →
  (∀ l, bounded_height_number_field_conditions (tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β)) (τ l)) →
  𝒢'.lifting_hypotheses (2 * tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β)) X (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 1)
    (fun l => aeval (ε.j ∘ c) (τ l)) →
  LinearIndependent F (𝒢'.row_at_label (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l))).row →
    let f₀ := fun l => aeval c (τ l)
    𝒢.bounded_by_iterate_transcendence_lift_instances (iterate_Q a β) X (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 1) J f₀ ∧
    LinearIndependent ℚ (𝒢.row_at_label 𝒢.D f₀).row ∧
    (∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F)) ∧
    𝒢'.row_at_label (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.row_at_label 𝒢.D f₀).map Rat.cast

def germ_wronskian_bound : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_linear_independence_bound → ∀ (𝒢 : Germ ℚ) (a β X L N : ℕ) (J : ℝ)
  (f₀ : Fin N → 𝒢.K), 1 ≤ a → 𝒢.s ≤ a ^ 2 → 𝒢.fundamental_strip (iterate_Q a β) X L (depth a β * L) J →
  𝒢.bounded_by_iterate_transcendence_lift_instances (iterate_Q a β) X (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 1) J f₀ →
  LinearIndependent ℚ (𝒢.row_at_label 𝒢.D f₀).row →
    bounded_independent_span_condition (𝒢.z.val ∘ f₀) (𝒢.row_at_label 𝒢.D f₀) (Real.exp (J / (2 ^ (β + 2) * a ^ 2)))

def matrix_submatrix_approximation : Prop := derivation_height_bound_height_bound_roth_theorem_3 → ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι : Type) (m N n M : ℕ)
  (Λ : ℝ) (ξ : ι → 𝒢.K) (f : Fin N → 𝒢.K) (u : Fin m → Derivation ℚ 𝒢.K 𝒢.K) (y : Fin N → ℚ)
  (U : Matrix (Fin m) (Fin N) ℚ) (e₀ : Matrix (Fin m) (Fin m) ℚ), 2 ≤ M →
  𝒢.schanuel_constants n M ξ f (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢.K 𝒢.K) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.row_at_label u f = U.map Rat.cast → (∀ w i, witt_coefficient_filter_condition w (Real.exp Λ) y ((e₀ * U) i)) →
    ∀ (s : ℕ) (I : Fin s → Fin m), ∃ N' : ℕ, 0 < N' ∧ Real.log N' ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      reduced_matrix_place_bounds N' (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) ((e₀.submatrix I id).map Rat.cast * 𝒢.row_at_label u ξ)

def correction_function_identities : Prop := ∀ (F : Type) [Field F] [CharZero F] (m n : ℕ) (ι : Type) (g : Fin m → Fin n)
  (Z : Matrix (Fin n) ι F) (e₀ : Matrix (Fin m) (Fin m) ℚ), Function.Bijective g → e₀.det ≠ 0 →
    ∃ e : Matrix (Fin n) (Fin n) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin n), ∃ I₀ : Fin s → Fin m,
      e.submatrix I id * Z = (e₀.submatrix I₀ id).map Rat.cast * Z.submatrix g id

def approximation_threshold_monotone_germ_extension_and_height_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (ι : Type) (N : ℕ) (Λ Λ' : ℝ) (x : ι → F)
  (Z : Matrix (Fin s) ι F), Λ ≤ Λ' → reduced_matrix_place_bounds N Λ x Z → reduced_matrix_place_bounds N Λ' x Z

def parameter_inequality_chain_germ_extension_and_height_bounds : Prop := growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → ∀ (a β X L m d : ℕ) (J : ℝ), 1 ≤ a → d ≤ a → 2 ≤ X → iterate_Q a β ≤ L →
  ((m + 2) ^ size (depth a β * L) : ℕ) * Real.log X ≤ J →
    let M : ℕ := X ^ size (L + threshold_power (iterate_Q a β) 1 + threshold_power (iterate_Q a β) 6)
    1 ≤ J ∧ 4 * (iterate_Q a β : ℝ) ^ 2 * (d + 2) * Real.log M ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
      J / (2 ^ (β + 2) * a ^ 2) + Real.log M + 1 ≤ J / (2 ^ (β + 1) * a ^ 2)

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
