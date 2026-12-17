import Proofs.witt_vector_truncation_valuation
import Proofs.witt_vector_filtration_12
import Proofs.finite_place_constraint_basis

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem main_result_with_many_hypotheses_witt_vector_valuation_filtration_3 (chain : submodule_ideal_membership_prop_v2) (mono : weighted_bound_monotonicity) (shift_equals_opaque_transform : shift_equals_chain_indicator_transform)
    (change : finsupp_weight_graded_submodule) (weight : power_tower_sum_expansion) (degree : iterated_power_tower_weight_identity)
    (normalized_weyl_element : monotone_in_k_prop_witt_vector_valuation_filtration_3_2)
    (coeff_membership_via_weight_bound : gauss_norm_submodule) (h_finsupp_reindex : finsupp_domain_reindex) (top : witt_vector_norm_bound) (scaled_matrix_column_entry : prime_decomposition_bound)
    (recursive_weight : main_theorem_part3_statement) (power_param : witt_vector_ideal_bounds) (inverse : main_theorem_part5_statement)
    (reduce_to_single_pivot : witt_bound_monotonicity)
    (shift : index_sum_polynomial_inequalities) (step : witt_filtration_norm_bounds) (main_contradiction_circuit_complexity_encoding : witt_vector_power_index_bound) (piecewise_reflection_function : power_bound_inequalities_2) :
    main_theorem_implication_chain_1_witt_vector_valuation_filtration_3 := by
  intro span linear lift_poly_to_extended_vars normal pair_adjoin_ratios pair_generator G hG
  have inv := inverse span
  exact piecewise_reflection_function chain span weight coeff_membership_via_weight_bound h_finsupp_reindex degree
    (step span lift_poly_to_extended_vars weight (top span normal mono weight h_finsupp_reindex)
      (power_param span linear lift_poly_to_extended_vars pair_generator weight (scaled_matrix_column_entry span pair_adjoin_ratios normalized_weyl_element weight)
        (recursive_weight span linear change))
      (reduce_to_single_pivot span linear change inv))
    (shift span linear shift_equals_opaque_transform weight inv) G (main_contradiction_circuit_complexity_encoding span degree G hG)

end bounded_height_framework.witt_vector_valuation_filtration

namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix

theorem main_result_under_hypotheses_witt_vector_valuation_filtration_3 (hD : integrality_statement) (hF : matrix_place_valuation_bounds)
    (hE : integral_element_submodule_escape) (hI : infinite_place_norm_bounds) (hM : reduced_basis_monotonicity_statement)
    (hA : place_height_bounds) (hP : matrix_valuation_unit_ball) : matrix_reduction_implication := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : admissibility_condition_witt_vector_valuation_filtration_3 V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial NumberField Module entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.algebraic_independence_bounding height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (lead hermite_bound_exists)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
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
  (∀ a, L a ≤ ∑ l, ∑ b, ht (scaled_matrix_by_vector x V l b) + 2 * height_offset F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * height_offset F)

def auxiliary_height_condition_witt_vector_valuation_filtration_3 (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
    (κ₁ : FinitePlace F → monomial_kind ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (infinite_place_coefficient_data w).bounded_error_term W ∧ (infinite_place_coefficient_data w).real = true ∧ (infinite_place_coefficient_data w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(infinite_place_coefficient_data w).e l)) ≤ 1 ∧ w (u true ^ ((infinite_place_coefficient_data w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).bounded_error_term W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (infinite_place_coefficient_data w).monomial_kind_degree D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).monomial_kind_degree D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def cubic_lower_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.size_parameter_class g → s + r ≤ g →
  etale_point_data 𝓛 c x V A → ∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def column_update_matrix_identities : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
  (κ₁ : FinitePlace F → monomial_kind ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S → bounded_matrix_family_condition x (fun w => place_transition_matrix (κ₁ w) (u false)) S

def matrix_extension_exists : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  bounded_matrix_family_condition x Φ S → ¬ small_solution_exists x V (J / k) →
  ∃ ν L, reduction_data_condition x V Φ ν L ∧ ∀ a, J / k < L a

def covering_family_exists : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → monomial_kind (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).bounded_error_term W) ∧
      ∀ κ' : monomial_kind (Fin s ⊕ Fin r), κ'.bounded_error_term W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def height_bound_inequality_witt_vector_valuation_filtration_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (step_three 0 2 g : ℝ) * (conductor_sum c + height_offset F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * height_offset F ≤ J

def main_constructive_bound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → monomial_kind (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.size_parameter_class g → etale_point_data 𝓛 c x V A → G g * (conductor_sum c + height_offset F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ small_solution_exists x V (J / k) → (∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S → reduction_data_condition x V (fun w => place_transition_matrix (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.parameter_constraints_structure_lattice_approximation_construction W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : elimination_variables s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.tendsto_cubic_bound z D W T e (G g) ∧ P.large_parameters_hypotheses z (· ≠ 0) ∧
      P.predicate_q_holds_on_all_constructions z (ht · ≤ G g * J) ∧ (∀ i, kernel_eval_map (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.indicator_map z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.indicator_map z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ log_absolute_value_diophantine_approximation_framework_2 (z.β j) a b

def matrix_vector_injectivity : Prop := matrix_reduction_bound → matrix_extension_exists
def impl_hypothesis_to_witt_vector_valuation_filtration_3_3 : Prop := good_function_property_number_field_approximation_and_witt_vectors → height_bound_inequality_witt_vector_valuation_filtration_3
def main_implication_chain_witt_vector_valuation_filtration_3_3 : Prop := good_function_property_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → height_growth_bound_algebraic_independence_bounding (step_three 0 1) → hermite_bound_exists →
  irreducible_decomposition → covering_family_exists → main_constructive_bound (step_three 0 2)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (hermite_bound_exists)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

def matrix_nonvanishing_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → small_solution_exists x V X

def tower_growth_bounds_2 : Prop := good_function_property_number_field_approximation_and_witt_vectors → den_clearing_bound → height_growth_bound_algebraic_independence_bounding (step_three 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → etale_point_data 𝓛 c x V A →
    (∀ a l, bounded_rational_expression ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (step_three 0 2 g : ℝ) * (conductor_sum c + height_offset F) ≤ J → ¬ small_solution_exists x V (J / k) →
    ∃ l, J ≤ step_three 0 2 g * ht (x l)

def place_height_inequality : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
  (κ₁ : FinitePlace F → monomial_kind ι) (S : Finset (FinitePlace F)) (sh : φ → monomial_kind ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S → (∀ w, sh (a w) = infinite_place_coefficient_data w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    log_absolute_value_diophantine_approximation_framework_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def log_absolute_value_height_bound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι)
  (κ₁ : FinitePlace F → monomial_kind ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def growth_hierarchy_and_bounded_poly_closure_conjunction : Prop := good_function_property_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → den_clearing_bound →
  height_growth_bound_algebraic_independence_bounding (step_three 0 1) → hermite_bound_exists → irreducible_decomposition → covering_family_exists → main_constructive_bound (step_three 0 2)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (hermite_bound_exists)

theorem opaque_main_result_witt_vector_valuation_filtration_3_3 (hq : cubic_lower_bound) (hf : column_update_matrix_identities)
    (hm : matrix_vector_injectivity) (hc : covering_family_exists) (hs : impl_hypothesis_to_witt_vector_valuation_filtration_3_3) (hp : growth_hierarchy_and_bounded_poly_closure_conjunction) :
    product_formula_x := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK h_d_in_adjoin h_kernel_bound_2 hKW
    hθ hT h_first hL h_extra_6 left_kernel_of_one_minus_eps hx integrality_under_hasse_derivative_property
  have hx0 := h_extra_6.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have k_le_w : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, infinite_place_coefficient_data, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J k_le_w h_first left_kernel_of_one_minus_eps) hx
  have hΦ := hf F _ K D W x J u infinite_place_coefficient_data κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 h_extra_6.dual hΦ integrality_under_hasse_derivative_property
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u infinite_place_coefficient_data κ₁ S ν L hk hs0 hK h_d_in_adjoin
    h_kernel_bound_2 hKW hθ hT h_first hL h_extra_6 left_kernel_of_one_minus_eps hx integrality_under_hasse_derivative_property (hq F s r g 𝓛 c x V A hL (by omega) h_extra_6) hk' hν hL'

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (lead next_lead_determinant)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

structure data_bundle_witt_vector_valuation_filtration_3 (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  infinite_place_coefficient_data : InfinitePlace F → monomial_kind (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → monomial_kind (Fin s ⊕ Fin r)

structure combinatorial_data_witt_vector_valuation_filtration_3 (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → monomial_kind (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : monomial_kind (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace data_bundle_witt_vector_valuation_filtration_3
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r)

def loc_scale : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def log_threshold : ℝ := Real.log d.loc_scale

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.log_threshold⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.log_threshold⌉₊

def recursive_weight (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    recursive_weight (j + 1) + (2 * recursive_weight (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def size_at_zero (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def size_at_pred (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def column_weight (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.recursive_weight j + 3) * d.size_at_zero j -
      d.T * d.size_at_zero j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.recursive_weight j * d.size_at_pred j -
      d.recursive_weight (j - 1) * d.size_at_pred j

end data_bundle_witt_vector_valuation_filtration_3

namespace data_bundle_witt_vector_valuation_filtration_3
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {φ : Type}

def param_matrix (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def inverse_flag (b : Bool) : F := if b then ((d.loc_scale : ℕ) : F)⁻¹ else 1

def reduction_matrix (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (κ : monomial_kind (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  place_transition_matrix κ (d.u κ.real) * d.param_matrix (ch.π j) j *
    Matrix.diagonal fun k => d.inverse_flag κ.real ^ d.size j k
end data_bundle_witt_vector_valuation_filtration_3

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def bounded_lu_decomposition (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.next_lead_determinant M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def choose_lu_decomposition (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => bounded_lu_decomposition M τ p.1 p.2 else (M, 1)

def choose_ordering {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.next_lead_determinant M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace data_bundle_witt_vector_valuation_filtration_3
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {φ : Type}

def step_decomposition_threshold_weight_reduction_data (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  choose_lu_decomposition (d.reduction_matrix ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def build_chain_data (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) : elimination_data_witt_vector_valuation_filtration_3 s r φ :=
  ⟨d.first, ch.π, d.size, d.recursive_weight, d.column_weight, ch.shape, ch.l₁⟩

def sum_elim_three_way (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (e : ℕ) : elimination_variables s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.inverse_flag
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.step_decomposition_threshold_weight_reduction_data ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.step_decomposition_threshold_weight_reduction_data ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.step_decomposition_threshold_weight_reduction_data ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.step_decomposition_threshold_weight_reduction_data ch f j).2 i i) ^
          (d.T - 2 * d.recursive_weight j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).monomial_kind_degree d.D d.W *
          d.inverse_flag (ch.shape f).real ^ d.column_weight j)

def classify_infinite_place (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.infinite_place_coefficient_data w) fun j => choose_ordering w.1 (d.reduction_matrix ch (d.infinite_place_coefficient_data w) j)

def classify_finite_place (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => choose_ordering w.1 (d.reduction_matrix ch (d.κ₁ w) j)
end data_bundle_witt_vector_valuation_filtration_3
end bounded_height_framework.witt_vector_valuation_filtration

end
