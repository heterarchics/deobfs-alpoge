module

public import Proofs.approximation_limit_structure
public import Proofs.stochastic_matrix_entropy
import Proofs.basis_coordinate_extraction
import Proofs.integral_order_volume_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ}

theorem filter_eventually_first_ge_two_and_second_ge_I : ∀ᶠ p in curried_at_top_filter, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [curried_at_top_filter, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem fst_tendsto_atTop : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) curried_at_top_filter atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem filter_le_2 : (ultrafilter_on_pairs : Filter (ℕ × ℕ)) ≤ curried_at_top_filter := Ultrafilter.of_le _

theorem const_div_fst_tendsto_zero (K : ℝ) :
    Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) ultrafilter_on_pairs (𝓝 0) :=
  tendsto_const_nhds.div_atTop (fst_tendsto_atTop.mono_left filter_le_2)

omit [Fintype ρ] [Fintype κ] in
theorem preservation_of_under_beta {s : zeta_measure_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop} (hs : s.is_basis_x Q) (β : κ → ℝ) :
    (s.replace_coefficients_basis_system_property_preservation β).is_basis_x Q := hs

theorem integral_of_transformed {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ)
    (τ : ∀ v, Λ v → ℕ) : Integral (color_indicator c T n τ) := fun z => by
  choose f hf using fun i => hT fun v => z v i
  unfold color_indicator; split_ifs
  exacts [⟨∏ i, f i, by simp [power_2, hf]⟩, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem count_zero_when_empty [IsEmpty ρ] (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ) (j : ℕ)
    (L : ℝ) : cardinality_weighted_objective φ s I j L = 0 := by
  simp [cardinality_weighted_objective]

theorem count_monotone_in_val {φ ψ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {s : zeta_measure_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop}
    (hs : s.is_basis_x Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : cardinality_weighted_objective φ s I j L ≤ cardinality_weighted_objective ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [cardinality_weighted_objective]
  unfold cardinality_weighted_objective
  gcongr
  exact φ.height_monotone_under_val_bound ψ (polynomial_nonvanishing_indexed_norm_entropy_fiber hs hj) _ fun n τ hp =>
    h _ (integral_of_transformed _ (polynomial_integrable_indexed_norm_entropy_fiber s j) n τ) hp

omit [DecidableEq ρ] in
theorem weight_expansion_formula (s : zeta_measure_structure Nat_index_type ρ κ) (j : ℕ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) :
    weighted_sum_indexed_norm_entropy_fiber (Λ := fun _ => κ ⊕ ρ) (beta_correction_function s I E j) τ =
      ∑ i, tau_at_kappa τ i * s.β i - ∑ i, tau_at_kappa τ i * weighted_integral (s.x i) I j := by
  simp [weighted_sum_indexed_norm_entropy_fiber, beta_correction_function, Fintype.sum_sum_type, mul_sub, sum_sub_distrib, mul_comm]

def error_term_definition (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (coeff_sum_abbreviation s I E j n τ) - ∑ i, tau_at_kappa τ i * weighted_integral (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + fiber_weighted_sum I j)

theorem count_lower_bound_with_beta (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ) {j n : ℕ} (L : ℝ)
    {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ} (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (error_term_definition φ s I j L n τ + ∑ i, tau_at_kappa τ i / n * β i) ≤
      cardinality_weighted_objective φ (s.replace_coefficients_basis_system_property_preservation β) I j L := by
  replace h : coeff_sum_abbreviation (s.replace_coefficients_basis_system_property_preservation β) I E j n τ ≠ 0 := h
  show (Fintype.card ρ : ℝ) * (error_term_definition φ (s.replace_coefficients_basis_system_property_preservation β) I j L n τ +
    ∑ i, (tau_at_kappa τ i : ℝ) / n * (s.replace_coefficients_basis_system_property_preservation β).β i) ≤ _
  generalize s.replace_coefficients_basis_system_property_preservation β = t at h ⊢
  have key := φ.height_bound_via_weighted_sum _ (beta_correction_function t I E j) _ n τ h
  rw [weight_expansion_formula] at key
  unfold cardinality_weighted_objective error_term_definition
  rw [operator_decomposition_indexed_norm_entropy_fiber]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by exact_mod_cast hn)]
  linarith

structure good_parameters_structure_coupling_entropy_bounds (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : coeff_sum_abbreviation s I E j n τ ≠ 0
  top : cardinality_weighted_objective φ s I j L ≤
    Fintype.card ρ * (error_term_definition φ s I j L n τ + ∑ i, tau_at_kappa τ i / n * s.β i + 1 / L)

theorem existence_of_good_parameters_coupling_entropy_bounds [Nonempty ρ] (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) {s : zeta_measure_structure Nat_index_type ρ κ}
    {Q : path_x Nat_index_type → Prop} (hs : s.is_basis_x Q) {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, good_parameters_structure_coupling_entropy_bounds φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := special_element_approximation_bounds.exists_k_with_log_bound
    (max C (φ.G * ∑ _v : bool_or_finset_sum E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, kernel_nonzero_2, ht⟩ := φ.exists_common_top_time (fun _ a => a.1) (beta_correction_function s I E j) (polynomial_nonvanishing_indexed_norm_entropy_fiber hs hj) n
  rw [weight_expansion_formula] at ht
  have h_last_bound_3 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have hm := hl n le_rfl
  refine ⟨n, τ, ⟨hn, kernel_nonzero_2, ?_⟩, ?_⟩
  · unfold cardinality_weighted_objective error_term_definition
    rw [operator_decomposition_indexed_norm_entropy_fiber]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by exact_mod_cast hn)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) h_last_bound_3).trans hm]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) h_last_bound_3).trans hm]

structure valid_coupling (v : Matrix ρ κ ℤ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = tau_at_rho τ r
  col : ∀ i, ∑ r, π r i = tau_at_kappa τ i

theorem existence_of_partition {s : zeta_measure_structure Nat_index_type ρ κ} {j n : ℕ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}
    (h : coeff_sum_abbreviation s I E j n τ ≠ 0) : ∃ π, valid_coupling s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := entropy_determinant_bounds.nonzero_determinant_exists_decomposition h
  exact ⟨entropy_determinant_bounds.joint_multiplicity r i, fun a c h0 =>
    entropy_determinant_bounds.joint_multiplicity_zero_iff.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]),
    fun a => (entropy_determinant_bounds.joint_multiplicity_marginal_first r i a).trans (congrFun ho.row a),
    fun c => (entropy_determinant_bounds.joint_multiplicity_marginal_second r i c).trans (congrFun ho.Sub_scaled c)⟩

def normalize_coupling (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section normalize_coupling
variable {s : zeta_measure_structure Nat_index_type ρ κ} {j n : ℕ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem valid_coupling.normalized_coupling_row_sum_equals_tau_div_n (h : valid_coupling s.v τ π) (r : ρ) :
    ∑ i, normalize_coupling π n r i = tau_at_rho τ r / n := by
  simp only [normalize_coupling, ← sum_div, ← Nat.cast_sum, h.row]

omit [DecidableEq ρ] in
theorem valid_coupling.normalized_coupling_column_sum_equals_tau_div_n (h : valid_coupling s.v τ π) (i : κ) :
    ∑ r, normalize_coupling π n r i = tau_at_kappa τ i / n := by
  simp only [normalize_coupling, ← sum_div, ← Nat.cast_sum, h.col]

omit [DecidableEq ρ] in
theorem valid_coupling.entropy_of_normalized_coupling (h : valid_coupling s.v τ π) :
    row_marginal_entropy (normalize_coupling π n) = ∑ r, Real.negMulLog (tau_at_rho τ r / n) := by
  simp only [row_marginal_entropy, h.normalized_coupling_row_sum_equals_tau_div_n]

theorem valid_coupling.nonnegativity_of_normalized_coupling (h : valid_coupling s.v τ π) (hn : 0 < n)
    (h0 : coeff_sum_abbreviation s I E j n τ ≠ 0) : sub_probability_distribution s.v (normalize_coupling π n) where
  nonneg r i := by unfold normalize_coupling; positivity
  supp r i boolean_component_weight := by simp [normalize_coupling, h.supp r i boolean_component_weight]
  total := by
    classical
    simp only [h.normalized_coupling_row_sum_equals_tau_div_n, ← sum_div, ← Nat.cast_sum, (nonzero_multiset_sums_to_n h0).2]
    exact div_self (Nat.cast_pos.2 hn).ne'
end normalize_coupling

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
