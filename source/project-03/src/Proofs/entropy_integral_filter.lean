module

public import Proofs.ultrafilter_limit_entropy
public import Proofs.entropy_coupling_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ}

theorem filter_eventually_first_ge_two_and_second_ge_I : ∀ᶠ p in seq_elem, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [seq_elem, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem filter_first_component_tendsto_atTop : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) seq_elem atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [seq_elem, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem filter_le_x : (ultrafilter_on_pairs : Filter (ℕ × ℕ)) ≤ seq_elem := Ultrafilter.of_le _

theorem constant_over_first_tendsto_zero (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) ultrafilter_on_pairs (𝓝 0) :=
  tendsto_const_nhds.div_atTop (filter_first_component_tendsto_atTop.mono_left filter_le_x)

omit [Fintype ρ] [Fintype κ] in
theorem preservation_of_under_beta {s : zeta_function_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop} (hs : s.valid_basis_conditions Q) (β : κ → ℝ) :
    (s.replace_coefficients_basis_system_property_preservation β).valid_basis_conditions Q := hs

theorem integral_preserved_under_construction_coupling_entropy_bounds {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (color_indicator c T n τ) := by
  intro z
  unfold color_indicator
  split_ifs
  · exact hT.power_2 n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem vanishes_when_rho_empty [IsEmpty ρ] (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_function_structure Nat_index_type ρ κ) (j : ℕ) (L : ℝ) :
    entropy_like_expression_def φ s I j L = 0 := by simp [entropy_like_expression_def]

theorem monotone_in_phi {φ ψ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {s : zeta_function_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop} (hs : s.valid_basis_conditions Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : entropy_like_expression_def φ s I j L ≤ entropy_like_expression_def ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [vanishes_when_rho_empty]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.height_monotone_under_val_bound ψ (nonzero_indexed_norm_entropy_fiber hs hj) _ fun n τ hτ =>
    h _ (integral_preserved_under_construction_coupling_entropy_bounds _ (integral_indexed_norm_entropy_fiber s j) n τ) hτ

omit [DecidableEq ρ] in
theorem expansion_formula_coupling_entropy_bounds (s : zeta_function_structure Nat_index_type ρ κ) (j : ℕ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) :
    weighted_type_sum (Λ := fun _ => κ ⊕ ρ) (beta_correction_function s I E j) τ =
      ∑ i, tau_at_kappa τ i * s.β i - ∑ i, tau_at_kappa τ i * scaled_entropy_integral (s.x i) I j := by
  simp [weighted_type_sum, Fintype.sum_sum_type, beta_correction_function, ← sum_sub_distrib, mul_sub, mul_comm]

def error_term_definition (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_function_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (coeff_sum_abbreviation s I E j n τ) - ∑ i, tau_at_kappa τ i * scaled_entropy_integral (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + fiber_weighted_sum I j)

theorem upper_bound_via_weighted_sum (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_function_structure Nat_index_type ρ κ) {j n : ℕ} (L : ℝ) {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : coeff_sum_abbreviation s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (error_term_definition φ s I j L n τ + ∑ i, tau_at_kappa τ i / n * β i) ≤ entropy_like_expression_def φ (s.replace_coefficients_basis_system_property_preservation β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.entropy_bound_with_coefficients (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (beta_correction_function (s.replace_coefficients_basis_system_property_preservation β) I E j) (pairing_map s I E j) n τ h
  rw [expansion_formula_coupling_entropy_bounds, ← unfold_indexed_norm_entropy_fiber, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [error_term_definition, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, tau_at_kappa τ i * β i - ∑ i, tau_at_kappa τ i * scaled_entropy_integral (s.x i) I j)) / _ ≤
    φ.sup_valuation_ratio (pairing_map (s.replace_coefficients_basis_system_property_preservation β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem log_growth_bound_coupling_entropy_bounds (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, quadratic_form_real_part_nonnegativity⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, quadratic_form_real_part_nonnegativity, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast quadratic_form_real_part_nonnegativity)] at hn
  exact hn.le

structure good_configuration_coupling_entropy_bounds (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_function_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : coeff_sum_abbreviation s I E j n τ ≠ 0
  top : entropy_like_expression_def φ s I j L ≤ Fintype.card ρ * (error_term_definition φ s I j L n τ + ∑ i, tau_at_kappa τ i / n * s.β i + 1 / L)

theorem existence_of_good_configuration_coupling_entropy_bounds [Nonempty ρ] (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) {s : zeta_function_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop} (hs : s.valid_basis_conditions Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, good_configuration_coupling_entropy_bounds φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : bool_or_finset_sum E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, nonvanishing_log_representation⟩ := log_growth_bound_coupling_entropy_bounds (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.common_top_time_exists (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (beta_correction_function s I E j) (nonzero_indexed_norm_entropy_fiber hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [expansion_formula_coupling_entropy_bounds, ← unfold_indexed_norm_entropy_fiber, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans nonvanishing_log_representation) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [error_term_definition, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans nonvanishing_log_representation

structure valid_coupling (v : Matrix ρ κ ℤ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = tau_at_rho τ r
  col : ∀ i, ∑ r, π r i = tau_at_kappa τ i

theorem existence_of_coupling {s : zeta_function_structure Nat_index_type ρ κ} {j n : ℕ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ} (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    ∃ π, valid_coupling s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [color_indicator, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = encode_triple s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω h_weight_2 boolean_component_weight using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (h_weight_2 m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (h_weight_2 m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => boolean_component_weight m ?_)
    rw [hm.1, hm.2, h0]
  · rw [tau_at_rho, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [tau_at_kappa, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def normalize_coupling (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section normalize_coupling
variable {s : zeta_function_structure Nat_index_type ρ κ} {j n : ℕ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem valid_coupling.row_sum_normalized_coupling (h : valid_coupling s.v τ π) (r : ρ) : ∑ i, normalize_coupling π n r i = tau_at_rho τ r / n := by
  simp only [normalize_coupling, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem valid_coupling.col_sum_normalized_coupling (h : valid_coupling s.v τ π) (i : κ) : ∑ r, normalize_coupling π n r i = tau_at_kappa τ i / n := by
  simp only [normalize_coupling, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem valid_coupling.entropy_of_normalized_coupling (h : valid_coupling s.v τ π) :
    row_marginal_entropy (normalize_coupling π n) = ∑ r, Real.negMulLog (tau_at_rho τ r / n) := by
  simp only [row_marginal_entropy, h.row_sum_normalized_coupling]

theorem valid_coupling.normalized_coupling_is_stochastic (h : valid_coupling s.v τ π) (hn : 0 < n) (h0 : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    sub_probability_distribution s.v (normalize_coupling π n) := by
  classical
  refine ⟨fun r i => by unfold normalize_coupling; positivity, fun r i boolean_component_weight => by simp [normalize_coupling, h.supp r i boolean_component_weight], ?_⟩
  simp only [h.row_sum_normalized_coupling, ← sum_div]
  rw [← Nat.cast_sum, (nonzero_index_sums h0).2, div_self (by exact_mod_cast hn.ne')]
end normalize_coupling

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
