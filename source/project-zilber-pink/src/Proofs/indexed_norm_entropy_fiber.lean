module

public import Proofs.coefficient_beta_corrections
public import Proofs.prime_sum_log_bound
import Proofs.entropy_integral_bound
import Proofs.abs_coefficient_sum_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open entropy_determinant_bounds
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  {I : Finset Nat_index_type} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem operator_decomposition_indexed_norm_entropy_fiber (s : zeta_measure_structure Nat_index_type ρ κ) (j : ℕ) : beta_minus_scaled_x_function s I E j = fun v a => beta_correction_function s I E j v a.1 := by
  funext v a
  rcases v with (_ | _) | _ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

theorem polynomial_nonvanishing_indexed_norm_entropy_fiber [Nonempty ρ] {s : zeta_measure_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop} (hs : s.is_basis_x Q) {j : ℕ}
    (hj : #I ≤ j) :
    scaled_indicator s I E j ≠ 0 := by
  intro h0
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := evaluation_continuity_factorization.omega_S_nonempty hj
  have := congrFun h0 (encode_triple s I E j r i ω)
  rw [coordinate_extraction, hi r] at this
  simp at this

theorem polynomial_integrable_indexed_norm_entropy_fiber (s : zeta_measure_structure Nat_index_type ρ κ) (j : ℕ) : Integral (scaled_indicator s I E j) :=
  coordinate_map_is_integral

theorem nonzero_multiset_sums_to_n {s : zeta_measure_structure Nat_index_type ρ κ} {j n : ℕ} {τ} (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    ∑ i, tau_at_kappa τ i = n ∧ ∑ r, tau_at_rho τ r = n := by
  obtain ⟨r, i, -, ho⟩ := nonzero_determinant_exists_decomposition h
  exact ⟨by rw [← ho.vec_single_of_vanishing, multiset_cardinality_eq_n], by rw [← ho.row, multiset_cardinality_eq_n]⟩

private def sum_abs_finset (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem finset_max_nonneg (E : Finset ℝ) : 0 ≤ sum_abs_finset E :=
  sum_nonneg fun e _ => abs_nonneg e

private theorem element_le_max {e : ℝ} (he : e ∈ E) : e ≤ sum_abs_finset E :=
  (le_abs_self e).trans (single_le_sum (f := fun e => |e|) (fun e _ => abs_nonneg e) he)

theorem flat_approximation_bound_indexed_norm_entropy_fiber_3 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.eval_subst_valuation (test_vector E j L) ∧ Flat.eval_subst_valuation (test_vector E j L) ≤ L + K * log_ratio_expr j := by
  refine ⟨Real.pi * sum_abs_finset E, fun j L hL => ?_⟩
  have hw : 0 ≤ log_ratio_expr j := Real.sqrt_nonneg _
  have hδ := mul_nonneg (finset_max_nonneg E) hw
  have product_in_graded_ideal : dist (0 : grid_pair) !₂[0, L] = L := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq hL]
  have hp := length_two_points (0 : grid_pair) !₂[0, L]
  rw [eq_range, product_in_graded_ideal] at hp
  rw [eq_range]
  refine ⟨product_in_graded_ideal.symm.le.trans (dist_le_diameter_indexed_norm_entropy_fiber_3 (Set.finite_range _).isBounded ⟨.inl false, rfl⟩
    ⟨.inl true, rfl⟩), ?_⟩
  have := diameter_approx_bound_indexed_norm_entropy_fiber_3 (K := Set.range (test_vector E j L))
    (Set.finite_range ![0, !₂[0, L]]).isBounded hδ ?_
  · linarith
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨_, ⟨0, rfl⟩, by simpa [test_vector] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [test_vector] using hδ⟩
  · refine ⟨_, ⟨0, rfl⟩, ?_⟩
    simpa [test_vector, EuclideanSpace.norm_eq, Fin.sum_univ_two, 
      Real.sqrt_sq (mul_nonneg (hE e e.2).le hw)] using
      mul_le_mul_of_nonneg_right (element_le_max e.2) hw

section round_gamma_bounds
variable {s : zeta_measure_structure Nat_index_type ρ κ} {j n : ℕ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

private theorem scaled_multiset_property (hs : s.is_basis_x (modular_action_structure I E)) (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    symmetric_function_structure (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * log_ratio_expr j) (sum_abs_finset E * log_ratio_expr j)
      (stabilizer_subgroup_entropy_determinant_bounds_3 (coeff_sum_abbreviation s I E j n τ)) (stabilizer_eval_hom_entropy_determinant_bounds_3 _) := by
  obtain ⟨-, i, -, -⟩ := nonzero_determinant_exists_decomposition h
  exact monotone_bound_with_nonzero_condition (fun c => (hs.1 c).2.1.mono) (finset_max_nonneg E)
    (fun e he => ⟨((hs.1 (i ⟨0, hn⟩)).2.2.1 e he).le, element_le_max he⟩) h

private theorem log_card_gap_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl false) ≤
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) := by
  linarith [weight_bound_with_card hn h, entropy_lower_bound_entropy_determinant_bounds h]

private def main_constant (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset Nat_index_type) (E : Finset ℝ) : ℝ :=
  sum_abs_finset E ^ 2 * (2 * (Real.log (Fintype.card (indexed_fin_tuple I)) + Real.log (Fintype.card ρ) +
    Real.log (Fintype.card κ)))

private theorem scaled_evaluation_upper_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) (b : Bool) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl b) * (sum_abs_finset E * log_ratio_expr j) ^ 2 ≤ main_constant ρ κ I E * n := by
  have h1 := Real.log_natCast_nonneg (Fintype.card ρ)
  have h2 := Real.log_natCast_nonneg (Fintype.card κ)
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL : log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl b) ≤
      n * (transfer_structure_linear_algebra_transfer I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    cases b
    · linarith [weight_bound_with_card hn h, mul_nonneg hn' h1]
    · linarith [entropy_bound_log_card_entropy_determinant_bounds hn h, mul_nonneg hn' h2]
  have hc : 0 ≤ (n : ℝ) * sum_abs_finset E ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (weighted_sq_log_bound I j) hc
  have h4 := mul_le_mul_of_nonneg_left (sq_le_two_entropy_determinant_bounds_3 j) (mul_nonneg hc (add_nonneg h1 h2))
  have h5 := mul_le_mul_of_nonneg_right hL (sq_nonneg (sum_abs_finset E * log_ratio_expr j))
  unfold main_constant
  linarith

private theorem upper_bound_on_entropy_like_function (hs : s.is_basis_x (modular_action_structure I E)) (hn : 0 < n)
    (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    integrated_entropy_bound (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * log_ratio_expr j) ≤
      ∑ c, tau_at_kappa τ c * weighted_integral (s.x c) I j + sum_abs_finset E * Real.log (Fintype.card κ) * n :=
  weighted_sum_upper_bound_entropy_determinant_bounds (fun c => (hs.1 c).2.1) (finset_max_nonneg E) (fun _ he => element_le_max he) hn h

private theorem existence_of_constant_for_main_estimate_indexed_norm_entropy_fiber (hs : s.is_basis_x (modular_action_structure I E)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → coeff_sum_abbreviation s I E j n τ ≠ 0 →
    n * L * (transfer_structure_linear_algebra_transfer I j + Real.log (Fintype.card ρ)) + ∑ i, tau_at_kappa τ i * weighted_integral (s.x i) I j - D ≤ f →
    section_data (coeff_sum_abbreviation s I E j n τ) (test_vector E j L) (f - 1)
      (log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) - K * (D + n) / L) := by
  have hc := Real.log_natCast_nonneg (Fintype.card κ)
  have hM := finset_max_nonneg E
  have hQ : 0 ≤ main_constant ρ κ I E := by unfold main_constant; positivity
  have combined_geometry_hyp := mul_nonneg hM hc
  refine ⟨4 * (1 + sum_abs_finset E * Real.log (Fintype.card κ) + Real.log (Fintype.card κ) +
    main_constant ρ κ I E), by linarith, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h_log_height_bound_2 := (scaled_multiset_property hs hn h).perturbed_point (D := D + sum_abs_finset E * Real.log (Fintype.card κ) * n + 1)
    (δ := n * Real.log (Fintype.card κ)) (Q := main_constant ρ κ I E * n) hL
    (by nlinarith [mul_nonneg combined_geometry_hyp (Nat.cast_nonneg (α := ℝ) n)]) (by positivity) (log_card_gap_bound hn h)
    (scaled_evaluation_upper_bound hn h)
  rw [← scaled_finset_sum_identity E j L] at h_log_height_bound_2
  have h2 := mul_le_mul_of_nonneg_left (entropy_bound_log_card_entropy_determinant_bounds hn h) (by linarith : (0 : ℝ) ≤ L)
  have h3 := upper_bound_on_entropy_like_function hs hn h
  intro G hG A _ _ _ k
  refine le_trans ?_ (h_log_height_bound_2 G (by linarith) A k)
  gcongr _ + (_ - ?_ / _) * _
  all_goals nlinarith [nonneg_indexed_norm_entropy_fiber_4 k, mul_nonneg combined_geometry_hyp hD, mul_nonneg hc hD, mul_nonneg hQ hD]

end round_gamma_bounds

theorem flat_function_upper_bound {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) :
    ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → coeff_sum_abbreviation s I E j n τ ≠ 0 →
    G.val (approx_of_leq_R (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) ≤
      n * L * (transfer_structure_linear_algebra_transfer I j + ∑ r, Real.negMulLog (tau_at_rho τ r / n)) +
        ∑ i, tau_at_kappa τ i * weighted_integral (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + sum_abs_finset E * Real.log (Fintype.card κ) +
    main_constant ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  have h1 := (scaled_multiset_property hs hn h).flat_val_bound_under_symmetric_structure G hL
  rw [← scaled_finset_sum_identity E j L] at h1
  have h2 := mul_le_mul_of_nonneg_left (entropy_bound_neg_mul_log hn h) (by linarith : (0 : ℝ) ≤ L)
  linarith [log_card_gap_bound hn h, upper_bound_on_entropy_like_function hs hn h, scaled_evaluation_upper_bound hn h false]

open Classical in
private theorem sum_of_logs_bounded_by_height (C : minimal_flat_with_liouville_property) {E : Type} [Fintype E] [DecidableEq E]
    {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    {y : Bool ⊕ E → grid_pair} {j h : ℝ} (hj : 0 ≤ j) (hy : 0 < Flat.eval_subst_valuation y)
    (h_log_height_bound_2 : section_data T y (C.F.val (approx_of_leq_R T y) - 1) (log_fiber_cardinality T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (approx_of_leq_R T y) - cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ (Flat.eval_subst_valuation y) T y) ≤ h + j :=
  prime_sum_log_bound_v2 C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    (fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩) one_pos hj le_rfl hy h_log_height_bound_2
    (fun a => hh a _ fun _ hx => (mem_filter.1 hx).2) S hS

theorem main_theorem_with_prime_sum_bound (C : minimal_flat_with_liouville_property) {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → coeff_sum_abbreviation s I E j n τ ≠ 0 →
      n * L * (transfer_structure_linear_algebra_transfer I j + Real.log (Fintype.card ρ)) + ∑ i, tau_at_kappa τ i * weighted_integral (s.x i) I j - D ≤
        C.F.val (approx_of_leq_R (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = tau_at_rho τ r) ∧
        (∀ i, ∑ r, π r i = tau_at_kappa τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (approx_of_leq_R (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) -
          cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ (Flat.eval_subst_valuation (test_vector E j L)) (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (tau_at_rho τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK0, hK⟩ := existence_of_constant_for_main_estimate_indexed_norm_entropy_fiber hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r₀, i₀, ho, hb⟩ := nonzero_coefficient_exp_bound hn h
  have height_bound_bilinear (r : ρ) : ∑ i, joint_multiplicity r₀ i₀ r i = tau_at_rho τ r :=
    (joint_multiplicity_marginal_first r₀ i₀ r).trans (congrFun ho.row r)
  refine ⟨joint_multiplicity r₀ i₀, fun r i boolean_component_weight => joint_multiplicity_zero_iff.2 fun k hk hik => ho.ne k (hk ▸ hik ▸ boolean_component_weight),
    height_bound_bilinear, fun i => (joint_multiplicity_marginal_second r₀ i₀ i).trans (congrFun ho.vec_single_of_vanishing i), fun S hS => ?_⟩
  obtain ⟨_, hV⟩ := flat_approximation_bound_indexed_norm_entropy_fiber_3 fun e he => (hs.1 (i₀ ⟨0, hn⟩)).2.2.1 e he
  have l_pos : (0 : ℝ) < L := by linarith
  have h_clearable_product := add_nonneg hD n.cast_nonneg
  have h1 := sum_of_logs_bounded_by_height C determinant_map_is_integral h (div_nonneg (mul_nonneg hK0 h_clearable_product) l_pos.le)
    (by linarith [(hV j L l_pos.le).1]) (hK j n L D _ τ hL hn hD h hf) hb S hS
  simp only [conditional_mutual_info_like, abs_value_of_component, height_bound_bilinear] at h1
  simp only [add_mul, add_div]
  linarith [mul_nonneg hK0 (Real.log_nonneg (by simp : (1 : ℝ) ≤ n + 1)),
    div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ρ * Fintype.card κ) h_clearable_product) l_pos.le]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
