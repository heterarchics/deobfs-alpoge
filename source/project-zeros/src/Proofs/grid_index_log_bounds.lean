module

public import Proofs.grid_index_construction
public import Proofs.bounded_index_compression_3
public import Proofs.weight_predicate_preservation
public import Proofs.exponential_band_ratio

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds

open additive_combinatorics_sieve spectral_character_approximation.subexponential_matrix spectral_character_approximation.main_sieve_estimate.bounded_index_compression spectral_character_approximation.exponential_band_ratio_monotonicity

open Classical

theorem index_bounded_by_r (η β : ℝ) (r h₀ : ℕ) (t : Fin (grid_size β r h₀)) (k : ℤ) : indexed_integer_sequence_from_grid η β r h₀ t k ≤ r :=
  bounded_by_r_bounded_index_compression η β r h₀ _ k

theorem nonzero_implies_condition {η β : ℝ} {r h₀ : ℕ} {x : Fin (ceiling_step_count β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hk : count_valid_indices η β r h₀ x k ≠ 0) : exponential_in_beta_band 1 η β k := by
  by_contra hI
  apply hk
  unfold count_valid_indices
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ν _
  simp [exponential_nilpotent, hI]

private lemma log_ratio_bound_by_linear {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    Real.log (7 / 5 * (1 + β)) - Real.log (7 / 5 * (1 - β)) ≤ 3 * β := by
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + β by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
  have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem property_holds_grid_index_bounds {η β : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    parameter_conditions η (indexed_integer_sequence_from_grid η β r h₀) := by
  intro t k kernel_nonzero_2
  obtain ⟨hk, -, he, -⟩ := index_range_and_property one_pos hη (by linarith) (nonzero_implies_condition (x := grid_index_equiv β r h₀ t) kernel_nonzero_2)
  exact ⟨hk.le, he.trans (by norm_num)⟩

theorem k_shifted_in_interval {η β β₀ : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ₀ : 3 * β ≤ β₀) (hβ' : β ≤ 1 / 500)
    (t : Fin (grid_size β r h₀)) (k : ℤ) (hk : indexed_integer_sequence_from_grid η β r h₀ t k ≠ 0) :
    0 ≤ k - log_ceiling_parameter η β ∧ (k - log_ceiling_parameter η β + 1) * η ≤ β₀ := by
  have hI := nonzero_implies_condition (x := grid_index_equiv β r h₀ t) hk
  simp only [exponential_in_beta_band, scaled_height, exponential_scale, one_mul, mul_one] at hI
  obtain ⟨h1, h2⟩ := hI
  have hP : (0 : ℝ) < 7 / 5 * (1 - β) := by nlinarith
  have log_nonneg_24 : Real.log (7 / 5 * (1 - β)) ≤ k * η := (Real.log_le_iff_le_exp hP).2 h1
  have from_membership : ((k : ℝ) + 1) * η ≤ Real.log (7 / 5 * (1 + β)) :=
    (Real.le_log_iff_exp_le (by nlinarith)).2 h2
  have transition_matrix_existence : Real.log (7 / 5 * (1 - β)) ≤ log_ceiling_parameter η β * η := by
    have := Int.le_ceil (Real.log (7 / 5 * (1 - β)) / η)
    rw [div_le_iff₀ hη] at this
    exact this
  have hle : log_ceiling_parameter η β ≤ k := by
    unfold log_ceiling_parameter
    exact Int.ceil_le.2 ((div_le_iff₀ hη).2 log_nonneg_24)
  have nonvanishing_log_representation := log_ratio_bound_by_linear hβ hβ'
  refine ⟨by omega, ?_⟩
  nlinarith

theorem nonneg_grid_index_bounds {η β : ℝ} (hη : 0 < η) (hβ' : β ≤ 1 / 500) : 0 ≤ log_ceiling_parameter η β := by
  unfold log_ceiling_parameter
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hη.le)

theorem product_eta_bounded {η β : ℝ} (hη : 0 < η) (eta_bound : η ≤ 1 / 100) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    |(log_ceiling_parameter η β : ℝ) * η| ≤ 1 := by
  have h0 := nonneg_grid_index_bounds hη hβ'
  have k_nonneg : (0 : ℝ) ≤ log_ceiling_parameter η β := by exact_mod_cast h0
  have hc := Int.ceil_lt_add_one (Real.log (7 / 5 * (1 - β)) / η)
  have hc' : (log_ceiling_parameter η β : ℝ) * η < Real.log (7 / 5 * (1 - β)) + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 5 * (1 - β) by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

private lemma floor_plus_one_le_count (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < n) :
    ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y).card : ℝ) := by
  have hfl : ⌊y⌋₊ < n := by
    have : (⌊y⌋₊ : ℝ) < n := (Nat.floor_le hy0).trans_lt hy
    exact_mod_cast this
  have hle : ⌊y⌋₊ + 1 ≤ n := hfl
  have key := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (⌊y⌋₊ + 1))))
    (t := Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y) (Fin.castLE hle)
    (fun i _ => by
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hi : (i : ℕ) ≤ ⌊y⌋₊ := Nat.lt_succ_iff.1 i.isLt
      simp only [Fin.val_castLE]
      exact (Nat.cast_le.2 hi).trans (Nat.floor_le hy0))
    (Fin.castLE_injective hle).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at key
  exact_mod_cast key

private lemma lower_bound_grid_index_bounds {η β : ℝ} {r h₀ : ℕ} (hN : large_params_struct 1 η β r 0) (x : Fin (ceiling_step_count β r + 1) × Fin (2 ^ h₀))
    (hl : ((x.1 : ℕ) : ℝ) ≤ β * ceiling_step_count β r / 20) (boolean_component_weight : ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β * r / 20 ≤ (count_valid_indices η β r h₀ x k : ℝ) := by
  have hβ := hN.beta_pos_x
  have hβ' := hN.beta_bound_4
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hy0 : 0 ≤ β * r / 20 := by positivity
  have hylt : β * r / 20 < r := by nlinarith
  have hfl : ⌊β * r / 20⌋₊ < r := by
    have : (⌊β * r / 20⌋₊ : ℝ) < r := (Nat.floor_le hy0).trans_lt hylt
    exact_mod_cast this
  have hcard : ⌊β * r / 20⌋₊ + 1 ≤ count_valid_indices η β r h₀ x k := by
    unfold count_valid_indices
    rw [← Finset.card_range (⌊β * r / 20⌋₊ + 1)]
    apply Finset.card_le_card
    intro ν hν
    rw [Finset.mem_range] at hν
    have h_digit_map : (ν : ℝ) ≤ β * r / 20 := (Nat.cast_le.2 (Nat.lt_succ_iff.1 hν)).trans (Nat.floor_le hy0)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have independent_on_Z := lower_bound_on_main_sieve_estimate (k := k) (l := (x.1 : ℕ)) (ν := ν) hN h_digit_map hl
      (by unfold scaled_height; linarith) (by unfold exponential_scale scaled_height; linarith)
    rw [← NNReal.coe_le_coe]
    push_cast
    have h2 : (0 : ℝ) ≤ 2 ^ h₀ := by positivity
    nlinarith
  have h1 : β * r / 20 < (⌊β * r / 20⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊β * r / 20⌋₊ + 1 : ℕ) : ℝ) ≤ (count_valid_indices η β r h₀ x k : ℝ) := by exact_mod_cast hcard
  push_cast at h2
  linarith

private lemma average_lower_bound_cubic {η β : ℝ} {r h₀ : ℕ} (hN : large_params_struct 1 η β r 0) (hh : 2 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β ^ 3 * r / 112000 ≤ (∑ t, (indexed_integer_sequence_from_grid η β r h₀ t k : ℝ)) / grid_size β r h₀ := by
  have hβ := hN.beta_pos_x
  have hβ' := hN.beta_bound_4
  have hsum : ∑ t, (indexed_integer_sequence_from_grid η β r h₀ t k : ℝ) = ∑ x, (count_valid_indices η β r h₀ x k : ℝ) :=
    Equiv.sum_comp (grid_index_equiv β r h₀) (fun x => (count_valid_indices η β r h₀ x k : ℝ))
  rw [hsum]
  set n := ceiling_step_count β r with hn
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
  set A := Finset.univ.filter fun l : Fin (n + 1) => ((l : ℕ) : ℝ) ≤ β * n / 20 with hA
  set B := Finset.univ.filter fun v : Fin (2 ^ h₀) => ((v : ℕ) : ℝ) ≤ β * 2 ^ h₀ / 70 - 1 with hB
  have hermitian_matrix_eq := floor_plus_one_le_count (n + 1) (y := β * n / 20) (by positivity) (by push_cast; nlinarith)
  have h_nonvanishing_5 := floor_plus_one_le_count (2 ^ h₀) (y := β * 2 ^ h₀ / 70 - 1) (by linarith) (by push_cast; nlinarith)
  rw [← hA] at hermitian_matrix_eq
  rw [← hB] at h_nonvanishing_5
  push_cast at hermitian_matrix_eq h_nonvanishing_5
  have hfA := Nat.lt_floor_add_one (β * n / 20)
  have floor_nonneg_2 : (0 : ℝ) ≤ ⌊β * n / 20⌋₊ := Nat.cast_nonneg _
  have hfB := Nat.lt_floor_add_one (β * 2 ^ h₀ / 70 - 1)
  have hA' : β * (n + 1) / 40 ≤ (A.card : ℝ) := by nlinarith
  have hB' : β * 2 ^ h₀ / 140 ≤ (B.card : ℝ) := by nlinarith
  have hD : ∀ x ∈ A ×ˢ B, β * r / 20 ≤ (count_valid_indices η β r h₀ x k : ℝ) := fun x hx => by
    rw [Finset.mem_product] at hx
    have h1 := (Finset.mem_filter.1 hx.1).2
    have h2 := (Finset.mem_filter.1 hx.2).2
    exact lower_bound_grid_index_bounds hN x h1 (by linarith) hk hk'
  have hS : ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x, (count_valid_indices η β r h₀ x k : ℝ) := by
    calc ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x ∈ A ×ˢ B, (count_valid_indices η β r h₀ x k : ℝ) := by
          have := Finset.card_nsmul_le_sum (A ×ˢ B) (fun x => (count_valid_indices η β r h₀ x k : ℝ)) (β * r / 20) hD
          simpa [nsmul_eq_mul] using this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.card_product] at hS
  push_cast at hS
  have hN' : (grid_size β r h₀ : ℝ) = (n + 1) * 2 ^ h₀ := by simp only [grid_size]; push_cast; ring
  rw [hN', le_div_iff₀ (by positivity)]
  have hr0 : (0 : ℝ) ≤ β * r / 20 := by positivity
  calc β ^ 3 * r / 112000 * ((n + 1) * 2 ^ h₀)
        = (β * (n + 1) / 40) * (β * 2 ^ h₀ / 140) * (β * r / 20) := by ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * (β * r / 20) := by gcongr
    _ ≤ _ := hS

theorem quartic_lower_bound_sum : ∃ c : ℝ, 0 < c ∧ ∀ {η β₀ : ℝ} {r h₀ : ℕ}, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η →
    η ≤ β₀ ^ 2 / 10 ^ 6 → 10 ^ 6 / β₀ ≤ r → 10 ^ 6 / β₀ ≤ 2 ^ h₀ →
    c * β₀ ^ 4 * r ≤ η * ∑ k ∈ Finset.Ico (log_ceiling_parameter η (beta_threshold β₀)) (log_ceiling_parameter η (beta_threshold β₀) + ⌈β₀ / η⌉),
      (∑ t, (indexed_integer_sequence_from_grid η (beta_threshold β₀) r h₀ t k : ℝ)) / grid_size (beta_threshold β₀) r h₀ := by
  refine ⟨1 / 10 ^ 10, by norm_num, ?_⟩
  intro η β₀ r h₀ h0 h1 hη eta_bound hr hh
  have hb1 : β₀ / 5 ≤ beta_threshold β₀ := le_min (by linarith) (by linarith)
  have hb2 : 3 * beta_threshold β₀ ≤ β₀ := by
    have := min_le_left (β₀ / 3) (1 / 500)
    unfold beta_threshold
    linarith
  have h_growth_bound_13 : beta_threshold β₀ ≤ 1 / 500 := min_le_right _ _
  set β := beta_threshold β₀ with h_degree_bound_27
  have hβ : 0 < β := by linarith
  have hsq : β₀ ^ 2 ≤ β₀ / 100 := by nlinarith
  have h_vanishing : η ≤ β / 100 := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ 10 ^ 6 / β₀ := (one_le_div h0).2 (by linarith)
    exact_mod_cast this.trans hr
  have hN : large_params_struct 1 η β r 0 := ⟨one_pos, hβ, by linarith, hη, h_vanishing, hr1, le_rfl⟩
  have h_infimum : 2 ≤ β * 2 ^ h₀ / 70 := by
    have reduction_coordinate_height_dichotomy : 10 ^ 6 ≤ β₀ * (2 : ℝ) ^ h₀ := by
      rw [div_le_iff₀ h0] at hh
      linarith
    have := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ 2 ^ h₀ by positivity)
    nlinarith
  set x := β / 20 with hx
  have hx0 : 0 < x := by positivity
  have valuation_ring_hom_prop : x ≤ 1 / 10000 := by linarith
  set alternating_form_structure := Real.log (7 / 5 * (1 - x)) with h_analytic_on_ball
  set sum_type_with_bool_pair := Real.log (7 / 5 * (1 + x)) with h_good_structure_bound
  set h_zero_smul := Real.log (7 / 5 * (1 - β)) with l_pos
  set ceiling_quotient_formula : ℤ := ⌈alternating_form_structure / η⌉ with from_membership
  set m : ℕ := ⌊β / 40 / η⌋₊ with hm
  set drop_first_var_aeval := log_ceiling_parameter η β with transition_matrix_existence
  have h_linear_map : alternating_form_structure + 3 * β / 40 ≤ sum_type_with_bool_pair := by
    rw [h_analytic_on_ball, h_good_structure_bound, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + x by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have eval_rename_sum_inr_eq_aeval_map : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h_form_bound : alternating_form_structure ≤ h_zero_smul + 2 * β := by
    rw [h_analytic_on_ball, l_pos, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have eval_rename_sum_inr_eq_aeval_map : (1 - β)⁻¹ ≤ 1 + 2 * β := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h_form_le_bound : alternating_form_structure ≤ ceiling_quotient_formula * η := by
    have := Int.le_ceil (alternating_form_structure / η)
    rwa [div_le_iff₀ hη] at this
  have ceiling_quotient_lt_sum : (ceiling_quotient_formula : ℝ) * η < alternating_form_structure + η := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (alternating_form_structure / η)) hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_bound_le_3 : h_zero_smul ≤ drop_first_var_aeval * η := by
    have := Int.le_ceil (h_zero_smul / η)
    rwa [div_le_iff₀ hη] at this
  have h_upper_bound : (m : ℝ) * η ≤ β / 40 := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have h_bound_48 : β / 40 - η ≤ (m : ℝ) * η := by
    have := Nat.sub_one_lt_floor (β / 40 / η)
    have := mul_lt_mul_of_pos_right this hη
    rw [sub_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    linarith
  have drop_first_le_ceil : drop_first_var_aeval ≤ ceiling_quotient_formula := by
    rw [transition_matrix_existence, from_membership]
    unfold log_ceiling_parameter
    exact Int.ceil_mono ((div_le_div_iff_of_pos_right hη).2
      (Real.log_le_log (by linarith) (by linarith)))
  have multi_index_state_construction : ceiling_quotient_formula + m ≤ drop_first_var_aeval + ⌈β₀ / η⌉ := by
    have hasFDeriv_re_of_hasDerivAt : ((ceiling_quotient_formula + m - drop_first_var_aeval : ℤ) : ℝ) ≤ β₀ / η := by
      rw [le_div_iff₀ hη]
      push_cast
      rw [sub_mul, add_mul]
      linarith
    have := hasFDeriv_re_of_hasDerivAt.trans (Int.le_ceil (β₀ / η))
    have : ceiling_quotient_formula + m - drop_first_var_aeval ≤ ⌈β₀ / η⌉ := by exact_mod_cast this
    omega
  have hsub : Finset.Ico ceiling_quotient_formula (ceiling_quotient_formula + m) ⊆ Finset.Ico drop_first_var_aeval (drop_first_var_aeval + ⌈β₀ / η⌉) := Finset.Ico_subset_Ico drop_first_le_ceil multi_index_state_construction
  have hT : ∀ k ∈ Finset.Ico ceiling_quotient_formula (ceiling_quotient_formula + m),
      β ^ 3 * r / 112000 ≤ (∑ t, (indexed_integer_sequence_from_grid η β r h₀ t k : ℝ)) / grid_size β r h₀ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h_ker_finrank_eq : (ceiling_quotient_formula : ℝ) ≤ k := by exact_mod_cast hk.1
    have km1_r_le_a : (k : ℝ) + 1 ≤ ceiling_quotient_formula + m := by
      have : k + 1 ≤ ceiling_quotient_formula + m := hk.2
      exact_mod_cast this
    refine average_lower_bound_cubic hN h_infimum ?_ ?_
    · refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right h_ker_finrank_eq hη.le
      linarith
    · refine (Real.le_log_iff_exp_le (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right km1_r_le_a hη.le
      rw [add_mul] at this
      linarith
  have hS1 := Finset.card_nsmul_le_sum _ _ _ hT
  rw [Int.card_Ico, show ceiling_quotient_formula + (m : ℤ) - ceiling_quotient_formula = m by ring, Int.toNat_natCast, nsmul_eq_mul] at hS1
  have hS2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (∑ t, (indexed_integer_sequence_from_grid η β r h₀ t k : ℝ)) / grid_size β r h₀) (fun _ _ _ => by positivity)
  have hS := hS1.trans hS2
  have hB : 0 ≤ β ^ 3 * r / 112000 := by positivity
  have h4 : (β₀ / 5) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by positivity) hb1 4
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have height_upper_bound_2 := mul_le_mul_of_nonneg_right h4 hr0
  calc 1 / 10 ^ 10 * β₀ ^ 4 * r ≤ (3 * β / 200) * (β ^ 3 * r / 112000) := by nlinarith
    _ ≤ ((m : ℝ) * η) * (β ^ 3 * r / 112000) := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = η * ((m : ℝ) * (β ^ 3 * r / 112000)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hη.le

theorem bounds_grid_index_bounds {β₀ : ℝ} (h0 : 0 < β₀) (h1 : β₀ ≤ 1 / 100) :
    β₀ / 5 ≤ beta_threshold β₀ ∧ 3 * beta_threshold β₀ ≤ β₀ ∧ beta_threshold β₀ ≤ 1 / 500 := by
  unfold beta_threshold
  refine ⟨le_min (by linarith) (by linarith), ?_, min_le_right _ _⟩
  have := min_le_left (β₀ / 3) (1 / 500)
  linarith

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds
