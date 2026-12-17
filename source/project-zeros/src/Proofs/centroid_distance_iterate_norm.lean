module

public import Proofs.weight_sieve_construction
public import Proofs.predicate_height_bounds
public import Proofs.rational_approximation_bounds_4
public import Proofs.product_barycenter_decomposition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.combinatorial_identities_and_iterate_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.Filter spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_construction_estimates

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem sum_complement_equals_choose_two (r : ℕ) :
    ∑ l : Fin (r + 1), ((r - (l : ℕ) : ℕ) : ℝ) = (((r + 1).choose 2 : ℕ) : ℝ) := by
  have h : ∑ l : Fin (r + 1), (r - (l : ℕ)) = (r + 1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => r - l) (r + 1)]
    have h1 := Finset.sum_range_reflect (fun l => l) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.choose_two_right]
  exact_mod_cast h

private theorem choose_two_double_equals_product (r : ℕ) : (((r + 1).choose 2 : ℕ) : ℝ) * 2 = r * (r + 1) := by
  have h1 : (r + 1).choose 2 = ∑ i ∈ Finset.range (r + 1), i := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  have h2 : (r + 1).choose 2 * 2 = (r + 1) * r := by
    rw [h1, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have h3 : ((((r + 1).choose 2 * 2 : ℕ)) : ℝ) = (((r + 1) * r : ℕ) : ℝ) := by rw [h2]
  push_cast at h3
  linarith

private theorem product_metric_triangle {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private theorem scalar_mul_preserves_vanishing {Γ : Type} {Z : product_finite_type → Γ} {a : w.A.M.F} (h : probabilistic_independence_bounds.stabilizer_of_coloring Z a ∧ a.step_mean = 0) (c : ℝ≥0) :
    probabilistic_independence_bounds.stabilizer_of_coloring Z (c • a) ∧ (c • a).step_mean = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h.2, mul_zero]

private theorem sum_zero_is_zero_group_action_rational_approximation {ι : Type} (s : Finset ι) : span_of_finset_pairwise s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact normed_smul_metric_space.op_zero_right 0

theorem iterate_boxed_property {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) {r : ℕ} (hr1 : 1 ≤ r) {q : ℕ} [NeZero q]
    {y : approximation_data_field_sieve_construction w (Box fun _ : σ => q)} {R D o : ℝ} (r_nonneg : 0 ≤ R) (hD0 : 0 ≤ D) (h_o_nonneg : 0 ≤ o)
    (hR : ((r : ℝ) + 1) ^ 2 * (R + 1) ≤ S₁)
    (hD : ((r : ℝ) + 1) ^ 2 * (D + S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (lift_box_element r y) (((r : ℝ) + 1) ^ 2 * (R + δ))
      (((r + 1).choose 2 : ℕ) * D + ((r : ℝ) + 1) ^ 2 * S₁ ^ 6 * Real.log S) (((r : ℝ) + 1) ^ 2 * (o + δ)) := by
  have hS := hr.s_lower_bound_2
  have hS₁ := hr.h_height_lower_bound_2
  have h_s1_le_s := hr.s_one_le_s
  have hδ1 := hr.delta_le_one_3
  have h_s1_nonneg : (0 : ℝ) < S₁ := by linarith
  have h_delta_nonneg_3 : 0 ≤ δ := le_trans (one_div_nonneg.2 h_s1_nonneg.le) hr.delta_lower_bound
  have h_delta_le_s : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_s1_nonneg h_s1_le_s) hr.delta_lower_bound
  have nonvanishing_log_representation : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have block_decomp_2 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) nonvanishing_log_representation
  have h_rprime_le_card : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set n : ℝ := (r : ℝ) + 1 with hn
  set C : ℝ := (((r + 1).choose 2 : ℕ) : ℝ) with h_c_def_3
  have implication_chain : C * 2 = r * n := choose_two_double_equals_product r
  have valuation_compat_3 : 0 ≤ C := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by linarith
  have hrn : (r : ℝ) ≤ n := by linarith
  have hc_le_n : C ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hrn quadratic_form_real_part_nonnegativity]
  have hn2 : n + 1 ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith) quadratic_form_real_part_nonnegativity]
  have hn1 : 1 ≤ n ^ 2 := by linarith
  have h_r_le_n_sq : (r : ℝ) ≤ n ^ 2 := by linarith
  have hR' : n ^ 2 * R + n ^ 2 ≤ S₁ := by linarith [hR]
  have hD' : n ^ 2 * D + n ^ 2 * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by linarith [hD]
  have n_sq_le_s1 : n ^ 2 ≤ S₁ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) r_nonneg]
  set c : Fin (r + 1) → ℝ≥0 := fun l => (((r - (l : ℕ) : ℕ)) : ℝ≥0) with hc
  have hcR : ∀ l, (c l : ℝ) = ((r - (l : ℕ) : ℕ) : ℝ) := fun l => NNReal.coe_natCast _
  have hc0 : ∀ l, (0 : ℝ) ≤ c l := fun l => (c l).2
  have h_basis_ext : ∀ l, (c l : ℝ) ≤ r := fun l => by rw [hcR]; exact_mod_cast Nat.sub_le _ _
  have hcs : ∑ l, (c l : ℝ) = C := by simp only [hcR]; exact sum_complement_equals_choose_two r
  have hcard : ((Finset.univ : Finset (Fin (r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hnR := mul_le_mul_of_nonneg_right hn1 r_nonneg
  have h_n_le_d := mul_le_mul_of_nonneg_right hn1 hD0
  have scaled_bound_lower := mul_le_mul_of_nonneg_right hn1 block_decomp_2
  have h_main_bound_5 : R ≤ S₁ := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) r_nonneg]
  have h_last_hyp_2 : D ≤ S / 10 ^ 9 := by linarith
  have h_inv_bound : S / 10 ^ 9 ≤ S := by linarith
  have height_bound_bilinear : ∀ l, shift_invariance_bounds (y.smul (c l)) (c l * R + δ) (c l * D + S₁ ^ 6 * Real.log S) (c l * o + δ) :=
    fun l => predicate_smul_bound hr (c l) (by linarith [h_basis_ext l]) h_main_bound_5 h_last_hyp_2 h
  show shift_invariance_bounds (preimage_2 (swap_product_indices_equiv σ r q) (matrix_word_data.equiv_is_valid _) (approximation_data_field_sieve_construction.iInf_mem_x fun l : Fin (r + 1) => approximation_data_field_sieve_construction.smul (c l) y)) _ _ _
  apply predicate_preserved_under_map
  intro X hX
  have hU := (indep_pi_iff (E := fun l ω => X ω l)).1 hX
  choose u hu hdu using fun l => height_bound_bilinear l _ (hU.1 l)
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  have h_lambda_nonneg_2 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, boolean_component_weight, h_forall_k_j, -⟩ := rat_approx_finite_set w.f_prime_additive ω hS h_delta_le_s hδ1 Finset.univ (by rw [hcard]; linarith)
    (u := u) (R := fun l => (c l : ℝ) * R + δ) (B := fun l => (c l : ℝ) * D + S₁ ^ 6 * Real.log S)
    (fun l _ => hu l)
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((h_basis_ext l).trans h_r_le_n_sq) r_nonneg])
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((h_basis_ext l).trans h_r_le_n_sq) hD0]) h_lambda_nonneg_2
  have h_rs_bound : ∑ l, ((c l : ℝ) * R + δ) = C * R + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsB : ∑ l, ((c l : ℝ) * D + S₁ ^ 6 * Real.log S) = C * D + n * (S₁ ^ 6 * Real.log S) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hso : ∑ l, ((c l : ℝ) * o + δ) = C * o + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [h_rs_bound, hsB, hcard] at boolean_component_weight
  refine ⟨v, boolean_component_weight.mono ?_ ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hc_le_n r_nonneg, mul_le_mul_of_nonneg_right hn2 h_delta_nonneg_3]
  · have h5 : (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 6 := by
      have h_rank_bound : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
      calc (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 5 * S₁ := mul_le_mul_of_nonneg_right h_rank_bound h_s1_nonneg.le
        _ = S₁ ^ 6 := by ring
    have h_sum_bound_23 : C * R + n * δ + 1 ≤ S₁ := by
      linarith [mul_le_mul_of_nonneg_right hc_le_n r_nonneg, mul_le_mul_of_nonneg_left hδ1 quadratic_form_real_part_nonnegativity]
    have hk : 2 * 10 ^ 5 * (C * R + n * δ + 1) ≤ r * S₁ ^ 6 := by
      linarith [mul_le_mul_of_nonneg_right h_rprime_le_card (by positivity : (0 : ℝ) ≤ S₁ ^ 6)]
    have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg quadratic_form_real_part_nonnegativity nonvanishing_log_representation)
    have e : n ^ 2 * S₁ ^ 6 * Real.log S = n * (S₁ ^ 6 * Real.log S) + n * Real.log S * (r * S₁ ^ 6) := by
      rw [hn]; ring
    linarith
  · change dist v (span_of_finset_pairwise Finset.univ fun l => (approximation_data_field_sieve_construction.smul (c l) y).Y fun o => X o l) ≤ _
    have hd := product_metric_triangle Finset.univ u fun l => (approximation_data_field_sieve_construction.smul (c l) y).Y fun o => X o l
    have hd' : ∑ l, dist (u l) ((approximation_data_field_sieve_construction.smul (c l) y).Y fun o => X o l) ≤ C * o + n * δ := by
      rw [← hso]; exact Finset.sum_le_sum fun l _ => hdu l
    calc _ ≤ dist v (span_of_finset_pairwise Finset.univ u) + dist (span_of_finset_pairwise Finset.univ u)
          (span_of_finset_pairwise Finset.univ fun l => (approximation_data_field_sieve_construction.smul (c l) y).Y fun o => X o l) := dist_triangle _ _ _
      _ ≤ δ + (C * o + n * δ) := add_le_add h_forall_k_j (hd.trans hd')
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hc_le_n h_o_nonneg, mul_le_mul_of_nonneg_right hn2 h_delta_nonneg_3]

theorem iterate_norm_bound_combinatorial_identities_and_iterate_bounds (r : ℕ) {q : ℕ} [NeZero q] (y : approximation_data_field_sieve_construction w (Box fun _ : σ => q)) :
    y_common_value (lift_box_element r y) ≤ Real.sqrt ((r : ℝ) ^ 3) * y_common_value y := by
  have hy0 : 0 ≤ y_common_value y := by
    unfold y_common_value
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : product_finite_type → Box (fun _ : σ × Fin (r + 1) => q), uniform_random_variable X
  · obtain ⟨X, hX⟩ := hex
    have hX' : uniform_random_variable fun ω => swap_product_indices_equiv σ r q (X ω) :=
      composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid _) X hX
    have hU := (indep_pi_iff (E := fun l ω => swap_product_indices_equiv σ r q (X ω) l)).1 hX'
    have hx : ∀ l : Fin (r + 1),
        probabilistic_independence_bounds.stabilizer_of_coloring (fun ω => swap_product_indices_equiv σ r q (X ω) l)
          ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l) ∧
        ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l).step_mean = 0 :=
      fun l => scalar_mul_preserves_vanishing ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (r + 1),
        probabilistic_independence_bounds.stabilizer_of_coloring (fun ω => swap_product_indices_equiv σ r q (X ω) l) (0 : w.A.M.F) ∧ (0 : w.A.M.F).step_mean = 0 :=
      fun l => ⟨fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩
    have hb := (product_dist_and_barycenter w.A hU.2 hx hx0).1
    rw [sum_zero_is_zero_group_action_rational_approximation] at hb
    rw [y_common_value_witness _ X hX]
    change norm_from_origin (span_of_finset_pairwise Finset.univ fun l : Fin (r + 1) =>
      (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l) ≤ _
    have log_height_bound : ∀ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l) 0 ^ 2 ≤
          (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) * y_common_value y ^ 2 := by
      intro l
      have e1 : dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l) 0 =
          ((r - (l : ℕ) : ℕ) : ℝ) * y_common_value y := by
        have hs := normed_smul_metric_space.norm_smul_nnreal (((r - (l : ℕ) : ℕ) : ℝ≥0)) (y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l)
        rw [NNReal.coe_natCast] at hs
        rw [y_common_value_witness y _ (hU.1 l)]
        exact hs
      rw [e1]
      have hc0 : (0 : ℝ) ≤ ((r - (l : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_basis_ext : ((r - (l : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
      have hn2 : 0 ≤ y_common_value y ^ 2 := sq_nonneg _
      have : ((r - (l : ℕ) : ℕ) : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) ≤ (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h_basis_ext hc0
      nlinarith
    have hsum : ∑ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l) 0 ^ 2 ≤
        (r : ℝ) ^ 3 * y_common_value y ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => log_height_bound l).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_complement_equals_choose_two]
      have hC := choose_two_double_equals_product r
      have hn2 : 0 ≤ y_common_value y ^ 2 := sq_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have key : (r : ℝ) * (((r + 1).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp
        · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
          have e : (r : ℝ) * ((((r + 1).choose 2 : ℕ) : ℝ) * 2) = (r : ℝ) * ((r : ℝ) * (r + 1)) := by rw [hC]
          have hp : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith
      exact mul_le_mul_of_nonneg_right key hn2
    have h_cubic_identity_2 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
    calc norm_from_origin (span_of_finset_pairwise Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l)
        ≤ |dist (span_of_finset_pairwise Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => swap_product_indices_equiv σ r q (X ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt ((r : ℝ) ^ 3 * y_common_value y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((r : ℝ) ^ 3) * y_common_value y := by rw [Real.sqrt_mul h_cubic_identity_2, Real.sqrt_sq hy0]
  · have h0 : y_common_value (lift_box_element r y) = 0 := by
      unfold y_common_value
      simp [hex]
    rw [h0]
    positivity

end spectral_character_approximation.sieve_construction_estimates.combinatorial_identities_and_iterate_bounds
