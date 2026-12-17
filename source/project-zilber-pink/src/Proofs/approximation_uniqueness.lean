module
public import Proofs.approximate_linear_combination
public import Proofs.pairwise_independence_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

theorem main_construction_data_additive_combinatorics_sieve.main_approximation_theorem_field_galois_approximation_3 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → σ) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α))
    {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ} (J : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, saturation_set → ZMod (q i)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i ∈ s, proper_analytic_action_data (Z i)) (V : σ → saturation_set → ℤ)
    (hV : ∀ i ∈ s, V (e i) = inv_apply_2 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (coroot_commutes_with_other_e : 60 * N * e₀ ≤ sc.e)
    (hG₀ : 1 ≤ G₀) (log_ratio_bound_2 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.good_reduction_element sc a V (span_of_finset_pairwise s fun i => (J i).Y (Z i)) := by
  classical
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have term_hjesdr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_pos_n : (0 : ℝ) < N := by linarith
  have h_g0_pos : (0 : ℝ) < G₀ := by linarith
  have h_one_le_half_div : e₀ ≤ 1 := by nlinarith
  obtain ⟨S, h_s_def_3⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_s_def_3]; positivity
  have det_diophantine : S ≤ 3 * N * G₀ := by rw [h_s_def_3]; nlinarith
  have h_iter_le : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [h_s_def_3]; positivity
  have l_pos : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀, h_s_def_3]; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_mem_cast : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_pos_n hN'
        _ = sc.T := Real.log_exp _
    have reduction_coordinate_height_dichotomy : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_iter_le
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_pos_n).ne' (div_pos h_g0_pos he₀).ne',
            Real.log_mul (by norm_num) h_pos_n.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨L, hessian_def⟩ : ∃ L : ℝ, L = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hessian_def] at l_pos hL
  obtain ⟨rational_bounded_by, height_axiom⟩ : ∃ rational_bounded_by : ℝ, rational_bounded_by = N * G₀ + 2000 * N * S * L := ⟨_, rfl⟩
  have sl_condition : S * L ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul det_diophantine hL l_pos (by positivity)
  have height_nonneg_2 : 0 ≤ rational_bounded_by := by
    rw [height_axiom]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ 2000 * (N : ℝ) * (S * L) := mul_nonneg (by positivity) (mul_nonneg hS0 l_pos)
    linarith
  have h_meet_step : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have h_def_eq_2 : rational_bounded_by ≤ sc.G := by
    have h1 : 2000 * (N : ℝ) * (S * L) ≤ 2000 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left sl_condition (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ N ^ 2 * G₀ * sc.T := by
      have := mul_le_mul_of_nonneg_left h_meet_step (by positivity : (0 : ℝ) ≤ N * G₀)
      linarith
    rw [height_axiom]
    linarith
  have h_s_upper_bound : 2 * S ≤ sc.G := by
    have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ 10 ^ 5 * (N * sc.T) := by linarith
    have := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by positivity : (0 : ℝ) ≤ N * G₀)
    linarith
  have three_n_le_gn : (N : ℝ) ≤ sc.G := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5 * (N * sc.T) * G₀ := by
      have := mul_le_mul h_meet_step hG₀ (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ N)
    linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_ideal_gen_prop
  have hΛ : 8 * S * N ^ 3 * rational_bounded_by / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.scale_bound
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_pow_le_one_3 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have g_pow_bound : (64 : ℝ) ≤ sc.G ^ 15 :=
      calc (64 : ℝ) ≤ 100 ^ 15 := by norm_num
        _ ≤ sc.G ^ 15 := pow_le_pow_left₀ (by norm_num) hG 15
    have h_scaled_bound_9 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) three_n_le_gn 3
    have h_s_le_sc_g : S ≤ sc.G := by linarith
    have h_mul_le_2 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_s_le_sc_g h_scaled_bound_9 (by positivity) (by linarith)
    have h_witness_62 : S * N ^ 3 * rational_bounded_by ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_mul_le_2 h_def_eq_2 height_nonneg_2 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * rational_bounded_by := mul_nonneg (mul_nonneg hS0 (by positivity)) height_nonneg_2
    have z_sub_x_ne_zero : S * N ^ 3 * rational_bounded_by * sc.e ^ 17 ≤ sc.G * sc.G ^ 3 * sc.G * 1 := mul_le_mul h_witness_62 h_pow_le_one_3 (by positivity) (by positivity)
    have implication_chain_11 : 0 ≤ sc.G ^ 5 := by positivity
    have h_size_bound := mul_le_mul_of_nonneg_right g_pow_bound implication_chain_11
    have e1 : 8 * S * N ^ 3 * rational_bounded_by * (8 * sc.e ^ 17) = 64 * (S * N ^ 3 * rational_bounded_by * sc.e ^ 17) := by ring
    have e2 : sc.G * sc.G ^ 3 * sc.G * 1 = sc.G ^ 5 := by ring
    have g_inverse_lipschitz : sc.G ^ 15 * sc.G ^ 5 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at z_sub_x_ne_zero
    rw [g_inverse_lipschitz] at h_size_bound
    linarith
  have h_lambda_nonneg_3 : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← hessian_def, ← height_axiom]; exact hΛ
  obtain ⟨lt_max_right, finite_prod_swap⟩ := w.approximate_linear_combination_bound s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω
    (fun i hi => (J i).mean _ (one_point_weighted_sum_probabilistic_independence_bounds i hi)) (fun i hi => (J i).approx _ (one_point_weighted_sum_probabilistic_independence_bounds i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_one_le_half_div (by positivity) h_s_def_3 h_lambda_nonneg_3
  simp only [one_smul] at lt_max_right finite_prod_swap
  rw [← hessian_def, ← height_axiom] at lt_max_right
  refine ⟨w.sum_vanishes s _ fun i hi => (J i).mean _ (one_point_weighted_sum_probabilistic_independence_bounds i hi),
    main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (w := w) lt_max_right h_s_upper_bound h_def_eq_2 (by nlinarith), ?_⟩
  have h_matrix_eq_2 := prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (inv_apply_2 (Z i)) →
      dist (w.A.field_map P ((J i).Y (Z i))) (w.span_membership_set P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (one_point_weighted_sum_probabilistic_independence_bounds i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_matrix_eq_2
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h_log_cubed_eq_3 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by nlinarith
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) h_matrix_eq_2 finite_prod_swap) h_log_cubed_eq_3 ?_
  rintro P _ ⟨hn, hm⟩ E hE h_proper_analytic_20
  have fiberwise_indep := fiberwise_independent hE
  rw [← w.sum_extension_by_zero_padding P sc.n a ha E hE s e he ha0]
  calc dist (w.A.field_map P (span_of_finset_pairwise s fun i => (J i).Y (Z i))) (span_of_finset_pairwise s fun i => w.span_membership_set P sc.n (a (e i)) (E (e i)))
      ≤ dist (w.A.field_map P (span_of_finset_pairwise s fun i => (J i).Y (Z i))) (span_of_finset_pairwise s fun i => w.A.field_map P ((J i).Y (Z i))) +
          dist (span_of_finset_pairwise s fun i => w.A.field_map P ((J i).Y (Z i)))
            (span_of_finset_pairwise s fun i => w.span_membership_set P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.A.field_map P ((J i).Y (Z i))) (w.span_membership_set P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (dist_weighted_avg_le_sum_dist _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        refine hn i hi (E (e i)) ⟨fiberwise_indep (e i), ?_⟩
        rw [← hV i hi]
        exact h_proper_analytic_20 (e i)
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith

theorem main_construction_data_additive_combinatorics_sieve.good_reduction_element.g {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → ℤ}
    {x : w.A.M.F} (h : w.good_reduction_element sc a V x) (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α)) (hV : ∀ α, Loc (V α)) (g : equiv_relabeling_as_monodromy_matrix) :
    w.good_reduction_element sc a (fun α => loc_action g (V α)) (g • x) := by
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, hy.g w.f_prime_additive g, ?_⟩, ?_⟩
  · rw [(group_action_preserves_components g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) hM le_rfl ?_
    intro P _ hQ E hE h_proper_analytic_20
    have fiberwise_indep : ∀ α, proper_analytic_action_data (E α) := fiberwise_independent hE
    set E' : σ → saturation_set → ZMod ((P : ℕ) ^ sc.n) := fun α => loc_action g⁻¹ (E α) with term_pqkfpc
    have h_k_exists_3 : proper_analytic_action_data fun ω α => E' α ω := hE.loc_action g⁻¹
    have h_witt_in_filter : ∀ α, loc_action g (E' α) = E α := fun α => independent_family_measure.rename_involutive g (E α)
    have h_evasion_condition : ∀ α, probability_x (fun ω => E' α ω ≠ real_span_lie _ (V α) ω) ≤ sc.τ := by
      intro α
      have hloc : Loc (fun ω => E' α ω ≠ real_span_lie _ (V α) ω) :=
        (Loc.pair_height_add ((fiberwise_indep α).1.loc_action g⁻¹) ((hV α).comp fun v : ℤ => (v : ZMod ((P : ℕ) ^ sc.n)))).comp
          fun p => p.1 ≠ p.2
      rw [← prob_action_invariant g hloc]
      have e1 : loc_action g (fun ω => E' α ω ≠ real_span_lie _ (V α) ω) = fun ω => loc_action g (E' α) ω ≠ real_span_lie _ (loc_action g (V α)) ω := rfl
      rw [e1, h_witt_in_filter α]
      exact h_proper_analytic_20 α
    have h1 := hQ E' h_k_exists_3 h_evasion_condition
    have hcone : ∀ α, w.span_membership_set P sc.n (a α) (E α) = g • w.span_membership_set P sc.n (a α) (E' α) := by
      intro α
      simp only [main_construction_data_additive_combinatorics_sieve.span_membership_set]
      split_ifs with h7
      · rw [← (w.core P).map_preserves_group_smul g, (additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h7) (ha α)).eqv g (E' α) ((fiberwise_indep α).loc_action g⁻¹), h_witt_in_filter α]
      · exact (smul_zero_eq_zero_indexed_family_kernel_3 g).symm
    have height_product_bound_height_invariance_and_dependence : (span_of_finset_pairwise Finset.univ fun α => w.span_membership_set P sc.n (a α) (E α)) =
        g • span_of_finset_pairwise Finset.univ fun α => w.span_membership_set P sc.n (a α) (E' α) := by
      rw [smul_finite_sum]; simp only [hcone]
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_3 P g x, height_product_bound_height_invariance_and_dependence, _root_.dist_smul]
    exact h1

theorem main_construction_data_additive_combinatorics_sieve.good_reduction_element.limit_is_lipschitz {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    {V V' : σ → saturation_set → ℤ} {x x' : w.A.M.F} (h : w.good_reduction_element sc a V x) (h' : w.good_reduction_element sc a V' x')
    (h_exp_v_ge_one : ∀ α, probability_x (fun ω => V α ω ≠ V' α ω) ≤ sc.τ / 2)
    (exists_good_approximation : ∀ P ∈ sc.ω.S, ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ sc.n), proper_analytic_action_data (fun ω α => E α ω) ∧
      ∀ α, probability_x (fun ω => E α ω ≠ real_span_lie _ (V α) ω) ≤ sc.τ / 4) :
    dist x x' ≤ 20 * sc.e := by
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.tau_positive
  have he := sc.chain_edge_lengths_positive
  have key : sc.ω.weight_exception_sum_bound (1 / 10 + 1 / 10) fun P => dist (w.A.field_map P x) (w.A.field_map P x') ≤ 2 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hE, h_proper_analytic_20⟩ := exists_good_approximation P hP
    have h1 := hx E hE fun α => (h_proper_analytic_20 α).trans (by linarith)
    have h2 := hx' E hE fun α => (disagreement_bound (E α) (V α) (V' α)).trans (by linarith [h_proper_analytic_20 α, h_exp_v_ge_one α])
    calc dist (w.A.field_map P x) (w.A.field_map P x')
        ≤ dist (w.A.field_map P x) (span_of_finset_pairwise Finset.univ fun α => w.span_membership_set P sc.n (a α) (E α)) +
            dist (span_of_finset_pairwise Finset.univ fun α => w.span_membership_set P sc.n (a α) (E α)) (w.A.field_map P x') := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 (by rw [dist_comm]; exact h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.sc_T_lower_bound; have := sc.t_upper_bound; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.dist_bound_via_covering hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω key
    (by have := sc_ratio_lt_four_fifths sc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end additive_combinatorics_sieve
