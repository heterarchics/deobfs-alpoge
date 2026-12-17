module
public import Proofs.sieve_parameter_context
public import Proofs.rational_approximation
public import Proofs.norm_scalar_bounds
public import Proofs.additive_combinatorics_sieve_4
public import Proofs.zmod_digit_extraction
public import Proofs.rational_approximation_monotonicity
public import Proofs.independent_family_props
public import Proofs.equidistribution_sieve_bounds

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

theorem main_construction_data_additive_combinatorics_sieve.approximate_linear_combination_bound {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.A.M.F) (c : ι → ℝ≥0) (ω : prime_weight_structure) {R₀ B₀ e₀ e₁ S : ℝ} (hx0 : ∀ i ∈ s, (x i).step_mean = 0)
    (hx : ∀ i ∈ s, w.approximation_sequence (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (h_one_le_half_div : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    w.approximation_sequence (span_of_finset_pairwise s fun i => c i • x i) (2 * S) (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (20 * N * e₀) ∧
      ω.weight_exception_sum_bound e₁ fun P => dist (w.A.field_map P (span_of_finset_pairwise s fun i => c i • x i)) (span_of_finset_pairwise s fun i => c i • w.A.field_map P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, h_k_def_2⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + 2000 * N * S * Real.log (2 * S / e₀) with h_height_def
  set m := 2000 * S * Real.log (2 * S / e₀) with h_m_def_2
  have valuation_bound_submodule_2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_pos_n : (0 : ℝ) < N := by linarith
  have det_diophantine : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have h_e0_le_s : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have h_reduction_bound : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) h_pos_n.le
  have z_sub_x_ne_zero : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos h_pos_n 2)
  have hK : 0 < K := by rw [h_k_def_2]; exact div_pos (pow_pos he₁ 2) z_sub_x_ne_zero
  have hm0 : 0 ≤ m := mul_nonneg (by linarith) (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have h_alg_indep_apply : 0 ≤ H := by rw [h_height_def]; nlinarith
  have hex : ∀ i, ∃ y : w.A.M.F, i ∈ s → (w.A.finite_step_range_condition y ∧ step_function_is_staircase y e₀ (R₀ + 2 * e₀) ∧ w.d.D y ≤ B₀ ∧
      |y.step_mean| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.exists_nearby_approximation (w.scalar_mult_preserves_additive_combinatorics_sieve (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨threshold_bound_height_bound_thue_siegel, def_height_bounds_and_constructions_5, analytic_box_measure_dynamics, imaginary_part_det_2, imaginary_part_det, imaginary_part_bound_2⟩ := w.sum_of_elements_bound ω z (fun i => c i • x i) (H := H) (K := K) (m := m)
    (B₀ := B₀) (e₀ := e₀) he₀ h_e0_le_s hR₁ h_reduction_bound hK rfl (le_of_eq (by rw [h_height_def]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).is_rat_of, ?_, ?_⟩, ?_⟩
  · have hr : step_function_threshold_probabilistic_independence_bounds ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold step_function_is_staircase at def_height_bounds_and_constructions_5
      unfold step_function_threshold_probabilistic_independence_bounds
      exact ⟨def_height_bounds_and_constructions_5.2.1, def_height_bounds_and_constructions_5.2.2⟩
    refine (IsRat.is_rat_of w.f_prime_additive threshold_bound_height_bound_thue_siegel hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_reduction_bound
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := analytic_box_measure_dynamics
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_height_def, h_m_def_2]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).is_rat_of ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (span_of_finset_pairwise s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ imaginary_part_det
          rw [symmetry_extension.dist_eq_abs_val (submodule_index_one w.A)]
          exact imaginary_part_det_2
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have half_pow_sq : √(8 * S * K) = e₁ / N := by
      rw [h_k_def_2, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_pos_n.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_pos_n).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_log_cubed_eq_3 : (s.toList.length : ℝ) * (H / (K * ω.Λ)) ≤ e₁ := by
      have h_compact : 0 < K * ω.Λ := mul_pos hK ω.h_lambda_positive
      refine le_trans (mul_le_mul_of_nonneg_right hcard (div_nonneg h_alg_indep_apply h_compact.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ h_compact, h_k_def_2,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ z_sub_x_ne_zero]
      have : (N : ℝ) * H * (8 * S * N ^ 2) = 8 * S * N ^ 3 * H := by ring
      rw [this]
      linarith
    refine prime_weight_structure.weight_exception_sum_bound.mono ω imaginary_part_bound_2 h_log_cubed_eq_3 fun P _ hP => ?_
    have h1 : dist (w.A.field_map P (span_of_finset_pairwise s fun i => c i • x i)) (w.A.field_map P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.dist_nonexpanding_under P _ _).trans ?_
      rw [dist_comm]
      exact imaginary_part_det
    have h3 : dist ((s.toList.map fun i => w.A.field_map P (z i)).foldr (· ⊞₂ ·) 0)
        (span_of_finset_pairwise s fun i => c i • w.A.field_map P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (span_of_finset_pairwise s fun i => w.A.field_map P (z i)) _ ≤ _
      refine (dist_weighted_avg_le_sum_dist s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.A.field_map P (z i)) (c i • w.A.field_map P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x]
            exact (w.dist_nonexpanding_under P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_pos_n).le
        _ = e₁ := by field_simp
    rw [half_pow_sq] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.A.field_map P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.A.field_map P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem main_construction_data_additive_combinatorics_sieve.sum_of_structures_existence {ω : prime_weight_structure} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.approximation_structure_field_sieve_construction ω q n (a i) R₀ B₀ e₀ τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, decreasing_truncated_sequence_prop n (a i)) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_one_le_half_div : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.approximation_structure_field_sieve_construction ω q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = span_of_finset_pairwise s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have valuation_bound_submodule_2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : proper_analytic_action_data X) => w.approximate_linear_combination_bound s hs hN (fun i => (J i).Y X) c ω
    (fun i _ => (J i).mean X hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ h_one_le_half_div he₁ hS hΛ
  refine ⟨{ Y := fun X => span_of_finset_pairwise s fun i => c i • (J i).Y X
            eqv := ?_
            mean := fun X hX => w.sum_component_equals_sum s c _ fun i _ => (J i).mean X hX
            fix := ?_
            approx := fun X hX => (hsum X hX).1.mono (w := w) le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • span_of_finset_pairwise s (fun i => c i • (J i).Y E) = span_of_finset_pairwise s fun i => c i • (J i).Y (loc_action g E)
    rw [smul_finite_sum]
    exact congrArg (span_of_finset_pairwise s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • span_of_finset_pairwise s (fun i => c i • (J i).Y X) = span_of_finset_pairwise s fun i => c i • (J i).Y X
    rw [smul_finite_sum]
    exact congrArg (span_of_finset_pairwise s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_condition_finset_sum ω s (fun _ => ε₀)
      (fun i P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ n), exceptional_set_density_prop τ E (inv_apply_2 X) → dist (w.A.field_map P ((J i).Y X)) (w.span_membership_set P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω cubic_diophantine_bound_for_helper_fn (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      show dist (w.A.field_map P (span_of_finset_pairwise s fun i => c i • (J i).Y X)) (w.span_membership_set P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.conic_representation P s a c ha hE.1]
      have h3 : dist (span_of_finset_pairwise s fun i => c i • w.A.field_map P ((J i).Y X)) (span_of_finset_pairwise s fun i => c i • w.span_membership_set P n (a i) E) ≤
          s.card * e₀ := by
        refine (dist_weighted_avg_le_sum_dist s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.A.field_map P ((J i).Y X)) (c i • w.span_membership_set P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (span_of_finset_pairwise s fun i => c i • w.A.field_map P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

theorem main_construction_data_additive_combinatorics_sieve.existence_of_combined_jacobian_sc {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.approximation_structure_field_sieve_construction sc.ω q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, decreasing_truncated_sequence_prop sc.n (a i))
    (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (hc : ∀ i ∈ s, c i ≤ 1)
    (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ sc.e)
    (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (log_ratio_bound_2 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 10 ^ 5 * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (height_product_bound_height_invariance_and_dependence : 10 * sc.Y ^ sc.n ≤ sc.τ * q) (hq : Real.log q ≤ sc.T) :
    ∃ J' : w.field_sieve_data sc q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = span_of_finset_pairwise s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have h_exp_pos := sc.chain_edge_lengths_positive
  have h_ramification_tower := sc.degree_bound_under_map_over_morphism
  have det_ratio_ne_zero := sc.scale_bound
  have valuation_bound_submodule_2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_ramification_tower.trans (by rw [div_le_one valuation_subring_integral]; linarith)
  have h_one_le_half_div : e₀ ≤ 1 := by nlinarith
  have h_min_spec : 0 < sc.G := by linarith
  have h_meet_step : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have three_n_le_gn : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have : (N : ℝ) * G₀ * 1 ≤ N * G₀ * (N * sc.T) := mul_le_mul_of_nonneg_left h_meet_step (by nlinarith)
    nlinarith
  set S := (N : ℝ) * (G₀ + 2) with h_s_def_3
  have hS0 : 0 < S := by rw [h_s_def_3]; nlinarith
  have det_diophantine : S ≤ 3 * N * G₀ := by rw [h_s_def_3]; nlinarith
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith))
  have log_bound_8 : Real.log N ≤ sc.T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have nonvanishing_log_representation : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have reduction_coordinate_height_dichotomy : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have h_ratio_pos_2 : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos reduction_coordinate_height_dichotomy
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) h_ratio_pos_2.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + sc.T + sc.T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * sc.T := by linarith
  have hmid : 2000 * N * S * Real.log (2 * S / e₀) ≤ 2000 * N * (3 * N * G₀) * (3 * sc.T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left det_diophantine (by positivity)) nonvanishing_log_representation h_log_nonneg_29 (by nlinarith)
  have hH : (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) ≤ sc.G := by nlinarith
  have h_iter_le : 2 * S ≤ sc.G := by nlinarith
  have hΛ : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ det_ratio_ne_zero
    have hN2 : (N : ℝ) ^ 2 ≤ sc.G := by nlinarith
    have h_scaled_bound_9 : (N : ℝ) ^ 3 ≤ sc.G ^ 2 := by
      calc (N : ℝ) ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ valuation_bound_submodule_2 (by norm_num)
        _ = (N ^ 2) ^ 2 := by ring
        _ ≤ sc.G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
    have h_s_upper_bound : S ≤ sc.G := by linarith
    have h_h_pos : 0 ≤ (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) := by positivity
    have hnum : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G ^ 4 := by
      calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G * sc.G ^ 2 * sc.G := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_s_upper_bound (by norm_num)) h_scaled_bound_9 (by positivity)
              (by positivity)) hH h_h_pos (by positivity)
        _ = 8 * sc.G ^ 4 := by ring
    have h_ratio_bound_4 : 0 < (sc.e / 2) ^ 3 := by positivity
    calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤
          8 * sc.G ^ 4 / (sc.e / 2) ^ 3 := div_le_div_of_nonneg_right hnum h_ratio_bound_4.le
      _ = 64 * (sc.G / sc.e) ^ 3 * sc.G := by field_simp; ring
      _ ≤ 64 * (sc.G / sc.e) ^ 3 * (sc.G / sc.e) :=
          mul_le_mul_of_nonneg_left (le_div_self h_min_spec.le h_exp_pos he1)
            (mul_nonneg (by norm_num) (pow_nonneg (div_pos h_min_spec h_exp_pos).le 3))
      _ = 64 * (sc.G / sc.e) ^ 4 := by ring
      _ ≤ (sc.G / sc.e) ^ 16 * (sc.G / sc.e) ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos h_min_spec h_exp_pos).le 4)
          have hr : (100 : ℝ) ≤ sc.G / sc.e := by linarith [le_div_self h_min_spec.le h_exp_pos he1]
          calc (64 : ℝ) ≤ sc.G / sc.e := by linarith
            _ ≤ (sc.G / sc.e) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (sc.G / sc.e) ^ 20 := by ring
  obtain ⟨J', hJ'⟩ := w.sum_of_structures_existence s hs hN a c J hε₀ ha hc hG₀ (by linarith) he₀ h_one_le_half_div (half_pos h_exp_pos) h_s_def_3 hΛ
  obtain ⟨h_approx_field, h_step_mean⟩ := J'.mono (w := w) (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    h_iter_le hH (by linarith) le_rfl (by linarith)
  have h_sum_elim_eq : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toapproximation_structure_field_sieve_construction := h_approx_field, iterative_join := ?_, le_one := hle, supp := ?_, hat := height_product_bound_height_invariance_and_dependence, log_q_le_t := hq }, fun X => ?_⟩
  · rw [h_sum_elim_eq]
    exact property_list_sum _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul kernel_nonzero)
  · show h_approx_field.Y X = _
    rw [h_step_mean]
    exact hJ' X

theorem main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.height_shift_x {ω : prime_weight_structure} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop 1 a)
    {R B e τ ε : ℝ} (J : w.approximation_structure_field_sieve_construction ω q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.approximation_structure_field_sieve_construction ω q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, mean := J.mean, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
  have fourier_parity : proper_analytic_action_data (truncated_composition_in_kernel (P : ℕ) 1 ∘ E) := hE.1.comp (reduction_injective_probabilistic_independence_bounds (p := (P : ℕ)) hn)
  have h_main_bound_2 : ∀ ω', E ω' = real_span_lie ((P : ℕ) ^ n) (inv_apply_2 X) ω' → (truncated_composition_in_kernel (P : ℕ) 1 ∘ E) ω' = real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 X) ω' := by
    intro ω' h
    simp only [Function.comp_apply, h, real_span_lie, truncated_composition_in_kernel]
    rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow (P : ℕ) hn)]
  have hpr : probability_x (fun ω' => (truncated_composition_in_kernel (P : ℕ) 1 ∘ E) ω' ≠ real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 X) ω') ≤
      probability_x (fun ω' => E ω' ≠ real_span_lie ((P : ℕ) ^ n) (inv_apply_2 X) ω') :=
    MeasureTheory.measureReal_mono (fun ω' h h' => h (h_main_bound_2 ω' h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.span_membership_set P n a E = w.span_membership_set P 1 a (truncated_composition_in_kernel (P : ℕ) 1 ∘ E) := by
    unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.cone_level_compatibility (w.sys P h7) ha hn hE.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  exact hP _ ⟨fourier_parity, hpr.trans hE.2⟩

end additive_combinatorics_sieve
