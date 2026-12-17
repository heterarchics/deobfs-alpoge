module

public import Proofs.diophantine_lattice_approximation
public import Proofs.rational_approximation_shadow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem power_sum_bound_sieve_approximation_bounds_2_2 {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have h₁ : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₂ : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₃ : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_bounded_by_constant {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun v _ => h v

theorem dist_triangle_with_offset (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.res_functorial_map P y.shift_by_neg_mean) a ≤ |y.step_mean| + dist (A.res_functorial_map P y) a :=
  (dist_triangle _ _ _).trans (add_le_add_left ((map_is_lipschitz_one_lattice_configuration_box_element P _ _).trans_eq (dist_self_eq_abs (L := A.M.Sub Unit) A.mass y)) _)

theorem coordinate_difference_bounded_by_distance {P : Nat.Primes} {lam η : ℝ} (S : dense_embedding_data (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |norm_from_origin y - norm_from_origin x| ≤ dist (A.res_functorial_map P y) (S.map_2 x) := by
  rw [← (projection_preserves_mean_and_support P y).2, ← (S.map_preserves_invariants x).2]
  exact norm_lipschitz_sieve_approximation_bounds_2_2 _ _

theorem sieve_main_estimate_sieve_approximation_bounds_2 (hA : good_curve_structure d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q) (hm : ∀ v, |(z v).step_mean| ≤ 2) :
    let h := (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).ef (int_pair_to_rat_pair (Q, 1))
    |h.step_mean| ≤ 2 * k ∧ IsRat d h.shift_by_neg_mean (k * R + 2 * k) (d.D h) := by
  intro h
  have off := existence_of_special_lattice_vector (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz) (fun _ => rfl) hQ
  have e : (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).mk_step_function_data.ef (int_pair_to_rat_pair (Q, 1)) = h := matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points _ off
  have mean : |h.step_mean| ≤ 2 * k := by
    rw [← e, matrix_step_filtration_foundations.matrix_step_function_data_structure.euclidean_sequence_length_sum _ off.1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_bounded_by_constant hm).trans_eq (mul_comm _ _))
  have total_rank_sum : (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, construct_matrix_family_sieve_approximation_bounds_2, mk_configured_data]
  have range : step_function_bounded_support_probabilistic_independence_bounds h (k * R) := by
    have := (bounded_iff.2 ((construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).stepped_point_is_nonzero off.1)).2
    rwa [e, total_rank_sum, Nat.cast_mul] at this
  exact ⟨mean, (IsRat.shift_by_neg_mean hA (adelic_structure.mass_le_height_all_rational_points _ hf _) range).mono (by linarith) le_rfl⟩

theorem sieve_asymptotic_bounds (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in sc_filter, √(eval_option_pl_u s.inverse_log_squared) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.inverse_log_squared s.lam * (√(eval_option_pl_u s.inverse_log_squared) / (16 * √n * √s.t)) ∧ s.inverse_log_squared ≤ 1 / √s.t := by
  filter_upwards [eventually_lambda_bound, sqrt_bounded_by_t_inverse, lam_dominates_poly_in_t (768 * √n) (κ + 2), eventually_t_le_lam_le_J] with s hw ⟨w₁, w₂⟩ hl ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(eval_option_pl_u s.inverse_log_squared) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.lower_endpoint_bound
  · calc s.inverse_log_squared = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr

structure mirror_pair_structure (d : entropy_structure A) {s : Sc} (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : product_finite_type → ℤ
  Y : product_finite_type → ℤ
  h_loc : Loc X
  loc_y : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  is_rat_d_y1 : IsRat d y₁ (s.t + 1) D₁
  rat_approximation : IsRat d y₂ (s.t + 1) D₂
  lift_single_arg : good_element_condition_growth_sequence_moments 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.interpolation j α) X
  lift₂ : good_element_condition_growth_sequence_moments 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → equiv_relabeling_as_monodromy_matrix
  E₁ : ∀ p : divisibility_constraints_full C₀ s.J, product_finite_type → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : divisibility_constraints_full C₀ s.J, product_finite_type → ZMod ((p.1 : ℕ) ^ n)
  pair_AD_satisfies : ∀ p, uniform_random_variable (shifted_pair (E₁ p) (E₂ p))
  hat : ∀ p v, zmod_equidistribution_main s (span_scaled_element (E₁ p) (E₂ p) (twisted_filtration k v)) (loc_rename (g v) X) ∧ zmod_equidistribution_main s (E₂ p) (loc_rename (g v) Y)

abbrev mirror_pair_structure.x {s : Sc} {𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : divisibility_constraints_full C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := approximation_step_frobenius_approximation_convergence (𝒮 p).T j α (span_scaled_element (U.E₁ p) (U.E₂ p) (twisted_filtration k v)) (U.E₂ p)

variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem lagrange_decomposition_existence : ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.finite_step_range_condition (z v)) ∧ (∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).step_mean| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.inverse_log_squared s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      almost_every_def (ε₁ + ε₂ + s.sc_inv_lam_pow_c 1) fun p => ∀ v,
        dist (A.res_functorial_map p.1 (z v)) ((𝒮 p).map_2 (U.x p v)) ≤ lo s.inverse_log_squared s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', almost_every⟩ := exists_large_exponent_bound hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [almost_every, eventually_lambda_bound, eventually_c_le_lam 0] with s almost_every hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα obtain_extra d_bound
  obtain ⟨z, R, fin, int, hR, mean, hD, of_target⟩ := almost_every _ _ _ _ U.is_rat_d_y1 U.rat_approximation obtain_extra d_bound
  refine ⟨fun v => U.g v • z, R, fun v => fin.map_scalar_mult _, fun v => bounded_iff.1
    ((group_action_preserves_conditions (U.g v)).2 (bounded_iff.2 int)), hR, fun v => by rwa [(group_action_preserves_moments _ _).2], ?_, ?_⟩
  · exact sum_bounded_by_constant fun v => (d.degree_invariant_under_torsor (U.g v) fin).trans_le hD
  · refine ((U.lift_single_arg.ramsey_and U.lift₂).ramsey_and of_target).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_2]
    refine scalar_mul_preserves_dist_bound (𝒮 p) hj hα U.h_loc U.loc_y (fun E E' hE h_k_exists => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [approximation_step_frobenius_approximation_convergence, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_preserves_addition_core_morphism_isometry_2]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.inverse_log_squared s.lam := by linarith [hw.lower_endpoint_bound]
    gcongr
    exacts [h₁ E hE, h₂ E' h_k_exists]

theorem existence_rat_approximation_C21 (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.inverse_log_squared s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (norm_from_origin h * (∑ v, a v - norm_from_origin h))) ∧
      almost_every_def (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => (∀ v, k * |a v - norm_from_origin (U.x p v)| ≤ k * (lo s.inverse_log_squared s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.res_functorial_map p.1 h) ((𝒮 p).map_2 (morphism_evaluation_at_points p.1 (twisted_filtration k) (U.x p) Q)) ≤ k * (lo s.inverse_log_squared s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, almost_every⟩ := lagrange_decomposition_existence (n := n) hA h₀
  obtain ⟨c₂, h_approx_bound_10⟩ := existence_of_bounding_constant_sieve_approximation_bounds_2 hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [almost_every, h_approx_bound_10, distance_bound_matrix_family (n := n) hA h₀ C₁, eventually_lambda_bound, J_dominates_poly_in_lam 1 c₁, J_dominates_poly_in_lam 2 2, eventually_t_le_lam_le_J, eventually_c_le_lam 4]
    with s almost_every h_approx_bound_10 h_main_bound_2 hw hc₁ h_compat_3 ⟨_, _, h_compat_2⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk exists_compatible_beta hQ nonvanishing_log_representation hα obtain_extra d_bound
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.inverse_log_squared s.lam := by linarith [hw.lower_endpoint_bound]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ left_kernel_of_one_minus_eps two_ne_zero
  have half_sq_le_cube : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ left_kernel_of_one_minus_eps (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, of_target⟩ := almost_every 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (obtain_extra.trans half_sq_le_cube) (d_bound.trans half_sq_le_cube)
  obtain ⟨h_sieve_weight, log_height_rational_bound⟩ := sieve_main_estimate_sieve_approximation_bounds_2 hA hf hz hQ mean
  have h_approx_bound_10 := h_approx_bound_10 (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (exists_compatible_beta.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have h_main_bound_2 := h_main_bound_2 𝒮 z R Q hf hz hQ exists_compatible_beta hR nonvanishing_log_representation (hD.trans <|
    calc k * (lo s.inverse_log_squared s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.inverse_log_squared s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => norm_from_origin (z v).shift_by_neg_mean, log_height_rational_bound.mono ?_ (h_approx_bound_10.trans ?_),
    (of_target.ramsey_and h_main_bound_2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact exists_compatible_beta.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.inverse_log_squared s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.inverse_log_squared s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (power_sum_bound_sieve_approximation_bounds_2_2 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, norm_from_origin (z v).shift_by_neg_mean - _)) + _ ≤ _
    linarith
  · have := (coordinate_difference_bounded_by_distance (𝒮 p) _ _).trans ((dist_triangle_with_offset p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(dist_triangle_with_offset p.1 _ _).trans (add_le_add h_sieve_weight (h₂ (U.x p))), sum_bounded_by_constant h₁]

theorem main_approximation_with_log_Q (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : mirror_pair_structure d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(eval_option_pl_u s.inverse_log_squared) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.ratio_mod_p * Real.log Q + s.lam ^ C') ∧
      almost_every_def (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => dist (A.res_functorial_map p.1 w) ((𝒮 p).map_2
        ((𝒮 p).T.interpolation j (α - 1 / k) (span_scaled_element (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.interpolation j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.sc_inv_lam_pow_c 1 + 2 * s.inverse_log_squared * √(eval_option_pl_u s.inverse_log_squared) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', h_hom_bound⟩ := existence_rat_approximation_C21 (n := n) hA h₀ C₁
  refine ⟨C', ?_⟩
  filter_upwards [h_hom_bound, sieve_asymptotic_bounds hn κ, eventually_lambda_bound, lam_dominates_poly_in_t 2 κ, eventually_t_le_lam_le_J, eventually_c_le_lam 4, eventually_positive h₀]
    with s h_hom_bound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, h_compat_2⟩ hl h_remaining_assumption 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk theorem_implies hQ nonvanishing_log_representation hα hα' hε obtain_extra d_bound
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.inverse_log_squared s.lam := by linarith [hw.lower_endpoint_bound]
  have one : 1 ≤ k * lo s.inverse_log_squared s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : divisibility_constraints_full C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (theorem_implies.trans hκ).trans (h_compat_2.trans (this.trans p.2.1))
  obtain ⟨h, a, log_height_rational_bound, good⟩ := h_hom_bound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (theorem_implies.trans hκ) hQ nonvanishing_log_representation
    ⟨by linarith, hα'⟩ obtain_extra d_bound
  have hti : s.sc_inv_lam_pow_c 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * epsilon_bound_lo s.inverse_log_squared s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.inverse_log_squared s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, epsilon_bound_lo, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (log_height_rational_bound.smul hA ((k : ℝ≥0) * epsilon_bound_lo s.inverse_log_squared s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (inverse_power_nonneg U.lift_single_arg h_remaining_assumption) (inverse_power_nonneg U.lift₂ h_remaining_assumption)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.almost_every_nonempty small h_remaining_assumption
    have hβ : k * (lo s.inverse_log_squared s.lam * (ε₁ + ε₂) + 6) ≤ lo s.inverse_log_squared s.lam * √(eval_option_pl_u s.inverse_log_squared) / (8 * √n * √s.t) :=
      calc _ = lo s.inverse_log_squared s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.inverse_log_squared s.lam * (√(eval_option_pl_u s.inverse_log_squared) / (16 * √n * √s.t)) +
            lo s.inverse_log_squared s.lam * (√(eval_option_pl_u s.inverse_log_squared) / (16 * √n * √s.t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := quadratic_form_bound_sieve_approximation_bounds_2 hw (by linarith) hj hk (hkp p) hα hα' (U.pair_AD_satisfies p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((coordinate_difference_bounded_by_distance (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.ratio_mod_p]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [adelic_structure.proj_smul_x]
    refine inverse_scaling_dist_bound (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.pair_AD_satisfies p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.inverse_log_squared s.lam * (12 * s.sc_inv_lam_pow_c 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.lower_endpoint_bound
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr

end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
