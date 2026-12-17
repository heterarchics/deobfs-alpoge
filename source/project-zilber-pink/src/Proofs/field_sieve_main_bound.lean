module
public import Proofs.field_sieve_approximation_2
public import Proofs.field_sieve_construction
public import Proofs.p_adic_cone_construction
public import Proofs.combined_jacobian_sieve
public import Proofs.covering_contraction_bounds
public import Proofs.exceptional_set_cone_distance
public import Proofs.radius_log_inequalities
public import Proofs.log_cubic_rational_bounds
public import Proofs.projection_module_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

set_option maxHeartbeats 800000 in
theorem main_inequality_bound_field_sieve_construction {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (has_fderiv_series : w.compatibility_condition_extension_data_boundedness sc.ω S sc.n s β q B e') (J : ∀ α, w.field_sieve_data sc β (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, decreasing_truncated_sequence_prop sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.defect_log (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ z)
    (hτ : sc.τ ≤ delta_i S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (coroot_commutes_with_other_e : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) (hc : w.supported_by_K_only ≤ sc.T)
    (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (hX : proper_analytic_action_data (fun o α => X α o)) :
    w.approximation_sequence (w.multi_sieve_apply J X) (S ^ 3) B
      (Real.sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have h_pos_n : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_pos_n
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ramification_tower : sc.e ≤ 1 / sc.T := sc.degree_bound_under_map_over_morphism
  have he1 : sc.e ≤ 1 / 100 := h_ramification_tower.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_ramification_tower (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hG : 100 ≤ sc.G := hT.trans sc.t_upper_bound
  have three_n_le_gn : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.t_upper_bound
  have hτ1 : sc.τ ≤ 1 := by
    have h := sc.tau_le_bound_2
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he0.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := h
      _ ≤ 1 := pow_le_one₀ h0 h1
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have power_series_homogenized_eval : w.supported_by_K_only ≤ sc.G := hc.trans sc.t_upper_bound
  have d_hyp : (Fintype.card w.D : ℝ) ≤ sc.G := hdc.trans power_series_homogenized_eval
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  have proper_analytic_action_2 : ∀ α, proper_analytic_action_data (X α) := fun α => (indep_pi_iff.mp hX).1 α
  have hIn : w.monotone_predicate_le sc.ω := (J (Classical.arbitrary σ)).omega_is_valid
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfm, hfy⟩ := has_fderiv_series X hX
  have he'0 : 0 ≤ e' :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (sc.ω.nonneg P) (rational_in_zmultiples_implies_zero P)) hfm
  set I : ℝ := N * sc.G + w.supported_by_K_only * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) with eq_i_def
  have hI : sc.e * I ≤ sc.G ^ 7 := log_cubic_rational_bounds.log_bound_by_G_seventh hG he0 he1 hN1 three_n_le_gn hc0 power_series_homogenized_eval
  have hI0 : 0 ≤ I := by
    have hq : 1 ≤ 2 * (N * (sc.G + 2)) / sc.e := by
      rw [le_div_iff₀ he0]; nlinarith
    have := Real.log_nonneg hq
    positivity
  obtain ⟨approx_comb_bound_2, hcomm⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) le_rfl h_pos_n
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => ((J α).valid_implies_well_formed _ (proper_analytic_action_2 α)).step_mean) (fun α _ => (J α).approx _ (proper_analytic_action_2 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (log_cubic_rational_bounds.cubic_bound_by hG he0 he1 hN1 three_n_le_gn sc.scale_bound (by linarith) d_hyp hI0 hI)
  simp only [one_smul] at approx_comb_bound_2 hcomm
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have coordinate_satisfies_H : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P₀ hP₀
    have nonvanishing_log_representation : 1 ≤ Real.log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (Real.sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hM1 := prime_weight_structure.weighted_bound_scaling sc.ω rational_in_zmultiples_implies_zero (K := 2 * e' + sc.e) (by linarith) hfm
  have hM2 := prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ (fun _ => sc.e) _
    (fun α _ => (J α).names (X α) (proper_analytic_action_2 α))
  have h_intro_116 : sc.ω.weight_exception_sum_bound (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P => dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P (w.multi_sieve_apply J X)) ≤ η := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω hM1 hM2) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, h_matrix_eq_2⟩, next_witness⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hIn (Finset.mem_coe.mpr hP)
    have h_card_bound_6 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have log_height_nonneg_2 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) h_diag
    have h_find_spec_3 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      have h2 := (J α).hat
      have h3 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (pow_nonneg log_height_nonneg_2 _) moller_column_decomposition
      linarith
    have zero_character_bounded_denominator : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h := h_find_spec_3 α
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ q α := by nlinarith [zero_character_bounded_denominator α, sc.tau_positive]
      exact_mod_cast h'
    obtain ⟨E, trunc_error_bound_2, h_coord_pair⟩ := independent_mod_reduction w (β := β) hX hSp (n := sc.n) hm
    have root_field_bound : ∀ α, probability_x (fun o => E α o ≠ w.gamma_existence_2 P sc.n (inv_apply_2 (w.ext_galois_basis β) (X α o))) ≤ sc.τ := fun α => by
      refine (h_coord_pair α).trans ?_
      rw [div_le_iff₀ (zero_character_bounded_denominator α)]
      push_cast
      nlinarith [h_find_spec_3 α, sc.tau_positive, zero_character_bounded_denominator α]
    have h_sieve_bound_7 : w.valid_modular_assignment P sc.n (delta_i S) E (fun α o => inv_apply_2 (w.ext_galois_basis β) (X α o)) :=
      ⟨trunc_error_bound_2, fun α => (root_field_bound α).trans hτ⟩
    have hIs : ∀ α, w.good_reduction_condition_field_sieve_construction P sc.n sc.τ (E α) (fun o => inv_apply_2 (w.ext_galois_basis β) (X α o)) :=
      fun α => ⟨(indep_pi_iff.mp trunc_error_bound_2).1 α, root_field_bound α⟩
    have h1 : dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P sc.n (s P) E) ≤ f P := hfy P hP E h_sieve_bound_7
    have h2 : dist (w.omega_is_good.cone_module_from_family P sc.n (s P) E) (w.omega_is_good.cone_module_from_family P sc.n a E) ≤ r₁ := by
      have hsq := w.dist_squared_cone_sum h_card_bound_6 (hst P hP) (fun α => (J α).iterative_join) trunc_error_bound_2
      have hdist : dist (w.omega_is_good.cone_module_from_family P sc.n (s P) E) (w.omega_is_good.cone_module_from_family P sc.n a E) =
          Real.sqrt (∑ α, Cone.defect_log (P : ℕ) sc.n (s P α) (a α)) := by
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      rw [hdist]
      refine le_min ?_ ?_
      · calc Real.sqrt (∑ α, Cone.defect_log (P : ℕ) sc.n (s P α) (a α)) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (hd P hP)
          _ = r := Real.sqrt_sq hr
      · refine Real.sqrt_le_sqrt ?_
        calc ∑ α, Cone.defect_log (P : ℕ) sc.n (s P α) (a α) ≤ ∑ _α : σ, (sc.n * Real.log (P : ℕ) : ℝ) :=
              Finset.sum_le_sum fun α _ => Cone.cone_divergence_bound _ _ (hs P α) (J α).le_one
          _ = N * (sc.n * Real.log (P : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * z := mul_le_mul_of_nonneg_left (hz P hP) (by positivity)
    have h3 : dist (w.omega_is_good.cone_module_from_family P sc.n a E) (span_of_finset_pairwise Finset.univ fun α => w.truncated_composition_in_kernel P ((J α).Y (X α))) ≤
        N * sc.e := by
      calc dist (w.omega_is_good.cone_module_from_family P sc.n a E) (span_of_finset_pairwise Finset.univ fun α => w.truncated_composition_in_kernel P ((J α).Y (X α)))
          ≤ ∑ α ∈ Finset.univ, dist (w.omega_is_good.span_membership_set P sc.n (a α) (E α)) (w.truncated_composition_in_kernel P ((J α).Y (X α))) :=
            dist_weighted_avg_le_sum_dist _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            exact (dist_comm _ _).trans_le (h_matrix_eq_2 α (Finset.mem_univ α) (E α) (hIs α))
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : dist (span_of_finset_pairwise Finset.univ fun α => w.truncated_composition_in_kernel P ((J α).Y (X α))) (w.truncated_composition_in_kernel P (w.multi_sieve_apply J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact next_witness
    have h2' : @dist ((w.A.res P).M.F) _ (w.omega_is_good.cone_module_from_family P sc.n (s P) E) (w.omega_is_good.cone_module_from_family P sc.n a E) ≤ r₁ := h2
    have h_g3_fixed : @dist ((w.A.res P).M.F) _ (w.omega_is_good.cone_module_from_family P sc.n a E)
        (span_of_finset_pairwise Finset.univ fun α => w.truncated_composition_in_kernel P ((J α).Y (X α))) ≤ N * sc.e := h3
    have distance_triangle_ineq := dist_triangle4 (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P sc.n (s P) E) (w.omega_is_good.cone_module_from_family P sc.n a E)
      (span_of_finset_pairwise Finset.univ fun α => w.truncated_composition_in_kernel P ((J α).Y (X α)))
    have dist_triangle_inst := dist_triangle (w.truncated_composition_in_kernel P y) (span_of_finset_pairwise Finset.univ fun α => w.truncated_composition_in_kernel P ((J α).Y (X α)))
      (w.truncated_composition_in_kernel P (w.multi_sieve_apply J X))
    rw [hη]
    linarith
  have h_sum_const_eq : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have half_r_s_eq : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have fraction_surj := log_cubic_rational_bounds.rational_expression_bound_log_cubic_rational_bounds hG he0 he1 hN1 three_n_le_gn sc.scale_bound hB (by linarith) d_hyp hc0 power_series_homogenized_eval hI0 hI
  have hε : (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4) +
      (Fintype.card w.D : ℝ) * (B + I + w.supported_by_K_only * (2 * (N * (sc.G + 2)) + 1) *
        (2 * (2 * (N * (sc.G + 2)) + 1) / (sc.e / 64))) /
        (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) * sc.ω.Λ) < 1 := by
    rw [h_sum_const_eq]; linarith
  have hx : w.approximation_sequence y (S ^ 3) B 0 := ⟨y, hy, by simp⟩
  have det_diophantine : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by
    have h : sc.G + 2 ≤ N * (sc.G + 2) := le_mul_of_one_le_left (by linarith) hN1
    linarith only [hR, h, he1, he0, hG]
  have h_linarith_bound : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) := by positivity
  have key := w.dist_bound_via_covering hx approx_comb_bound_2 (by positivity) det_diophantine h_linarith_bound hK sc.ω hIn h_intro_116 hε
  have h_sqrt_eq : Real.sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) =
      sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) = (sc.e / 8) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h_sqrt_eq] at key
  have r1_pos_2 : 0 ≤ r₁ := le_min hr (Real.sqrt_nonneg _)
  refine ⟨y, hy, ?_⟩
  calc dist y (w.multi_sieve_apply J X) ≤ r₁ + (2 * e' + 63 * N * sc.e) := by
        have hk : dist y (w.multi_sieve_apply J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + sc.e / 8 := key
        rw [hη] at hk
        have e_le_n_times_e : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
        linarith
    _ ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * (N : ℝ) ^ 2 * (e' + sc.e) * z) :=
        radius_inequality r1_pos_2 (min_le_left _ _) (min_le_right _ _) hN1 coordinate_satisfies_H he0 he1 hNe he'0 coroot_commutes_with_other_e

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
