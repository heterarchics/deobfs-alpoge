module

public import Proofs.sieve_weight_construction
public import Proofs.modular_approximation_bounds
public import Proofs.bounded_coefficient_cond
public import Proofs.sieve_weighted_measure
public import Proofs.fiber_counting_variance
public import Proofs.crt_gauss_sum_decompose
public import Proofs.approximate_linear_combination
public import Proofs.additive_combinatorics_sieve_4
public import Proofs.pairwise_independence_sum
public import Proofs.rational_approximation_construction
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace error_correction_log_power_decay_bounds

theorem exists_error_correction {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → product_finite_type → ZMod (q α)} (hX : uniform_random_variable fun o α => X α o) (P : Nat.Primes) (n : ℕ) {τ : ℝ}
    (hτ : τ ≤ 1) (hq : ∀ α, ((P : ℕ) : ℝ) ^ n ≤ τ * q α) :
    ∃ E : σ → product_finite_type → ZMod ((P : ℕ) ^ n), uniform_random_variable (fun o α => E α o) ∧
      ∀ α, probability_x (fun o => E α o ≠ slice_by_fixed_q ((P : ℕ) ^ n) (lift_vec_to_O (X α)) o) ≤ τ := by
  obtain ⟨iterated_bound_prop, hIX⟩ := hX.1
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have integrality_iff_real_cast : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
    have h1 : τ * q α ≤ q α := by nlinarith
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := (hq α).trans h1
    exact_mod_cast this
  obtain ⟨E, Q, h_adjoin_le_q, -, hpr⟩ := additive_combinatorics_sieve.field_ext_pigeonhole_decoding hX (Z := fun _ : product_finite_type => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_index_sets hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) integrality_iff_real_cast
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : uniform_random_variable (shifted_pair (fun o α => E α o) (fun o α => Q α o)) := independent_family_measure.indep_equiv_map h_adjoin_le_q e
  refine ⟨E, independent_family_measure.indep_fst hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ slice_by_fixed_q ((P : ℕ) ^ n) (lift_vec_to_O (X α)) o} ⊆
      {o | lift_vec_to_O (X α) o ≠ lift_vec_to_O (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [slice_by_fixed_q]
    rw [heq]
    simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have zero_character_bounded_denominator : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  calc probability_x (fun o => E α o ≠ slice_by_fixed_q ((P : ℕ) ^ n) (lift_vec_to_O (X α)) o)
      ≤ probability_x (fun o => lift_vec_to_O (X α) o ≠ lift_vec_to_O (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) :=
        measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ τ := by
      rw [div_le_iff₀ zero_character_bounded_denominator]
      push_cast
      exact hq α

theorem field_power_bound {N G e Λ : ℝ} (hN : 1 ≤ N) (three_n_le_gn : N ≤ G) (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) / e ^ 3
      ≤ Λ := by
  set S := N * (G + 2) with hS
  have hS0 : 0 < S := by positivity
  have det_diophantine : 3 ≤ S := by nlinarith
  have hS2 : S ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right three_n_le_gn (by linarith)
    nlinarith
  have hx : 0 < 2 * S / e := by positivity
  have l_pos : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg (by rw [le_div_iff₀ he]; nlinarith)
  have hL : Real.log (2 * S / e) ≤ 4 * G ^ 2 / e := by
    have h1 : Real.log (2 * S / e) ≤ 2 * S / e := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have h_scaled_bound_8 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by linarith) three_n_le_gn 3
  have h_min_spec : 0 ≤ G := by linarith
  have implication_chain_2 : G ^ 2 ≤ G ^ 5 / e := by
    have h1 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans (le_div_self (by positivity) he he1)
  have hH : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * (G ^ 5 / e) := by
    have h1 : N * G ≤ G ^ 2 := by nlinarith
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left three_n_le_gn (by norm_num)) hS2 hS0.le (by positivity)) hL l_pos
        (by positivity)
    have h3 : 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 16000 * (G ^ 5 / e) := by ring
    linarith
  have h_alg_indep_apply : 0 ≤ N * G + 2000 * N * S * Real.log (2 * S / e) := by positivity
  have hP : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤
      8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by norm_num)) h_scaled_bound_8 (by positivity) (by positivity)) hH
      h_alg_indep_apply (by positivity)
  have h_g_le_iterate : (256016 : ℝ) ≤ G ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have h_e2_nonneg : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  refine le_trans ?_ hΛ
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hP (by positivity)
    _ = 256016 * G ^ 10 / e ^ 4 := by field_simp; ring
    _ ≤ (G / e) ^ 20 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 256016 * G ^ 10 * e ^ 20 ≤ 256016 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_left h_e2_nonneg (by positivity)
        _ ≤ G ^ 10 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_g_le_iterate (by positivity)) (by positivity)
        _ = G ^ 20 * e ^ 4 := by ring

theorem thirty_over_T_bound {S : ℝ} (hS : 100 ≤ S) (j k : ℕ) (hjk : j + 5 ≤ k) : 22 * S * S⁻¹ ^ k ≤ S⁻¹ ^ j := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.2 hS0
  have hu : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 4 + 1 + t := ⟨k - (j + 5), by omega⟩
  have cover_by_balls : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have h4 : S⁻¹ ^ 4 ≤ 100⁻¹ ^ 4 := pow_le_pow_left₀ hu0.le hu 4
  have ht : S⁻¹ ^ t ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have hj : 0 ≤ S⁻¹ ^ j := by positivity
  have e1 : 22 * S * S⁻¹ ^ (j + 4 + 1 + t) = 22 * (S * S⁻¹) * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t := by ring
  rw [e1, cover_by_balls]
  have h_derived_series_le : 22 * S⁻¹ ^ 4 ≤ 1 := by nlinarith
  calc 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t ≤ 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * 1 := by gcongr
    _ = S⁻¹ ^ j * (22 * S⁻¹ ^ 4) := by ring
    _ ≤ S⁻¹ ^ j * 1 := mul_le_mul_of_nonneg_left h_derived_series_le hj
    _ = S⁻¹ ^ j := mul_one _

end error_correction_log_power_decay_bounds

theorem scaling_preserves_property_sieve_cone_convolution_main_constructions {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {S G : ℝ} (hreg : ultrafilter_growth_data sc.ω S G) (hST : S ≤ sc.T)
    (w_height_gap : sc.e ≤ S⁻¹ ^ 14) (h_tau_le_galois : sc.τ ≤ delta_i S) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : parameter_size_constraints_complexity_degree_bounds sc.ω S sc.n q)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n fun _ => a) (J : ∀ α, w.field_sieve_data sc (q α) (a α))
    {R D ε : ℝ} (hR : R ≤ S ^ 7) (hD : D ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (h : w.multi_sieve_quality J R D ε)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = (Fintype.card σ : ℝ) ^ (-(1 / 2 : ℝ))) :
    w.compatibility_condition_extension_data_boundedness sc.ω S sc.n (fun _ α => c₀ • a α) q (c₀ * D) (ε + 1 / S) := by
  classical
  intro X hX
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_contradiction : (Fintype.card σ : ℝ) ≤ S := ha.2.1
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 := sc.tau_le_bound_2.trans
    (pow_le_one₀ (div_nonneg hep.le (by linarith)) ((div_le_self hep.le (by linarith)).trans he1))
  have h_scaling : sc.τ ≤ 4 * delta_i S := by
    have : 0 ≤ additive_combinatorics_sieve.delta_i S := by unfold additive_combinatorics_sieve.delta_i; positivity
    linarith
  have proper_analytic_action_4 : ∀ α, uniform_random_variable (X α) := additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve hX
  have c_nonneg_x : (0 : ℝ) ≤ c₀ := c₀.2
  have h_c0_le_one : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h_sqrt_card_eq_one : (c₀ : ℝ) * Real.sqrt (Fintype.card σ) = 1 := by
    rw [hc₀, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨y, hy, hyx⟩ := h X hX
  have hyr : IsRat w.d (c₀ • y) (c₀ * R) (c₀ * D) := hy.smul w.f_prime_additive c₀
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n fun (_ : Nat.Primes) α => c₀ • a α := by
    refine ⟨fun P _ => ⟨fun α => (J α).iterative_join.smul c₀, fun α m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 : ((a α m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    have h2 : (0 : ℝ) ≤ a α m μ := (a α m μ).2
    show ((c₀ * a α m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have ht := additive_combinatorics_sieve.energy_form_bound (by linarith) hst hq hX
  have hex : ∀ P : Nat.Primes, ∃ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), P ∈ sc.ω.S →
      uniform_random_variable (fun o α => E α o) ∧ ∀ α, probability_x (fun o => E α o ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O (X α)) o) ≤ sc.τ := by
    intro P
    by_cases hP : P ∈ sc.ω.S
    · have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
      have hq' : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α := by
        intro α
        have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
        have h2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h1
        have h3 := (J α).hat
        linarith
      obtain ⟨E, fourier_parity, implies_euclidean_plane⟩ := error_correction_log_power_decay_bounds.exists_error_correction hX P sc.n hτ1 hq'
      exact ⟨E, fun _ => ⟨fourier_parity, implies_euclidean_plane⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hP⟩
  choose E hE using hex
  have finite_prod_swap := (w.approximate_linear_combination_bound Finset.univ (le_of_eq Finset.card_univ) Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (fun α _ => (J α).mean _ (proper_analytic_action_4 α))
    (fun α _ => (J α).approx _ (proper_analytic_action_4 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) hep he1 hep rfl
    (error_correction_log_power_decay_bounds.field_power_bound hN1 (by linarith) (by linarith) hep he1 sc.scale_bound)).2
  simp only [one_smul] at finite_prod_swap
  have h_matrix_eq_2 := prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E' : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E' (lift_vec_to_O (X α)) →
      dist (w.A.field_map P ((J α).Y (X α))) (w.parallel_set P sc.n (a α) E') ≤ sc.e)
    fun α _ => (J α).names (X α) (proper_analytic_action_4 α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_matrix_eq_2
  have hRS : (c₀ : ℝ) * R ≤ S ^ 7 := by
    rcases le_total 0 R with r_nonneg | r_nonneg
    · calc (c₀ : ℝ) * R ≤ 1 * R := mul_le_mul_of_nonneg_right h_c0_le_one r_nonneg
        _ = R := one_mul R
        _ ≤ S ^ 7 := hR
    · have h1 : (c₀ : ℝ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos c_nonneg_x r_nonneg
      have h2 : (0 : ℝ) ≤ S ^ 7 := by positivity
      linarith
  have blocks_eq : (Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) w_height_gap hep.le (by positivity)
  have cardinality_bound_5 : (21 * Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) w_height_gap hep.le (by positivity)
  have h_log_cubed_eq_2 : (Fintype.card σ : ℝ) * sc.e + sc.e ≤ S⁻¹ ^ 9 := by
    have h1 := error_correction_log_power_decay_bounds.thirty_over_T_bound hS 9 14 (by norm_num)
    have e1 : (Fintype.card σ + 1 : ℝ) * sc.e = Fintype.card σ * sc.e + sc.e := by ring
    linarith
  have h_j_bound_2 : 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e ≤ S⁻¹ ^ 2 := by
    have h1 := error_correction_log_power_decay_bounds.thirty_over_T_bound hS 2 14 (by norm_num)
    have e1 : (21 * Fintype.card σ + 1 : ℝ) * sc.e = 20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := by
      ring
    linarith
  refine w.main_counting_simplified hreg ht hyr hRS E (fun P hP => ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans h_scaling⟩)
    (g := fun _ => ε) (fun _ => hε) (e := ε) (by linarith) (prime_weight_structure.weighted_sum_bound_by_pointwise (ω := sc.ω) fun _ _ => le_rfl) ?_
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := sc.ω) h_matrix_eq_2 finite_prod_swap) h_log_cubed_eq_2 ?_
  rintro P hP ⟨hn, hm⟩
  have h_conjugation := hE P hP
  have fiberwise_indep := additive_combinatorics_sieve.fiberwise_independent h_conjugation.1
  have hyx' : dist y (span_of_finset_pairwise Finset.univ fun α => (J α).Y (X α)) ≤ ε * Real.sqrt (Fintype.card σ) := hyx
  have hsum : dist (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P ((J α).Y (X α)))
      (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (E P α)) ≤ Fintype.card σ * sc.e := by
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    calc ∑ α, dist (w.A.field_map P ((J α).Y (X α))) (w.parallel_set P sc.n (a α) (E P α)) ≤ ∑ _α : σ, sc.e :=
          Finset.sum_le_sum fun α _ => hn α (Finset.mem_univ _) (E P α) ⟨fiberwise_indep α, h_conjugation.2 α⟩
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have v_le_bound_expr : dist (w.A.field_map P y) (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (E P α)) ≤
      ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e) + Fintype.card σ * sc.e :=
    (dist_triangle4 _ (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => (J α).Y (X α)))
      (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P ((J α).Y (X α))) _).trans
      (add_le_add (add_le_add ((entropy_decomposition_determinant.probabilistic_independence_bounds.restriction_is_contraction P y _).trans hyx') hm) hsum)
  have height_product_bound_height_invariance_and_dependence : w.cone_module_from_family P sc.n (fun α => c₀ • a α) (E P) =
      c₀ • span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (E P α) := by
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family
    rw [smul_sum_commute]
    congr 1
    funext α
    exact w.scalar_mul_rational_approximation_construction P (J α).iterative_join c₀ (fiberwise_indep α)
  show dist (w.A.field_map P (c₀ • y)) (w.cone_module_from_family P sc.n (fun α => c₀ • a α) (E P)) ≤ ε + S⁻¹ ^ 2
  rw [entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, height_product_bound_height_invariance_and_dependence, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  have h_log_height_nonneg_2 : 0 ≤ 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e := by positivity
  have h_coefficient_bound_4 : (c₀ : ℝ) * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) ≤
      20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := mul_le_of_le_one_left h_log_height_nonneg_2 h_c0_le_one
  calc (c₀ : ℝ) * dist (w.A.field_map P y) (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (E P α))
      ≤ c₀ * (ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e)) := by
        refine mul_le_mul_of_nonneg_left ?_ c_nonneg_x
        linarith
    _ = ε * (c₀ * Real.sqrt (Fintype.card σ)) +
          c₀ * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) := by ring
    _ ≤ ε + S⁻¹ ^ 2 := by rw [h_sqrt_card_eq_one]; linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
