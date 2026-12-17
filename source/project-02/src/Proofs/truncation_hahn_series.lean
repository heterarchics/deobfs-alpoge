import Proofs.hensel_dvr_implications
import Proofs.laurent_series_power_series_bounds
import Proofs.laurent_series_deriv
import Proofs.laurent_derivative_product
import Proofs.aeval_power_series_coeff
import Proofs.hahn_series_convergence
import Proofs.gradient_homogeneous_scaling

open MvPolynomial Matrix Filter Topology
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

open smooth_approximation_tools_2.laurent_series_analysis.hahn_series_convergence

private theorem aeval_in_special_set_and_eval_commutes {k : ℕ} (P : MvPolynomial (Fin k) ℂ) {W : Fin k → ℂ⸨X⸩}
    (hW : ∀ j, W j ∈ convergent_hahn_series_subalgebra) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    aeval W P ∈ convergent_hahn_series_subalgebra ∧ ring_hom_from_pq (aeval W P) s = eval (fun j => ring_hom_from_pq (W j) s) P := by
  let W' : Fin k → convergent_hahn_series_subalgebra := fun j => ⟨W j, hW j⟩
  have h1 : aeval W P = convergent_hahn_series_subalgebra.val (aeval W' P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  refine ⟨h1 ▸ (aeval W' P).2, ?_⟩
  rw [h1]
  have h2 := hahn_series_eval_alg_hom_apply s hs hs1 (aeval W' P)
  have h3 : (fun i => eval_sum_hom_to_A s hs hs1 (W' i)) = fun j => ring_hom_from_pq (W j) s :=
    funext fun j => hahn_series_eval_alg_hom_apply s hs hs1 (W' j)
  rw [Subalgebra.coe_val, ← h2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h3, aeval_def,
    Algebra.algebraMap_self]
  rfl

private theorem nonzero_element_nonvanishing_near_zero {f : ℂ⸨X⸩} (hf : f ∈ convergent_hahn_series_subalgebra) (rational_in_zmultiples_implies_zero : f ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ring_hom_from_pq f s ≠ 0 := by
  have ht := smooth_approximation_tools_2.laurent_series_analysis.laurent_series_differentiation.laurent_series_tendsto_coeff hf f.order
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  have kernel_nonzero : f.coeff f.order ≠ 0 := fun h => rational_in_zmultiples_implies_zero (HahnSeries.coeff_order_eq_zero.mp h)
  filter_upwards [ht.eventually_ne kernel_nonzero] with s hs h0
  exact hs (by simp only [ring_hom_from_pq] at h0; rw [h0, zero_mul])

private theorem exists_small_nonzero_satisfying_property {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ p s := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
    simpa using hs
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩ := (h1.and (h.and self_mem_nhdsWithin)).exists
  exact ⟨s, h_unit_valuation_2, hs1, pfaffian_as_determinant_of_submatrix⟩

private theorem hahn_series_eval_mul {a b : ℂ⸨X⸩} (ha : a ∈ convergent_hahn_series_subalgebra) (hb : b ∈ convergent_hahn_series_subalgebra) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : ring_hom_from_pq (a * b) s = ring_hom_from_pq a s * ring_hom_from_pq b s := by
  have := map_mul (eval_sum_hom_to_A s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [hahn_series_eval_alg_hom_apply, hahn_series_eval_alg_hom_apply, hahn_series_eval_alg_hom_apply] at this

private theorem truncation_sub {a b : ℂ⸨X⸩} (ha : a ∈ convergent_hahn_series_subalgebra) (hb : b ∈ convergent_hahn_series_subalgebra) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : ring_hom_from_pq (a - b) s = ring_hom_from_pq a s - ring_hom_from_pq b s := by
  have := map_sub (eval_sum_hom_to_A s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [hahn_series_eval_alg_hom_apply, hahn_series_eval_alg_hom_apply, hahn_series_eval_alg_hom_apply] at this

private theorem truncation_pow {a : ℂ⸨X⸩} (ha : a ∈ convergent_hahn_series_subalgebra) (k : ℕ) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : ring_hom_from_pq (a ^ k) s = ring_hom_from_pq a s ^ k := by
  have := map_pow (eval_sum_hom_to_A s hs hs1) ⟨a, ha⟩ k
  rwa [hahn_series_eval_alg_hom_apply, hahn_series_eval_alg_hom_apply] at this

private theorem truncation_cross_product {u v : Fin 3 → ℂ⸨X⸩} (hu : ∀ j, u j ∈ convergent_hahn_series_subalgebra)
    (frame_derivative_formula : ∀ j, v j ∈ convergent_hahn_series_subalgebra) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (∀ j, (u ⨯₃ v) j ∈ convergent_hahn_series_subalgebra) ∧
      (fun j => ring_hom_from_pq ((u ⨯₃ v) j) s) = (fun j => ring_hom_from_pq (u j) s) ⨯₃ (fun j => ring_hom_from_pq (v j) s) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp only [cross_apply] <;>
      exact sub_mem (mul_mem (hu _) (frame_derivative_formula _)) (mul_mem (hu _) (frame_derivative_formula _))
  · ext j
    fin_cases j <;> simp only [cross_apply] <;>
      simp [truncation_sub (mul_mem (hu _) (frame_derivative_formula _)) (mul_mem (hu _) (frame_derivative_formula _)) hs hs1,
        hahn_series_eval_mul (hu _) (frame_derivative_formula _) hs hs1]

private theorem aeval_optionEquivLeft_decomposition {k : ℕ} (v : Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) : aeval v p = eval v p := by
  rw [aeval_def, Algebra.algebraMap_self]; rfl

private theorem truncation_zero_diophantine_approximation_main_7 (s : ℂ) : ring_hom_from_pq 0 s = 0 := by simp [ring_hom_from_pq]

theorem special_set_theorem_instance : prop_a_implies_b_implies_c_diophantine_approximation_main_7 := by
  intro _ ha_applied δ a n G H H' x X ρ c y z m hδ hG h_q_2 hx commutator_in_r hy hz hyw hzw hc c_le_x hH h_apply_27 height_pos_x h_intro_19 log_height_eq_2
  obtain ⟨homogeneous_mul, h_log_height_nonneg_4, h_third_component_4, w_fourth, h_shift_degree_eq⟩ := commutator_in_r
  rcases le_or_gt m 0 with hm | hm
  · have : 0 ≤ ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ := by positivity
    nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 3 := ⟨δ - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at log_height_eq_2 ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxi : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  have coeff_neg_zero_2 : ∀ j, ∀ n < 0, (X j).coeff n = 0 := fun j n hn => (h_log_height_nonneg_4 j).2 n hn
  have hyc : y ∈ convergent_hahn_series_subalgebra := bounded_coefficients_implies_convergent y hyw
  have coeff_complex_height_bound : z ∈ convergent_hahn_series_subalgebra := bounded_coefficients_implies_convergent z hzw
  set W : Fin 3 → ℂ⸨X⸩ := c • X with h_span
  have w_continuous_on : ∀ j, W j ∈ convergent_hahn_series_subalgebra := fun j =>
    Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption) (c_le_x j)
  have zero_le_w_mul_d : ∀ j, LaurentSeries.derivative ℂ (W j) ∈ convergent_hahn_series_subalgebra := fun j => by
    have := w_continuous_on j
    rw [mem_convergent_hahn_series_iff] at this ⊢
    exact fun s hs hs1 => smooth_approximation_tools_2.laurent_series_analysis.laurent_series_differentiation.derivative_laurent_summable this hs hs1
  have power_ineq_hy1 : aeval W G = 0 := by
    rw [h_span, smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG, homogeneous_mul, mul_zero]
  have log_height_bound_6 : y * aeval W H' = z * aeval W H := by
    rw [h_span, smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hH,
      smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds h_apply_27]
    linear_combination c ^ n * h_intro_19
  have h_aeval_ne_zero_11 : aeval W H' ≠ 0 := by
    rw [h_span, smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds h_apply_27]
    exact mul_ne_zero (pow_ne_zero _ hc) height_pos_x
  have h_deriv_eq_6 : (fun j => LaurentSeries.derivative ℂ (W j)) =
      LaurentSeries.derivative ℂ c • X + c • fun j => LaurentSeries.derivative ℂ (X j) := by
    funext j
    simp only [h_span, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact smooth_approximation_tools_2.laurent_series_analysis.laurent_derivative_product_rule.laurent_derivative_mul c (X j)
  have braid_vector_eq : braid_vector G W = c ^ (e + 2) • braid_vector G X := by
    funext j
    simp only [braid_vector, h_span, Pi.smul_apply, smul_eq_mul]
    rw [smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hG.pderiv (i := j))]
    rfl
  have wronskian_braid_eq : W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j)) = (c ^ 2 * ρ) • braid_vector G X := by
    rw [h_deriv_eq_6, h_span]
    simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, h_shift_degree_eq, smul_zero, zero_add,
      smul_smul]
    ring_nf
  set σ : ℂ⸨X⸩ := ρ * X i ^ e with sigma_def
  set P : Fin 3 → ℂ⸨X⸩ := fun j =>
    (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e with h_p_def_4
  have hPQ : ∀ j, P j = σ * braid_vector G W j := by
    intro j
    show (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e = σ * braid_vector G W j
    rw [wronskian_braid_eq, braid_vector_eq]
    simp only [h_span, Pi.smul_apply, smul_eq_mul, sigma_def]
    ring
  have hσ : σ = aeval ![ρ, X i] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) ℂ) := by
    simp [sigma_def]
  have coeff_neg_zero_4 : ∀ k : Fin 2, ∀ n < 0, (![ρ, X i] k).coeff n = 0 := by
    intro k n hn
    fin_cases k
    · exact h_third_component_4 n hn
    · exact coeff_neg_zero_2 i n hn
  have coeff_neg_zero_5 : ∀ n < 0, σ.coeff n = 0 := fun n hn => by
    rw [hσ]; exact smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.aeval_negative_coeff_zero _ _ coeff_neg_zero_4 hn
  have h_sigma_exists_2 : σ.coeff 0 = ρ.coeff 0 * x i ^ e := by
    rw [hσ, smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.coeff_zero_aeval_commutes _ _ coeff_neg_zero_4]
    simp [(h_log_height_nonneg_4 i).1]
  have h_log_height_3 : x i ≠ 0 := by
    intro h0
    apply hx
    have : ‖x‖ = 0 := by rw [← hxi, h0, norm_zero]
    exact norm_eq_zero.mp this
  have h_coeff_ne_zero_3 : σ.coeff 0 ≠ 0 := by
    rw [h_sigma_exists_2]; exact mul_ne_zero w_fourth.ne_zero (pow_ne_zero _ h_log_height_3)
  have sigma_nonzero : σ ≠ 0 := fun h => h_coeff_ne_zero_3 (by rw [h, HahnSeries.coeff_zero])
  have h_order_zero : σ.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h_coeff_ne_zero_3) (le_of_not_gt fun h => ?_)
    exact sigma_nonzero (HahnSeries.coeff_order_eq_zero.mp (coeff_neg_zero_5 _ h))
  have hfx : (fun j => (X j).coeff 0) = x := funext fun j => (h_log_height_nonneg_4 j).1
  have h_g_def_2 : eval x G = 0 := by
    have := smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.coeff_zero_aeval_commutes G X coeff_neg_zero_2
    rw [homogeneous_mul, HahnSeries.coeff_zero, hfx] at this
    exact this.symm
  obtain ⟨j, hj⟩ : ∃ j, eval x (pderiv j G) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (h_q_2 ℂ (RingHom.id ℂ) x h_g_def_2 hcon)
  have h_coeff_ne_zero_5 : (braid_vector G X j).coeff 0 ≠ 0 := by
    have := smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.coeff_zero_aeval_commutes (pderiv j G) X coeff_neg_zero_2
    rw [hfx] at this
    simp only [braid_vector]
    rw [this]
    exact hj
  have h_q_ne_bot : braid_vector G W j ≠ 0 := by
    rw [braid_vector_eq, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hc) fun h => h_coeff_ne_zero_5 (by rw [h, HahnSeries.coeff_zero])
  have h_top_le_preimage : (braid_vector G W j).coeff (braid_vector G W j).order ≠ 0 := fun h =>
    h_q_ne_bot (HahnSeries.coeff_order_eq_zero.mp h)
  have h_ideal_neq : P j ≠ 0 := by rw [hPQ]; exact mul_ne_zero sigma_nonzero h_q_ne_bot
  have h_ideal_sheaf_order_6 : (P j).order = (braid_vector G W j).order := by
    rw [hPQ, HahnSeries.order_mul sigma_nonzero h_q_ne_bot, h_order_zero, zero_add]
  have h_degree_bound_14 : (P j).coeff (braid_vector G W j).order = σ.coeff 0 * (braid_vector G W j).coeff (braid_vector G W j).order := by
    have := HahnSeries.coeff_mul_order_add_order σ (braid_vector G W j)
    rw [h_order_zero, zero_add, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_order_zero, ← hPQ] at this
    exact this
  have half_r_s_eq : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have half_norm_lt_one : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h_cross_prod := (truncation_cross_product w_continuous_on zero_le_w_mul_d half_r_s_eq half_norm_lt_one).1
  have h_witness_exists_3 : ∀ k, braid_vector G W k ∈ convergent_hahn_series_subalgebra := fun k => (aeval_in_special_set_and_eval_commutes (pderiv k G) w_continuous_on half_r_s_eq half_norm_lt_one).1
  have p_eq_maximal_ideal : ∀ k, P k ∈ convergent_hahn_series_subalgebra := fun k => mul_mem (h_cross_prod k) (pow_mem (w_continuous_on i) e)
  set def_bounded_approximation_arrays_2 : ℂ → Fin 3 → ℂ := fun s k => ring_hom_from_pq (W k) s with unit_congruence_def
  have h_has_deriv_at : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, HasDerivAt (fun t => ring_hom_from_pq (W k) t)
      (ring_hom_from_pq (LaurentSeries.derivative ℂ (W k)) s) s :=
    fun s hs hs1 k => smooth_approximation_tools_2.laurent_series_analysis.laurent_series_differentiation.laurent_series_has_deriv_at (w_continuous_on k) hs hs1
  have hderiv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      deriv def_bounded_approximation_arrays_2 s = fun k => ring_hom_from_pq (LaurentSeries.derivative ℂ (W k)) s := by
    intro s hs hs1
    rw [deriv_pi fun k => (h_has_deriv_at s hs hs1 k).differentiableAt]
    funext k; exact (h_has_deriv_at s hs hs1 k).deriv
  have diff_on_unit_congruence : DifferentiableOn ℂ def_bounded_approximation_arrays_2 {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (differentiableAt_pi.2 fun k => (h_has_deriv_at s hs.1 hs.2 k).differentiableAt).differentiableWithinAt
  have h_braid_vector_eval : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, braid_vector G (def_bounded_approximation_arrays_2 s) k = ring_hom_from_pq (braid_vector G W k) s := by
    intro s hs hs1 k
    show aeval (def_bounded_approximation_arrays_2 s) (pderiv k G) = ring_hom_from_pq (aeval W (pderiv k G)) s
    rw [(aeval_in_special_set_and_eval_commutes (pderiv k G) w_continuous_on hs hs1).2]
    exact aeval_optionEquivLeft_decomposition _ _
  have hPf : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k,
      (def_bounded_approximation_arrays_2 s ⨯₃ deriv def_bounded_approximation_arrays_2 s) k * def_bounded_approximation_arrays_2 s i ^ e = ring_hom_from_pq (P k) s := by
    intro s hs hs1 k
    rw [hderiv s hs hs1, ← (truncation_cross_product w_continuous_on zero_le_w_mul_d hs hs1).2]
    simp only [h_p_def_4]
    rw [hahn_series_eval_mul (h_cross_prod k) (pow_mem (w_continuous_on i) e) hs hs1, truncation_pow (w_continuous_on i) e hs hs1]
  have eval_unit_congruence : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → eval (def_bounded_approximation_arrays_2 s) G = 0 := by
    intro s hs hs1
    rw [← (aeval_in_special_set_and_eval_commutes G w_continuous_on hs hs1).2, power_ineq_hy1, truncation_zero_diophantine_approximation_main_7]
  have log_height_div : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k l,
      (def_bounded_approximation_arrays_2 s ⨯₃ deriv def_bounded_approximation_arrays_2 s) k * def_bounded_approximation_arrays_2 s i ^ (e + 3 - 3) * braid_vector G (def_bounded_approximation_arrays_2 s) l =
        (def_bounded_approximation_arrays_2 s ⨯₃ deriv def_bounded_approximation_arrays_2 s) l * def_bounded_approximation_arrays_2 s i ^ (e + 3 - 3) * braid_vector G (def_bounded_approximation_arrays_2 s) k := by
    intro s hs hs1 k l
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hPf s hs hs1, h_braid_vector_eval s hs hs1, h_braid_vector_eval s hs hs1,
      ← hahn_series_eval_mul (p_eq_maximal_ideal k) (h_witness_exists_3 l) hs hs1, ← hahn_series_eval_mul (p_eq_maximal_ideal l) (h_witness_exists_3 k) hs hs1, hPQ, hPQ, mul_right_comm]
  have hlim : Tendsto (fun s => (def_bounded_approximation_arrays_2 s ⨯₃ deriv def_bounded_approximation_arrays_2 s) j * def_bounded_approximation_arrays_2 s i ^ (e + 3 - 3) / braid_vector G (def_bounded_approximation_arrays_2 s) j)
      (𝓝[≠] 0) (𝓝 (σ.coeff 0)) := by
    have height_eq_one_when_in_ring := smooth_approximation_tools_2.laurent_series_analysis.laurent_series_differentiation.laurent_series_tendsto_coeff (p_eq_maximal_ideal j) (braid_vector G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (h_ideal_sheaf_order_6 ▸ hn))
    have height_of_pair_u_one := smooth_approximation_tools_2.laurent_series_analysis.laurent_series_differentiation.laurent_series_tendsto_coeff (h_witness_exists_3 j) (braid_vector G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
    have ht := height_eq_one_when_in_ring.div height_of_pair_u_one h_top_le_preimage
    rw [h_degree_bound_14, mul_div_cancel_right₀ _ h_top_le_preimage] at ht
    refine ht.congr' ?_
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
      simpa using hs
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, h_braid_vector_eval s hs hs1]
    exact mul_div_mul_right _ _ (zpow_ne_zero _ hs)
  have aeval_in_subalg : aeval W H' ∈ convergent_hahn_series_subalgebra := (aeval_in_special_set_and_eval_commutes H' w_continuous_on half_r_s_eq half_norm_lt_one).1
  have h_log_height_bound_9 : aeval W H ∈ convergent_hahn_series_subalgebra := (aeval_in_special_set_and_eval_commutes H w_continuous_on half_r_s_eq half_norm_lt_one).1
  have deriv_diff_on : DifferentiableOn ℂ (ring_hom_from_pq (aeval W H')) {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (smooth_approximation_tools_2.laurent_series_analysis.laurent_series_differentiation.laurent_series_has_deriv_at aeval_in_subalg hs.1 hs.2).differentiableAt.differentiableWithinAt
  have height_bound_with_discriminant_height_and_lattice_definitions := exists_small_nonzero_satisfying_property (nonzero_element_nonvanishing_near_zero aeval_in_subalg h_aeval_ne_zero_11)
  have h_w_i_ne_zero : W i ≠ 0 := by
    simp only [h_span, Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc fun h => h_log_height_3 ?_
    rw [← (h_log_height_nonneg_4 i).1, h, HahnSeries.coeff_zero]
  have term_agszgt : ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ < 1 ∧ def_bounded_approximation_arrays_2 s ≠ 0 := by
    obtain ⟨s, hs, hs1, h_log_sum_bound⟩ := exists_small_nonzero_satisfying_property (nonzero_element_nonvanishing_near_zero (w_continuous_on i) h_w_i_ne_zero)
    exact ⟨s, hs, hs1, fun h => h_log_sum_bound (congrFun h i)⟩
  have norm_lt_one_bound : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      ring_hom_from_pq y s * eval (def_bounded_approximation_arrays_2 s) H' = ring_hom_from_pq z s * eval (def_bounded_approximation_arrays_2 s) H := by
    intro s hs hs1
    rw [← (aeval_in_special_set_and_eval_commutes H' w_continuous_on hs hs1).2, ← (aeval_in_special_set_and_eval_commutes H w_continuous_on hs hs1).2,
      ← hahn_series_eval_mul hyc aeval_in_subalg hs hs1, ← hahn_series_eval_mul coeff_complex_height_bound h_log_height_bound_9 hs hs1, log_height_bound_6]
  have hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 →
      ring_hom_from_pq (aeval W H') s ≠ 0 → ring_hom_from_pq (aeval W H') t ≠ 0 →
      def_bounded_approximation_arrays_2 s ≠ 0 → def_bounded_approximation_arrays_2 t ≠ 0 → def_bounded_approximation_arrays_2 s ⨯₃ def_bounded_approximation_arrays_2 t = 0 → s = t := by
    intro s t hs hs_lt ht t_lower_bound_3 h_total_degree h_approx_bound_16 hWs _ hst
    have hs1 : ‖s‖ < 1 := by linarith
    have height_eq_one_when_in_ring : ‖t‖ < 1 := by linarith
    obtain ⟨τ, hτ⟩ := smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.cross_product_zero_implies_parallel_aeval_scaling_coefficients hWs hst
    rw [(aeval_in_special_set_and_eval_commutes H' w_continuous_on hs hs1).2] at h_total_degree
    rw [(aeval_in_special_set_and_eval_commutes H' w_continuous_on ht height_eq_one_when_in_ring).2] at h_approx_bound_16
    have e1 := norm_lt_one_bound s hs hs1
    have e2 := norm_lt_one_bound t ht height_eq_one_when_in_ring
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous n →
        eval (def_bounded_approximation_arrays_2 t) Q = τ ^ n * eval (def_bounded_approximation_arrays_2 s) Q := by
      intro Q hQ
      rw [hτ, ← aeval_optionEquivLeft_decomposition, ← aeval_optionEquivLeft_decomposition,
        smooth_approximation_tools_2.laurent_series_analysis.abelian_function_data.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hQ]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting H' h_apply_27, eval2_homogeneous_scaling_compatible_embedding_lifting H hH] at e2
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting H' h_apply_27] at h_approx_bound_16
    have h_inductive_result : τ ^ n ≠ 0 := left_ne_zero_of_mul h_approx_bound_16
    have eval_one_neg_three_sum_twelve : ring_hom_from_pq y t * eval (def_bounded_approximation_arrays_2 s) H' = ring_hom_from_pq z t * eval (def_bounded_approximation_arrays_2 s) H := by
      apply mul_left_cancel₀ h_inductive_result
      linear_combination e2
    refine smooth_approximation_tools_2.laurent_series_analysis.laurent_series_bounds.ideal_sheaf_mul_cancellation_eq hy.1 hy.2 hz.1 hz.2 hyw hzw
      hs hs_lt ht t_lower_bound_3 ?_
    apply mul_right_cancel₀ h_total_degree
    change ring_hom_from_pq y s * ring_hom_from_pq z t * _ = ring_hom_from_pq y t * ring_hom_from_pq z s * _
    linear_combination ring_hom_from_pq z t * e1 - ring_hom_from_pq z s * eval_one_neg_three_sum_twelve
  have hb := smooth_approximation_tools_2.laurent_series_analysis.gradient_homogeneous_bounds.pi_bound_from_gradient_conditions (e + 3) hδ G hG h_q_2 m hm log_height_eq_2 def_bounded_approximation_arrays_2 diff_on_unit_congruence
    eval_unit_congruence term_agszgt i (σ.coeff 0) log_height_div j hlim (ring_hom_from_pq (aeval W H')) deriv_diff_on height_bound_with_discriminant_height_and_lattice_definitions hinj ha_applied
  rw [h_sigma_exists_2, norm_mul, norm_pow, hxi] at hb
  have hpi := Real.pi_gt_three
  have zero_character_bounded_denominator : 0 ≤ ‖x‖ ^ e * ‖ρ.coeff 0‖ * m := by positivity
  have norm_inv_two_rat_le_one : (‖x‖ ^ e * ‖ρ.coeff 0‖ * m) ^ 2 ≤ 40000 * ((e + 3 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 ≤
        Real.pi * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 := by
      gcongr
    nlinarith
  have hd : (3 : ℝ) ≤ ((e + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  nlinarith

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
