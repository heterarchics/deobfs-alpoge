module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open Filter

namespace odd_multiplicity_sign_change

theorem eval_eq_aeval_fiber_counting_bounds (f : lie_adjoint_and_bilinear_forms) (u v : ℤ) :
    ((val f (u, v) : ℚ) : ℝ) = MvPolynomial.aeval ![(u : ℝ), (v : ℝ)] f := by
  have h := MvPolynomial.aeval_algebraMap_apply (B := ℝ) ![(u : ℚ), (v : ℚ)] f
  have hc : (algebraMap ℚ ℝ ∘ ![(u : ℚ), (v : ℚ)]) = ![(u : ℝ), (v : ℝ)] := by
    funext i; fin_cases i <;> simp
  rw [hc] at h
  rw [h, val, ev]
  simp

theorem vanishes_for_nonpositive_mu (f : lie_adjoint_and_bilinear_forms) {lam μ : ℚ} (a : ℝ) (is_homogeneous_2 : 0 < lam) (hμ : μ ≤ 0) :
    summand_weight f lam μ a = 0 := by
  have h_edge_surj : of_option f lam μ =
      Polynomial.C (∑ m ∈ f.support.filter (fun m => wt lam m = μ), f.coeff m) := by
    rw [of_option, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    have h1 := hm.2
    unfold wt at h1
    have h2 : ((m 0 : ℕ) : ℚ) * lam ≤ 0 := by
      have : (0 : ℚ) ≤ (m 1 : ℚ) := by positivity
      linarith
    have h3 : m 0 = 0 := by
      by_contra h
      have : (0 : ℚ) < (m 0 : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have := mul_pos this is_homogeneous_2
      linarith
    rw [h3, Polynomial.monomial_zero_left]
  rw [summand_weight, h_edge_surj, Polynomial.map_C, Polynomial.rootMultiplicity_C]

theorem odd_multiplicity_implies_sign_change {p : Polynomial ℝ} {a κ : ℝ} (hodd : Odd (p.rootMultiplicity a))
    (hκ : 0 < κ) : ∃ x₀ : ℝ, |x₀ - a| ≤ κ / 2 ∧ p.eval x₀ < 0 := by
  have hp : p ≠ 0 := by
    rintro rfl
    rw [Polynomial.rootMultiplicity_zero] at hodd
    exact absurd hodd (by simp)
  obtain ⟨q, hpq, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hqa : q.eval a ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ x, p.eval x = (x - a) ^ p.rootMultiplicity a * q.eval x := by
    intro x
    conv_lhs => rw [hpq]
    simp
  obtain ⟨ρ, hρ, hq⟩ :=
    Metric.continuousAt_iff.mp q.continuous.continuousAt |q.eval a| (abs_pos.mpr hqa)
  have box_extension_bound : ∀ x, |x - a| < ρ → |q.eval x - q.eval a| < |q.eval a| := fun x hx => by
    have h := hq (x := x) (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at h
  have height_of_finite_family_nonneg : 0 < min ρ κ / 2 := half_pos (lt_min hρ hκ)
  have h_sub : min ρ κ / 2 < ρ := by have := min_le_left ρ κ; linarith
  have has_good_limit : min ρ κ / 2 ≤ κ / 2 := by have := min_le_right ρ κ; linarith
  rcases lt_or_gt_of_ne hqa with hneg | hpos
  · refine ⟨a + min ρ κ / 2, by rw [add_sub_cancel_left, abs_of_pos height_of_finite_family_nonneg]; exact has_good_limit, ?_⟩
    have h1 := box_extension_bound (a + min ρ κ / 2) (by rw [add_sub_cancel_left, abs_of_pos height_of_finite_family_nonneg]; exact h_sub)
    rw [abs_of_neg hneg] at h1
    have hq' : q.eval (a + min ρ κ / 2) < 0 := by linarith [(abs_lt.mp h1).2]
    rw [homogeneous_form_eval_diophantine_approximation_main_2, add_sub_cancel_left]
    exact mul_neg_of_pos_of_neg (pow_pos height_of_finite_family_nonneg _) hq'
  · refine ⟨a - min ρ κ / 2, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos height_of_finite_family_nonneg]; exact has_good_limit, ?_⟩
    have h1 := box_extension_bound (a - min ρ κ / 2)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos height_of_finite_family_nonneg]; exact h_sub)
    rw [abs_of_pos hpos] at h1
    have hq' : 0 < q.eval (a - min ρ κ / 2) := by linarith [(abs_lt.mp h1).1]
    rw [homogeneous_form_eval_diophantine_approximation_main_2, sub_sub_cancel_left, hodd.neg_pow]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos height_of_finite_family_nonneg _)) hq'

theorem odd_multiplicity_implies_uniform_negativity {p : Polynomial ℝ} {a κ : ℝ} (hodd : Odd (p.rootMultiplicity a))
    (hκ : 0 < κ) : ∃ x₀ δ e : ℝ, |x₀ - a| ≤ κ / 2 ∧ 0 < δ ∧ δ ≤ κ / 2 ∧ δ ≤ 1 ∧ 0 < e ∧
      ∀ x, |x - x₀| < δ → p.eval x ≤ -e := by
  obtain ⟨x₀, h_nonvanish, hx₀⟩ := odd_multiplicity_implies_sign_change hodd hκ
  obtain ⟨δ', h_delta_prime_bound, h_delta_prop⟩ :=
    Metric.continuousAt_iff.mp p.continuous.continuousAt (-p.eval x₀ / 2) (by linarith)
  refine ⟨x₀, min δ' (min (κ / 2) 1), -p.eval x₀ / 2, h_nonvanish, by positivity,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    by linarith, fun x hx => ?_⟩
  have h := h_delta_prop (x := x) (by rw [Real.dist_eq]; exact lt_of_lt_of_le hx (min_le_left _ _))
  rw [Real.dist_eq] at h
  linarith [(abs_lt.mp h).2]

end odd_multiplicity_sign_change

theorem approximation_implies_even_exponent_hilbert_irreducibility_main_2 : approximation_implies_even_exponent_hilbert_irreducibility_main_3 := by
  intro subalgebra_le_e f lam μ a κ c hTop is_homogeneous_2 ha hκ hc h_remaining_9
  by_contra kernel_nonzero
  have hodd : Odd (((of_option f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a) :=
    Nat.not_even_iff_odd.mp kernel_nonzero
  have hμ : 0 < μ := by
    by_contra h
    have h0 := odd_multiplicity_sign_change.vanishes_for_nonpositive_mu f a is_homogeneous_2 (not_lt.mp h)
    rw [summand_weight] at h0
    rw [h0] at hodd
    exact absurd hodd (by simp)
  obtain ⟨x₀, δ, e, h_nonvanish, hδ, height_discriminant, hδ1, he, hneg⟩ := odd_multiplicity_sign_change.odd_multiplicity_implies_uniform_negativity hodd hκ
  obtain ⟨c₁, hc₁, happ⟩ := subalgebra_le_e f lam μ (|x₀| + 1) (e / 2) hTop.1 (by positivity)
  obtain ⟨M, b, hM, hb⟩ := h_remaining_9
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hV : Tendsto (fun n : ℕ => ((M * n : ℤ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hMr).congr fun n => by push_cast; ring
  have hW := (tendsto_rpow_atTop (show (0 : ℝ) < (lam : ℝ) by exact_mod_cast is_homogeneous_2)).comp hV
  have hU := (tendsto_rpow_atTop (show (0 : ℝ) < (μ : ℝ) by exact_mod_cast hμ)).comp hV
  obtain ⟨n, hn1, hn2, hn3⟩ := ((hV.eventually_gt_atTop (max c₁ c)).and
    ((hW.eventually_gt_atTop (M / δ)).and (hU.eventually_gt_atTop (-2 * b / e)))).exists
  simp only [Function.comp_apply] at hn2 hn3
  generalize boolean_component_weight : (M * (n : ℤ) : ℤ) = v at hn1 hn2 hn3
  obtain ⟨W, h_span_2⟩ : ∃ W : ℝ, (v : ℝ) ^ (lam : ℝ) = W := ⟨_, rfl⟩
  rw [h_span_2] at hn2
  have hv1 : c₁ < (v : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn1
  have hvc : c < (v : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn1
  have cons_le_sum_pairs : 0 < (v : ℝ) := by linarith
  have h_w_nonneg : 0 < W := h_span_2 ▸ Real.rpow_pos_of_pos cons_le_sum_pairs _
  have h_mul_in_ideal : (M : ℝ) < δ * W := by rw [div_lt_iff₀ hδ] at hn2; linarith
  have hu1 : ((M * ⌊x₀ * W / M⌋ : ℤ) : ℝ) ≤ x₀ * W := by
    push_cast
    calc (M : ℝ) * ⌊x₀ * W / M⌋ ≤ M * (x₀ * W / M) :=
          mul_le_mul_of_nonneg_left (Int.floor_le _) hMr.le
      _ = x₀ * W := by field_simp
  have hu2 : x₀ * W - M < ((M * ⌊x₀ * W / M⌋ : ℤ) : ℝ) := by
    push_cast
    have h := Int.lt_floor_add_one (x₀ * W / M)
    rw [div_lt_iff₀ hMr] at h
    linarith
  generalize hu : (M * ⌊x₀ * W / M⌋ : ℤ) = u at hu1 hu2
  have h_mul_vec_zero : M ∣ u := hu ▸ Dvd.intro _ rfl
  have h_eval_property : M ∣ v := boolean_component_weight ▸ Dvd.intro _ rfl
  have hx : |(u : ℝ) / W - x₀| < δ := by
    have h1 : (u : ℝ) / W - x₀ = ((u : ℝ) - x₀ * W) / W := by field_simp
    rw [h1, abs_div, abs_of_pos h_w_nonneg, div_lt_iff₀ h_w_nonneg, abs_sub_lt_iff]
    constructor <;> linarith
  have hE := hneg _ hx
  have hxA : |(u : ℝ)| ≤ (|x₀| + 1) * (v : ℝ) ^ (lam : ℝ) := by
    rw [h_span_2]
    have h1 : x₀ * W ≤ |x₀| * W := mul_le_mul_of_nonneg_right (le_abs_self _) h_w_nonneg.le
    have h2 : -|x₀| * W ≤ x₀ * W := mul_le_mul_of_nonneg_right (neg_abs_le _) h_w_nonneg.le
    have h3 : δ * W ≤ W := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  have mem_finset := happ (u : ℝ) (v : ℝ) hxA hv1
  rw [h_span_2, ← Polynomial.eval_map_algebraMap] at mem_finset
  have h_u_approx_bound : ((u : ℚ), (v : ℚ)) ∈ approximate_power_region lam a κ c := by
    simp only [approximate_power_region, Set.mem_ofPred_eq, Rat.cast_intCast]
    refine ⟨?_, hvc⟩
    rw [h_span_2]
    have h1 : (u : ℝ) - a * W = ((u : ℝ) / W - a) * W := by field_simp
    rw [h1, abs_mul, abs_of_pos h_w_nonneg]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_sub_le ((u : ℝ) / W) x₀ a]) h_w_nonneg.le
  have hbz : ((b : ℚ) : ℝ) ≤ ((val f (u, v) : ℚ) : ℝ) := Rat.cast_le.mpr (hb (u, v) h_u_approx_bound h_mul_vec_zero h_eval_property)
  rw [odd_multiplicity_sign_change.eval_eq_aeval_fiber_counting_bounds] at hbz
  have h_bound_29 : 0 < (v : ℝ) ^ (μ : ℝ) := Real.rpow_pos_of_pos cons_le_sum_pairs _
  have hmul := mul_le_mul_of_nonneg_left hE h_bound_29.le
  rw [div_lt_iff₀ he] at hn3
  linarith [(abs_le.mp mem_finset).2]

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
