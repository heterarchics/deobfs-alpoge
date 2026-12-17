import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

theorem conjecture_a_implies_b_discriminant_height_main : degree_property := by
  intro hsize h_upper_unipotent_eq h_size_2 d hd ε hε
  obtain ⟨delta_bound_hypothesis, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hsize
  obtain ⟨cs, h_xs_zero, hcs⟩ := log_height_upper_bound_height_bounds_and_monotonicity d
  obtain ⟨ch, h_ch, hch⟩ := h_upper_unipotent_eq d
  have moller_character_formula : (0 : ℝ) < 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set e : ℝ := ε / (2 * d) with he
  have he0 : 0 < e := div_pos hε moller_character_formula
  obtain ⟨nested_bool_fin_sum_type, hBt⟩ := h_size_2 d hd e he0
  set K : ℝ := cs ^ 2 * ch ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  refine ⟨((d : ℝ) + 1) ^ (d - 2) * max nested_bool_fin_sum_type 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e, ?_⟩
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with h_eval_2
  obtain ⟨f, t, ht, rational_in_zmultiples_implies_zero, hfd, hD0, bilinear_form_sub_left, hfG⟩ := hch G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have h_f_property : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hBt f hfd hD0 x (y - t * x) V hcop h_f_property hV0
  obtain ⟨hS1, -, h_param_power_bound, -, -, h_decomp_component⟩ := hcs f rational_in_zmultiples_implies_zero hfd
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with one_le_h
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have specialization_transfer_preservation_polynomial_evaluation_and_n : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have x_abs_le_h1 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have h_yt_bound : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have h_witness_17 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have w_h1_nonneg : 0 ≤ H1 := (abs_nonneg _).trans x_abs_le_h1
  have h_h_le_scaled : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [specialization_transfer_preservation_polynomial_evaluation_and_n]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have h1_le_bound : H1 ≤ ((d : ℝ) + 1) * H := by
    have h_alg_indep_apply : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [specialization_transfer_preservation_polynomial_evaluation_and_n]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have height_ge_one : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at h_witness_17 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [h_eval_2])
  have complexification_tensor_lift : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp h_min_spec
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have sl_condition : S ≤ ch * L := bilinear_form_sub_left
  have hS0 : 0 ≤ S := by linarith
  have h_mem_filter_5 : min (max_distance D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √cs * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(cs * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt h_param_power_bound
        _ = √cs * S ^ (d - 1) := by
          rw [Real.sqrt_mul (by linarith)]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (max_distance D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √cs * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √cs * (ch * L) ^ (2 * d - 3) := by gcongr
      _ = √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  have hR : max_distance (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have h_third_2 : max_distance (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := (delta_bound_hypothesis V).2.2 D
      have h2 := (delta_bound_hypothesis V).2.1 hV0
      have h3 := (delta_bound_hypothesis D).2.1 hD0
      have h4 := (delta_bound_hypothesis D).1
      calc max_distance (V * D) ≤ max_distance V * max_distance D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have h_abs_bound_3 : |(V : ℝ)| ≤ cs * S * H1 ^ d := by
      have := h_decomp_component x (y - t * x)
      rw [← h_f_property] at this
      simpa [one_le_h] using this
    have hbound : max_distance (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have l_pos : 0 ≤ L := by linarith
      calc max_distance (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := h_third_2
        _ ≤ (cs * S * H1 ^ d) * (cs * S ^ (2 * d - 2)) := by
          apply mul_le_mul h_abs_bound_3 h_param_power_bound (abs_nonneg _); positivity
        _ = cs ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ cs ^ 2 * (ch * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          have hK0 : 0 ≤ K := by positivity
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ max_distance (V * D) := by linarith [(delta_bound_hypothesis (V * D)).1]
    have hK0 : 0 ≤ K := by positivity
    have hHL : 0 ≤ H * L := by positivity
    calc max_distance (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0.le
      _ = K ^ e * (H * L) ^ ε := by
        rw [Real.mul_rpow hK0 (pow_nonneg hHL _), ← Real.rpow_natCast, ← Real.rpow_mul hHL]
        congr 2
        rw [he]; push_cast; field_simp
  have hB0 : 0 ≤ max nested_bool_fin_sum_type 0 := le_max_right _ _
  have h_max_dist_nonneg : 0 ≤ max_distance V := by linarith [(delta_bound_hypothesis V).1]
  have hm0 : 0 ≤ min (max_distance D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (max_distance D) √|(D : ℝ)| := le_min (by linarith [(delta_bound_hypothesis D).1]) (Real.sqrt_nonneg _)
    positivity
  have valuation_compat_3 : 0 ≤ max_distance (V * D) ^ e := Real.rpow_nonneg (by linarith [(delta_bound_hypothesis (V * D)).1]) _
  have hT' : H1 ^ (d - 2) ≤ max nested_bool_fin_sum_type 0 * max_distance V * (min (max_distance D) √|(D : ℝ)| * S ^ (d - 2)) *
      max_distance (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ nested_bool_fin_sum_type * max_distance V * min (max_distance D) √|(D : ℝ)| * S ^ (d - 2) * max_distance (V * D) ^ e := hT
      _ = nested_bool_fin_sum_type * (max_distance V * (min (max_distance D) √|(D : ℝ)| * S ^ (d - 2)) * max_distance (V * D) ^ e) := by ring
      _ ≤ max nested_bool_fin_sum_type 0 * (max_distance V * (min (max_distance D) √|(D : ℝ)| * S ^ (d - 2)) * max_distance (V * D) ^ e) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by ring
  have h_alg_indep_apply : 0 ≤ H := by linarith
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ h_alg_indep_apply h_h_le_scaled _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (max nested_bool_fin_sum_type 0 * max_distance V * (√cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = ((d : ℝ) + 1) ^ (d - 2) * max nested_bool_fin_sum_type 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e * max_distance V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
