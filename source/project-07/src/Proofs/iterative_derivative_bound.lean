module
public import Proofs.bivariate_poly_density
public import Proofs.directional_deriv_bound
public import Proofs.polynomial_slice_expansion
public import Proofs.polynomial_eval_lower_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace directional_derivative_iterative_bound
open MvPolynomial
open scoped Polynomial

theorem iterative_bound_inequality_directional_derivative_iterative_bound (k : ℕ) (e₁ A G y w V s : ℝ) (he₁ : 0 < e₁) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hy : 1 ≤ y) (h_y_property : 2 * G / e₁ ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V)
    (h : e₁ * |s| * y ^ k ≤ A * y ^ (k - 1) * w ^ (k - 1) * V + G * y ^ (k - 1) * (1 + |s|))
    (hk : 1 ≤ k) :
    |s| * y ≤ 2 * (A + G) / e₁ * w ^ (k - 1) * (1 + V) := by
  have hyk : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ]; congr 1; omega
  have hy0 : 0 < y ^ (k - 1) := by positivity
  have h_g_exists : G ≤ e₁ * y / 2 := by rw [div_le_iff₀ he₁] at h_y_property; linarith
  have hs := abs_nonneg s
  have hw1 : 1 ≤ w ^ (k - 1) := one_le_pow₀ hw
  have key : e₁ / 2 * (|s| * y) ≤ A * w ^ (k - 1) * V + G := by
    have h2 : y ^ (k - 1) * (e₁ / 2 * (|s| * y)) ≤ y ^ (k - 1) * (A * w ^ (k - 1) * V + G) := by
      rw [hyk] at h
      nlinarith [mul_le_mul_of_nonneg_left h_g_exists (mul_nonneg hy0.le hs)]
    exact le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₁]
  nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.2 hw1) hV), mul_nonneg hG (sub_nonneg.2 hw1),
    mul_nonneg hG hV, mul_nonneg (mul_nonneg hG (sub_nonneg.2 hw1)) hV, mul_nonneg hA hV]

theorem power_bound_simplification (k L : ℕ) (ε₀ K y V : ℝ) (hL : ε₀ * L ≤ 1 / 2) (hK : 0 ≤ K)
    (hy : 1 ≤ y) (hV : 0 ≤ V) (h : y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1)) :
    y ≤ K ^ 2 * (1 + V) ^ (4 * k + 2) := by
  have hy0 : 0 < y := by linarith
  have hw : (y ^ ε₀) ^ L ≤ Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy hL
  have hX : 0 ≤ (1 + V) ^ (2 * k + 1) := by positivity
  have h1 : Real.sqrt y * Real.sqrt y ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by
    rw [Real.mul_self_sqrt hy0.le]
    calc y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1) := h
      _ ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by gcongr
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have h2 : Real.sqrt y ≤ K * (1 + V) ^ (2 * k + 1) := by
    have : Real.sqrt y * Real.sqrt y ≤ Real.sqrt y * (K * (1 + V) ^ (2 * k + 1)) := by linarith
    exact le_of_mul_le_mul_left this hsq
  have h3 := mul_self_le_mul_self hsq.le h2
  rw [Real.mul_self_sqrt hy0.le] at h3
  calc y ≤ K * (1 + V) ^ (2 * k + 1) * (K * (1 + V) ^ (2 * k + 1)) := h3
    _ = K ^ 2 * (1 + V) ^ (4 * k + 2) := by ring

theorem combined_exponent_bound_directional_derivative_iterative_bound (k : ℕ) (ε ε₀ h_y_bound_3 exponent_bound_2 y V s : ℝ) (hε₀ : 0 < ε₀)
    (hε : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε) (h_nonneg_7 : 0 ≤ h_y_bound_3) (h_nonneg_3 : 0 ≤ exponent_bound_2) (hy : 1 ≤ y)
    (hV : 0 ≤ V)
    (hyV : y ≤ exponent_bound_2 * (1 + V) ^ (4 * k + 2)) (hs : |s| * y ≤ h_y_bound_3 * (y ^ ε₀) ^ (k - 1) * (1 + V)) :
    |s| * y ≤ h_y_bound_3 * exponent_bound_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hV1 : 1 ≤ 1 + V := by linarith
  have he : 0 ≤ ε₀ * (k - 1 : ℕ) := by positivity
  have h1 : (y ^ ε₀) ^ (k - 1) ≤ exponent_bound_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    calc y ^ (ε₀ * (k - 1 : ℕ)) ≤ (exponent_bound_2 * (1 + V) ^ (4 * k + 2)) ^ (ε₀ * (k - 1 : ℕ)) :=
          Real.rpow_le_rpow hy0 hyV he
      _ = exponent_bound_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ((4 * k + 2 : ℕ) * (ε₀ * (k - 1 : ℕ))) := by
          rw [Real.mul_rpow h_nonneg_3 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ exponent_bound_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
          have h4 :
              ((4 * k + 2 : ℕ) : ℝ) * (ε₀ * (k - 1 : ℕ)) = ε₀ * (k - 1 : ℕ) * (4 * k + 2) := by
            push_cast; ring
          gcongr
          linarith
  calc |s| * y ≤ h_y_bound_3 * (y ^ ε₀) ^ (k - 1) * (1 + V) := hs
    _ ≤ h_y_bound_3 * (exponent_bound_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε) * (1 + V) := by gcongr
    _ = h_y_bound_3 * exponent_bound_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

theorem binomial_sum_bound_directional_derivative_iterative_bound (D i : ℕ) (c : ℕ → ℝ) (T V s : ℝ) (hT : 0 ≤ T)
    (hc : ∀ n, |c n| ≤ T ^ n * V) :
    |∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) * c (n + i) * (-s) ^ n| ≤
      (∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ)) * T ^ i * V * (1 + T * |s|) ^ D := by
  have hV : 0 ≤ V := le_trans (abs_nonneg _) ((hc 0).trans (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have h_n_le_d : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hTs : 0 ≤ T * |s| := by positivity
  have h1 : (T * |s|) ^ n ≤ (1 + T * |s|) ^ D :=
    (pow_le_pow_left₀ hTs (by linarith) n).trans (pow_le_pow_right₀ (by linarith) h_n_le_d)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
  have h2 : |c (n + i)| * |s| ^ n ≤ T ^ i * V * (1 + T * |s|) ^ D := by
    calc |c (n + i)| * |s| ^ n ≤ T ^ (n + i) * V * |s| ^ n := by gcongr; exact hc _
      _ = T ^ i * V * (T * |s|) ^ n := by ring
      _ ≤ T ^ i * V * (1 + T * |s|) ^ D := by gcongr
  calc ((n + i).choose i : ℝ) * |c (n + i)| * |s| ^ n
      = ((n + i).choose i : ℝ) * (|c (n + i)| * |s| ^ n) := by ring
    _ ≤ ((n + i).choose i : ℝ) * (T ^ i * V * (1 + T * |s|) ^ D) := by gcongr
    _ = ((n + i).choose i : ℝ) * T ^ i * V * (1 + T * |s|) ^ D := by ring

theorem recursive_bound_estimation (i k : ℕ) (e₂ M field_data h_y_bound_3 y w V s : ℝ) (he₂ : 0 < e₂) (hM : 0 ≤ M) (h_def_7 : 0 ≤ field_data)
    (hy : 1 ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V) (hk : 1 ≤ k)
    (hs : |s| * y ≤ h_y_bound_3 * w ^ (k - 1) * (1 + V))
    (h : e₂ * y ^ (i + 1) ≤ M * (field_data * y * w) ^ i * V * (1 + field_data * y * w * |s|) ^ (2 * k)) :
    y ≤ M * field_data ^ i * (1 + field_data * h_y_bound_3) ^ (2 * k) / e₂ * w ^ (i + k * (2 * k)) *
      (1 + V) ^ (2 * k + 1) := by
  have hwk : w * w ^ (k - 1) = w ^ k := by rw [← pow_succ']; congr 1; omega
  have h_one_le_pow_6 : 1 ≤ w ^ k := one_le_pow₀ hw
  have morphism_evaluation_at_points : 1 + field_data * y * w * |s| ≤ (1 + field_data * h_y_bound_3) * w ^ k * (1 + V) := by
    have : field_data * y * w * |s| ≤ field_data * h_y_bound_3 * w ^ k * (1 + V) := by
      calc field_data * y * w * |s| = field_data * w * (|s| * y) := by ring
        _ ≤ field_data * w * (h_y_bound_3 * w ^ (k - 1) * (1 + V)) := by gcongr
        _ = field_data * h_y_bound_3 * (w * w ^ (k - 1)) * (1 + V) := by ring
        _ = field_data * h_y_bound_3 * w ^ k * (1 + V) := by rw [hwk]
    nlinarith [mul_le_mul h_one_le_pow_6 (le_refl (1 + V)) (by linarith) (by linarith : (0:ℝ) ≤ w ^ k)]
  have h_z_nonneg : 0 ≤ 1 + field_data * y * w * |s| := by positivity
  have house_pow_le_pow_house : (1 + field_data * y * w * |s|) ^ (2 * k) ≤
      (1 + field_data * h_y_bound_3) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k) := by
    calc (1 + field_data * y * w * |s|) ^ (2 * k) ≤ ((1 + field_data * h_y_bound_3) * w ^ k * (1 + V)) ^ (2 * k) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  have hy0 : 0 < y ^ i := by positivity
  have h2 : y ^ i * (e₂ * y) ≤ y ^ i * (M * field_data ^ i * (1 + field_data * h_y_bound_3) ^ (2 * k) *
      w ^ (i + k * (2 * k)) * (1 + V) ^ (2 * k + 1)) := by
    have hV1 : V ≤ 1 + V := by linarith
    calc y ^ i * (e₂ * y) = e₂ * y ^ (i + 1) := by ring
      _ ≤ M * (field_data * y * w) ^ i * V * (1 + field_data * y * w * |s|) ^ (2 * k) := h
      _ ≤ M * (field_data * y * w) ^ i * (1 + V) *
          ((1 + field_data * h_y_bound_3) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k)) := by gcongr
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₂]
  linarith

end directional_derivative_iterative_bound

open MvPolynomial directional_derivative_iterative_bound in
theorem approximation_from_hypotheses_instance : approximation_from_hypotheses_hilbert_irreducibility_main := by
  intro h_intro_52 f k a b ε hk hε h_extra_hypothesis
  obtain ⟨F, a', b', h_le_trans, in_tsch_eval, hsupp, ⟨mk, h_mk_property, h_kernel_nonzero_2, lift_result⟩, ⟨sigma_fst_is_nat_fn, sigma_snd_eq, hmi⟩⟩ := h_extra_hypothesis
  have from_membership : 1 ≤ k := by omega
  have hpj : (slice_x0_degree F (sigma_fst_is_nat_fn 0)).coeff (sigma_fst_is_nat_fn 1) = F.coeff sigma_fst_is_nat_fn := slice_coeff_extract F sigma_fst_is_nat_fn
  have coeff_sigma_fst_ne_zero : F.coeff sigma_fst_is_nat_fn ≠ 0 := mem_support_iff.1 sigma_snd_eq
  have hp0 : slice_x0_degree F (sigma_fst_is_nat_fn 0) ≠ 0 := fun h => coeff_sigma_fst_ne_zero (by rw [← hpj, h, Polynomial.coeff_zero])
  have hpd : sigma_fst_is_nat_fn 1 ≤ (slice_x0_degree F (sigma_fst_is_nat_fn 0)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hpj]; exact coeff_sigma_fst_ne_zero)
  obtain ⟨e₀, R₀, he₀, hR₀, ideal_restriction_norm_bound⟩ := polynomial_eval_lower_bound_directional_derivative_iterative_bound _ hp0
  have hD : ∀ m ∈ F.support, m 0 ≤ 2 * k := fun m hm => by
    rcases (hsupp m hm).1 with h | h <;> omega
  set i := sigma_fst_is_nat_fn 0 with hi
  set L := i + k * (2 * k) with hL
  set ε₀ : ℝ := min (1 / (2 * ((L : ℝ) + 1))) (ε / ((4 * k + 2) * k)) with def_x
  have h_k_le_d : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have h_eps_le_one : ε₀ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ L := by positivity
    linarith)
  have eps_l_bound : ε₀ * L ≤ 1 / 2 := by
    have h1 : ε₀ * (2 * ((L : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have epsilon_bound : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε := by
    have h1 : ε₀ * ((4 * k + 2) * k) ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ (4 * k + 2) * k)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  obtain ⟨H, C₀, hH, hC₀, h_module_ext⟩ := h_intro_52 f ε₀ hε₀
  set δ := a' - a with h_det_eq_7
  have h_delta_nonneg : 0 < |δ| := abs_pos.2 (sub_ne_zero.2 h_le_trans)
  set α := a' / (a' - a) with hα
  set β := 1 / (a' - a) with hβ
  set κ := |δ| / 2 with hκ
  set K₁ := 2 + |a| + κ with hK₁
  set K₃ := 2 * |α| + |β| * K₁ with hK₃
  set field_data := C₀ * K₁ * K₃ with h_def_7
  set h_divisibility_lift := 1 + κ + |b| + |δ| + |b'| with h_l_over_eps
  set γ := F.coeff mk with hγ
  have h_diag_bound : γ ≠ 0 := mem_support_iff.1 h_mk_property
  set e₁ := k * |γ| * (|δ| / 4) ^ k with he₁
  set derivation_frame_existence := ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) with h_finite_dim_field
  set G := derivation_frame_existence * h_divisibility_lift ^ (k - 1) with hG
  set h_y_bound_3 := 2 * (field_data ^ (k - 1) + G) / e₁ with h_nonneg_7
  set M := ∑ n ∈ Finset.range (2 * k + 1), ((n + i).choose i : ℝ) with hM
  set e₂ := e₀ * (|δ| / 4) ^ (i + 1) with he₂
  set exponent_bound_2 := M * field_data ^ i * (1 + field_data * h_y_bound_3) ^ (2 * k) / e₂ with h_nonneg_3
  set c := max (max 1 (4 * |b'| / |δ|)) (max (2 * G / e₁) (4 * R₀ / |δ|)) with hc
  have h_nonneg_expression : 0 < κ := by positivity
  have h_k_one_le : 1 ≤ K₁ := by have := abs_nonneg a; linarith
  have hc1 : 1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hcb : 4 * |b'| / |δ| ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have power_series_homogenized_eval : 2 * G / e₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcR : 4 * R₀ / |δ| ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have h_e1_nonneg : 0 < e₁ :=
    mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (abs_pos.2 h_diag_bound)) (pow_pos (div_pos h_delta_nonneg four_pos) k)
  have h_height_degree_bounds : 0 < e₂ := mul_pos he₀ (pow_pos (div_pos h_delta_nonneg four_pos) _)
  have h_c0_nonneg : 0 ≤ C₀ := by linarith
  have h_k3_nonneg : 0 ≤ K₃ := by have := abs_nonneg α; have := abs_nonneg β; positivity
  have quotient_nonneg : 0 ≤ field_data := mul_nonneg (mul_nonneg h_c0_nonneg (by linarith)) h_k3_nonneg
  have loc_fun_prop : 1 ≤ h_divisibility_lift := by
    have := abs_nonneg b; have := abs_nonneg b'; have := abs_nonneg δ; linarith
  have derivation_nonneg : 0 ≤ derivation_frame_existence := Finset.sum_nonneg fun m _ => by positivity
  have h_min_spec : 0 ≤ G := mul_nonneg derivation_nonneg (pow_nonneg (by linarith) _)
  have div_nonneg_proof : 0 ≤ h_y_bound_3 := div_nonneg (by have := pow_nonneg quotient_nonneg (k - 1); linarith) h_e1_nonneg.le
  have omega1_relation : 0 ≤ M := Finset.sum_nonneg fun n _ => by positivity
  have div_nonneg_bound : 0 ≤ exponent_bound_2 := div_nonneg (mul_nonneg (mul_nonneg omega1_relation (pow_nonneg quotient_nonneg _))
    (pow_nonneg (by have := mul_nonneg quotient_nonneg div_nonneg_proof; linarith) _)) h_height_degree_bounds.le
  clear_value c exponent_bound_2 e₂ M h_y_bound_3 G derivation_frame_existence e₁ γ h_divisibility_lift field_data K₃ K₁ κ β α δ ε₀ L
  refine ⟨H, max (exponent_bound_2 ^ 2) (h_y_bound_3 * (exponent_bound_2 ^ 2) ^ (ε₀ * (k - 1 : ℕ))), hH, κ, c, h_nonneg_expression, by linarith, ?_⟩
  intro z hz h_coeff_degree_2
  obtain ⟨coordinate_satisfies_H, hz2⟩ := hz
  simp only [Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at coordinate_satisfies_H hz2
  set x : ℝ := (z.1 : ℝ) with hx
  set y : ℝ := (z.2 : ℝ) with hy
  set V := |(val f z : ℝ)| with hV
  have hV0 : 0 ≤ V := abs_nonneg _
  have hy1 : 1 ≤ y := hc1.trans hz2.le
  have hyb : 4 * |b'| / |δ| ≤ y := hcb.trans hz2.le
  have h_y_property : 2 * G / e₁ ≤ y := power_series_homogenized_eval.trans hz2.le
  have hyR : 4 * R₀ / |δ| ≤ y := hcR.trans hz2.le
  have hxa : |x - a * y| ≤ κ * y := coordinate_satisfies_H
  have h_norm_x_zero_ge_one : |x| ≤ (|a| + κ) * y := by
    have h1 : |x| ≤ |x - a * y| + |a * y| := by
      have := abs_add_le (x - a * y) (a * y); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    linarith
  set s := x - a * y - b with hs
  set t := x - a' * y - b' with ht
  set w := y ^ ε₀ with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy1 hε₀.le
  set φ := aeval (span_single x y α β) (map (algebraMap ℚ ℝ) f) with phi_def
  clear_value w t s V y x
  have hφ : φ = aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F := by
    rw [phi_def, in_tsch_eval, hα, hβ, hs, ht]; exact aeval_linear_substitution_identity_directional_derivative_iterative_bound a a' b b' x y h_le_trans F
  have log_height_upper_bound_height_bounds_and_monotonicity : S_bound z ≤ K₁ * y := by
    have : S_bound z = 1 + |x| + |y| := by rw [hx, hy]; rfl
    rw [this, abs_of_pos (by linarith : (0 : ℝ) < y), hK₁]
    linarith
  have h_bounded_dependence_13 : 0 ≤ S_bound z := by unfold S_bound; positivity
  have h_weight_bound_9 : S_bound z ^ ε₀ ≤ K₁ * w := by
    calc S_bound z ^ ε₀ ≤ (K₁ * y) ^ ε₀ := Real.rpow_le_rpow h_bounded_dependence_13 log_height_upper_bound_height_bounds_and_monotonicity hε₀.le
      _ = K₁ ^ ε₀ * w := by rw [hw]; exact Real.mul_rpow (by linarith) (by linarith)
      _ ≤ K₁ * w := by
        gcongr
        calc K₁ ^ ε₀ ≤ K₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_k_one_le h_eps_le_one
          _ = K₁ := Real.rpow_one K₁
  have hPQ : |α| * (1 + |y|) + |β| * (1 + |x|) ≤ K₃ * y := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < y)]
    have h1 : 1 + |x| ≤ K₁ * y := by rw [hK₁]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    have h3 : |α| * (1 + y) ≤ |α| * (2 * y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
    rw [hK₃]; linarith
  have valuation_subring_integral_2 : 0 ≤ C₀ * S_bound z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) := by positivity
  have hT : C₀ * S_bound z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ field_data * y * w := by
    calc C₀ * S_bound z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ C₀ * (K₁ * w) * (K₃ * y) := by
          gcongr
      _ = field_data * y * w := by rw [h_def_7]; ring
  have h_deg : ∀ n, |φ.coeff n| ≤ (field_data * y * w) ^ n * V := fun n => by
    refine (coefficient_bound_via_partial_derivatives x y α β (C₀ * S_bound z ^ ε₀) (1 + |y|) (1 + |x|) V _
      (fun i j => ?_) n).trans ?_
    · rw [hx, hy, eval_integer_point_matches_val, hV]; exact h_module_ext z h_coeff_degree_2 i j
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ valuation_subring_integral_2 hT n) hV0
  have divisibility_subset_monotone : |s| ≤ h_divisibility_lift * y := by
    have h1 : |s| ≤ |x - a * y| + |b| := by rw [hs]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b)
    have h3 := mul_nonneg (abs_nonneg δ) (by linarith : (0 : ℝ) ≤ y)
    have h4 := mul_nonneg (abs_nonneg b') (by linarith : (0 : ℝ) ≤ y)
    rw [h_l_over_eps]; linarith
  have h_nu_exists : x - a * y - δ * y - b' = t := by rw [h_det_eq_7, ht]; ring
  have ht_monotone_in_diameter : |t| ≤ h_divisibility_lift * y := by
    rw [← h_nu_exists]
    have h1 : |x - a * y - δ * y - b'| ≤ |x - a * y| + |δ * y| + |b'| := by
      have := abs_sub (x - a * y - δ * y) b'
      have := abs_sub (x - a * y) (δ * y)
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b')
    have h3 := mul_nonneg (abs_nonneg b) (by linarith : (0 : ℝ) ≤ y)
    rw [h_l_over_eps]; linarith
  have alg_indep_kernel_height_bound : |δ| / 4 * y ≤ |t| := by
    have h1 : |δ * y| ≤ |x - a * y| + |t| + |b'| := by
      have : δ * y = (x - a * y) - t - b' := by rw [← h_nu_exists]; ring
      rw [this]
      have := abs_sub ((x - a * y) - t) b'
      have := abs_sub (x - a * y) t
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    rw [div_le_iff₀ h_delta_nonneg] at hyb
    rw [hκ] at hxa
    linarith
  have hR1 : 1 ≤ h_divisibility_lift * y := one_le_mul_of_one_le_of_one_le loc_fun_prop hy1
  have hlead := coeff_k_minus_1_approximation F k from_membership hsupp mk h_kernel_nonzero_2 lift_result s t (h_divisibility_lift * y) hR1 divisibility_subset_monotone ht_monotone_in_diameter
  rw [← hφ, ← hγ, ← h_finite_dim_field] at hlead
  have e1_abs_s_bound : e₁ * |s| * y ^ k ≤ field_data ^ (k - 1) * y ^ (k - 1) * w ^ (k - 1) * V +
      G * y ^ (k - 1) * (1 + |s|) := by
    have h1 : e₁ * |s| * y ^ k ≤ |k * γ * s * t ^ k| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc e₁ * |s| * y ^ k = k * |γ| * |s| * (|δ| / 4 * y) ^ k := by rw [he₁, mul_pow]; ring
        _ ≤ k * |γ| * |s| * |t| ^ k := by gcongr
    have h2 : |k * γ * s * t ^ k| ≤ |φ.coeff (k - 1)| + derivation_frame_existence * (h_divisibility_lift * y) ^ (k - 1) * (1 + |s|) := by
      have := abs_sub_abs_le_abs_sub (k * γ * s * t ^ k) (φ.coeff (k - 1))
      rw [abs_sub_comm] at this
      linarith
    calc e₁ * |s| * y ^ k ≤ (field_data * y * w) ^ (k - 1) * V + derivation_frame_existence * (h_divisibility_lift * y) ^ (k - 1) * (1 + |s|) := by
          linarith [h_deg (k - 1)]
      _ = _ := by rw [hG, mul_pow, mul_pow, mul_pow]; ring
  have h_convex_bound := iterative_bound_inequality_directional_derivative_iterative_bound k e₁ (field_data ^ (k - 1)) G y w V s h_e1_nonneg (pow_nonneg quotient_nonneg _) h_min_spec
    hy1 h_y_property hw1 hV0 e1_abs_s_bound from_membership
  rw [← h_nonneg_7] at h_convex_bound
  have binom_expansion := slice_eval_binomial_expansion F s t i (2 * k) hD
  rw [← hφ] at binom_expansion
  have hsum := binomial_sum_bound_directional_derivative_iterative_bound (2 * k) i (fun n => φ.coeff n) (field_data * y * w) V s
    (mul_nonneg (mul_nonneg quotient_nonneg (by linarith)) (by linarith)) h_deg
  rw [← binom_expansion, ← hM] at hsum
  have log_bound_4 : R₀ ≤ |t| := by
    rw [div_le_iff₀ h_delta_nonneg] at hyR
    linarith
  have height_eq_one_when_in_ring : 1 ≤ |t| := hR₀.trans log_bound_4
  have total_coeff_degree : i + 1 ≤ (slice_x0_degree F i).natDegree := by omega
  have h3 : e₂ * y ^ (i + 1) ≤ e₀ * |t| ^ (slice_x0_degree F i).natDegree := by
    calc e₂ * y ^ (i + 1) = e₀ * (|δ| / 4 * y) ^ (i + 1) := by rw [he₂, mul_pow]; ring
      _ ≤ e₀ * |t| ^ (i + 1) := by gcongr
      _ ≤ e₀ * |t| ^ (slice_x0_degree F i).natDegree := by gcongr
  have submean_ineq := recursive_bound_estimation i k e₂ M field_data h_y_bound_3 y w V s h_height_degree_bounds omega1_relation quotient_nonneg hy1 hw1 hV0 from_membership h_convex_bound
    (h3.trans ((ideal_restriction_norm_bound t log_bound_4).trans hsum))
  rw [← h_nonneg_3, ← hL, hw] at submean_ineq
  rw [hw] at h_convex_bound
  have hyV := power_bound_simplification k L ε₀ exponent_bound_2 y V eps_l_bound div_nonneg_bound hy1 hV0 submean_ineq
  have h_in_span :=
    combined_exponent_bound_directional_derivative_iterative_bound k ε ε₀ h_y_bound_3 (exponent_bound_2 ^ 2) y V s hε₀ epsilon_bound div_nonneg_proof (by positivity) hy1 hV0 hyV h_convex_bound
  have one_le_dim : 0 ≤ (1 + V) ^ (4 * k + 2) := by positivity
  have hpow2 : 0 ≤ (1 + V) ^ (1 + ε) := by positivity
  exact ⟨hyV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) one_le_dim),
    h_in_span.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow2)⟩

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
