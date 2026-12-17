module
public import Proofs.slice_poly_fiber_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main.fiber_counting_bounds
open MvPolynomial
open scoped Polynomial

theorem c_bound {a κ : ℝ} (hκ : 0 < κ) (h_param_6 : κ < a / 2) (z : ℤ × ℤ)
    (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (boolean_component_weight : 1 ≤ (z.2 : ℝ)) :
    S_bound z ≤ (2 + a + κ) * z.2 := by
  have ha : 0 < a := by linarith
  have hl : (z.2 : ℝ) ^ (2 / 3 : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le boolean_component_weight (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have h_last_bound : 0 ≤ (z.2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have h1 := abs_sub_abs_le_abs_sub (z.1 : ℝ) (a * (z.2 : ℝ) ^ (2 / 3 : ℝ))
  rw [abs_of_nonneg (by positivity : 0 ≤ a * (z.2 : ℝ) ^ (2 / 3 : ℝ))] at h1
  unfold S_bound; rw [abs_of_pos (by linarith : (0 : ℝ) < z.2)]; nlinarith

theorem coordinate_bounds_near_curve {a κ Y u v : ℝ} (hκ : 0 < κ) (h_param_6 : κ < a / 2) (hY : 1 ≤ Y)
    (h : |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ)) (hv1 : Y ^ (3 / 2 : ℝ) ≤ v)
    (global_presentation_existence_conjecture_trivial : v ≤ 2 * Y ^ (3 / 2 : ℝ)) : a / 2 * Y ≤ u ∧ u ≤ 2 * (a + κ) * Y := by
  have log_height_nonneg_2 : 0 ≤ Y := by linarith
  have hp : (Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = Y := by rw [← Real.rpow_mul log_height_nonneg_2]; norm_num
  have hB0 : 0 ≤ Y ^ (3 / 2 : ℝ) := by positivity
  have p1 : Y ≤ v ^ (2 / 3 : ℝ) := hp ▸ Real.rpow_le_rpow hB0 hv1 (by norm_num)
  have p2 : v ^ (2 / 3 : ℝ) ≤ 2 * Y := by
    calc v ^ (2 / 3 : ℝ) ≤ (2 * Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (hB0.trans hv1) global_presentation_existence_conjecture_trivial (by norm_num)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Y := by rw [Real.mul_rpow (by norm_num) hB0, hp]
      _ ≤ 2 * Y := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hA := abs_sub_le_iff.1 h
  have m1 := mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ a - κ)
  have double_poly_map := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ a + κ)
  have implication_chain_3 := mul_nonneg (by linarith : 0 ≤ a / 2 - κ) log_height_nonneg_2
  constructor <;> nlinarith

theorem second_derivative_lower_bound {f H : lie_adjoint_and_bilinear_forms} {C0 a κ c1 e1 : ℝ} (hκ : 0 < κ) (h_param_6 : κ < a / 2) (hc1 : 1 ≤ c1)
    (h_module_ext : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * S_bound z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (hT : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (z : ℤ × ℤ) (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (coeff_complex_height_bound : c1 < z.2) (hH : val H z ≠ 0) :
    e1 * (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) * |(val f z : ℝ)| := by
  have hv1 : (1 : ℝ) < z.2 := by linarith
  have cons_le_sum_pairs : (0 : ℝ) < z.2 := by linarith
  have hC : |aeval ![(z.1 : ℝ), (z.2 : ℝ)] ((pderiv 0)^[2] f)| ≤
      (C0 * S_bound z ^ (1 / 60 : ℝ)) ^ 2 * (1 + |(z.2 : ℝ)|) ^ 2 * |(val f z : ℝ)| := by
    have := h_module_ext z hH 2 0
    rw [eval_eq_aeval_fiber_counting_bounds ((pderiv 0)^[2] ((pderiv 1)^[0] f))] at this
    simpa using this
  have ha : 0 < a := by linarith
  have h_bounded_dependence_13 : 0 ≤ S_bound z := by unfold S_bound; positivity
  have log_height_upper_bound_height_bounds_and_monotonicity := c_bound hκ h_param_6 z hz hv1.le
  have house_pow_le_pow_house : (C0 * S_bound z ^ (1 / 60 : ℝ)) ^ 2 = C0 ^ 2 * S_bound z ^ (1 / 30 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (S_bound z ^ _), ← Real.rpow_mul h_bounded_dependence_13]; norm_num
  have hsz' : S_bound z ^ (1 / 30 : ℝ) ≤ (2 + a + κ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (1 / 30 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) cons_le_sum_pairs.le]
    exact Real.rpow_le_rpow h_bounded_dependence_13 log_height_upper_bound_height_bounds_and_monotonicity (by norm_num)
  have hsplit : (z.2 : ℝ) ^ (8 / 3 : ℝ) =
      (z.2 : ℝ) ^ (19 / 30 : ℝ) * ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add cons_le_sum_pairs, ← Real.rpow_add cons_le_sum_pairs]; norm_num
  have h_common_max_2 : (1 + |(z.2 : ℝ)|) ^ 2 ≤ 4 * (z.2 : ℝ) ^ 2 := by rw [abs_of_pos cons_le_sum_pairs]; nlinarith
  have key : e1 * (z.2 : ℝ) ^ (19 / 30 : ℝ) * ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) ≤
      (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) * |(val f z : ℝ)|) *
        ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) := by
    calc _ = e1 * (z.2 : ℝ) ^ (8 / 3 : ℝ) := by rw [hsplit]; ring
      _ ≤ _ := hT _ _ hz coeff_complex_height_bound
      _ ≤ _ := hC
      _ = C0 ^ 2 * S_bound z ^ (1 / 30 : ℝ) * (1 + |(z.2 : ℝ)|) ^ 2 * |(val f z : ℝ)| := by rw [house_pow_le_pow_house]
      _ ≤ C0 ^ 2 * ((2 + a + κ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (1 / 30 : ℝ)) * (4 * (z.2 : ℝ) ^ 2) *
          |(val f z : ℝ)| := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right key (by positivity)

theorem fiber_cardinality_bound_fiber_counting_bounds {f : lie_adjoint_and_bilinear_forms} {galois_ring_of_integers a κ c1 e1 N B : ℝ} (hκ : 0 < κ) (h_param_6 : κ < a / 2) (he1 : 0 < e1)
    (hB : 1 ≤ B) (hN : 0 ≤ N)
    (implication_chain : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ galois_ring_of_integers * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (iterated_tower_bounds_2 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧
      c1 < z.2 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2) (u₀ : ℤ) :
    ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤ galois_ring_of_integers * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := by
  classical
  set F := T.filter (fun z => z.1 = u₀)
  set V := F.image Prod.snd
  have hcard : F.card = V.card := (Finset.card_image_of_injOn fun x hx y hy h =>
    Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) h).symm
  have hV : ∀ n ∈ V, (u₀, n) ∈ T := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    have h := Finset.mem_filter.1 hz
    have hz' : z = (u₀, z.2) := Prod.ext h.2 rfl
    exact hz' ▸ h.1
  have hL : 0 < e1 * B ^ 2 := by positivity
  rw [hcard]
  rcases V.eq_empty_or_nonempty with h_diff_on_entries | h_cover_3
  · have h0 := implication_chain (slice f u₀) 1 0 (e1 * B ^ 2) N ∅ hL hN
      (fun t ht => absurd (ht.1.trans ht.2) (by norm_num)) (by simp)
    rw [h_diff_on_entries]; simpa using h0
  · have hlo := hT _ (hV _ (V.min'_mem h_cover_3))
    have hhi := hT _ (hV _ (V.max'_mem h_cover_3))
    simp only at hlo hhi
    apply implication_chain (slice f u₀) (V.min' h_cover_3) (V.max' h_cover_3) (e1 * B ^ 2) N V hL hN
    · intro t ht
      rw [slice_iterated_derivative, slice_eval_as_aeval]
      have h_lo_nonneg_2 : (0 : ℝ) ≤ (V.min' h_cover_3 : ℤ) := by linarith [hlo.2.2.2]
      have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := h_lo_nonneg_2.trans ht.1
      have hp1 : ((V.min' h_cover_3 : ℤ) : ℝ) ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow h_lo_nonneg_2 ht.1 (by norm_num)
      have hp2 : t ^ (2 / 3 : ℝ) ≤ ((V.max' h_cover_3 : ℤ) : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow height_of_finite_family_nonneg ht.2 (by norm_num)
      have hA := abs_sub_le_iff.1 hlo.1
      have hB' := abs_sub_le_iff.1 hhi.1
      have h_nonneg_expression : 0 ≤ a - κ := by linarith
      have h_u_approx_bound : |(u₀ : ℝ) - a * t ^ (2 / 3 : ℝ)| ≤ κ * t ^ (2 / 3 : ℝ) := by
        have m1 := mul_le_mul_of_nonneg_left hp1 (by linarith : (0 : ℝ) ≤ a + κ)
        have double_poly_map := mul_le_mul_of_nonneg_left hp2 h_nonneg_expression
        rw [abs_sub_le_iff]; constructor <;> linarith [hA.1, hB'.2]
      have hBt : B ≤ t := hlo.2.2.2.trans ht.1
      calc e1 * B ^ 2 ≤ e1 * t ^ (2 : ℝ) := by
            rw [Real.rpow_two]; gcongr
        _ ≤ _ := iterated_tower_bounds_2 _ _ h_u_approx_bound (hlo.2.1.trans_le ht.1)
    · intro n hn
      refine ⟨⟨Int.cast_le.2 (V.min'_le n hn), Int.cast_le.2 (V.le_max' n hn)⟩, ?_⟩
      rw [slice_eval_as_aeval]
      have := (hT _ (hV n hn)).2.2.1
      rwa [eval_eq_aeval_fiber_counting_bounds] at this

theorem derivative_factor_bound {f H G : lie_adjoint_and_bilinear_forms} {cs : ℚ} {C0 : ℝ} (hfv : pderiv 1 f = C cs * G)
    (h_module_ext : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * S_bound z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hH : val H z ≠ 0) :
    |(cs : ℝ)| * |(val G z : ℝ)| ≤
      C0 * S_bound z ^ (1 / 60 : ℝ) * (1 + |(z.1 : ℝ)|) * |(val f z : ℝ)| := by
  have h := h_module_ext z hH 0 1
  simp only [Function.iterate_zero, id, Function.iterate_one, zero_add, pow_zero, pow_one,
    mul_one] at h
  rw [hfv] at h
  have e : (val (C cs * G) z : ℝ) = cs * val G z := by simp [val, ev]
  rwa [e, abs_mul] at h

theorem factor_value_upper_bound {f H G : lie_adjoint_and_bilinear_forms} {cs : ℚ} {C0 a κ N Y : ℝ} (hcs : cs ≠ 0) (valuation_compat_3 : 1 ≤ C0) (hκ : 0 < κ)
    (h_param_6 : κ < a / 2) (hY : 1 ≤ Y) (hfv : pderiv 1 f = C cs * G)
    (h_module_ext : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * S_bound z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (hH : val H z ≠ 0) (hfz : |(val f z : ℝ)| ≤ N) (hv1 : Y ^ (3 / 2 : ℝ) ≤ z.2)
    (global_presentation_existence_conjecture_trivial : (z.2 : ℝ) ≤ 2 * Y ^ (3 / 2 : ℝ)) (h_card_bijection : N ≤ Y ^ (11 / 10 : ℝ))
    (h_det_norm_lower_bound : (C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8 ≤ Y) :
    |(val G z : ℝ)| ≤ Y ^ (9 / 4 : ℝ) := by
  set axiom_prime_ideal_properties := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  have ha : 0 < a := by linarith
  have log_height_nonneg_2 : 0 < Y := by linarith
  have hcs' : 0 < |(cs : ℝ)| := abs_pos.2 (by exact_mod_cast hcs)
  have prime_ideal_nonneg : 0 ≤ axiom_prime_ideal_properties := by positivity
  have ideal_bound_le : axiom_prime_ideal_properties ≤ Y ^ (1 / 8 : ℝ) := by
    calc axiom_prime_ideal_properties = (axiom_prime_ideal_properties ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul prime_ideal_nonneg]; norm_num
      _ ≤ Y ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h_det_norm_lower_bound (by norm_num)
  have hB1 : 1 ≤ Y ^ (3 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have log_height_upper_bound_height_bounds_and_monotonicity := c_bound hκ h_param_6 z hz (by linarith)
  have h_bounded_dependence_13 : 0 ≤ S_bound z := by unfold S_bound; positivity
  have hu := coordinate_bounds_near_curve hκ h_param_6 hY hz hv1 global_presentation_existence_conjecture_trivial
  have h_iterated_bound_3 : S_bound z ^ (1 / 60 : ℝ) ≤ (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * Y ^ (1 / 40 : ℝ) := by
    calc S_bound z ^ (1 / 60 : ℝ) ≤ (2 * (2 + a + κ) * Y ^ (3 / 2 : ℝ)) ^ (1 / 60 : ℝ) :=
          Real.rpow_le_rpow h_bounded_dependence_13 (by nlinarith) (by norm_num)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul log_height_nonneg_2.le]; norm_num
  have h_first_component_5 : 1 + |(z.1 : ℝ)| ≤ (1 + 2 * (a + κ)) * Y := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have abs_cs_eq_c0 : |(cs : ℝ)| * axiom_prime_ideal_properties = C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) := by
    rw [hKG]; field_simp
  have exp_nilpotent_intertiner : Y ^ (1 / 8 : ℝ) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) = Y ^ (9 / 4 : ℝ) := by
    rw [show (9 / 4 : ℝ) = 1 / 8 + (1 / 40 + 1 + 11 / 10) by norm_num, Real.rpow_add log_height_nonneg_2,
      Real.rpow_add log_height_nonneg_2, Real.rpow_add log_height_nonneg_2, Real.rpow_one]
  have key : |(cs : ℝ)| * |(val G z : ℝ)| ≤ |(cs : ℝ)| * Y ^ (9 / 4 : ℝ) := by
    calc |(cs : ℝ)| * |(val G z : ℝ)|
        ≤ C0 * S_bound z ^ (1 / 60 : ℝ) * (1 + |(z.1 : ℝ)|) * |(val f z : ℝ)| :=
          derivative_factor_bound hfv h_module_ext z hH
      _ ≤ C0 * ((2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * Y ^ (1 / 40 : ℝ)) * ((1 + 2 * (a + κ)) * Y) *
          Y ^ (11 / 10 : ℝ) := by gcongr; exact hfz.trans h_card_bijection
      _ = (|(cs : ℝ)| * axiom_prime_ideal_properties) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) := by rw [abs_cs_eq_c0]; ring
      _ ≤ |(cs : ℝ)| * Y ^ (1 / 8 : ℝ) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) := by gcongr
      _ = |(cs : ℝ)| * Y ^ (9 / 4 : ℝ) := by rw [mul_assoc, exp_nilpotent_intertiner]
  exact le_of_mul_le_mul_left key hcs'

theorem injective_projection_cardinality (T : Finset (ℤ × ℤ)) (P Q : ℤ × ℤ → Prop) (M W : ℝ) (hW : 0 < W)
    (hM : 0 ≤ M) (hU : ∀ z ∈ T, 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ M) (hPQ : ∀ z ∈ T, P z ∧ ¬ Q z)
    (h3 : ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ W) → (∀ i, P (z i)) → ∃ i, Q (z i)) :
    ((T.image Prod.fst).card : ℝ) ≤ 2 * (M / W + 1) := by
  classical
  apply separated_set_card_bound_fiber_counting_bounds _ M W hW hM
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    exact hU z hz
  · intro x hx y hy w hw hxy hxw hyw h1 h2 h4
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
    have a1 := abs_sub_lt_iff.1 h1
    have a2 := abs_sub_lt_iff.1 h2
    have a_le_t_minus_invR_times_J_with_Q := abs_sub_lt_iff.1 h4
    obtain ⟨i, hi⟩ := h3 ![p, q, s]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith)
      (by intro i; fin_cases i <;> simp [(hPQ p hp).1, (hPQ q hq).1, (hPQ s hs).1])
    fin_cases i
    · exact (hPQ p hp).2 (by simpa using hi)
    · exact (hPQ q hq).2 (by simpa using hi)
    · exact (hPQ s hs).2 (by simpa using hi)

end bounded_height_framework.valid_construction.hilbert_irreducibility_main.fiber_counting_bounds
