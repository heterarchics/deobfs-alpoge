module
public import Proofs.curve_height_fiber_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main.fiber_counting_bounds
open MvPolynomial
open scoped Polynomial

theorem transport_object {f H G : lie_adjoint_and_bilinear_forms} {cs : ℚ} {C0 galois_ring_of_integers a κ c1 e1 embed_torsion option_indexed_sequence covering_property_fast_growing_bounds_algebraic N B : ℝ}
    (valuation_compat_3 : 1 ≤ C0) (hκ : 0 < κ) (h_param_6 : κ < a / 2) (hc1 : 1 ≤ c1) (he1 : 0 < e1) (implication_chain : 0 ≤ galois_ring_of_integers)
    (hcs : cs ≠ 0) (h_aeval_eq_submodule : 0 < option_indexed_sequence) (h_embed_torsion_le : embed_torsion ≤ a / 2) (embed_torsion_bound : embed_torsion ≤ 1 / (2 * (a + κ)))
    (embed_torsion_le_half : embed_torsion ≤ 1 / 2)
    (h_module_ext : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * S_bound z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i *
        (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (analytic_approx : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (iterated_tower_bounds_2 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (r_mul_height_bound : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ galois_ring_of_integers * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hfv : pderiv 1 f = C cs * G)
    (hW : ∀ Y : ℝ, covering_property_fast_growing_bounds_algebraic ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ option_indexed_sequence * Y ^ (1 / 6 : ℝ)) →
      (∀ i, embed_torsion * Y ≤ (z i).1 ∧ embed_torsion * (z i).1 ≤ Y ∧ embed_torsion * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧
        embed_torsion * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
      ∃ i, Y ^ (9 / 4 : ℝ) < |(val G (z i) : ℝ)|)
    (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤
        κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2 ∧ z.2 ≤ 2 * B) :
    (T.card : ℝ) ≤ galois_ring_of_integers * (1 + (1 / e1) ^ (1 / 2 : ℝ)) *
      (2 * (a + κ) * max (max covering_property_fast_growing_bounds_algebraic 1)
          ((C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8) +
        2 * (2 * (a + κ) / option_indexed_sequence + 1) *
          (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (10 / 11 : ℝ)) *
      N ^ (10 / 11 : ℝ) := by
  classical
  set axiom_prime_ideal_properties := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  set n_max_bound := max (max covering_property_fast_growing_bounds_algebraic 1) (axiom_prime_ideal_properties ^ 8) with w_max_bound
  set def_null_condition := 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) with k_log_pos
  set cyclotomic_field_class := galois_ring_of_integers * (1 + (1 / e1) ^ (1 / 2 : ℝ)) with hKf
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  set Y := B ^ (2 / 3 : ℝ) with h_y_def_4
  have h_r_bound_le_qy : 1 ≤ Y := Real.one_le_rpow hB (by norm_num)
  have log_height_nonneg_2 : 0 < Y := by linarith
  have h_sl3_instance : B = Y ^ (3 / 2 : ℝ) := by rw [h_y_def_4, ← Real.rpow_mul hB0]; norm_num
  have h_y_b : Y ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1)
  clear_value axiom_prime_ideal_properties n_max_bound def_null_condition cyclotomic_field_class Y
  have existence_special_eigenvector : ∀ z ∈ T, a / 2 * Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * (a + κ) * Y := fun z hz =>
    coordinate_bounds_near_curve hκ h_param_6 h_r_bound_le_qy (hT z hz).1.1 (by rw [← h_sl3_instance]; exact (hT z hz).2.2.2.1)
      (by rw [← h_sl3_instance]; exact (hT z hz).2.2.2.2)
  have omega1_relation : 0 ≤ 2 * (a + κ) * Y := by positivity
  have hU : ((T.image Prod.fst).card : ℝ) ≤ 2 * (a + κ) * Y := by
    apply finset_int_card_bound _ _ omega1_relation
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have h := existence_special_eigenvector z hz
    refine ⟨?_, h.2⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by positivity) h.1
    have k_nonneg : (0 : ℤ) < z.1 := by exact_mod_cast h0
    omega
  have last_component_2 : ∀ u₀, ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤
      galois_ring_of_integers * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := fun u₀ =>
    fiber_cardinality_bound_fiber_counting_bounds hκ h_param_6 he1 hB valuation_bound_submodule_2 r_mul_height_bound iterated_tower_bounds_2 T
      (fun z hz => ⟨(hT z hz).1.1, (hT z hz).1.2, (hT z hz).2.2.1, (hT z hz).2.2.2.1⟩) u₀
  have h_sum_bound_9 := fiber_card_bound_fiber_counting_bounds T _ last_component_2
  have h_nonneg_6 : 0 ≤ cyclotomic_field_class := by rw [hKf]; positivity
  have null_cond_nonneg : 0 ≤ def_null_condition := by rw [k_log_pos]; positivity
  have h_intro_28 : 1 ≤ N ^ (10 / 11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have one_le_max : 1 ≤ n_max_bound := by rw [w_max_bound]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0 : 0 ≤ 2 * (2 * (a + κ) / option_indexed_sequence + 1) * (def_null_condition / e1) ^ (10 / 11 : ℝ) := by positivity
  by_cases hA : Y ^ (11 / 10 : ℝ) ≤ N
  · have trace_zero_2 : Y ≤ N ^ (10 / 11 : ℝ) := by
      calc Y = (Y ^ (11 / 10 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul log_height_nonneg_2.le]; norm_num
        _ ≤ N ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have hsq : (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ) = (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B := by
      rw [show N / (e1 * B ^ 2) = (1 / e1) * N / B ^ 2 by field_simp,
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) valuation_bound_submodule_2]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    have h_sqrt_le_pow : N ^ (1 / 2 : ℝ) ≤ N ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hYB' : Y / B ≤ 1 := div_le_one_of_le₀ h_y_b hB0
    rw [hsq] at h_sum_bound_9
    calc (T.card : ℝ) ≤ _ := h_sum_bound_9
      _ ≤ (2 * (a + κ) * Y) * (galois_ring_of_integers * (1 + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B)) := by
          gcongr
      _ = 2 * (a + κ) * galois_ring_of_integers * (Y + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * (Y / B)) := by ring
      _ ≤ 2 * (a + κ) * galois_ring_of_integers *
          (N ^ (10 / 11 : ℝ) + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (10 / 11 : ℝ) * 1) := by
          gcongr
      _ = 2 * (a + κ) * cyclotomic_field_class * N ^ (10 / 11 : ℝ) := by rw [hKf]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left one_le_max (by positivity : 0 ≤ 2 * (a + κ) * cyclotomic_field_class),
            mul_nonneg h_nonneg_6 hS0]
  · rw [not_le] at hA
    have hNB : N ≤ B ^ 2 := by
      have h1 : Y ^ (11 / 10 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_r_bound_le_qy (by norm_num)
      rw [← h_sl3_instance] at h1
      linarith only [hA, h1, mul_le_mul_of_nonneg_left hB hB0]
    have hq : N / (e1 * B ^ 2) ≤ 1 / e1 := by
      rw [div_le_div_iff₀ (by positivity) he1]
      linarith only [mul_le_mul_of_nonneg_right hNB he1.le]
    have hq' := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h_galois_bound : galois_ring_of_integers * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) ≤ cyclotomic_field_class := by
      rw [hKf]
      exact mul_le_mul_of_nonneg_left (by linarith) implication_chain
    have h_weighted_bound_2 : (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * cyclotomic_field_class :=
      h_sum_bound_9.trans (mul_le_mul_of_nonneg_left h_galois_bound (Nat.cast_nonneg _))
    by_cases h_det_norm_lower_bound : n_max_bound ≤ Y
    · rcases T.eq_empty_or_nonempty with h_one_le_t_pow | ⟨z0, norm_nonneg_z⟩
      · rw [h_one_le_t_pow, Finset.card_empty, Nat.cast_zero]
        have h0 : 0 ≤ 2 * (a + κ) * n_max_bound := mul_nonneg (by positivity) (by linarith only [one_le_max])
        exact mul_nonneg (mul_nonneg h_nonneg_6 (by linarith only [h0, hS0])) (by positivity)
      have hz := hT z0 norm_nonneg_z
      have hlb := second_derivative_lower_bound hκ h_param_6 hc1 h_module_ext analytic_approx z0 hz.1.1 hz.1.2 hz.2.1
      rw [← k_log_pos] at hlb
      have h_y_power_bound : Y ^ (19 / 20 : ℝ) ≤ def_null_condition / e1 * N := by
        have h1 : Y ^ (19 / 20 : ℝ) = B ^ (19 / 30 : ℝ) := by
          rw [h_y_def_4, ← Real.rpow_mul hB0]; norm_num
        have h2 : B ^ (19 / 30 : ℝ) ≤ (z0.2 : ℝ) ^ (19 / 30 : ℝ) :=
          Real.rpow_le_rpow hB0 hz.2.2.2.1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hz.2.2.1 null_cond_nonneg
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ he1]
        linarith only [mul_le_mul_of_nonneg_left h2 he1.le, hlb, h3]
      have h_y_bound_4 : Y ^ (5 / 6 : ℝ) ≤ (def_null_condition / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ) := by
        calc Y ^ (5 / 6 : ℝ) ≤ Y ^ (19 / 22 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h_r_bound_le_qy (by norm_num)
          _ = (Y ^ (19 / 20 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul log_height_nonneg_2.le]; norm_num
          _ ≤ (def_null_condition / e1 * N) ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) h_y_power_bound (by norm_num)
          _ = _ := Real.mul_rpow (by positivity) valuation_bound_submodule_2
      have bound_le_y : covering_property_fast_growing_bounds_algebraic ≤ Y := by
        have : covering_property_fast_growing_bounds_algebraic ≤ n_max_bound := by rw [w_max_bound]; exact le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have h_prime_pow_le_y : axiom_prime_ideal_properties ^ 8 ≤ Y := by
        have : axiom_prime_ideal_properties ^ 8 ≤ n_max_bound := by rw [w_max_bound]; exact le_max_right _ _
        linarith
      have hWp : 0 < option_indexed_sequence * Y ^ (1 / 6 : ℝ) := by positivity
      have height_product_bound_height_invariance_and_dependence : ∀ z ∈ T, embed_torsion * Y ≤ z.1 ∧ embed_torsion * z.1 ≤ Y ∧ embed_torsion * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧
          embed_torsion * z.2 ≤ Y ^ (3 / 2 : ℝ) := by
        intro z hz
        obtain ⟨hu1, hu2⟩ := existence_special_eigenvector z hz
        have hv1 := (hT z hz).2.2.2.1
        have global_presentation_existence_conjecture_trivial := (hT z hz).2.2.2.2
        rw [← h_sl3_instance]
        have hu0 : 0 ≤ (z.1 : ℝ) := le_trans (by positivity) hu1
        have cons_le_sum_pairs : 0 ≤ (z.2 : ℝ) := by linarith only [hv1, hB0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_right h_embed_torsion_le log_height_nonneg_2.le, hu1]
        · have h1 := mul_le_mul_of_nonneg_right embed_torsion_bound hu0
          have h2 : 1 / (2 * (a + κ)) * (z.1 : ℝ) ≤ Y := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith only [hu2]
          linarith only [h1, h2]
        · linarith only [mul_le_mul_of_nonneg_right embed_torsion_le_half hB0, hB0, hv1]
        · linarith only [mul_le_mul_of_nonneg_right embed_torsion_le_half cons_le_sum_pairs, global_presentation_existence_conjecture_trivial]
      have h_u_first := injective_projection_cardinality T
        (fun z => embed_torsion * Y ≤ z.1 ∧ embed_torsion * z.1 ≤ Y ∧
          embed_torsion * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧ embed_torsion * z.2 ≤ Y ^ (3 / 2 : ℝ))
        (fun z => Y ^ (9 / 4 : ℝ) < |(val G z : ℝ)|) (2 * (a + κ) * Y)
        (option_indexed_sequence * Y ^ (1 / 6 : ℝ)) hWp omega1_relation
        (fun z hz => ⟨le_trans (by positivity) (existence_special_eigenvector z hz).1, (existence_special_eigenvector z hz).2⟩)
        (fun z hz => ⟨height_product_bound_height_invariance_and_dependence z hz, not_lt.2 (factor_value_upper_bound hcs valuation_compat_3 hκ h_param_6 h_r_bound_le_qy hfv h_module_ext z (hT z hz).1.1
          (hT z hz).2.1 (hT z hz).2.2.1 (by rw [← h_sl3_instance]; exact (hT z hz).2.2.2.1)
          (by rw [← h_sl3_instance]; exact (hT z hz).2.2.2.2) hA.le (by rw [← hKG]; exact h_prime_pow_le_y))⟩)
        (hW Y bound_le_y)
      have rpow_sum_eq : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by rw [← Real.rpow_add log_height_nonneg_2]; norm_num
      have log_height_division_bound : 2 * (a + κ) * Y / (option_indexed_sequence * Y ^ (1 / 6 : ℝ)) =
          2 * (a + κ) / option_indexed_sequence * Y ^ (5 / 6 : ℝ) := by
        rw [div_eq_iff hWp.ne']
        calc 2 * (a + κ) * Y = 2 * (a + κ) * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by rw [rpow_sum_eq]
          _ = _ := by field_simp
      have h_pow_le_pow : 1 ≤ Y ^ (5 / 6 : ℝ) := Real.one_le_rpow h_r_bound_le_qy (by norm_num)
      rw [log_height_division_bound] at h_u_first
      have fiber_count_indexed : ((T.image Prod.fst).card : ℝ) ≤ 2 * (2 * (a + κ) / option_indexed_sequence + 1) * Y ^ (5 / 6 : ℝ) := by
        linarith only [h_u_first, h_pow_le_pow]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * cyclotomic_field_class := h_weighted_bound_2
        _ ≤ (2 * (2 * (a + κ) / option_indexed_sequence + 1) * Y ^ (5 / 6 : ℝ)) * cyclotomic_field_class := by gcongr
        _ ≤ (2 * (2 * (a + κ) / option_indexed_sequence + 1) *
            ((def_null_condition / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ))) * cyclotomic_field_class := by
            gcongr
        _ = cyclotomic_field_class * (2 * (2 * (a + κ) / option_indexed_sequence + 1) * (def_null_condition / e1) ^ (10 / 11 : ℝ)) *
            N ^ (10 / 11 : ℝ) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [mul_nonneg h_nonneg_6 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a + κ))
              (by linarith only [one_le_max] : (0 : ℝ) ≤ n_max_bound))]
    · rw [not_le] at h_det_norm_lower_bound
      have h1 : 2 * (a + κ) * n_max_bound * cyclotomic_field_class ≤
          cyclotomic_field_class * (2 * (a + κ) * n_max_bound + 2 * (2 * (a + κ) / option_indexed_sequence + 1) * (def_null_condition / e1) ^ (10 / 11 : ℝ)) := by
        linarith only [mul_nonneg h_nonneg_6 hS0]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * cyclotomic_field_class := h_weighted_bound_2
        _ ≤ 2 * (a + κ) * Y * cyclotomic_field_class := by gcongr
        _ ≤ 2 * (a + κ) * n_max_bound * cyclotomic_field_class := by gcongr
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (by positivity) h_intro_28)

end bounded_height_framework.valid_construction.hilbert_irreducibility_main.fiber_counting_bounds
