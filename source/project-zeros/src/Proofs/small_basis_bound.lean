module
public import Proofs.sieve_weight_constructions
public import Proofs.finite_probability_entropy
import Proofs.taylor_expansion_coefficients
import Proofs.quadratic_form_gaussian_sum
import Proofs.entropy_quadratic_form_bounds
import Proofs.gaussian_sum_reversal_bounds

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

theorem convex_hull_of_map : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r κ : ℕ), 1 ≤ κ →
    ∃ (E : Finset (Fin κ → Fin (r + 1) → ℤ)) (obtain_divisibility : ℝ), E.Nonempty ∧
      obtain_divisibility ≤ (((r + 1) * κ : ℕ) : ℝ) ^ 2 * C ^ r ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ obtain_divisibility) ∧
      ∀ (N : ℕ) [NeZero N],
        ∑ v, complement_weight v * ∑ i : Fin r,
            entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) =>
              fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
                apply_transform v (lift_modular (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
          r * entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) +
            κ * (triangular_number_shifted r : ℝ) * combined_subspace + r * (Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 4) := by
  obtain ⟨C0, valuation_compat_3, hQ⟩ := norm_equivalence_bound_sieve_constructions
  refine ⟨360 * C0 ^ 2, by nlinarith, ?_⟩
  intro r κ hκ
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    refine ⟨{0}, 0, Finset.singleton_nonempty _, by positivity, ?_, ?_⟩
    · intro y hy k l
      rw [Finset.mem_singleton] at hy
      subst hy
      simp
    · intro N _
      have hN : triangular_number_shifted 0 = 0 := by
        unfold triangular_number_shifted
        exact Nat.choose_eq_zero_of_lt (by norm_num)
      simp [hN]
  have moller_column_decomposition : (1 : ℝ) ≤ (((r + 1) * κ : ℕ) : ℝ) := by
    have : 1 ≤ (r + 1) * κ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
    exact_mod_cast this
  have moller_char_formula : (((r + 1) * κ : ℕ) : ℝ) = ((r : ℝ) + 1) * κ := by push_cast; ring
  set d : ℝ := (((r + 1) * κ : ℕ) : ℝ) with hd
  have one_le_c0_pow_r : 1 ≤ C0 ^ r := one_le_pow₀ valuation_compat_3
  have c0_pow_nonneg : 0 ≤ C0 ^ r := zero_le_one.trans one_le_c0_pow_r
  set P : ℝ := (3 * C0) ^ r with hP
  have hP1 : C0 ^ r ≤ P := pow_le_pow_left₀ (by linarith) (by linarith) r
  have h_one_le_p_2 : 1 ≤ P := one_le_c0_pow_r.trans hP1
  set R : ℝ := 15 * d * P with hR
  have h_r_nonneg : 0 < R := by rw [hR]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have half_pow_sq : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have key : P * (1 / 3) ^ r = C0 ^ r := by rw [hP, ← mul_pow]; congr 1; ring
  have hσ : ∀ v l, 14 * d ≤ R * sd r v l * Real.sqrt (2 * Real.pi) := by
    intro v l
    have h1 := sd_lower_bound r v l
    have h2 : 0 ≤ 15 * d * P := mul_nonneg (by linarith) (by linarith)
    have h3 : 15 * d * P * (1 / 3) ^ r ≤ 15 * d * P * sd r v l := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ 15 * d * P * sd r v l := mul_nonneg h2 (fiber_chart_growth.sd_positive_gaussian_sum_quadratic_forms_2 r v l).le
    have h5 : 15 * d * P * (1 / 3) ^ r = 15 * d * C0 ^ r := by rw [mul_assoc, key]
    rw [hR]
    nlinarith only [h3, h4, h5, half_pow_sq, one_le_c0_pow_r, moller_column_decomposition]
  obtain ⟨E, h_e4_nonzero, h_adjoin_le_q, h_lattice_set⟩ := fiber_chart_growth.existence_bounded_lattice_set hκ h_r_nonneg (fun l => hσ 2 l)
  rw [← hd] at h_adjoin_le_q h_lattice_set
  have term_ihntzz : 0 ≤ R * (8 * d * C0 ^ r) := mul_nonneg h_r_nonneg.le (by nlinarith only [moller_column_decomposition, c0_pow_nonneg])
  refine ⟨E, R * (8 * d * C0 ^ r), h_e4_nonzero, ?_, ?_, ?_⟩
  · have e1 : R * (8 * d * C0 ^ r) = 120 * d ^ 2 * (3 * C0 ^ 2) ^ r := by
      rw [hR, hP, mul_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    have e2 : (360 * C0 ^ 2) ^ r = 120 ^ r * (3 * C0 ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have h120 : (120 : ℝ) ≤ 120 ^ r := le_self_pow₀ (by norm_num) hr.ne'
    have hX : 0 ≤ d ^ 2 * (3 * C0 ^ 2) ^ r := by positivity
    rw [e1, e2]
    nlinarith only [mul_le_mul_of_nonneg_right h120 hX]
  · intro y hy k l
    have hq := h_adjoin_le_q y hy
    have h_deriv_result : ∀ x : Fin (r + 1) → ℝ, 0 ≤ quadratic_form_eval_sieve_constructions r x := fun x => by
      rw [← inverse_transformed_norm_equals r 0 x]; positivity
    have hk : quadratic_form_eval_sieve_constructions r (fun l => (y k l : ℝ)) ≤ fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (y k l : ℝ)) := by
      unfold fiber_chart_growth.saturation_connectedness_transfer
      exact Finset.single_le_sum (f := fun k => quadratic_form_eval_sieve_constructions r (fun l => (y k l : ℝ)))
        (fun k _ => h_deriv_result _) (Finset.mem_univ k)
    have hl : (y k l : ℝ) ^ 2 ≤ ∑ l', (y k l' : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun l' => (y k l' : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h2 := (hQ r (fun l => (y k l : ℝ))).2
    have z_sub_x_ne_zero : 1 ≤ 8 * d * C0 ^ r := by nlinarith only [moller_column_decomposition, one_le_c0_pow_r]
    have h_sub_ne_zero : 8 * d * C0 ^ r ≤ (8 * d * C0 ^ r) ^ 2 := by nlinarith only [z_sub_x_ne_zero]
    have eval_sum_result : (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hk.trans hq.le) c0_pow_nonneg
      linarith only [hl, h2, this]
    have hsq : (y k l : ℝ) ^ 2 ≤ (R * (8 * d * C0 ^ r)) ^ 2 := by
      calc (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := eval_sum_result
        _ = R ^ 2 * (8 * d * C0 ^ r) := by ring
        _ ≤ R ^ 2 * (8 * d * C0 ^ r) ^ 2 := mul_le_mul_of_nonneg_left h_sub_ne_zero (sq_nonneg R)
        _ = (R * (8 * d * C0 ^ r)) ^ 2 := by ring
    exact (sq_le_sq.1 hsq).trans_eq (abs_of_nonneg term_ihntzz)
  intro N _
  haveI : Nonempty E := h_e4_nonzero.to_subtype
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h_one_le_n_2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have valuation_bound_submodule_2 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have r_nonneg : R ≠ 0 := h_r_nonneg.ne'
  have h_reduction_bound : 0 < (N : ℝ) * R := mul_pos (by linarith) h_r_nonneg
  have h1 := fiber_chart_growth.entropy_upper_bound_full (Ω := E × (Fin κ → Fin (r + 1) → ZMod N)) (κ := κ)
    (fun ω => lift_modular (N := N) ω.1.1 ω.2) h_reduction_bound
  beta_reduce at h1
  refine h1.trans ?_
  have hper : ∀ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (lift_modular (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2) ≤
        fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4 := by
    intro ω
    set y : Fin κ → Fin (r + 1) → ℝ := fun k l => (ω.1.1 k l : ℝ) with hy
    set u : Fin κ → Fin (r + 1) → ℝ := fun k l => ((ω.2 k l).val : ℝ) / N with hu
    have hT : (fun k l => (lift_modular (N := N) ω.1.1 ω.2 k l : ℝ)) = (N : ℝ) • (y + u) := by
      funext k l
      have e : (N : ℝ) * (((ω.2 k l).val : ℝ) / N) = (ω.2 k l).val := by field_simp
      simp only [lift_modular, hy, hu, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      rw [mul_add, e]
    have pair_second_component : fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (lift_modular (N := N) ω.1.1 ω.2 k l : ℝ)) =
        (N : ℝ) ^ 2 * fiber_chart_growth.saturation_connectedness_transfer r κ (y + u) := by
      rw [hT, fiber_chart_growth.quadratic_form_scalar_mul_gaussian_sum_quadratic_forms]
    obtain ⟨X, hX2, hXe⟩ := fiber_chart_growth.quadratic_form_cross_term_gaussian_sum_quadratic_forms r κ y u
    have hy0 := fiber_chart_growth.quadratic_form_nonneg_gaussian_sum_quadratic_forms r κ y
    have hu0 := fiber_chart_growth.quadratic_form_nonneg_gaussian_sum_quadratic_forms r κ u
    have hyb : fiber_chart_growth.saturation_connectedness_transfer r κ y < 8 * d * R ^ 2 := h_adjoin_le_q _ ω.1.2
    have hu1 : ∀ k l, (u k l) ^ 2 ≤ 1 := by
      intro k l
      have h_n_pos : (0 : ℝ) < N := by linarith
      have h0 : (0 : ℝ) ≤ u k l := div_nonneg (Nat.cast_nonneg _) h_n_pos.le
      have h_coeff_eq_5 : u k l ≤ 1 := by
        rw [hu]
        rw [div_le_one h_n_pos]
        exact_mod_cast (ZMod.val_lt (ω.2 k l)).le
      nlinarith only [h0, h_coeff_eq_5]
    have diophantine_approximation_property_holds_integral_extension_auto : ∀ k, quadratic_form_eval_sieve_constructions r (u k) ≤ C0 ^ r * (r + 1) := by
      intro k
      have h := (hQ r (u k)).1
      have hs : ∑ l, (u k l) ^ 2 ≤ ∑ _l : Fin (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => hu1 k l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      push_cast at hs
      linarith only [h, mul_le_mul_of_nonneg_left hs c0_pow_nonneg]
    have select_local_pick_structure : fiber_chart_growth.saturation_connectedness_transfer r κ u ≤ P * d := by
      calc fiber_chart_growth.saturation_connectedness_transfer r κ u = ∑ k, quadratic_form_eval_sieve_constructions r (u k) := rfl
        _ ≤ ∑ _k : Fin κ, C0 ^ r * (r + 1) := Finset.sum_le_sum fun k _ => diophantine_approximation_property_holds_integral_extension_auto k
        _ = C0 ^ r * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, moller_char_formula]; ring
        _ ≤ P * d := mul_le_mul_of_nonneg_right hP1 (by linarith)
    have h_closed_ball_prop : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [h_one_le_p_2]) h_one_le_p_2
    have valuation_compat : 200 * d ^ 2 * P ≤ R ^ 2 := by
      have e : (15 * d * P) ^ 2 = 225 * (d ^ 2 * P ^ 2) := by ring
      have h0 : 0 ≤ d ^ 2 * P := mul_nonneg (sq_nonneg d) (by linarith only [h_one_le_p_2])
      rw [hR, e]; linarith only [mul_le_mul_of_nonneg_left h_closed_ball_prop (sq_nonneg d), h0]
    have x_le_x_sq : X ^ 2 ≤ 8 * d ^ 2 * R ^ 2 * P := by
      calc X ^ 2 ≤ fiber_chart_growth.saturation_connectedness_transfer r κ y * fiber_chart_growth.saturation_connectedness_transfer r κ u := hX2
        _ ≤ (8 * d * R ^ 2) * (P * d) :=
          mul_le_mul hyb.le select_local_pick_structure hu0 (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [moller_column_decomposition])) (sq_nonneg R))
        _ = 8 * d ^ 2 * R ^ 2 * P := by ring
    have h_max_bound_4 : X ≤ R ^ 2 / 5 := by
      nlinarith only [x_le_x_sq, mul_le_mul_of_nonneg_left valuation_compat (sq_nonneg R), sq_nonneg R, sq_nonneg X]
    have h_eventually_ne : fiber_chart_growth.saturation_connectedness_transfer r κ u ≤ R ^ 2 / 20 := by
      have h0 : 0 ≤ P * d := mul_nonneg (by linarith only [h_one_le_p_2]) (by linarith only [moller_column_decomposition])
      nlinarith only [select_local_pick_structure, valuation_compat, mul_le_mul_of_nonneg_left moller_column_decomposition h0, sq_nonneg R]
    have h_matrix_eq : 0 < 2 * R ^ 2 := by positivity
    rw [pair_second_component, hXe]
    rw [show (N : ℝ) ^ 2 * (fiber_chart_growth.saturation_connectedness_transfer r κ y + 2 * X + fiber_chart_growth.saturation_connectedness_transfer r κ u) / (2 * ((N : ℝ) * R) ^ 2) =
        (fiber_chart_growth.saturation_connectedness_transfer r κ y + 2 * X + fiber_chart_growth.saturation_connectedness_transfer r κ u) / (2 * R ^ 2) by field_simp]
    rw [div_add' _ _ _ h_matrix_eq.ne', div_le_div_iff_of_pos_right h_matrix_eq]
    linarith only [h_max_bound_4, h_eventually_ne, sq_nonneg R]
  have h_card_embeddings : (0 : ℝ) < E.card := by exact_mod_cast h_e4_nonzero.card_pos
  have card_lt_bound : (0 : ℝ) < Fintype.card (Fin κ → Fin (r + 1) → ZMod N) := by
    exact_mod_cast Fintype.card_pos
  have step_mean_zero_6 : (∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (lift_modular (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2)) /
        (Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) : ℝ) ≤
      (∑ y ∈ E, fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card + 1 / 4 := by
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hper ω
    have h_nondeg_jacobian_lift : ∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
        (fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4) =
        (Fintype.card (Fin κ → Fin (r + 1) → ZMod N) : ℝ) *
          (∑ y ∈ E, fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2) + E.card / 4) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_coe_sort E (fun y => fiber_chart_growth.saturation_connectedness_transfer r κ (fun k l => (y k l : ℝ)) /
          (2 * R ^ 2)), Fintype.card_coe]
      ring
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hsum
      _ = _ := h_nondeg_jacobian_lift
      _ = _ := by field_simp
  have lead_neq_r : ∀ l : Fin (r + 1), 0 ≤ (r : ℝ) - ((l : ℕ) : ℝ) := by
    intro l
    have : ((l : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    linarith only [this]
  have existence_special_eigenvector : ∀ v l, Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d) +
        Real.log (sd r v l) := by
    intro v l
    have theorem_aux := fiber_chart_growth.sd_positive_gaussian_sum_quadratic_forms_2 r v l
    have pfaffian_as_determinant_of_submatrix : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hx : 0 < R * sd r v l * Real.sqrt (2 * Real.pi) := mul_pos (mul_pos h_r_nonneg theorem_aux) pfaffian_as_determinant_of_submatrix
    have h1 := fiber_chart_growth.log_linear_upper_bound_gaussian_sum_quadratic_forms hN1 hx
    have h2 : Real.log (R * sd r v l * Real.sqrt (2 * Real.pi)) =
        Real.log R + Real.log (sd r v l) + Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_mul (mul_pos h_r_nonneg theorem_aux).ne' pfaffian_as_determinant_of_submatrix.ne', Real.log_mul r_nonneg theorem_aux.ne']
    have h3 : 1 / (R * sd r v l * Real.sqrt (2 * Real.pi)) ≤ 1 / (14 * d) :=
      one_div_le_one_div_of_le (by linarith) (hσ v l)
    rw [show (N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) =
      N * (R * sd r v l * Real.sqrt (2 * Real.pi)) by ring]
    linarith only [h1, h2, h3]
  set c0 : ℝ := Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d)
    with hc0
  have hS1 : ∑ v, complement_weight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
      Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      r * (r + 1) * c0 + (r * ∑ l, Real.log (sd r 2 l) + (triangular_number_shifted r : ℝ) * combined_subspace) := by
    calc _ ≤ ∑ v, complement_weight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
          (c0 + Real.log (sd r v l)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (existence_special_eigenvector v l) (lead_neq_r l))
            (fiber_chart_growth.pos_determinant_log_sum v).le
      _ = (∑ v, complement_weight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ))) * c0 +
          ∑ v, complement_weight v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [weighted_log_sd_sum_identity r 2]
          simp only [fiber_chart_growth.arithmetic_series_sum]
          rw [← Finset.sum_mul, fiber_chart_growth.sum_equals_two]
          ring
  have factorization_eq : ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
      (r + 1) * (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + ∑ l, Real.log (sd r 2 l) := by
    have pfaffian_as_determinant_of_submatrix : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have e : ∀ l : Fin (r + 1), Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
        (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + Real.log (sd r 2 l) := by
      intro l
      have theorem_aux := fiber_chart_growth.sd_positive_gaussian_sum_quadratic_forms_2 r 2 l
      rw [Real.log_mul (mul_pos h_r_nonneg theorem_aux).ne' pfaffian_as_determinant_of_submatrix.ne', Real.log_mul r_nonneg theorem_aux.ne']
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [factorization_eq] at h_lattice_set
  have hpr : ∀ a : E × (Fin κ → Fin (r + 1) → ZMod N),
      entropy_decomposition_determinant.gl_index_type.probability_x (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω = a) =
        1 / Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) := by
    intro a
    unfold entropy_decomposition_determinant.gl_index_type.probability_x
    rw [Finset.card_eq_one.2 ⟨a, by ext; simp⟩]
    simp
  have hH : entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) =
      Real.log E.card + κ * ((r + 1) * Real.log N) := by
    rw [entropy_decomposition_determinant.gl_index_type.entropy_eq_log_card_uniform hpr, Fintype.card_prod, Fintype.card_coe]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rw [Real.log_mul h_card_embeddings.ne' (pow_ne_zero _ (pow_ne_zero _ valuation_bound_submodule_2)), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have intro_hypothesis_7 : (κ : ℝ) * ((r : ℝ) * (r + 1) * (1 / (14 * d))) = r / 14 := by
    have h_nonneg_expression : (κ : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [moller_char_formula]
    field_simp
  rw [hH]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have A1 := mul_le_mul_of_nonneg_left step_mean_zero_6 hr0
  have A2 := mul_le_mul_of_nonneg_left hS1 h_nonneg_expression
  have coeff_map_ideal_image := mul_le_mul_of_nonneg_left h_lattice_set hr0
  rw [hc0] at A2
  linarith only [A1, A2, coeff_map_ideal_image, intro_hypothesis_7, hr0]

end spectral_character_approximation.Filter
