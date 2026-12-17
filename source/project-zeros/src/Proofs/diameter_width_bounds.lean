module
public import Proofs.residue_sieve_approximation
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
import Proofs.convex_cone_partial_sums
import Proofs.projection_renaming_subgroup
import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.diameter_width_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem surjective_projection_zmod_product (q q' : ℕ) [NeZero q] [NeZero q'] :
    uniform_fiber_cardinality (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem diameter_bound_sum {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {dA d D' : ℝ} (h_val_nonneg : dA ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 2) (moller_character_formula : 0 ≤ d)
    (disc_ne_zero : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2 +
      4 * zmod_equidistribution_main.sieve_decay_power sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2) + 4 * zmod_equidistribution_main.sieve_decay_power sc 3 ^ 2) :
    dA + d ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) valuation_subring_integral
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  set u : ℝ := sc.T ^ (1 / 8100 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow analytic_approx (by norm_num)
  have hu0 : 0 < u := by linarith
  have house_pow_le_pow_house : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 8100) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]
    congr 1
    ring
  have h2 : zmod_equidistribution_main.sieve_decay_power sc 2 = (u ^ 900)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have h3 : zmod_equidistribution_main.sieve_decay_power sc 3 = (u ^ 300)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have h4 : zmod_equidistribution_main.sieve_decay_power sc 4 = (u ^ 100)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have lam_ge_hundred : sc.T ^ (1 / 100 : ℝ) = u ^ 81 := by
    rw [← house_pow_le_pow_house]
    norm_num
  have h_mem_filter : sc.T = u ^ 8100 := by
    rw [← house_pow_le_pow_house]
    norm_num
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ u ^ 9 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 9) ^ 900 ≤ 6 ^ 900 := pow_le_pow_left₀ (by positivity) hlt.le 900
    have eval_rename_sum_inr_eq_aeval_map : (6 : ℝ) ^ 900 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_indep_family_2 : sc.T < sc.T :=
      calc sc.T = u ^ 8100 := h_mem_filter
        _ = (u ^ 9) ^ 900 := by rw [← pow_mul]
        _ ≤ 6 ^ 900 := e1
        _ < 10 ^ 5000 := eval_rename_sum_inr_eq_aeval_map
        _ ≤ sc.T := valuation_subring_integral
    exact lt_irrefl _ h_indep_family_2
  set a : ℝ := (u ^ 109)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 = (u ^ 218)⁻¹ := by rw [ha, inv_pow, ← pow_mul]
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2) ≤ 2 * u ^ 81 := by
    have local_cont_diff_congruence_2 : D' ^ 2 ≤ (u ^ 81) ^ 2 := pow_le_pow_left₀ disc_ne_zero (by rwa [lam_ge_hundred] at hD') 2
    have hs1 : sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ 1 := by
      rw [lam_ge_hundred, h2, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    have h_one_le_pow : 1 ≤ u ^ 81 := one_le_pow₀ hu1
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2) ≤ √((2 * u ^ 81) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = 2 * u ^ 81 := Real.sqrt_sq (by positivity)
  have t1 : sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ a ^ 2 := by
    rw [lam_ge_hundred, h2, main_implication_one_holds_number_theoretic_transfer, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact hinv 819 218 (by norm_num)
  have t2 : 4 * zmod_equidistribution_main.sieve_decay_power sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2) ≤ 8 * a ^ 2 := by
    have e1 : zmod_equidistribution_main.sieve_decay_power sc 3 * (2 * u ^ 81) = 2 * (u ^ 219)⁻¹ := by
      rw [h3, show u ^ 300 = u ^ 219 * u ^ 81 by ring, mul_inv]
      field_simp
    have e2 : (u ^ 219)⁻¹ ≤ a ^ 2 := by
      rw [main_implication_one_holds_number_theoretic_transfer]
      exact hinv 219 218 (by norm_num)
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by rw [h3]; positivity
    have := mul_le_mul_of_nonneg_left hsq eval_rename_sum_inr_eq_aeval_map
    nlinarith
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 4 * zmod_equidistribution_main.sieve_decay_power sc 3 ^ 2 ≤ 4 * a ^ 2 := by
    have e2 : zmod_equidistribution_main.sieve_decay_power sc 3 ≤ a := by rw [h3, ha]; exact hinv 300 109 (by norm_num)
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by rw [h3]; positivity
    nlinarith
  have term_zasiob : d ≤ 4 * a := by
    have : d ^ 2 ≤ (4 * a) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ moller_character_formula (by positivity) two_ne_zero).mp this
  have h_lift_kahler_eq : dA ≤ 2 * a := by
    have : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ a := by rw [h2, ha]; exact hinv 900 109 (by norm_num)
    linarith
  have cayley_cont_result : 6 * a ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    rw [h4, ha, show u ^ 109 = u ^ 100 * u ^ 9 by ring, mul_inv]
    have corollary_Q : 0 < (u ^ 9)⁻¹ := by positivity
    have hb : 6 * (u ^ 9)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact reduction_coordinate_height_dichotomy
    have hc0 : 0 < (u ^ 100)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  linarith

theorem diameter_bound_via_N {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {D N : ℝ} (hD0 : 0 ≤ D)
    (hN : N ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + D)
    (hD : D ^ 2 ≤ (2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2) * N + zmod_equidistribution_main.sieve_decay_power sc 3) :
    D ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) valuation_subring_integral
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  set u : ℝ := sc.T ^ (1 / 486000 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow analytic_approx (by norm_num)
  have hu0 : 0 < u := by linarith
  have house_pow_le_pow_house : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 486000) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]
    congr 1
    ring
  have h2 : zmod_equidistribution_main.sieve_decay_power sc 2 = (u ^ 54000)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have h3 : zmod_equidistribution_main.sieve_decay_power sc 3 = (u ^ 18000)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have h4 : zmod_equidistribution_main.sieve_decay_power sc 4 = (u ^ 6000)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have h5 : zmod_equidistribution_main.sieve_decay_power sc 5 = (u ^ 2000)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have t_lower_bound_7 : sc.T ^ (1 / 2000 : ℝ) = u ^ 243 := by
    rw [← house_pow_le_pow_house]
    norm_num
  have h_mem_filter : sc.T = u ^ 486000 := by
    rw [← house_pow_le_pow_house]
    norm_num
  have h_lambda_shrink : (62 : ℝ) ≤ u ^ 1757 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 1757) ^ 277 ≤ 62 ^ 277 := pow_le_pow_left₀ (by positivity) hlt.le 277
    have e2 : u ^ 486000 ≤ (u ^ 1757) ^ 277 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have eval_rename_sum_inr_eq_aeval_map : (62 : ℝ) ^ 277 < 10 ^ 5000 :=
      calc (62 : ℝ) ^ 277 < 100 ^ 277 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
        _ = 10 ^ 554 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h_indep_family_2 : sc.T < sc.T :=
      calc sc.T = u ^ 486000 := h_mem_filter
        _ ≤ (u ^ 1757) ^ 277 := e2
        _ ≤ 62 ^ 277 := e1
        _ < 10 ^ 5000 := eval_rename_sum_inr_eq_aeval_map
        _ ≤ sc.T := valuation_subring_integral
    exact lt_irrefl _ h_indep_family_2
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  set e : ℝ := (u ^ 2000)⁻¹ with he
  set f : ℝ := (u ^ 5757)⁻¹ with hf
  have he0 : 0 < e := by positivity
  have rational_in_zmultiples_implies_zero : 0 < f := by positivity
  have hef : e ^ 2 = u ^ 1757 * f := by
    rw [he, hf, inv_pow, ← pow_mul]
    field_simp
  have f_le_exp_sq : 62 * f ≤ e ^ 2 := by rw [hef]; nlinarith
  have imaginary_part_inequality : 2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2 ≤ 3 * (u ^ 6000)⁻¹ := by
    rw [h4, h2]
    linarith [hinv 54000 6000 (by norm_num)]
  have h_six_inv_le_e : 6 * (u ^ 6000)⁻¹ ≤ e := by
    rw [he, show u ^ 6000 = u ^ 2000 * u ^ 4000 by ring, mul_inv]
    have nilpotent_intertw : (6 : ℝ) ≤ u ^ 4000 := le_trans (by norm_num) (le_trans h_lambda_shrink (pow_le_pow_right₀ hu1 (by norm_num)))
    have hb : 6 * (u ^ 4000)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact nilpotent_intertw
    have hc0 : 0 < (u ^ 2000)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  have power_identity : (u ^ 6000)⁻¹ * u ^ 243 = f := by
    rw [hf, show u ^ 6000 = u ^ 5757 * u ^ 243 by ring, mul_inv]
    field_simp
  have h3f : zmod_equidistribution_main.sieve_decay_power sc 3 ≤ f := by rw [h3, hf]; exact hinv 18000 5757 (by norm_num)
  have ha0 : 0 ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2 := by
    rw [h4, h2]; positivity
  have h_pow_nonneg_10 : 0 ≤ u ^ 243 := by positivity
  by_contra hlt
  push_neg at hlt
  have hN' : (2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2) * N ≤ e / 2 * D + 30 * f := by
    have ceiling_quotient_formula : (2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2) * N ≤
        (2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2) * (10 * u ^ 243) + (2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2) * D := by
      rw [← t_lower_bound_7, ← mul_add]
      exact mul_le_mul_of_nonneg_left hN ha0
    have degree_formula_local_embedding_approximation : (2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2) * (10 * u ^ 243) ≤ 30 * f := by
      rw [← power_identity]
      nlinarith [mul_le_mul_of_nonneg_right imaginary_part_inequality h_pow_nonneg_10]
    have unit_shift_lemma : (2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2) * D ≤ e / 2 * D := by
      apply mul_le_mul_of_nonneg_right _ hD0
      linarith
    linarith
  have key : D * (D - e / 2) ≤ 31 * f := by nlinarith
  have low : e * (e / 2) < D * (D - e / 2) := by
    have : e / 2 < D - e / 2 := by linarith
    calc e * (e / 2) < D * (e / 2) := by nlinarith
      _ ≤ D * (D - e / 2) := by nlinarith
  nlinarith

theorem barycenter_smul_commute {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} (X : product_finite_type → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    preserves_truncation X (K • z) = K • preserves_truncation X z := by
  have hc := fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) X
  have hp := projection_properties_probabilistic_independence_bounds_3 hc.1 hc.2 z
  refine renaming_stabilizer_and_projections.projection_uniqueness hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [inner_smul_left_nnreal, inner_smul_left_nnreal]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [norm_smul_nnreal, smul_invariant_dist, show preserves_truncation X z = katet_metric_space.proj {y | stabilizer_of_coloring X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem scaled_width_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (c : ℝ≥0) (A B L v : w.A.M.F) (e : ℝ)
    (h : inner_product_form (A ⊞₂ B) v ≤ inner_product_form L v + e * norm_from_origin v) : inner_product_form (c • A ⊞₂ c • B) v ≤ inner_product_form (c • L) v + (c : ℝ) * e * norm_from_origin v := by
  rw [← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.inner_smul_left_nnreal, normed_smul_metric_space.inner_smul_left_nnreal]
  have := mul_le_mul_of_nonneg_left h c.2
  calc (c : ℝ) * inner_product_form (A ⊞₂ B) v ≤ (c : ℝ) * (inner_product_form L v + e * norm_from_origin v) := this
    _ = (c : ℝ) * inner_product_form L v + (c : ℝ) * e * norm_from_origin v := by ring

theorem scaled_width_squared_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (c : ℝ≥0) (Q L : w.A.M.F) (d : ℝ)
    (h : norm_from_origin L ^ 2 - d ≤ inner_product_form Q L) : norm_from_origin (c • L) ^ 2 - (c : ℝ) ^ 2 * d ≤ inner_product_form (c • Q) (c • L) := by
  rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.smul_invariant_dist]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (c : ℝ))
  calc ((c : ℝ) * norm_from_origin L) ^ 2 - (c : ℝ) ^ 2 * d = (c : ℝ) ^ 2 * (norm_from_origin L ^ 2 - d) := by ring
    _ ≤ (c : ℝ) ^ 2 * inner_product_form Q L := this
    _ = (c : ℝ) * (c : ℝ) * inner_product_form Q L := by ring

end spectral_character_approximation.pairing_pattern_structure.diameter_width_bounds
