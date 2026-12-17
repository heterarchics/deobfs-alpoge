import Proofs.valuation_discriminant_transcendence
import Proofs.height_bound_valuation_framework
import Proofs.conditional_eval_hom

namespace bounded_height_framework.valuation_transcendence

open MvPolynomial NumberField Height Module diophantine_approximation_height_bounds V.algebraic_independence_bounding transcendence_height_bounds

def height_bound_property_valuation_transcendence (G : ℕ → ℕ) : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M) (q : X.K), bounded_degree_polynomial_system g B e p → X.size_bound_class g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → bounded_dependence_with_constant g (X.x ∘ X.T) q → (∀ i, X.bounded_degree_polynomial_family B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y →
    bounded_algebraic_dependence (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * fiber_card B e y + (k + 1) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem height_bound_lift_valuation_transcendence {G₀ G G' : ℕ → ℕ} (le : ∀ b, G₀ b ≤ G b) (hL : Lift G G') (f_is_additive : size_bound_class.entropy_admissibility G)
    (dominance_via_pointwise_bounds : height_bound_valuation_framework.height_bound_G_variant G₀) : height_bound_property_valuation_transcendence G' := by
  intro g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_self i g
  have two : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  have hM := hd.1
  have hn := X.pair_size_bound
  let P := conditional_aeval_evaluation.shifted_pair X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), conditional_aeval_evaluation.conditional_value X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => conditional_aeval_evaluation.conditional_value_active_case w (X.x_T_nonzero i)
  have size : ∀ b, bounded_dependence_with_constant g (X.x ∘ X.T) (conditional_aeval_evaluation.conditional_value X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := conditional_aeval_evaluation.exists_coefficient X.one b
    rw [hc _ _ X.one]
    exact hX c
  have index_degree : ∀ {s}, main_estimates_and_descent g s → main_estimates_and_descent (G^[5] g) (conditional_aeval_evaluation.power_product_in X.x s) := fun h =>
    poly_degree_monotone_algebraic_independence_bounding (hG.up (hG.c_plus_8_le_C (up 0) (by simp)) (by norm_num)) (conditional_aeval_evaluation.bounded_on_compact_set h)
  have quot : ∀ i, bounded_rational_expression (G^[5] g) (conditional_aeval_evaluation.conditional_value X.x X.x) (aeval X.x (p i) * q / X.max_det_abs (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : bounded_dependence_with_constant (G (G^[3] g)) X.cone_mk.y (aeval X.x (p i) * q / X.max_det_abs (X.x ∘ X.T) ^ m) := by
      refine (f_is_additive.2.1 X.cone_mk _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, constant_one_genericity,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [evaluation_divisibility_monotone (up 3) hs, evaluation_divisibility_monotone (up 3) (hX b)]
      · refine poly_degree_monotone_algebraic_independence_bounding ?_ (height_mul_algebraic_independence_bounding (height_mul_algebraic_independence_bounding (height_rename_algebraic_independence_bounding (hd.2.2 i) _) (poly_variable_degree_bound _)) (height_pow_algebraic_independence_bounding
          ((bounded_poly_closure_properties_holds _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => poly_variable_degree_bound _).2 m))
        refine hG.c_plus_8_le_C (hG.up (le_trans (by omega) two) (by norm_num)) (hG.entropy_subadditive (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.product_inverse]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have sigma_tendsto_at_top : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.lower_tail_sup _).le
    rw [← h₅]
    exact f_is_additive.2.2.2.2.1 X.cone_mk _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) sigma_tendsto_at_top),
      (Fintype.card_fin _).trans_le (le_trans (by omega) sigma_tendsto_at_top),
      fun b => evaluation_divisibility_monotone (le_trans (by omega) sigma_tendsto_at_top) (size b)⟩
      h₄ (P.adjoin_eq_top_3.ge trivial)
  have h₀ := conditional_aeval_evaluation.implies_zero_preservation hy
  have h₁ := conditional_aeval_evaluation.preserves_unit hy X.one
  have key := dominance_via_pointwise_bounds (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => conditional_aeval_evaluation.power_product_in X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact evaluation_divisibility_monotone (up 5) (size b),
      fun j => index_degree (hd.2.1 j).2⟩, hG.up (hG.c_plus_8_le_C (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := conditional_aeval_evaluation.invert_coordinate X.one O b hb
      obtain ⟨u, u₁, sum_problem_instance_parameters, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at sum_problem_instance_parameters, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => index_degree (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (conditional_aeval_evaluation.power_product_in X.x (p i)) = _ from conditional_aeval_evaluation.aeval_eq_aeval_conditional_aeval_evaluation_3 (fun _ h => h) _]
      field_simp)
    F (conditional_aeval_evaluation.conditional_value X.x y) (conditional_aeval_evaluation.evaluation_ratio_identity hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.iterate_bound_apply_g (hG.c_plus_8_le_C
    (hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_self 5 _))))
  refine key.imp (fun h => eval_vanishes_monotone (hL.le ((le _).trans (hG.iterate_bound_apply_g (i := 5) le_rfl)) (by norm_num))
    (by rwa [comp] at h)) fun h => ?_
  have hc : P.defect_sum (conditional_aeval_evaluation.conditional_value X.x y) = fiber_card B e y / d := by
    simp only [Pair.defect_sum, fiber_card, P, conditional_aeval_evaluation.aeval_eq_aeval_conditional_aeval_evaluation_3 h₀, conditional_aeval_evaluation.valuation_equiv_conditional_aeval_evaluation _ X.one h₀ h₁]
    rfl
  simp only [conditional_aeval_evaluation.aeval_eq_aeval_conditional_aeval_evaluation_3 h₀] at h
  rw [hc, conditional_aeval_evaluation.logHeight_eq_logHeight h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.entropy_subadditive ((Nat.le_add_left _ _).trans (hG.le_iterate_self 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (log_discriminant_bound_valuation_transcendence F))
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * fiber_card B e y + (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y +
    d * G₀ (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) ≤ _ by linarith))
  field_simp

theorem lift_preserves_property_valuation_transcendence_2 {G G' : ℕ → ℕ} (hL : Lift G G') (dominance_via_pointwise_bounds : height_bound_property_valuation_transcendence G) (small : power_lifting_existence G) :
    height_bound_main_estimate G' := by
  intro g M r N m k B e p X q hd hX hm ne hq sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_self i g
  have two : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * (g + 1) := ⟨_, rfl⟩
  have j₂ : j ≤ G^[2] g := hj ▸ hG.entropy_subadditive (le_trans (by omega) two) (le_trans (by omega) two)
  have group_action_cocycle : j * g ≤ G^[3] g := hG.entropy_subadditive j₂ (up 2)
  have hw : m * j + k * j ≤ G^[3] g := le_trans (by nlinarith) group_action_cocycle
  have hd' := hd.pow j (up 3) group_action_cocycle
  obtain ⟨L, q', L₀, L₁, hq', hs, local_surjectivity_near_identity⟩ := small (G^[3] g) M r N (m * j) (k * j) B e _ X (q ^ j) hd' (hX.mono (up 3))
    hw ne (pow_ne_zero j hq) fun i => by simpa only [map_pow, mul_pow] using (sec i).pow j
  have four : G (G^[3] g) ≤ G^[4] g := hG.iterate_bound_apply_g le_rfl
  have L₄ := L₁.trans four
  have succ : G^[3] g + 1 ≤ G^[4] g := (hG.lower_tail_sup _).trans_le four
  have key := dominance_via_pointwise_bounds (G^[5] g) M r N _ _ B e _ X q' (hd'.pow L (hG.up le_rfl (by norm_num))
    (hG.entropy_subadditive L₄ (hG.up le_rfl (by norm_num)))) (hX.mono (up 5))
    (show m * j * L + (k * j + 1) * L ≤ _ from le_trans (by nlinarith) (hG.entropy_subadditive succ L₄)) ne hq'
    (evaluation_divisibility_monotone (hG.up four (by norm_num)) hs) (fun i => by simpa only [map_pow] using local_surjectivity_near_identity i) F y hy
  set d := finrank ℚ F
  have hb : G (G^[5] g + d) ≤ G' (g + d) := hL.le (hG.iterate_bound_apply_g (hG.c_plus_8_le_C
    (hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_self 5 _)))) (by norm_num)
  refine key.imp (eval_vanishes_monotone (hL.le (hG.iterate_bound_apply_g (i := 5) le_rfl) (by norm_num))) fun h => ?_
  rw [logHeight_aeval_pow, logHeight_aeval_pow] at h
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L₀
  have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
  have j_inv_g_eq_two : (j : ℝ) * (1 / (g + 1)) = 2 := by
    rw [hj]
    push_cast
    field_simp
  have hb' : (G (G^[5] g + d) : ℝ) ≤ L * (j * G' (g + d)) := (Nat.cast_le.2 hb).trans
    ((le_mul_of_one_le_left (by positivity) hj₁).trans (le_mul_of_one_le_left (by positivity) hL₁))
  have hc := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (log_discriminant_bound_valuation_transcendence F))
  have ht := mul_le_mul_of_nonneg_right hL₁ (logHeight_nonneg y)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le hL₁)) (one_pos.trans_le hj₁)
  have : (L : ℝ) * (j * ((k + 1 / (g + 1)) * logHeight y)) = (k * j + 2) * L * logHeight y := by
    rw [← j_inv_g_eq_two]
    ring
  push_cast
  nlinarith

end bounded_height_framework.valuation_transcendence
