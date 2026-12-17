module
public import Proofs.torsion_modular_construction
public import Proofs.height_one_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds valuation_and_height_theory IsDedekindDomain NumberField Real Module
open scoped Classical

private theorem valuation_bound_weierstrass_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ)
    (hp : 13 ≤ p) (x y : F) (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L)
    (hr : ∀ i, r i ≠ 0) (hx : algebraMap F L x = r 0 + r 1) (hy : algebraMap F L y = r 0 * r 1)
    (hloc : ∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ local_deficiency P (algebraMap F L (j_invariant_variant W)) → local_deficiency P (r i) ≤ 12 * (p - 1) * local_deficiency P (6 : L)) ∧
        (local_deficiency P (algebraMap F L (j_invariant_variant W)) < 0 →
          local_deficiency P (r i) ≤ (p - 1) * local_deficiency P (algebraMap F L (j_invariant_variant W)) ∨
          p * local_deficiency P (r i) = -(p - 1) * local_deficiency P (algebraMap F L (j_invariant_variant W))))
    (h1 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (j_invariant_variant W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (j_invariant_variant W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * local_deficiency w (j_invariant_variant W) ≤ 12 * local_deficiency w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (w : HeightOneSpectrum (𝓞 F)) :
    local_deficiency w y + ((p : ℤ) - 2) * max 0 (-local_deficiency w (j_invariant_variant W)) ≤
      24 * p * local_deficiency w ((6 : ℕ) : F) + local_deficiency w (p : F) := by
  obtain ⟨P, e, he, sup_tangent_det_pos⟩ := height_one_spectrum_extension (L := L) w
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have hpz : (13 : ℤ) ≤ p := by exact_mod_cast hp
  have hz_mem : (0 : ℤ) < e := by exact_mod_cast he
  have reduction_coordinate_height_dichotomy : 0 ≤ local_deficiency w ((6 : ℕ) : F) := order_nat_cast_nonneg w 6
  have hpo : 0 ≤ local_deficiency w (p : F) := order_nat_cast_nonneg w p
  set O := local_deficiency w (j_invariant_variant W) with hO
  set a := local_deficiency P (r 0) with ha
  set b := local_deficiency P (r 1) with hb
  have hab : (e : ℤ) * local_deficiency w y = a + b := by
    rw [← (sup_tangent_det_pos y).2, hy, order_mul_additive_valuation_height_bounds_5 P (hr 0) (hr 1)]
  have h_mem_p : local_deficiency P (algebraMap F L (j_invariant_variant W)) = e * O := (sup_tangent_det_pos _).2
  have h_deficiency_eq : local_deficiency P (6 : L) = e * local_deficiency w ((6 : ℕ) : F) := by
    rw [← (sup_tangent_det_pos _).2, map_natCast]
    norm_num
  rcases le_or_gt 0 O with zero_in_ideal | zero_in_ideal
  · have hj0 : 0 ≤ local_deficiency P (algebraMap F L (j_invariant_variant W)) := by rw [h_mem_p]; positivity
    have ha' := (hloc P 0).1 hj0
    have hb' := (hloc P 1).1 hj0
    rw [h_deficiency_eq, ← ha] at ha'
    rw [h_deficiency_eq, ← hb] at hb'
    have hm : max 0 (-O) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    have key : (e : ℤ) * local_deficiency w y ≤ e * (24 * (p - 1) * local_deficiency w ((6 : ℕ) : F)) := by
      rw [hab]; nlinarith
    have := le_of_mul_le_mul_left key hz_mem
    nlinarith
  · have h_deficiency_neg : local_deficiency P (algebraMap F L (j_invariant_variant W)) < 0 := by
      rw [h_mem_p]; exact mul_neg_of_pos_of_neg hz_mem zero_in_ideal
    have ha' := (hloc P 0).2 h_deficiency_neg
    have hb' := (hloc P 1).2 h_deficiency_neg
    rw [h_mem_p, ← ha] at ha'
    rw [h_mem_p, ← hb] at hb'
    set E := (e : ℤ) * O with hE
    have hm : max 0 (-O) = -O := max_eq_right (by linarith)
    rw [hm]
    have h_derivation_2 : (e : ℤ) * O < 0 := mul_neg_of_pos_of_neg hz_mem zero_in_ideal
    have h_j_bound_2 : (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        w.valuation F x < 1 ∧ w.valuation F y < 1 := by
      rintro ⟨h0, h_coeff_eq_4⟩
      have hpa : 0 < a := by nlinarith
      have hpb : 0 < b := by nlinarith
      have v0 := (valuation_pos_iff_lt_one_valuation_and_height_theory P (hr 0)).1 hpa
      have v1 := (valuation_pos_iff_lt_one_valuation_and_height_theory P (hr 1)).1 hpb
      refine ⟨?_, ?_⟩
      · have hxv : P.valuation L (algebraMap F L x) < 1 := by
          rw [hx]; exact Valuation.map_add_lt _ v0 v1
        rw [(sup_tangent_det_pos x).1] at hxv
        exact (pow_lt_one_iff he.ne').mp hxv
      · have : 0 < local_deficiency w y := by
          have : 0 < (e : ℤ) * local_deficiency w y := by rw [hab]; linarith
          exact pos_of_mul_pos_right this hz_mem.le
        exact (valuation_pos_iff_lt_one_valuation_and_height_theory w hy0).1 this
    have index_bound : 1 < w.valuation F (j_invariant_variant W) := (valuation_neg_iff_gt_one_valuation_height_bounds_5 w _).1 zero_in_ideal
    have canon : ¬ (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        local_deficiency w y + (p - 2) * -O ≤ 24 * p * local_deficiency w ((6 : ℕ) : F) + local_deficiency w (p : F) := by
      intro hnot
      have key : (p : ℤ) * (e * local_deficiency w y) ≤ p * ((p - 2) * (e * O)) := by
        rw [hab]
        have hp0 : (0 : ℤ) ≤ p := by linarith
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
        · have s : a + b ≤ (p - 2) * E := by nlinarith
          exact mul_le_mul_of_nonneg_left s hp0
        · nlinarith [mul_le_mul_of_nonneg_left ha' hp0]
        · nlinarith [mul_le_mul_of_nonneg_left hb' hp0]
        · exact absurd ⟨ha', hb'⟩ hnot
      have degree_formula_local_embedding_approximation := le_of_mul_le_mul_left key (by linarith)
      have unit_shift_lemma : (e : ℤ) * local_deficiency w y ≤ e * ((p - 2) * O) := by linarith
      have := le_of_mul_le_mul_left unit_shift_lemma hz_mem
      nlinarith
    rcases (valuation_of_natural_le_one_valuation_height_bounds_5 w p).lt_or_eq with boolean_component_weight | boolean_component_weight
    · rcases h2 w index_bound boolean_component_weight with add_order_eq_n | hnc
      ·
        have bounding_sequence : a ≤ -(e * O) := by
          rcases ha' with ha' | ha'
          · nlinarith
          · nlinarith
        have index_degree : b ≤ -(e * O) := by
          rcases hb' with hb' | hb'
          · nlinarith
          · nlinarith
        have unit_shift_lemma : (e : ℤ) * local_deficiency w y ≤ e * (-2 * O) := by rw [hab]; linarith
        have pair_four_eq_neg := le_of_mul_le_mul_left unit_shift_lemma hz_mem
        have pair_five_eq_inv : 12 * ((p : ℤ) * -O) ≤ 12 * local_deficiency w (p : F) := by nlinarith
        nlinarith
      · exact canon (fun h => hnc (h_j_bound_2 h))
    · exact canon (fun h => h1 w index_bound boolean_component_weight (h_j_bound_2 h))
private theorem archimedean_log_bound {F : Type} [Field F] (p : ℕ) (j x y : F)
    (hy : y ≠ 0)
    (φ : F →+* ℂ)
    (h3 : ∀ r : ℂ, r ^ 2 - φ x * r + φ y = 0 → -log (max 1 ‖φ j‖) - 24 * log p - 1000 ≤ log ‖r‖)
    (h4 : log (max 1 ‖φ j‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ j‖) - 10) ≤ log ‖r‖ + 20 * log p) :
    ((p : ℝ) - 2) * log (max 1 ‖φ j‖) - (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000) ≤
      log ‖φ y‖ := by
  have left_kernel_of_one_minus_eps : 0 ≤ log (max 1 ‖φ j‖) := Real.log_nonneg (le_max_left _ _)
  have hL : 0 ≤ log (p : ℝ) := Real.log_natCast_nonneg p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hB : 0 ≤ 8 * (p : ℝ) * log p ^ 20 := by positivity
  have cont_diff_at_two : φ y ≠ 0 := (map_ne_zero φ).2 hy
  have split : ∀ s : ℂ, s ^ 2 - φ x * s + φ y = 0 →
      log ‖φ y‖ = log ‖s‖ + log ‖φ x - s‖ ∧ (φ x - s) ^ 2 - φ x * (φ x - s) + φ y = 0 := by
    intro s hs
    have e1 : φ y = s * (φ x - s) := by linear_combination hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e1
      exact cont_diff_at_two e1
    have hs1 : φ x - s ≠ 0 := by
      intro h
      rw [h, mul_zero] at e1
      exact cont_diff_at_two e1
    refine ⟨?_, by linear_combination hs⟩
    rw [e1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hs0) (norm_ne_zero_iff.2 hs1)]
  rcases h4 with h_j_bound_2 | ⟨s, hs, h_det_norm_lower_bound⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 - φ x * s + φ y = 0 := by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-φ x) (φ y))
      obtain ⟨s, hs⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨d, hd⟩
      exact ⟨s, by linear_combination hs⟩
    obtain ⟨e, hs'⟩ := split s hs
    have a1 := h3 s hs
    have a2 := h3 _ hs'
    have : (p : ℝ) * log (max 1 ‖φ j‖) ≤ p * (8 * log p ^ 20) :=
      mul_le_mul_of_nonneg_left h_j_bound_2 hp0
    nlinarith
  · obtain ⟨e, hs'⟩ := split s hs
    have a2 := h3 _ hs'
    nlinarith

private theorem log_max_one_eq_pos_log {t : ℝ} (ht : 0 ≤ t) : log (max 1 t) = log⁺ t := by
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, Real.log_one, Real.posLog, max_eq_left (Real.log_nonpos ht h)]
  · rw [max_eq_right h, Real.posLog, max_eq_right (Real.log_nonneg h)]

private theorem infinite_place_nat_cast_valuation_height_bounds_5 {F : Type} [Field F] (v : InfinitePlace F)
    (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem sum_valuations_log_norm {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 F), (local_deficiency w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ F * log n := by
  rw [← product_formula_infinite_places_valuation_and_height_theory (by exact_mod_cast hn : (n : F) ≠ 0)]
  simp_rw [infinite_place_nat_cast_valuation_height_bounds_5]
  rw [← Finset.sum_mul, sum_multiplicities_eq_degree_valuation_and_height_theory]

private theorem log_height_bound_valuation_height_bounds_5_4 {F : Type} [Field F] [NumberField F] (j y : F) (hy : y ≠ 0)
    (c' k : ℤ)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (B : ℝ)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 F),
      local_deficiency w y + c' * max 0 (-local_deficiency w j) ≤ k * local_deficiency w (m : F) + local_deficiency w (n : F))
    (hinf : ∀ v : InfinitePlace F, (c' : ℝ) * log⁺ (v j) - B ≤ log (v y)) :
    (c' : ℝ) * Height.logHeight₁ j ≤ finrank ℚ F * (B + k * log m + log n) := by
  have valuation_bound_submodule_2 : ∀ w : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
    fun w => Real.log_natCast_nonneg _
  have fin := (((valuation_support_finite_valuation_and_height_theory y).union (valuation_support_finite_valuation_and_height_theory j)).union
    ((valuation_support_finite_valuation_and_height_theory (m : F)).union (valuation_support_finite_valuation_and_height_theory (n : F))))
  set S := fin.toFinset with hS
  have out : ∀ (z : F) (w : HeightOneSpectrum (𝓞 F)), z = y ∨ z = j ∨ z = (m : F) ∨ z = (n : F) →
      w ∉ S → local_deficiency w z = 0 := by
    intro z w hz hw
    by_contra h
    apply hw
    rw [hS, Set.Finite.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have toS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ w ∉ S, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ S, f w := by
    intro f hf
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h
    exact hw (hf w h)
  have eval_mv_poly_map := product_formula_infinite_places_valuation_and_height_theory hy
  rw [toS _ (fun w hw => by rw [out y w (Or.inl rfl) hw]; simp)] at eval_mv_poly_map
  have em := sum_valuations_log_norm (F := F) hm
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inl rfl))) hw]; simp)] at em
  have en := sum_valuations_log_norm (F := F) hn
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inr rfl))) hw]; simp)] at en
  have algebra_extension_property_valuation_approximation_main := log_height_one_decomposition_valuation_and_height_theory j
  rw [toS _ (fun w hw => by rw [out j w (Or.inr (Or.inl rfl)) hw]; simp)] at algebra_extension_property_valuation_approximation_main
  have hsum : ∑ w ∈ S, ((local_deficiency w y + c' * max 0 (-local_deficiency w j) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ w ∈ S, ((k * local_deficiency w (m : F) + local_deficiency w (n : F) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hfin w) (valuation_bound_submodule_2 w)
  have l1 : ∑ w ∈ S, ((local_deficiency w y + c' * max 0 (-local_deficiency w j) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      ∑ w ∈ S, (local_deficiency w y : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (c' : ℝ) * ∑ w ∈ S, ((max 0 (-local_deficiency w j) : ℤ) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have r1 : ∑ w ∈ S, ((k * local_deficiency w (m : F) + local_deficiency w (n : F) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      (k : ℝ) * ∑ w ∈ S, (local_deficiency w (m : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        ∑ w ∈ S, (local_deficiency w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have infinite_place_sum : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have q_times_H1_times_exp_le_H1_pi : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) =
      (c' : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v j) - B * finrank ℚ F := by
    rw [← sum_multiplicities_eq_degree_valuation_and_height_theory, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [l1, r1, em, en] at hsum
  rw [q_times_H1_times_exp_le_H1_pi] at infinite_place_sum
  rw [algebra_extension_property_valuation_approximation_main, mul_add]
  have eq : (k : ℝ) * (finrank ℚ F * log m) + finrank ℚ F * log n + B * finrank ℚ F =
      finrank ℚ F * (B + k * log m + log n) := by ring
  linarith

private theorem polynomial_inequality_p_l {P L : ℝ} (hP : 100 ≤ P) (hL : 100 ≤ L) (hLP : L ≤ P) :
    8 * P * L ^ 20 + 10 * P + 48 * L + 2000 + 24 * P * log 6 + L ≤ (P - 2) * L ^ 21 := by
  have ht : 100 ≤ L ^ 20 := le_trans hL (le_self_pow₀ (by linarith) (by norm_num))
  have h_minkowski_approx : log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have f1 : P * log 6 ≤ P * 5 := mul_le_mul_of_nonneg_left h_minkowski_approx (by linarith)
  have f2 : P * 100 ≤ P * L ^ 20 := mul_le_mul_of_nonneg_left ht (by linarith)
  have parametric_hypotheses_imply_cardinality_bound : (P - 2) * 100 * L ^ 20 ≤ (P - 2) * L * L ^ 20 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by linarith)) (by positivity)
  have pair_four_eq_and : 0 ≤ L ^ 20 * (90 * P - 200) := mul_nonneg (by positivity) (by linarith)
  have frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant : L ^ 21 = L * L ^ 20 := by ring
  rw [frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant]
  nlinarith

private def tower_of_twos (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem security_parameter_equals_tower160 : security_parameter_bound = tower_of_twos 160 := rfl

private theorem lower_bound_2_pow_200 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ tower_of_twos k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private theorem prime_lower_bounds {p : ℕ} (hp : security_parameter_bound ≤ p) :
    2 ^ 200 ≤ p ∧ (100 : ℝ) ≤ log p := by
  have h0 : 2 ^ 200 ≤ security_parameter_bound :=
    security_parameter_equals_tower160 ▸ lower_bound_2_pow_200 160 (by norm_num)
  have h1 : 2 ^ 200 ≤ p := le_trans h0 hp
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast h1
  have h3 : Real.exp 100 ≤ 2 ^ 200 := by
    have e : Real.exp 100 = Real.exp 1 ^ 100 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 100 ≤ (3 : ℝ) ^ 100 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 100
      _ ≤ 2 ^ 200 := by norm_num
  calc (100 : ℝ) = log (Real.exp 100) := (Real.log_exp 100).symm
    _ ≤ log p := Real.log_le_log (Real.exp_pos 100) (h3.trans h2)

theorem hypotheses_bundle_3_holds : hypotheses_bundle_3 := by
  intro hloc F _ _ W p T x y hΔ hp hpc dg_deg_bot_eq hxy h1 h2 h3 h4
  obtain ⟨one_le_x_pow, hL⟩ := prime_lower_bounds hpc
  have h_extra_31 : 13 ≤ p := le_trans (by norm_num) one_le_x_pow
  have hP : (100 : ℝ) ≤ p := by
    have : (100 : ℕ) ≤ p := le_trans (by norm_num) one_le_x_pow
    exact_mod_cast this
  refine valuation_bound_on_torsion W p T x y hΔ hp (by omega) dg_deg_bot_eq.1 hxy hloc _ ?_
  intro L _ _ _ r hr hx hy hlr
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have key := log_height_bound_valuation_height_bounds_5_4 (j_invariant_variant W) y hy0 ((p : ℤ) - 2) (24 * p) 6 p (by norm_num)
    hp.ne_zero (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000)
    (fun w => valuation_bound_weierstrass_valuation_height_bounds_5 W p h_extra_31 x y L r hr hx hy hlr h1 h2 w)
    (fun v => by
      have := archimedean_log_bound p (j_invariant_variant W) x y hy0 v.embedding (h3 v.embedding) (h4 v.embedding)
      rw [log_max_one_eq_pos_log (norm_nonneg _), InfinitePlace.norm_embedding_eq,
        InfinitePlace.norm_embedding_eq] at this
      push_cast
      exact this)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLP : log (p : ℝ) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)
    linarith
  have num := polynomial_inequality_p_l hP hL hLP
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at key
  have hc : (0 : ℝ) < p - 2 := by linarith
  have : ((p : ℝ) - 2) * Height.logHeight₁ (j_invariant_variant W) ≤
      ((p : ℝ) - 2) * (log p ^ 21 * finrank ℚ F) := by
    nlinarith
  exact le_of_mul_le_mul_left this hc

end valuation_height_bounds_4
