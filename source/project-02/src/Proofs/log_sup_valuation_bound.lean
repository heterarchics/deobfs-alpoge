import Proofs.valuation_wronskian_implications
import Proofs.step_case_solution_extraction

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module

namespace bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

private theorem log_sup_bound_by_B {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (Δ : delta_structure Y) (P : diophantine_approximation_height_bounds.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

private theorem place_val_bound_via_jacobian {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (w : FinitePlace F)
    (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u y i ∈ z.A) (integral_valued_implies_bounded_denominator : w (z.val (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (left_kernel_of_one_minus_eps : ι (P.determinant_ratio u) ∈ z.A) (j_squared_eq_neg_one : ι (P.determinant_ratio u) ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (ι (P.determinant_ratio u))) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u y i * y ^ m * ι (P.determinant_ratio u) ^ (m * Δ.level) := by
    simp only [derivation_quotient_rule_derivation_quotient_extension, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← ring_hom_preserves_pow_discriminant_height_main z hfi, key, valuation_val_mul z (mul_mem hq (pow_mem hy m)) (pow_mem left_kernel_of_one_minus_eps _),
    valuation_val_mul z hq (pow_mem hy m), ring_hom_preserves_pow_discriminant_height_main z hy, ring_hom_preserves_pow_discriminant_height_main z left_kernel_of_one_minus_eps, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (ι (P.determinant_ratio u))) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u y i)) *
        (w (z.val y) ^ m * w (z.val (ι (P.determinant_ratio u))) ^ (m * Δ.level)) := by ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (ι (P.determinant_ratio u))) ^ (m * Δ.level)) :=
        mul_le_mul_of_nonneg_right integral_valued_implies_bounded_denominator h0
    _ = _ := by ring

open Classical in
theorem log_sup_main_estimate {F : Type} [Field F] [NumberField F] [Algebra k F] (z : pointed_stalk_hom K F) (w : FinitePlace F)
    (c : construction_data_structure_matrix_quadratic_forms Δ P) (u : Fin P.n → P.K) (hc : good_hypotheses Δ P c) (hu : build_frame Δ P c = some u)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (hA : ∀ a ∈ active_denominator_set Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ conditional_denominator_set Δ P c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (rational_in_zmultiples_implies_zero : z.val (f 0) ≠ 0)
    (left_kernel_of_one_minus_eps : ι (P.determinant_ratio u) ∈ z.A) (hJ' : (ι (P.determinant_ratio u))⁻¹ ∈ z.A)
    (hx : ∀ i, Y.x i ∈ z.A) (hx' : ∀ i, (Y.x i)⁻¹ ∈ z.A) (hE : ∀ j l, eval_equation_poly Δ j l ∈ z.A) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.determinant_ratio u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.height_bound_condition_delta_valuation_conditions (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := finite_place_abs_norm_gt_one w
  have log_bound_4 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have h_pos_n : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have j_squared_eq_neg_one : ι (P.determinant_ratio u) ≠ 0 := (map_ne_zero ι).2 (nonzero_denominator_value Δ P hc hu)
  have h_pos_weight : 0 < w (z.val (ι (P.determinant_ratio u))) := FinitePlace.pos_iff.2 (ring_hom_invertible_nonzero z left_kernel_of_one_minus_eps hJ' j_squared_eq_neg_one)
  have hL : Δ.level ≠ 0 := Δ.system_positive_at_index.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_level_bound : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (ι (P.determinant_ratio u))) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.determinant_ratio u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.height_bound_condition_delta_valuation_conditions (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_sup_bound_by_B w (fun i => z.val (f i)) hL rational_in_zmultiples_implies_zero (mul_pos (pow_pos h_pos_weight m) (pow_pos h_pos_n m)).le h
    rw [Real.log_mul (pow_pos h_pos_weight m).ne' (pow_pos h_pos_n m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have h_weight_bound_14 : (∀ i, w (z.val (f i)) ^ Δ.level ≤ (w (z.val (ι (P.determinant_ratio u))) ^ m) ^ Δ.level) →
      ((if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        if Δ.height_bound_condition_delta_valuation_conditions (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.determinant_ratio u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.height_bound_condition_delta_valuation_conditions (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h hle
    have hS := log_sup_bound_by_B w (fun i => z.val (f i)) hL rational_in_zmultiples_implies_zero (pow_pos h_pos_weight m).le h
    rw [Real.log_pow] at hS
    nlinarith [mul_le_mul_of_nonneg_left hle hm]
  have hA' : ∀ a ∈ exceptional_set_instruction_term_height_bounds Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [active_denominator_set, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ numerator_set_valuation_ring_hom_properties_7 Δ P c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [conditional_denominator_set, hc, ↓reduceIte] using hb)
  cases c with
  | integer n => simp [build_frame] at hu
  | unit u' =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply (show P.determinant_ratio u' ≠ 0 from hc)
      rw [diophantine_approximation_height_bounds.Pair.determinant_ratio]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hw1 : ∀ i, w (z.val (ι (u' i))) = 1 := by
      intro i
      obtain ⟨ha, imaginary_part_inequality⟩ := hA' (ι (u' i)) (by simp [exceptional_set_instruction_term_height_bounds])
      obtain ⟨hb, hb1⟩ := hA' (ι (u' i))⁻¹ (by simp [exceptional_set_instruction_term_height_bounds])
      have kernel_nonzero : z.val (ι (u' i)) ≠ 0 := ring_hom_invertible_nonzero z ha hb ((map_ne_zero ι).2 (hu0 i))
      rw [val_inverse z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 kernel_nonzero)] at hb1
      exact le_antisymm imaginary_part_inequality hb1
    refine h_weight_bound_14 (fun i => ?_) ?_
    · have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u' 1 i) (by simp [exceptional_set_instruction_term_height_bounds])
      refine (place_val_bound_via_jacobian Δ P ι m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) left_kernel_of_one_minus_eps j_squared_eq_neg_one).trans ?_
      rw [ring_hom_preserves_one_discriminant_height_main, map_one, one_pow, mul_one, pow_mul]
    · have hno : ¬ ∃ i, w (z.val (ι (u' i))) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
      simp only [hno, ↓reduceIte]
      split_ifs <;> linarith
  | small u' x =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [numerator_set_valuation_ring_hom_properties_7])
    have valuation_ring_hom_prop_2 := finite_place_small_value_bound_valuation_ring_hom_properties_7 w hx1
    refine h_level_bound fun i => ?_
    have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u' (x ^ Δ.level) i) (by simp [exceptional_set_instruction_term_height_bounds])
    refine (place_val_bound_via_jacobian Δ P ι m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2) hq.1 hq.2 (hf i)
      left_kernel_of_one_minus_eps j_squared_eq_neg_one).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) valuation_ring_hom_prop_2 _
    rw [ring_hom_preserves_pow_discriminant_height_main z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg h_pos_weight.le _) _)
  | eqn u' x j b l =>
    simp only [build_frame, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, hx0, hx_bound⟩ := hc
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [numerator_set_valuation_ring_hom_properties_7])
    have corollary_Q : Y.x b ≠ 0 := Y.x_ne b
    have hyb : z.val (Y.x b) ≠ 0 := ring_hom_invertible_nonzero z (hx b) (hx' b) corollary_Q
    have finite_place_pos : 0 < w (z.val (Y.x b)) := FinitePlace.pos_iff.2 hyb
    have h_eval_eq_15 : ∀ l', z.val (eval_equation_poly Δ j l') = aeval (fun i => z.val (Y.x i)) (Δ.eqn j l') := fun l' =>
      (valuation_aeval_commutes_parametrized_height_bounds_2 z hk Y.x hx (Δ.eqn j l')).2
    have h_weight_max_at_b : ∀ i, w (z.val (Y.x i)) ≤ w (z.val (Y.x b)) := by
      intro i
      have h := (hA' (Y.x i / Y.x b) (by simp [exceptional_set_instruction_term_height_bounds])).2
      rwa [embedding_commutes_with_rational_function z (hx i) (hx b) (hx' b), map_div₀, div_le_one finite_place_pos] at h
    have h_bound_eval : ∀ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l')) ≤
        w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l)) := by
      intro l'
      rw [← h_eval_eq_15, ← h_eval_eq_15]
      have hq := hA' (eval_equation_poly Δ j l' / eval_equation_poly Δ j l) (by simp [exceptional_set_instruction_term_height_bounds])
      have e : eval_equation_poly Δ j l' = eval_equation_poly Δ j l' / eval_equation_poly Δ j l * eval_equation_poly Δ j l := (div_mul_cancel₀ _ hx_bound).symm
      calc w (z.val (eval_equation_poly Δ j l')) = w (z.val (eval_equation_poly Δ j l' / eval_equation_poly Δ j l * eval_equation_poly Δ j l)) := by rw [← e]
        _ = w (z.val (eval_equation_poly Δ j l' / eval_equation_poly Δ j l)) * w (z.val (eval_equation_poly Δ j l)) := by
          rw [valuation_val_mul z hq.1 (hE j l), map_mul]
        _ ≤ w (z.val (eval_equation_poly Δ j l)) := mul_le_of_le_one_left (apply_nonneg w _) hq.2
    have hX : w (z.val x) * w (z.val (Y.x b)) ^ Δ.deg j = w (z.val (eval_equation_poly Δ j l)) := by
      have ha := hA' (x * Y.x b ^ Δ.deg j / eval_equation_poly Δ j l) (by simp [exceptional_set_instruction_term_height_bounds])
      have ha' := hA' (eval_equation_poly Δ j l / (x * Y.x b ^ Δ.deg j)) (by simp [exceptional_set_instruction_term_height_bounds])
      have H_product_rule : x * Y.x b ^ Δ.deg j / eval_equation_poly Δ j l * (eval_equation_poly Δ j l / (x * Y.x b ^ Δ.deg j)) = 1 := by
        rw [div_mul_div_comm, mul_comm (x * Y.x b ^ Δ.deg j) (eval_equation_poly Δ j l)]
        exact div_self (mul_ne_zero hx_bound (mul_ne_zero hx0 (pow_ne_zero _ corollary_Q)))
      have hw := congrArg w (congrArg z.val H_product_rule)
      rw [valuation_val_mul z ha.1 ha'.1, map_mul, ring_hom_preserves_one_discriminant_height_main, map_one] at hw
      have h0 := apply_nonneg w (z.val (x * Y.x b ^ Δ.deg j / eval_equation_poly Δ j l))
      have h1 : w (z.val (x * Y.x b ^ Δ.deg j / eval_equation_poly Δ j l)) = 1 := le_antisymm ha.2 (by nlinarith [ha'.2])
      have e : x * Y.x b ^ Δ.deg j = x * Y.x b ^ Δ.deg j / eval_equation_poly Δ j l * eval_equation_poly Δ j l :=
        (div_mul_cancel₀ _ hx_bound).symm
      have he := congrArg w (congrArg z.val e)
      rw [valuation_val_mul z hxA (pow_mem (hx b) _), ring_hom_preserves_pow_discriminant_height_main z (hx b), valuation_val_mul z ha.1 (hE j l), map_mul, map_mul,
        map_pow, h1, one_mul] at he
      exact he
    have h_ratio_in_oval : (⨆ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l'))) /
        (⨆ i, w (z.val (Y.x i))) ^ Δ.deg j = w (z.val x) := by
      rw [b_eq_at_q Δ (fun i => z.val (Y.x i)) w j b l h_weight_max_at_b h_bound_eval, ← h_eval_eq_15, ← hX,
        mul_div_assoc, div_self (pow_pos finite_place_pos _).ne', mul_one]
    have hbound : ∀ i, w (z.val (f i)) ^ Δ.level ≤
        (w (z.val (ι (P.determinant_ratio u'))) ^ m) ^ Δ.level * (w (z.val x) ^ Δ.weight j) ^ m := by
      intro i
      have hq := hA' (derivation_quotient_rule_derivation_quotient_extension Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [exceptional_set_instruction_term_height_bounds])
      have h := place_val_bound_via_jacobian Δ P ι m f z w u' (x ^ Δ.weight j) i (pow_mem hxA _) (pow_ne_zero _ hx0) hq.1 hq.2
        (hf i) left_kernel_of_one_minus_eps j_squared_eq_neg_one
      rwa [ring_hom_preserves_pow_discriminant_height_main z hxA, map_pow, pow_mul] at h
    by_cases ht_result : Δ.height_bound_condition_delta_valuation_conditions (fun i => z.val (Y.x i)) w
    · refine h_weight_bound_14 (fun i => (hbound i).trans ?_) ?_
      · exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg h_pos_weight.le _) _)
          (pow_le_one₀ (pow_nonneg (apply_nonneg w _) _) (pow_le_one₀ (apply_nonneg w _) hx1.le))
      · simp only [ht_result, ↓reduceIte]
        split_ifs <;> linarith
    · have h_submodule_pow_le := finite_place_weight_bound Δ (fun i => z.val (Y.x i)) w j ht_result (h_ratio_in_oval ▸ hx1)
      rw [h_ratio_in_oval] at h_submodule_pow_le
      refine h_level_bound fun i => (hbound i).trans ?_
      calc _ ≤ (w (z.val (ι (P.determinant_ratio u'))) ^ m) ^ Δ.level *
            ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) h_submodule_pow_le m)
            (pow_nonneg (pow_nonneg h_pos_weight.le _) _)
        _ = _ := by ring

end bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties
