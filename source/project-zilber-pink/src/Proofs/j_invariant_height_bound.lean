import Mathlib
import Proofs.normalized_log_height
import Proofs.weierstrass_curve_points
import Proofs.weierstrass_period_bounds
import Proofs.place_height_bounds
import Proofs.height_field_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open NumberField Height IntermediateField

noncomputable section

namespace height_field_extension

theorem absval_l_bound_char_zero {F : Type*} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hna : ∀ x y : F, w (x + y) ≤ max (w x) (w y)) (l J : F)
    (left_kernel_of_one_minus_eps : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    w l ≤ max 1 (w J) ^ 1 * ((w ((2 : ℕ) : F))⁻¹) ^ 4 := by
  set t := w l with ht
  set q := w ((2 : ℕ) : F) with hq
  have zero_character_bounded_denominator : 0 < q := w.pos (by exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0))
  have integral_valued_implies_bounded_denominator : q ≤ 1 := by
    have h := hna 1 1
    rw [map_one, max_self] at h
    rw [hq]
    convert h using 2
    push_cast; ring
  have hM1 : 1 ≤ max 1 (w J) := le_max_left _ _
  have h_inv_ge_one : 1 ≤ q⁻¹ := one_le_inv₀ zero_character_bounded_denominator |>.mpr integral_valued_implies_bounded_denominator
  rcases le_or_gt t 1 with h1 | h1
  · calc t ≤ 1 := h1
      _ ≤ max 1 (w J) ^ 1 * (q⁻¹) ^ 4 := by
        rw [pow_one]
        exact one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ h_inv_ge_one)
  have l_ne_one : w (l - 1) ≤ t := by
    have h := hna l (-1)
    rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at h
    exact h.trans (max_le le_rfl h1.le)
  have hX : t ^ 2 ≤ w (l ^ 2 - l + 1) := by
    have h := hna (l ^ 2 - l + 1) (l - 1)
    rw [show l ^ 2 - l + 1 + (l - 1) = l ^ 2 by ring, map_pow] at h
    rcases le_max_iff.mp h with h2 | h2
    · exact h2
    · nlinarith
  have hw := congrArg w left_kernel_of_one_minus_eps
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    show (256 : F) = ((2 : ℕ) : F) ^ 8 by push_cast; norm_num, map_pow] at hw
  rw [← ht, ← hq] at hw
  set X := w (l ^ 2 - l + 1)
  set Y := w (l - 1)
  have log_height_nonneg_2 : 0 ≤ Y := w.nonneg _
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have j_squared_eq_neg_one : 0 ≤ w J := w.nonneg _
  have z_sub_x_ne_zero : 0 < q ^ 8 := by positivity
  have h_x_cubed_le : t ^ 6 ≤ X ^ 3 := by
    calc t ^ 6 = (t ^ 2) ^ 3 := by ring
      _ ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hX 3
  have hA : q ^ 8 * t ^ 6 ≤ w J * t ^ 4 := by
    have h_bound_plus_kappa : Y ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ log_height_nonneg_2 l_ne_one 2
    calc q ^ 8 * t ^ 6 ≤ q ^ 8 * X ^ 3 := mul_le_mul_of_nonneg_left h_x_cubed_le z_sub_x_ne_zero.le
      _ = w J * (t ^ 2 * Y ^ 2) := hw.symm
      _ ≤ w J * (t ^ 2 * t ^ 2) := by gcongr
      _ = w J * t ^ 4 := by ring
  have hB : (t * q ^ 4) ^ 2 ≤ w J := by
    have galois_descent_main_group_action_analytic_chart_data : 0 < t ^ 4 := by positivity
    have : (t * q ^ 4) ^ 2 * t ^ 4 ≤ w J * t ^ 4 := by
      calc (t * q ^ 4) ^ 2 * t ^ 4 = q ^ 8 * t ^ 6 := by ring
        _ ≤ w J * t ^ 4 := hA
    exact le_of_mul_le_mul_right this galois_descent_main_group_action_analytic_chart_data
  have hC : t * q ^ 4 ≤ max 1 (w J) := by
    have hm : w J ≤ max 1 (w J) ^ 2 := by
      have := le_max_right 1 (w J)
      nlinarith
    have h2 : (t * q ^ 4) ^ 2 ≤ max 1 (w J) ^ 2 := hB.trans hm
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h2
  have hq4 : 0 < q ^ 4 := by positivity
  rw [pow_one, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hq4]
  exact hC

theorem absval_l_bound_256 {F : Type*} [Field F] (w : AbsoluteValue F ℝ) (mem_k : w 256 = 256) (l J : F)
    (left_kernel_of_one_minus_eps : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    w l ≤ 2 * max 1 (w J) ^ 1 := by
  set t := w l with ht
  rw [pow_one]
  have hM1 : 1 ≤ max 1 (w J) := le_max_left _ _
  rcases le_or_gt t 2 with h1 | h1
  · linarith
  have h_l_ne_one : w (l - 1) ≤ t + 1 := by
    have h := w.add_le l (-1)
    rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at h
    exact h
  have hX : t ^ 2 - t - 1 ≤ w (l ^ 2 - l + 1) := by
    have h := w.add_le (l ^ 2 - l + 1) (l - 1)
    rw [show l ^ 2 - l + 1 + (l - 1) = l ^ 2 by ring, map_pow] at h
    linarith
  have hw := congrArg w left_kernel_of_one_minus_eps
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, mem_k] at hw
  rw [← ht] at hw
  set X := w (l ^ 2 - l + 1)
  set Y := w (l - 1)
  have log_height_nonneg_2 : 0 ≤ Y := w.nonneg _
  have j_squared_eq_neg_one : 0 ≤ w J := w.nonneg _
  have four_a_sq_bound : t ^ 2 / 4 ≤ X := by nlinarith
  have h_x_cubed_le : (t ^ 2 / 4) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) four_a_sq_bound 3
  have h_bound_plus_kappa : Y ^ 2 ≤ (3 / 2 * t) ^ 2 := pow_le_pow_left₀ log_height_nonneg_2 (by linarith) 2
  have hA : 4 * t ^ 6 ≤ w J * (9 / 4 * t ^ 4) := by
    calc 4 * t ^ 6 = 256 * (t ^ 2 / 4) ^ 3 := by ring
      _ ≤ 256 * X ^ 3 := by linarith
      _ = w J * (t ^ 2 * Y ^ 2) := hw.symm
      _ ≤ w J * (t ^ 2 * (3 / 2 * t) ^ 2) := by gcongr
      _ = w J * (9 / 4 * t ^ 4) := by ring
  have galois_descent_main_group_action_analytic_chart_data : 0 < t ^ 4 := by positivity
  have hB : t ≤ w J := by
    have : (16 / 9 * t ^ 2) * t ^ 4 ≤ w J * t ^ 4 := by nlinarith
    have h2 := le_of_mul_le_mul_right this galois_descent_main_group_action_analytic_chart_data
    nlinarith
  linarith [le_max_right 1 (w J)]

theorem j_invariant_formula_j_invariant_absval_bounds {R : Type*} [Field R] (E : WeierstrassCurve R) [E.IsElliptic] :
    E.j = E.c₄ ^ 3 / E.Δ := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', div_eq_inv_mul]

theorem discriminant_of_lambda_curve {R : Type*} [Field R] (l : R) : (augmented_label l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem c4_of_lambda_curve {R : Type*} [Field R] (l : R) : (augmented_label l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem log_height_l_bound (F : Type) [Field F] [NumberField F] (l J : F)
    (left_kernel_of_one_minus_eps : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    logHeight₁ l ≤ logHeight₁ J + Module.finrank ℚ F * (5 * Real.log 2) := by
  have hfin : ∀ (v : FinitePlace F) (i : Unit), v ((fun _ : Unit => l) i) ≤
      max 1 (v J) ^ 1 * ((v ((2 : ℕ) : F))⁻¹) ^ 4 := fun v _ =>
    absval_l_bound_char_zero v.val (fun x y => v.add_le x y) l J left_kernel_of_one_minus_eps
  have hinf : ∀ (v : InfinitePlace F) (i : Unit), v ((fun _ : Unit => l) i) ≤
      2 * max 1 (v J) ^ 1 := by
    intro v _
    have h := elliptic_torsion_conjecture.G.height_and_place_bounds.infinite_place_rational_value v 256
    have mem_k : v.val 256 = 256 := by
      have e : ((256 : ℤ) : F) = 256 := by norm_num
      rw [e] at h
      rw [show v.val 256 = v 256 from rfl, h]
      norm_num
    exact absval_l_bound_256 v.val mem_k l J left_kernel_of_one_minus_eps
  have h := elliptic_torsion_conjecture.G.height_bound_from_place_estimates_height_bounds_and_derivations_2 F Unit (fun _ => l) J 1 4 2 2 (by norm_num) (by norm_num) hfin hinf
  have hle : logHeight₁ l ≤ logHeight (elliptic_torsion_conjecture.G.extend_with_one (fun _ : Unit => l)) := by
    rw [logHeight₁_eq_logHeight]
    have e : ![l, 1] = elliptic_torsion_conjecture.G.extend_with_one (fun _ : Unit => l) ∘ ![some (), none] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact logHeight_comp_le _ _
  have e2 : Real.log 2 + 4 * Real.log 2 = 5 * Real.log 2 := by ring
  push_cast at h
  nlinarith [h, hle]

end height_field_extension

theorem j_invariant_height_bound_public : j_invariant_height_bound_weierstrass_period_bounds := by
  intro K _ _ W _ l h_witness_6
  obtain ⟨transfer_structure_embedding_tower_proportionality, h_proportionality⟩ := h_witness_6
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  have hΔ : (augmented_label l).Δ ≠ 0 := by
    rw [← h_proportionality, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (WeierstrassCurve.isUnit_Δ _).ne_zero
  have delta_ne_zero_3 := hΔ
  rw [height_field_extension.discriminant_of_lambda_curve] at hΔ
  have h_last_bound_4 : l ≠ 0 := by rintro rfl; apply hΔ; ring
  have l_ne_one : l - 1 ≠ 0 := by intro h; apply hΔ; rw [h]; ring
  have hj : algebraMap K (AlgebraicClosure K) W.j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
    have e1 : (W.baseChange (AlgebraicClosure K)).j = algebraMap K (AlgebraicClosure K) W.j := WeierstrassCurve.map_j _ _
    rw [← e1, ← WeierstrassCurve.variableChange_j (W.baseChange (AlgebraicClosure K)) transfer_structure_embedding_tower_proportionality, height_field_extension.j_invariant_formula_j_invariant_absval_bounds,
      h_proportionality, height_field_extension.c4_of_lambda_curve, height_field_extension.discriminant_of_lambda_curve]
    rw [div_eq_div_iff (by rw [← height_field_extension.discriminant_of_lambda_curve]; exact delta_ne_zero_3)
      (mul_ne_zero (pow_ne_zero _ h_last_bound_4) (pow_ne_zero _ l_ne_one))]
    ring
  have hint : IsIntegral ℚ l := isIntegral_trans (R := ℚ) (A := K) l (Algebra.IsIntegral.isIntegral l)
  let _ : FiniteDimensional ℚ ℚ⟮l⟯ := adjoin.finiteDimensional hint
  let _ : NumberField ℚ⟮l⟯ := {}
  set g := AdjoinSimple.gen ℚ l
  have hg : algebraMap ℚ⟮l⟯ (AlgebraicClosure K) g = l := AdjoinSimple.algebraMap_gen ℚ l
  have hg0 : g ≠ 0 := by
    intro h; apply h_last_bound_4; rw [← hg, h, map_zero]
  have hg1 : g - 1 ≠ 0 := by
    intro h; apply l_ne_one; rw [← hg, ← map_one (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)), ← map_sub, h, map_zero]
  set J := 256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)
  have left_kernel_of_one_minus_eps : J * (g ^ 2 * (g - 1) ^ 2) = 256 * (g ^ 2 - g + 1) ^ 3 :=
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hg1))
  have alg_map_eq_x : algebraMap ℚ⟮l⟯ (AlgebraicClosure K) J = algebraMap K (AlgebraicClosure K) W.j := by
    rw [hj]
    simp only [J, map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg]
  have hb := height_field_extension.log_height_l_bound ℚ⟮l⟯ g J left_kernel_of_one_minus_eps
  have h1 := elliptic_torsion_conjecture.G.height_field_extension.log_height_one_embedding_formula (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)) g
  have h2 := elliptic_torsion_conjecture.G.height_field_extension.log_height_one_embedding_formula (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)) J
  rw [hg] at h1
  rw [alg_map_eq_x, elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations K (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K)) W.j] at h2
  have hd : (0 : ℝ) < Module.finrank ℚ ℚ⟮l⟯ := by
    have := Module.finrank_pos (R := ℚ) (M := ℚ⟮l⟯); exact_mod_cast this
  have nonvanishing_log_representation : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [h1, h2]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

end

end elliptic_torsion_conjecture.weierstrass_period_bounds
