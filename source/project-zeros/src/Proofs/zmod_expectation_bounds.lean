module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

theorem expectation_subset_difference_bound {α : Type} {S T : Finset α} (hT : T ⊆ S) (kernel_nonzero_2 : T.Nonempty)
    {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    |(𝔼 a ∈ S, f a) - 𝔼 a ∈ T, f a| ≤ (S.card - T.card) / S.card := by
  classical
  have ht : (0 : ℝ) < T.card := by exact_mod_cast kernel_nonzero_2.card_pos
  have hs : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hT
  have hc : ((S \ T).card : ℝ) = S.card - T.card := by
    rw [Finset.card_sdiff_of_subset hT, Nat.cast_sub (Finset.card_le_card hT)]
  have choice_2_aI1_n1_le_k0_2T : ∑ a ∈ S \ T, f a ≤ S.card - T.card := hc ▸ by
    simpa using Finset.sum_le_card_nsmul _ _ 1 fun a _ => h1 a
  have a1 : ∑ a ∈ T, f a ≤ T.card := by simpa using Finset.sum_le_card_nsmul _ _ 1 fun a _ => h1 a
  have hs0 : (0 : ℝ) < S.card := ht.trans_le hs
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← Finset.sum_sdiff hT,
    div_sub_div _ _ (by linarith) ht.ne', abs_div, abs_of_pos (mul_pos hs0 ht),
    div_le_div_iff₀ (mul_pos hs0 ht) hs0]
  refine (mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩ : _ ≤ (S.card - T.card : ℝ) * T.card)
    (by linarith)).trans (le_of_eq (by ring)) <;>
  nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hs), mul_le_mul_of_nonneg_right choice_2_aI1_n1_le_k0_2T ht.le,
    mul_nonneg (Finset.sum_nonneg fun a (_ : a ∈ T) => h0 a) (sub_nonneg.2 hs),
    mul_nonneg (Finset.sum_nonneg fun a (_ : a ∈ S \ T) => h0 a) ht.le]

def fin_equiv_zmod_modular_update_probability_3 (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun a := ((a : ℕ) : ZMod q)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv a := Fin.ext (ZMod.val_cast_of_lt a.2)
  right_inv x := ZMod.natCast_zmod_val x

theorem zmod_expectation_as_interval_average (q : ℕ) [NeZero q] (c : ℤ) (f : ℤ → ℝ) :
    (𝔼 x : ZMod q, f (x.val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), f a := by
  refine Finset.expect_nbij' (fun x => x.val + c) (fun a => ((a - c : ℤ) : ZMod q))
    (fun x _ => Finset.mem_Ico.2 ⟨by omega, by have := ZMod.val_lt x; omega⟩)
    (by simp) (fun x _ => by simp) (fun a ha => ?_) fun _ _ => rfl
  simp only [Finset.mem_Ico] at ha
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]; ring

theorem product_zmod_expectation_as_interval_average (m k : ℕ) [NeZero m] [NeZero k] (c : ℤ) (f : ℤ → ℝ) :
    (𝔼 x : ZMod m × ZMod k, f (x.1.val + m * x.2.val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), f a := by
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  refine Finset.expect_nbij' (fun x => x.1.val + m * x.2.val + c)
    (fun a => ((((a - c) % m : ℤ) : ZMod m), (((a - c) / m : ℤ) : ZMod k))) (fun x _ => ?_)
    (by simp) (fun x _ => ?_) (fun a ha => ?_) fun _ _ => rfl
  · have h1 : (x.1.val : ℤ) < m := by exact_mod_cast ZMod.val_lt x.1
    have h2 : (x.2.val : ℤ) + 1 ≤ k := by exact_mod_cast ZMod.val_lt x.2
    exact Finset.mem_Ico.2 ⟨le_add_of_nonneg_left (by positivity), by nlinarith⟩
  · have := ZMod.val_lt x.1
    simp only [add_sub_cancel_right, Int.add_mul_emod_self_left, Prod.ext_iff]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.add_mul_ediv_left _ _ hm.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  · simp only [Finset.mem_Ico] at ha
    have h2 : (a - c) / m < k := Int.ediv_lt_of_lt_mul hm (by linarith)
    rw [ZMod.val_intCast, ZMod.val_intCast, Int.emod_emod_of_dvd _ dvd_rfl,
      Int.emod_eq_of_lt (Int.ediv_nonneg (by omega) hm.le) h2]
    linarith [Int.emod_def (a - c) m]

theorem interval_expectation_approximation_bound {A B Q M : ℕ} (hQ : 1 ≤ Q) (h₁ : Q * B ≤ M) (h₂ : M ≤ Q * B + Q)
    {f : ℤ → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    |(𝔼 a ∈ Finset.Ico (-(A + Q * B) : ℤ) (-(A + Q * B) + Q * (2 * B + 1 : ℕ)), f a) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, f a| ≤ (2 * A + 3 * Q + 1) / (M + 1) := by
  have q_bracket_bound : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
  have m1 : (Q * B : ℤ) ≤ M := by exact_mod_cast h₁
  have double_poly_map : (M : ℤ) ≤ Q * B + Q := by exact_mod_cast h₂
  have key (z : ℤ) (hz : 0 ≤ z) : ((z.toNat : ℕ) : ℝ) = z := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
  have nat_seq_to_real_seq : ((Finset.Ico (-(A + Q * B) : ℤ) (-(A + Q * B) + Q * (2 * B + 1 : ℕ))).card : ℝ)
      = Q * (2 * B + 1) := by rw [Int.card_Ico, key _ (by push_cast; nlinarith)]; push_cast; ring
  have cH : ((Finset.Icc (-(A + Q * B + Q) : ℤ) (Q * B + Q)).card : ℝ)
      = A + 2 * (Q * B) + 2 * Q + 1 := by rw [Int.card_Icc, key _ (by nlinarith)]; push_cast; ring
  have vec_to_int : ((Finset.Icc (-M : ℤ) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc, key _ (by omega)]; push_cast; ring
  have e1 := expectation_subset_difference_bound (S := Finset.Icc (-(A + Q * B + Q) : ℤ) (Q * B + Q))
    (T := Finset.Ico (-(A + Q * B) : ℤ) (-(A + Q * B) + Q * (2 * B + 1 : ℕ)))
    (fun a ha => by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at ha ⊢; push_cast at ha
      constructor <;> linarith)
    ⟨-(A + Q * B), Finset.mem_Ico.2 ⟨le_rfl, by push_cast; nlinarith⟩⟩ h0 h1
  have e2 := expectation_subset_difference_bound (S := Finset.Icc (-(A + Q * B + Q) : ℤ) (Q * B + Q))
    (T := Finset.Icc (-M : ℤ) M)
    (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; constructor <;> linarith) ⟨0, by simp⟩ h0 h1
  rw [nat_seq_to_real_seq, cH] at e1; rw [vec_to_int, cH] at e2
  have r1 : (Q * B : ℝ) ≤ M := by exact_mod_cast h₁
  have r2 : (M : ℝ) ≤ Q * B + Q := by exact_mod_cast h₂
  refine (abs_sub_le _ (𝔼 a ∈ Finset.Icc (-(A + Q * B + Q) : ℤ) (Q * B + Q), f a) _).trans ?_
  rw [abs_sub_comm]
  refine (add_le_add e1 e2).trans ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left
    (show (M : ℝ) + 1 ≤ A + 2 * (Q * B) + 2 * Q + 1 by nlinarith)
    (show (0 : ℝ) ≤ 2 * A + 3 * Q + 1 by positivity)]

open Classical in
theorem zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (q : ℕ) [NeZero q] (v : ℤ) :
    ((Finset.univ.filter fun x : ZMod q => (((x + v).val : ℕ) : ℤ) ≠ x.val + v).card : ℝ) ≤
      |(v : ℝ)| := by
  have key : ((Finset.univ.filter fun x : ZMod q =>
      (((x + v).val : ℕ) : ℤ) ≠ x.val + v).card : ℤ) ≤ |v| := by
    refine (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x : ZMod q => (x.val : ℤ))
      (t := Finset.Ico 0 (-v) ∪ Finset.Ico (q - v) q) (fun x hx ↦ ?_) fun x _ y _ h ↦ ?_)).trans ?_
    · have e : x + (v : ZMod q) = ((x.val + v : ℤ) : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have hx' := (Finset.mem_filter.1 hx).2
      rw [e, ZMod.val_intCast] at hx'
      have := ZMod.val_lt x
      simp only [Finset.coe_union, Finset.coe_Ico, Set.mem_union, Set.mem_Ico]
      by_contra hn; exact hx' (Int.emod_eq_of_lt (by omega) (by omega))
    · exact ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)
    · refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
      simp only [Int.card_Ico]; rcases abs_cases v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  exact_mod_cast key

theorem floor_parameter_relations {x D : ℝ} (hD : 2 ≤ D) (hx : D ^ 2 ≤ x) {A B Q M k : ℕ} (hA : A = ⌊x * D⌋₊)
    (hQ : Q = ⌊x⌋₊) (hB : B = ⌊x ^ 2 / Q⌋₊) (hM : M = ⌊x ^ 2⌋₊) (hk : (2 * A + 1) / Q = k) :
    (1 ≤ A ∧ 1 ≤ B ∧ Q * B ≤ M ∧ M ≤ Q * B + Q) ∧ D / 2 ≤ k ∧
      (Q : ℝ) / (2 * A + 1 : ℕ) ≤ 1 / D ∧
      (k : ℝ) / (2 * B + 1 : ℕ) ≤ 6 / D ∧ (2 * A + 3 * Q + 1 : ℝ) / (M + 1) ≤ 6 / D ∧
      (B : ℝ) / (2 * A + 1 : ℕ) ≤ 2 / D := by
  have delta_le_v0_times_two_pow_T : 4 ≤ x := by nlinarith
  have fl (y : ℝ) (hy : 0 ≤ y) : (⌊y⌋₊ : ℝ) ≤ y ∧ y < ⌊y⌋₊ + 1 :=
    ⟨Nat.floor_le hy, Nat.lt_floor_add_one y⟩
  have eval_mv_poly_times_discriminant_power : (Q : ℝ) ≤ x ∧ x < Q + 1 := hQ ▸ fl x (by linarith)
  have spec_inclusion_localization : (A : ℝ) ≤ x * D ∧ x * D < A + 1 := hA ▸ fl _ (by positivity)
  have quadratic_form_expr : (M : ℝ) ≤ x ^ 2 ∧ x ^ 2 < M + 1 := hM ▸ fl _ (by positivity)
  have qp : (0 : ℝ) < Q := by linarith
  have spec_inclusion_to_invertible_subalgebra : (B : ℝ) ≤ x ^ 2 / Q ∧ x ^ 2 / Q < B + 1 := hB ▸ fl _ (by positivity)
  rw [le_div_iff₀ qp, div_lt_iff₀ qp] at spec_inclusion_to_invertible_subalgebra
  have q0 : 0 < Q := by exact_mod_cast qp
  have monotone_in_g_independence_valuation : (k * Q : ℝ) ≤ 2 * A + 1 ∧ (2 * A + 1 : ℝ) < (k + 1) * Q := hk ▸
    ⟨by exact_mod_cast Nat.div_mul_le_self _ _,
      by exact_mod_cast (Nat.lt_mul_div_succ (2 * A + 1) q0).trans_eq (mul_comm _ _)⟩
  have d0 : 0 ≤ D := by linarith
  have c0_prime_bound : (0 : ℝ) ≤ 2 * x := by linarith
  refine ⟨⟨by exact_mod_cast (show (1 : ℝ) ≤ A by nlinarith),
    by exact_mod_cast (show (1 : ℝ) ≤ B by nlinarith),
    by rw [hM]; exact Nat.le_floor (by push_cast; nlinarith),
    by exact_mod_cast (show (M : ℝ) ≤ Q * B + Q by nlinarith)⟩,
    by nlinarith [mul_le_mul_of_nonneg_left eval_mv_poly_times_discriminant_power.1 (show (0 : ℝ) ≤ k + 1 by positivity)],
    ?_, ?_, ?_, ?_⟩
  all_goals push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_right eval_mv_poly_times_discriminant_power.1 d0]
  · nlinarith [mul_le_mul_of_nonneg_right monotone_in_g_independence_valuation.1 d0, mul_le_mul_of_nonneg_right spec_inclusion_localization.1 d0,
      mul_le_mul_of_nonneg_left hx c0_prime_bound]
  · nlinarith [mul_le_mul_of_nonneg_right spec_inclusion_localization.1 d0, mul_le_mul_of_nonneg_left hx c0_prime_bound,
      mul_le_mul_of_nonneg_right eval_mv_poly_times_discriminant_power.1 d0]
  · nlinarith [mul_le_mul_of_nonneg_right spec_inclusion_to_invertible_subalgebra.1 d0, mul_lt_mul_of_pos_right spec_inclusion_localization.2 qp]

theorem bin_entropy_sqrt_bound {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : Real.binEntropy q ≤ 2 * √q := by
  rcases h₀.eq_or_lt with rfl | zero_character_bounded_denominator; · simp
  rcases h₁.eq_or_lt with rfl | integral_valued_implies_bounded_denominator; · simp
  have hs : 0 < √q := Real.sqrt_pos.2 zero_character_bounded_denominator
  have e : q⁻¹ = (√q)⁻¹ * (√q)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt h₀]
  have l1 : Real.log q⁻¹ ≤ 2 * ((√q)⁻¹ - 1) := by
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hs)]
  have choice_q_H_pi_bound := Real.log_le_sub_one_of_pos (inv_pos.2 (sub_pos.2 integral_valued_implies_bounded_denominator))
  have i_two_ge_one : q * (√q)⁻¹ = √q := by rw [mul_inv_eq_iff_eq_mul₀ hs.ne', Real.mul_self_sqrt h₀]
  have alpha_plus_three_le_two_pow_i_two : (1 - q) * (1 - q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  rw [Real.log_inv] at l1 choice_q_H_pi_bound
  nlinarith [mul_le_mul_of_nonneg_left l1 h₀, mul_le_mul_of_nonneg_left choice_q_H_pi_bound (sub_nonneg.2 h₁)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
