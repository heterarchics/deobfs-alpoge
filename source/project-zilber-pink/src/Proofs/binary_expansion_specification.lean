module
public import Proofs.boolean_approximation
import Proofs.dyadic_divisibility

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical divisibility_determinant_bounds
open Fintype (card)
noncomputable section

structure partition_block (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev cartan_matrix_condition (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X closed_ball_in_X : Type} {J z : ℕ}
def partition_block.slice_function (B : partition_block X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def partition_block.term (B : partition_block X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : cartan_matrix_condition J z → p_adic_condition :=
  Sum.elim (fun j => (B.t j x : p_adic_condition) * mono i (1, -B.h j)) fun o =>
    o.elim (lift_equiv (I x)) fun d => mono i (B.slice_function lo hi d.1 d.2 x)
def partition_block.Spec (B : partition_block X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (lift_equiv (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma abs_bound_from_ratio_bound {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  have h2 : (0 : ℚ) < 2 ^ acc := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) h2, one_mul] at h
  have h3 : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by
    rw [← pow_add, add_comm]; exact pow_le_pow_right₀ one_le_two hz
  have : |(E : ℚ)| ≤ 2 ^ z := le_of_mul_le_mul_right (h.trans h3) h2
  exact_mod_cast this

theorem exists_spec_from_predicate {I : X → Prop} {_ : DecidablePred I} {good_function_structure_probabilistic_independence_bounds : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : auxiliary_data_structure_algebraic_number_theory_minkowski (fun x => if I x then 1 else 0) good_function_structure_probabilistic_independence_bounds J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : partition_block X J z, (∀ j, good_function_structure_probabilistic_independence_bounds (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  choose lifted_point_value d_le_e using fun x => dirichlet_data_nonempty (abs_bound_from_ratio_bound (h2 x).2.1 hz)
  choose single_derivation h_d_exists using fun x => dirichlet_data_nonempty (h2 x).2.2
  have norm_estimate_quadratic_remainder : ∀ x, ∑ k : Fin (z + 1), ((lifted_point_value x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = (E x : ℚ) / 2 ^ lo := by
    intro x; rw [d_le_e x]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  have sZ : ∀ x, ∑ k : Fin (z + 1), ((single_derivation x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * (Z x : ℚ) := by
    intro x; rw [h_d_exists x]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  refine ⟨⟨t, e, fun c k x => cond c (single_derivation x k) (lifted_point_value x k)⟩, fun j => (h1 j).1, fun j => (h1 j).2, fun x => ?_⟩
  dsimp only
  simp only [Bool.cond_false, Bool.cond_true, norm_estimate_quadratic_remainder, sZ]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]; by_cases hx : I x <;> simp [lift_equiv, hx]

def Q_to_B [Fintype closed_ball_in_X] (st : closed_ball_in_X → cartan_matrix_condition J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def valid_row_add_condition [Fintype closed_ball_in_X] (κ : ℕ) (s : optional_bool) (st : closed_ball_in_X → cartan_matrix_condition J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ Q_to_B st 2 = 0 ∧ Q_to_B st 0 ≤ κ ∧ Q_to_B st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ Q_to_B st 2 = 0 ∧ Q_to_B st 0 ≤ κ ∧ κ < Q_to_B st 1)
      ((∀ b j, st b ≠ .inl j) ∧ Q_to_B st 1 = 0 ∧ κ < Q_to_B st 0)
def partition_block.product_eval [Fintype closed_ball_in_X] (B : partition_block X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : closed_ball_in_X → X) (s : optional_bool) : p_adic_condition :=
  ∑ st : closed_ball_in_X → cartan_matrix_condition J z, lift_equiv (valid_row_add_condition κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def is_digit_of_type (c : Fin 3) (s : cartan_matrix_condition J z) : Prop := ∃ k, s = .inr (some (c, k))
private def is_left_or_type_zero (s : cartan_matrix_condition J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ is_digit_of_type 1 s
private def is_right_not_type_two (s : cartan_matrix_condition J z) : Prop := s ≠ .inr none ∧ ¬ is_digit_of_type 2 s

section values
variable {B : partition_block X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def partition_block.fractional_tail_sum (B : partition_block X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma term_left_injection_eval (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [partition_block.term, mul_maps_to_mul, evaluation_mono, evaluation_int_cast, mul_comm]
private lemma eval_term_inr_none_eq_indicator (x : X) : ev (B.term lo hi i I x (.inr none)) = lift_equiv (I x) := by
  simp [partition_block.term, ev_of]
private lemma eval_term_inr_some_zero (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [partition_block.term, partition_block.slice_function, evaluation_mono]
private lemma eval_inr_some_term_eq_dg_times_pow (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  simp [partition_block.term, partition_block.slice_function, evaluation_mono, ← zpow_natCast]
private lemma eval_term_inr_some_two (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [partition_block.term, partition_block.slice_function, evaluation_mono]

private lemma sum_decomposition_by_cases (f : cartan_matrix_condition J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma sum_over_signs_eq_cond (x : X) (v : Bool) :
    ∑ s, lift_equiv (v = decide (is_digit_of_type 0 s)) * (lift_equiv (is_left_or_type_zero s) * ev (B.term lo hi i I x s)) =
      cond v (B.fractional_tail_sum lo x) (lift_equiv (I x) - B.fractional_tail_sum lo x) := by
  rw [sum_decomposition_by_cases]
  simp only [term_left_injection_eval, eval_term_inr_none_eq_indicator, eval_term_inr_some_zero, eval_inr_some_term_eq_dg_times_pow, eval_term_inr_some_two]
  cases v <;> simp [is_digit_of_type, is_left_or_type_zero, partition_block.fractional_tail_sum, lift_equiv]
  ring

private lemma sum_over_signs_eq_cond_spec (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, lift_equiv (v = decide (is_digit_of_type 0 s)) * (lift_equiv (is_right_not_type_two s) * ev (B.term lo hi i I x s)) =
      cond v (B.fractional_tail_sum lo x) (lift_equiv (I x) - B.fractional_tail_sum lo x) := by
  rw [sum_decomposition_by_cases]
  simp only [term_left_injection_eval, eval_term_inr_none_eq_indicator, eval_term_inr_some_zero, eval_inr_some_term_eq_dg_times_pow, eval_term_inr_some_two]
  cases v
  · have e := (h.2 x).1
    simp only [lift_equiv] at e
    simp at e
    simp [is_digit_of_type, is_right_not_type_two, partition_block.fractional_tail_sum, lift_equiv]
    linarith
  · simp [is_digit_of_type, is_right_not_type_two, partition_block.fractional_tail_sum, lift_equiv]

private lemma eval_term_divisibility_at_level1 (x : X) {s : cartan_matrix_condition J z} (hs : is_digit_of_type 1 s) : dyadic_rational hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  rw [eval_inr_some_term_eq_dg_times_pow]
  refine ⟨(B.dg true k x : ℤ) * 2 ^ k.1, ?_⟩
  push_cast; rw [zpow_natCast, pow_add]; ring

private lemma eval_term_divisibility_neg_lo_circuit_complexity_encoding_3 (h : B.Spec lo hi acc I) (x : X) (s : cartan_matrix_condition J z) :
    dyadic_rational (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), dyadic_rational (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    ⟨(B.dg false k x : ℤ) * 2 ^ k.1, by push_cast; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]; ring⟩
  rcases s with j | _ | ⟨c, k⟩
  · rw [term_left_injection_eval]
    refine ⟨2 ^ (B.h j + lo).toNat * B.t j x, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [(h.1 j).1]), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    ring_nf
  · rw [eval_term_inr_none_eq_indicator]; exact divisibility_downward_closed (denom_zero_is _) (by simp)
  · fin_cases c
    · show dyadic_rational _ (ev (B.term lo hi i I x (.inr (some (0, k)))))
      exact (eval_term_inr_some_zero x k).symm ▸ hE k
    · show dyadic_rational _ (ev (B.term lo hi i I x (.inr (some (1, k)))))
      exact divisibility_downward_closed (eval_term_divisibility_at_level1 x ⟨k, rfl⟩) (by omega)
    · show dyadic_rational _ (ev (B.term lo hi i I x (.inr (some (2, k)))))
      rw [eval_term_inr_some_two]
      have := divisibility_sub_divisibility_determinant_bounds zero_divisibility (hE k)
      rwa [zero_sub] at this

private lemma term_support_between_i_and_i1 (x : X) (s : cartan_matrix_condition J z) : central_idempotent_structure i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (central_idempotent_structure.val_int_int_cast _).mul (mono_is_bounded _ le_rfl (Nat.lt_succ_self i))
  · exact (is_sign_type_value.lift_equiv _).term_soudpy
  · exact mono_is_bounded _ le_rfl (Nat.lt_succ_self i)

variable [Fintype closed_ball_in_X] {κ : ℕ}

private lemma eval_multilinear_expansion (x : closed_ball_in_X → X) (s : optional_bool) : ev (B.product_eval lo hi i κ I x s) =
    ∑ st : closed_ball_in_X → cartan_matrix_condition J z, lift_equiv (valid_row_add_condition κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [partition_block.product_eval, ev, evaluation_finite_sum_circuit_complexity_encoding]
  refine Finset.sum_congr rfl fun st _ => ?_
  change ev _ = _
  rw [mul_maps_to_mul, ev_of, ev_prod_divisibility_determinant_bounds]

private lemma eq_card_count (st : closed_ball_in_X → cartan_matrix_condition J z) (c : Fin 3) : Q_to_B st c = #{b | is_digit_of_type c (st b)} := by
  unfold Q_to_B is_digit_of_type; convert rfl

private lemma reindex_sum_by_boolean_assignment (w : ℕ → Prop) (L : cartan_matrix_condition J z → Prop) (g : closed_ball_in_X → cartan_matrix_condition J z → ℚ) :
    ∑ st : closed_ball_in_X → cartan_matrix_condition J z, lift_equiv ((∀ b, L (st b)) ∧ w (Q_to_B st 0)) * ∏ b, g b (st b) =
      ∑ S : closed_ball_in_X → Bool, lift_equiv (w #{b | S b = true}) *
        ∏ b, ∑ s, lift_equiv (S b = decide (is_digit_of_type 0 s)) * (lift_equiv (L s) * g b s) := by
  simp_rw [← sum_prod_distrib_finite, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  simp_rw [Finset.prod_mul_distrib, indicator_prod_eq_forall]
  have e : ∀ S : closed_ball_in_X → Bool, (∀ b, S b = decide (is_digit_of_type 0 (st b))) ↔ S = fun b => decide (is_digit_of_type 0 (st b)) :=
    fun S => funext_iff.symm
  simp_rw [prop_to_field_indicator_iff (e _), mul_left_comm _ (lift_equiv (_ = _)), indicator_delta_right, ← mul_assoc, prop_to_field_indicator_mul, eq_card_count]
  simp [and_comm]

private lemma zero_iff_no_match {st : closed_ball_in_X → cartan_matrix_condition J z} {c : Fin 3} : Q_to_B st c = 0 ↔ ∀ b, ¬ is_digit_of_type c (st b) := by
  rw [eq_card_count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma eval_some_false_expansion (x : closed_ball_in_X → X) : ev (B.product_eval lo hi i κ I x (some false)) =
    ∑ S : closed_ball_in_X → Bool, lift_equiv (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.fractional_tail_sum lo (x b)) (lift_equiv (I (x b)) - B.fractional_tail_sum lo (x b)) := by
  rw [eval_multilinear_expansion]
  have e : ∀ st : closed_ball_in_X → cartan_matrix_condition J z, valid_row_add_condition κ (some false) st ↔ (∀ b, is_left_or_type_zero (st b)) ∧ κ < Q_to_B st 0 := by
    intro st
    simp only [valid_row_add_condition, Option.elim_some, Bool.cond_false, is_left_or_type_zero, zero_iff_no_match, forall_and, and_assoc]
  simp_rw [prop_to_field_indicator_iff (e _)]
  rw [reindex_sum_by_boolean_assignment (κ < ·) is_left_or_type_zero fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_over_signs_eq_cond]

private lemma eval_none_plus_some_true_circuit_complexity_encoding_3 (h : B.Spec lo hi acc I) (x : closed_ball_in_X → X) :
    ev (B.product_eval lo hi i κ I x none) + ev (B.product_eval lo hi i κ I x (some true)) =
    ∑ S : closed_ball_in_X → Bool, lift_equiv (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.fractional_tail_sum lo (x b)) (lift_equiv (I (x b)) - B.fractional_tail_sum lo (x b)) := by
  rw [eval_multilinear_expansion, eval_multilinear_expansion, ← Finset.sum_add_distrib]
  have e : ∀ st : closed_ball_in_X → cartan_matrix_condition J z, (lift_equiv (valid_row_add_condition κ none st) : ℚ) + lift_equiv (valid_row_add_condition κ (some true) st) =
      lift_equiv ((∀ b, is_right_not_type_two (st b)) ∧ Q_to_B st 0 ≤ κ) := by
    intro st
    by_cases hc : Q_to_B st 1 ≤ κ
    · rw [negative_eq_zero (p := valid_row_add_condition κ (some true) st) fun ha => absurd ha.2.2.2 (not_lt.mpr hc), add_zero]
      exact prop_to_field_indicator_iff (by simp [valid_row_add_condition, is_right_not_type_two, hc, zero_iff_no_match, forall_and, and_assoc])
    · rw [negative_eq_zero (p := valid_row_add_condition κ none st) fun ha => hc ha.2.2.2, zero_add]
      exact prop_to_field_indicator_iff (by simp [valid_row_add_condition, is_right_not_type_two, not_le.mp hc, zero_iff_no_match, forall_and, and_assoc])
  simp_rw [← add_mul, e]
  rw [reindex_sum_by_boolean_assignment (· ≤ κ) is_right_not_type_two fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [sum_over_signs_eq_cond_spec h]

private lemma sum_eval_eq_indicator (h : B.Spec lo hi acc I) (x : closed_ball_in_X → X) :
    ∑ s, ev (B.product_eval lo hi i κ I x s) = lift_equiv (∀ b, I (x b)) := by
  rw [option_sum_decomposition_divisibility_determinant_bounds, ← add_assoc, eval_none_plus_some_true_circuit_complexity_encoding_3 h, eval_some_false_expansion, ← Finset.sum_add_distrib]
  have e : ∀ n : ℕ, (lift_equiv (n ≤ κ) : ℚ) + lift_equiv (κ < n) = 1 := fun n => by
    rcases le_or_gt n κ with hn | hn
    · simp [lift_equiv, hn, hn.not_gt]
    · simp [lift_equiv, hn, hn.not_ge]
  simp_rw [← add_mul, e, one_mul]
  rw [sum_prod_distrib_finite (fun b v => cond v (B.fractional_tail_sum lo (x b)) (lift_equiv (I (x b)) - B.fractional_tail_sum lo (x b)))]
  simp [indicator_prod_eq_forall]

private lemma eval_some_false_bound (h : B.Spec lo hi acc I) (x : closed_ball_in_X → X) :
    |ev (B.product_eval lo hi i κ I x (some false))| ≤ 2 ^ (2 * card closed_ball_in_X) / 2 ^ (acc * κ) := by
  set g : closed_ball_in_X → optional_bool → ℚ := fun b t => t.elim (lift_equiv (I (x b)) - B.fractional_tail_sum lo (x b)) fun c => cond c 0 (B.fractional_tail_sum lo (x b))
  have hs : ∀ b, ∑ t, g b t = lift_equiv (I (x b)) := fun b => by simp [g]
  have e := sum_over_states_expansion (fun S : closed_ball_in_X → Bool => (lift_equiv (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [eval_some_false_expansion]
  refine (congrArg abs e).symm.le.trans (bounded_state_sum_inequality g (fun b => ?_) fun b => (h.2 (x b)).2)
  rw [hs]; unfold lift_equiv; split_ifs <;> simp

private lemma eval_divisibility_lower_bound (h : B.Spec lo hi acc I) (x : closed_ball_in_X → X) (s : optional_bool) {n : ℕ}
    (hn : ∀ st : closed_ball_in_X → cartan_matrix_condition J z, valid_row_add_condition κ s st → n ≤ Q_to_B st 1) :
    dyadic_rational (hi * n - lo * card closed_ball_in_X) (ev (B.product_eval lo hi i κ I x s)) := by
  rw [eval_multilinear_expansion]
  refine sum_divisibility_determinant_bounds fun st _ => ?_
  by_cases ha : valid_row_add_condition κ s st
  · rw [positive_eq_one ha, one_mul]
    have hk : ∀ b, dyadic_rational ((if is_digit_of_type 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      intro b
      split_ifs with hb
      · exact divisibility_downward_closed (eval_term_divisibility_at_level1 _ hb) (by omega)
      · rw [zero_sub]; exact eval_term_divisibility_neg_lo_circuit_complexity_encoding_3 h _ _
    refine divisibility_downward_closed (prod_divisibility_determinant_bounds _ hk) ?_
    have hn' := hn st ha
    rw [eq_card_count] at hn'
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : (hi : ℤ) * n ≤ #{b | is_digit_of_type 1 (st b)} * hi := by rw [mul_comm]; gcongr
    linarith
  · rw [negative_eq_zero ha, zero_mul]; exact zero_divisibility
end values

theorem main_theorem_spec_property [Fintype closed_ball_in_X] {B : partition_block X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : parameter_tuple_circuit_complexity_encoding} (h1 : p.e + 2 * card closed_ball_in_X ≤ acc * κ) (h2 : lo * card closed_ball_in_X ≤ p.b) (h3 : p.ζ + lo * card closed_ball_in_X ≤ hi * κ)
    (x : closed_ball_in_X → X) (h4 : ∀ s, p_adic_norm_formula D (B.product_eval lo hi i κ I x s) ≤ 2 ^ p.m) :
    principal_element_conditions D i p (∀ b, I (x b)) (B.product_eval lo hi i κ I x) := by
  have h2' : (lo : ℤ) * card closed_ball_in_X ≤ p.b := by exact_mod_cast h2
  have h_g3_fixed : (p.ζ : ℤ) + lo * card closed_ball_in_X ≤ hi * κ := by exact_mod_cast h3
  refine ⟨fun s => central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun st _ => (is_sign_type_value.lift_equiv _).term_soudpy.mul (central_idempotent_structure.height_prod_le fun b _ => term_support_between_i_and_i1 _ _),
    by rw [sum_eval_eq_indicator h x]; rfl, (eval_some_false_bound h x).trans ?_,
    divisibility_downward_closed (eval_divisibility_lower_bound h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith),
    divisibility_downward_closed (eval_divisibility_lower_bound h x _ fun st hst => hst.2.2.2.le) (by linarith), h4⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
