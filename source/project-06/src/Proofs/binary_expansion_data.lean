module

public import Proofs.fiber_count_approximation
import Proofs.divisibility_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical divisibility_determinant_bounds
open Fintype (card)
noncomputable section

structure partition_block (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev term_index_type (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X closed_ball_in_X : Type} {J z : ℕ}
def partition_block.slice_function (B : partition_block X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def partition_block.term (B : partition_block X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : term_index_type J z → nnreal_weighted_index :=
  Sum.elim (fun j => (B.t j x : nnreal_weighted_index) * mono i (1, -B.h j)) fun o =>
    o.elim (is_unit_of_is_unit_submodule (I x)) fun d => mono i (B.slice_function lo hi d.1 d.2 x)
def partition_block.Spec (B : partition_block X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (is_unit_of_is_unit_submodule (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma bound_abs_by_power {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem exists_binary_expansion {I : X → Prop} {_ : DecidablePred I} {good_function_structure_probabilistic_independence_bounds : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : auxiliary_data_structure_algebraic_number_theory_minkowski (fun x => if I x then 1 else 0) good_function_structure_probabilistic_independence_bounds J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : partition_block X J z, (∀ j, good_function_structure_probabilistic_independence_bounds (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose lifted_point_value hE using fun x => exp_tower_bound (bound_abs_by_power (hx x).2.1 hz)
  choose single_derivation morphism_evaluation_at_points using fun x => exp_tower_bound (hx x).2.2
  have h_k_exists : ∀ x, ∑ k, ((lifted_point_value x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((single_derivation x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [morphism_evaluation_at_points x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (single_derivation x k) (lifted_point_value x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, h_k_exists, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, prop_to_field_indicator_unfold]
  split_ifs with hI <;> simp [hI]

def Q_to_B [Fintype closed_ball_in_X] (st : closed_ball_in_X → term_index_type J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def valid_row_add_condition [Fintype closed_ball_in_X] (κ : ℕ) (s : optional_bool) (st : closed_ball_in_X → term_index_type J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ Q_to_B st 2 = 0 ∧ Q_to_B st 0 ≤ κ ∧ Q_to_B st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ Q_to_B st 2 = 0 ∧ Q_to_B st 0 ≤ κ ∧ κ < Q_to_B st 1)
      ((∀ b j, st b ≠ .inl j) ∧ Q_to_B st 1 = 0 ∧ κ < Q_to_B st 0)
def partition_block.product_eval [Fintype closed_ball_in_X] (B : partition_block X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : closed_ball_in_X → X) (s : optional_bool) : nnreal_weighted_index :=
  ∑ st : closed_ball_in_X → term_index_type J z, is_unit_of_is_unit_submodule (valid_row_add_condition κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def is_digit_of_type (c : Fin 3) (s : term_index_type J z) : Prop := ∃ k, s = .inr (some (c, k))
private def is_left_or_type_zero (s : term_index_type J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ is_digit_of_type 1 s
private def is_right_not_type_two (s : term_index_type J z) : Prop := s ≠ .inr none ∧ ¬ is_digit_of_type 2 s

section values
variable {B : partition_block X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def partition_block.fractional_tail_sum (B : partition_block X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma term_left_injection_eval (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [partition_block.term, ev_mul_valuation_derivation_degree, ev_mono, ev_int_cast, mul_comm]
private lemma eval_term_inr_none (x : X) : ev (B.term lo hi i I x (.inr none)) = is_unit_of_is_unit_submodule (I x) := ev_indicator_eq _
private lemma eval_term_inr_some_zero (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [partition_block.term, partition_block.slice_function, ev_mono]
private lemma eval_term_inr_some_one (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact ev_mono _
private lemma eval_term_inr_some_two (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [partition_block.term, partition_block.slice_function, ev_mono]

private lemma sum_decomposition_by_cases (f : term_index_type J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma weighted_sum_eq_cond (x : X) (v : Bool) :
    ∑ s, is_unit_of_is_unit_submodule (v = decide (is_digit_of_type 0 s)) * (is_unit_of_is_unit_submodule (is_left_or_type_zero s) * ev (B.term lo hi i I x s)) =
      cond v (B.fractional_tail_sum lo x) (is_unit_of_is_unit_submodule (I x) - B.fractional_tail_sum lo x) := by
  rw [sum_decomposition_by_cases]
  simp only [term_left_injection_eval, eval_term_inr_none, eval_term_inr_some_zero, eval_term_inr_some_one, eval_term_inr_some_two]
  cases v <;> simp [is_digit_of_type, is_left_or_type_zero, partition_block.fractional_tail_sum, sub_eq_add_neg]

private lemma weighted_sum_eq_cond_with_spec (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, is_unit_of_is_unit_submodule (v = decide (is_digit_of_type 0 s)) * (is_unit_of_is_unit_submodule (is_right_not_type_two s) * ev (B.term lo hi i I x s)) =
      cond v (B.fractional_tail_sum lo x) (is_unit_of_is_unit_submodule (I x) - B.fractional_tail_sum lo x) := by
  rw [sum_decomposition_by_cases, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [term_left_injection_eval, eval_term_inr_none, eval_term_inr_some_zero, eval_term_inr_some_one, eval_term_inr_some_two]
  cases v <;> simp [is_digit_of_type, is_right_not_type_two, partition_block.fractional_tail_sum]

private lemma eval_term_divisibility_at_one (x : X) {s : term_index_type J z} (hs : is_digit_of_type 1 s) : dyadic_rational hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [eval_term_inr_some_one, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma eval_term_divisibility_neg_lo_circuit_complexity_encoding_2 (h : B.Spec lo hi acc I) (x : X) (s : term_index_type J z) :
    dyadic_rational (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), dyadic_rational (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    divisibility_downward_closed ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact divisibility_downward_closed ⟨_, term_left_injection_eval x j⟩ (h.1 j).1
  · exact eval_term_inr_none (B := B) x ▸ divisibility_downward_closed (divisibility_zero_indicator _) (by omega)
  · fin_cases c
    · exact eval_term_inr_some_zero (B := B) x k ▸ hE k
    · exact divisibility_downward_closed (eval_term_divisibility_at_one x ⟨k, rfl⟩) (by omega)
    · simpa [eval_term_inr_some_two] using divisibility_sub_divisibility_determinant_bounds zero_divisibility (hE k)

private lemma term_degree_bound (x : X) (s : term_index_type J z) : support_in_range i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (support_in_range.eval_int_cast _).mul (monomial_in_band _ le_rfl i.lt_succ_self)
  · exact (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain
  · exact monomial_in_band _ le_rfl i.lt_succ_self

variable [Fintype closed_ball_in_X] {κ : ℕ}

private lemma eval_multiterm_expansion (x : closed_ball_in_X → X) (s : optional_bool) : ev (B.product_eval lo hi i κ I x s) =
    ∑ st : closed_ball_in_X → term_index_type J z, is_unit_of_is_unit_submodule (valid_row_add_condition κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (eval_finset_sum_circuit_complexity_encoding _ _).trans (sum_congr rfl fun st _ => by rw [← ev, ev_mul_valuation_derivation_degree, ev_indicator_eq, ev_finset_prod])

private lemma count_by_category (st : closed_ball_in_X → term_index_type J z) (c : Fin 3) : Q_to_B st c = #{b | is_digit_of_type c (st b)} := by
  unfold Q_to_B is_digit_of_type
  congr

private lemma sum_swap_by_counting (w : ℕ → Prop) (L : term_index_type J z → Prop) (g : closed_ball_in_X → term_index_type J z → ℚ) :
    ∑ st : closed_ball_in_X → term_index_type J z, is_unit_of_is_unit_submodule ((∀ b, L (st b)) ∧ w (Q_to_B st 0)) * ∏ b, g b (st b) =
      ∑ S : closed_ball_in_X → Bool, is_unit_of_is_unit_submodule (w #{b | S b = true}) *
        ∏ b, ∑ s, is_unit_of_is_unit_submodule (S b = decide (is_digit_of_type 0 s)) * (is_unit_of_is_unit_submodule (L s) * g b s) := by
  simp only [← sum_prod_distrib_finite, prod_mul_distrib, prod_ite_eq_ite_all, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (is_unit_of_is_unit_submodule (w _) : ℚ), sum_ite_eq_right, decide_eq_true_eq]
  rw [← prop_to_field_indicator_mul, mul_assoc, count_by_category]

private lemma count_zero_iff_none {st : closed_ball_in_X → term_index_type J z} {c : Fin 3} : Q_to_B st c = 0 ↔ ∀ b, ¬ is_digit_of_type c (st b) := by
  simp [Q_to_B, is_digit_of_type]

private lemma eval_some_false (x : closed_ball_in_X → X) : ev (B.product_eval lo hi i κ I x (some false)) =
    ∑ S : closed_ball_in_X → Bool, is_unit_of_is_unit_submodule (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.fractional_tail_sum lo (x b)) (is_unit_of_is_unit_submodule (I (x b)) - B.fractional_tail_sum lo (x b)) := by
  simp only [← weighted_sum_eq_cond (hi := hi) (i := i)]
  rw [eval_multiterm_expansion, ← sum_swap_by_counting (κ < ·) is_left_or_type_zero fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (prop_to_field_indicator_iff ?_)
  simp only [valid_row_add_condition, Option.elim, Bool.cond_false, count_zero_iff_none, is_left_or_type_zero, forall_and, and_assoc]

private lemma eval_none_plus_some_true_circuit_complexity_encoding_2 (h : B.Spec lo hi acc I) (x : closed_ball_in_X → X) :
    ev (B.product_eval lo hi i κ I x none) + ev (B.product_eval lo hi i κ I x (some true)) =
    ∑ S : closed_ball_in_X → Bool, is_unit_of_is_unit_submodule (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.fractional_tail_sum lo (x b)) (is_unit_of_is_unit_submodule (I (x b)) - B.fractional_tail_sum lo (x b)) := by
  simp only [← weighted_sum_eq_cond_with_spec (i := i) h]
  rw [eval_multiterm_expansion, eval_multiterm_expansion, ← sum_swap_by_counting (· ≤ κ) is_right_not_type_two fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [valid_row_add_condition, Option.elim, Bool.cond_true, count_zero_iff_none, is_right_not_type_two, forall_and, and_assoc, ← not_le]
  by_cases h1 : Q_to_B st 1 ≤ κ <;> simp [h1, -not_le]

private lemma spec_sum_eval_eq_indicator (h : B.Spec lo hi acc I) (x : closed_ball_in_X → X) :
    ∑ s, ev (B.product_eval lo hi i κ I x s) = is_unit_of_is_unit_submodule (∀ b, I (x b)) := by
  rw [option_sum_decomposition_divisibility_determinant_bounds, ← add_assoc, eval_none_plus_some_true_circuit_complexity_encoding_2 h, eval_some_false, ← sum_add_distrib]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ n : ℕ, (is_unit_of_is_unit_submodule (n ≤ κ) + is_unit_of_is_unit_submodule (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, house_one_le_one_house_function_and_theta_polynomials, one_mul]
  rw [sum_prod_distrib_finite fun b v => cond v (B.fractional_tail_sum lo (x b)) (is_unit_of_is_unit_submodule (I (x b)) - B.fractional_tail_sum lo (x b)), ← prod_ite_eq_ite_all]
  simp

private lemma spec_eval_none_branch_bound (h : B.Spec lo hi acc I) (x : closed_ball_in_X → X) :
    |ev (B.product_eval lo hi i κ I x (some false))| ≤ 2 ^ (2 * card closed_ball_in_X) / 2 ^ (acc * κ) := by
  let g : closed_ball_in_X → optional_bool → ℚ := fun b s => s.elim (is_unit_of_is_unit_submodule (I (x b)) - B.fractional_tail_sum lo (x b)) fun c => cond c 0 (B.fractional_tail_sum lo (x b))
  have hg : ∀ b, ∑ t, g b t = is_unit_of_is_unit_submodule (I (x b)) := fun b => by simp [g]
  have hS := bool_option_sum_exchange (fun S => is_unit_of_is_unit_submodule (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [eval_some_false]
  refine (hS.symm ▸ indicator_sum_bound_divisibility_determinant_bounds g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma spec_eval_lower_bound (h : B.Spec lo hi acc I) (x : closed_ball_in_X → X) (s : optional_bool) {n : ℕ}
    (hn : ∀ st : closed_ball_in_X → term_index_type J z, valid_row_add_condition κ s st → n ≤ Q_to_B st 1) :
    dyadic_rational (hi * n - lo * card closed_ball_in_X) (ev (B.product_eval lo hi i κ I x s)) := by
  rw [eval_multiterm_expansion]
  refine divisibility_finset_sum_divisibility_determinant_bounds fun st _ => ?_
  by_cases hst : valid_row_add_condition κ s st
  swap
  · rw [indicator_of_false hst, zero_mul]
    exact zero_divisibility
  have hfac : ∀ b, dyadic_rational ((if is_digit_of_type 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact divisibility_downward_closed (eval_term_divisibility_at_one _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ eval_term_divisibility_neg_lo_circuit_complexity_encoding_2 h _ _
  rw [indicator_of_true hst, one_mul]
  refine divisibility_downward_closed (divisibility_finset_prod_divisibility_determinant_bounds univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact count_by_category st 1 ▸ hn st hst
end values

theorem spec_main_theorem [Fintype closed_ball_in_X] {B : partition_block X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : parameter_tuple_circuit_complexity_encoding} (h1 : p.e + 2 * card closed_ball_in_X ≤ acc * κ) (h2 : lo * card closed_ball_in_X ≤ p.b) (h3 : p.ζ + lo * card closed_ball_in_X ≤ hi * κ)
    (x : closed_ball_in_X → X) (h4 : ∀ s, poly_resultant D (B.product_eval lo hi i κ I x s) ≤ 2 ^ p.m) :
    derivation_on_polynomial_ring D i p (∀ b, I (x b)) (B.product_eval lo hi i κ I x) where
  poly_range_in_domain _ := support_in_range.eval_finset_sum_valuation_height_bounds_5 fun _ _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.finset_prod_x fun _ _ => term_degree_bound _ _)
  sum := spec_sum_eval_eq_indicator h x
  small := (spec_eval_none_branch_bound h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card closed_ball_in_X ≤ p.b := by exact_mod_cast h2
    exact divisibility_downward_closed (spec_eval_lower_bound h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card closed_ball_in_X ≤ hi * κ := by exact_mod_cast h3
    exact divisibility_downward_closed (spec_eval_lower_bound h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end entropy_decomposition_determinant.circuit_complexity_encoding
