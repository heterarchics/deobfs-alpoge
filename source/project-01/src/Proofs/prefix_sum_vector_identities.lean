module

public import Proofs.weighted_interval_bounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
open probabilistic_independence_bounds Finset

variable {n : ℕ}

theorem to_stepFunction_add (a b : Fin n → ℝ≥0) (m : ℕ) : tag_of (fun j => a j + b j) m = tag_of a m + tag_of b m := by
  simp only [tag_of, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem prefix_sum_scalar_mul (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : tag_of (fun j => t * a j) m = t * tag_of a m := by
  simp only [tag_of, mul_sum, mul_ite, mul_zero]

theorem char_fn_finite_sum {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    tag_of (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, tag_of (a i) m := by
  simp only [tag_of]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem tail_sum_recursion (a : Fin n → ℝ≥0) (j : Fin n) : tag_of a j = a j + tag_of a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, tag_of, tag_of, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem suffix_sum_out_of_range (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : tag_of a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

def zmod_digit_extraction (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem indicator_vector_picks_element {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (zmod_digit_extraction n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [zmod_digit_extraction, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [zmod_digit_extraction]
    · intro j hj
      simp [zmod_digit_extraction, Fin.val_ne_of_ne hj]

theorem prefix_sum_of_indicator_shift {m : ℕ} (hm : m ≤ n) (i : ℕ) : tag_of (zmod_digit_extraction n m) i = if i < m then 1 else 0 := by
  have := indicator_vector_picks_element hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [tag_of, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

theorem field_extension_transfer_eval {a a' : Fin n → ℝ≥0} (h : interleave_condition a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * zmod_digit_extraction n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * zmod_digit_extraction n j i := by
  have hc : ∀ m, tag_of a m = tag_of a' m + (tag_of a m - tag_of a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, tag_of a' m = tag_of a (m + 1) + (tag_of a' m - tag_of a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => tag_of a' j - tag_of a (j + 1), fun j => tag_of a j - tag_of a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (tag_of a j - tag_of a' j) * zmod_digit_extraction n (j + 1) i = tag_of a i - tag_of a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [zmod_digit_extraction]
      · intro j hj
        simp [zmod_digit_extraction, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := tag_of a (i + 1)) ?_
    rw [← tail_sum_recursion, add_right_comm, add_comm _ (tag_of a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (tag_of a j - tag_of a' j) * zmod_digit_extraction n j i = tag_of a (i + 1) - tag_of a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [zmod_digit_extraction]
        · intro j hj
          simp [zmod_digit_extraction, Fin.val_ne_of_ne hj.symm]
      · rw [suffix_sum_out_of_range a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [zmod_digit_extraction, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := tag_of a' (i + 1)) ?_
    rw [← tail_sum_recursion, add_assoc, add_comm _ (tag_of a' (i + 1)), ← hc, add_comm, ← hb]

theorem schur_convex_function_difference_under_shift {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * zmod_digit_extraction n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * zmod_digit_extraction n j i) (κ : ℝ) : top_val n κ a - top_val n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (zmod_digit_extraction n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using indicator_vector_picks_element (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (zmod_digit_extraction n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using indicator_vector_picks_element (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [top_val, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then zmod_digit_extraction n m q.2.2 else 0
def frobenius_endomorphism_exists (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem swap_pair_symmetry (l : Λ) (j : Fin n) : (fun q => frobenius_endomorphism_exists α γ l j (Equiv.swap α γ q.1, q.2)) = frobenius_endomorphism_exists γ α l j := by
  funext q
  simp only [frobenius_endomorphism_exists, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem swap_pair_eval_at_alpha (kernel_nonzero : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    frobenius_endomorphism_exists α γ l j (α, l', i) = if l' = l then zmod_digit_extraction n (j + 1) i else 0 := by simp [frobenius_endomorphism_exists, gen, kernel_nonzero]

theorem swap_pair_eval_at_gamma (kernel_nonzero : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    frobenius_endomorphism_exists α γ l j (γ, l', i) = if l' = l then zmod_digit_extraction n j i else 0 := by simp [frobenius_endomorphism_exists, gen, kernel_nonzero.symm]

theorem swap_pair_eval_other_zero {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : frobenius_endomorphism_exists α γ l j (δ, l', i) = 0 := by
  simp [frobenius_endomorphism_exists, gen, h, h']

def distance_p1X_2L (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (tag_of (fun j => w (α, l, j)) m : ℝ) - tag_of (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem difference_operator_additive (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    distance_p1X_2L α γ (w + w') l m = distance_p1X_2L α γ w l m + distance_p1X_2L α γ w' l m := by
  simp only [distance_p1X_2L, Pi.add_apply, to_stepFunction_add, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem difference_operator_homogeneous (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    distance_p1X_2L α γ (t • w) l m = t * distance_p1X_2L α γ w l m := by
  simp only [distance_p1X_2L, Pi.smul_apply, smul_eq_mul, prefix_sum_scalar_mul, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem difference_operator_finite_sum {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    distance_p1X_2L α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, distance_p1X_2L α γ (w i) l m := by
  simp only [distance_p1X_2L, Finset.sum_apply, char_fn_finite_sum, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem difference_operator_nonneg_iff {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ distance_p1X_2L α γ w l m ↔ tag_of (fun j => w (γ, l, j)) m ≤ tag_of (fun j => w (α, l, j)) m := by
  rw [distance_p1X_2L, sub_nonneg, NNReal.coe_le_coe]

theorem difference_operator_on_swap_pair (kernel_nonzero : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    distance_p1X_2L α γ (frobenius_endomorphism_exists α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [distance_p1X_2L, swap_pair_eval_at_alpha kernel_nonzero, swap_pair_eval_at_gamma kernel_nonzero]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [prefix_sum_of_indicator_shift (m := j + 1) j.2, prefix_sum_of_indicator_shift j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, tag_of]

variable [Fintype σ] {η : ℝ}

def eval_2 (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * eval_option_pl_u η

omit [DecidableEq σ] in
theorem bilinear_form_additive_left (w w' u : σ × Λ × Fin n → ℝ≥0) : eval_2 η (w + w') u = eval_2 η w u + eval_2 η w' u := by
  simp only [eval_2, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem bilinear_form_homogeneous_left (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : eval_2 η (t • w) u = t * eval_2 η w u := by
  simp only [eval_2, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem bilinear_form_symmetric_row_ops_weighted_comb (w u : σ × Λ × Fin n → ℝ≥0) : eval_2 η w u = eval_2 η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem bilinear_form_sum_additivity {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    eval_2 η (∑ i ∈ S, w i) u = ∑ i ∈ S, eval_2 η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [eval_2]
  | cons i S hi ih => rw [sum_cons, sum_cons, bilinear_form_additive_left, ih]

theorem bilinear_form_gen_expansion_row_ops_weighted_comb_2 (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    eval_2 η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * eval_option_pl_u η := by
  rw [eval_2, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← indicator_vector_picks_element hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * eval_option_pl_u η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

theorem bilinear_form_swap_difference (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    eval_2 η (frobenius_endomorphism_exists γ α l j) u = eval_2 η (frobenius_endomorphism_exists α γ l j) u - distance_p1X_2L α γ u l j * eval_option_pl_u η := by
  have step : ∀ δ, eval_2 η (gen δ l (j + 1)) u = eval_2 η (gen δ l j) u + tag_of (fun i => u (δ, l, i)) j * eval_option_pl_u η := by
    intro δ
    rw [bilinear_form_gen_expansion_row_ops_weighted_comb_2 δ l (m := j + 1) j.2, bilinear_form_gen_expansion_row_ops_weighted_comb_2 δ l j.2.le, tag_of, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [frobenius_endomorphism_exists, frobenius_endomorphism_exists, bilinear_form_additive_left, bilinear_form_additive_left, step, step, distance_p1X_2L]
  ring

theorem bilinear_form_swap_self_value (kernel_nonzero : α ≠ γ) (l : Λ) (j : Fin n) :
    eval_2 η (frobenius_endomorphism_exists α γ l j) (frobenius_endomorphism_exists α γ l j) = (2 * j + 1) * eval_option_pl_u η := by
  have up := indicator_vector_picks_element (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * eval_option_pl_u η) (by simp)
  have down := indicator_vector_picks_element (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * eval_option_pl_u η) (by simp)
  nth_rw 1 [frobenius_endomorphism_exists]
  rw [bilinear_form_additive_left, bilinear_form_gen_expansion_row_ops_weighted_comb_2 α l (m := j + 1) j.2, bilinear_form_gen_expansion_row_ops_weighted_comb_2 γ l j.2.le]
  simp only [swap_pair_eval_at_alpha kernel_nonzero, swap_pair_eval_at_gamma kernel_nonzero, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

omit [DecidableEq σ] in
theorem seven_arg_bound_le_E2 (h0 : 0 ≤ eval_option_pl_u η) (h1 : eval_option_pl_u η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    eval_2 η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * eval_option_pl_u η ≤
      w (α, l, j) * (n ^ 2 * ∑ q, (w q : ℝ)) := by
    intro α l j
    have part : ∑ j', (w (α, l, j') : ℝ) ≤ ∑ q, (w q : ℝ) :=
      (sum_map univ ⟨fun j' => (α, l, j'), fun _ _ h => by simpa using h⟩ fun q => (w q : ℝ)).ge.trans
        (sum_le_univ_sum_of_nonneg fun q => (w q).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part (sq_nonneg (n : ℝ))) (w _).2)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have hm : ((min (j : ℕ) j' + 1 : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) :=
      Nat.cast_le.2 ((Nat.succ_le_of_lt ((min_le_left _ _).trans_lt j.2)).trans (Nat.le_self_pow two_ne_zero n))
    push_cast at hm ⊢
    have hw : (0 : ℝ) ≤ w (α, l, j) * w (α, l, j') := by positivity
    have := mul_le_mul hm h1 h0 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  refine (sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => row α l j).trans_eq ?_
  simp only [← sum_mul, ← Fintype.sum_prod_type' (fun l j => (w (_, l, j) : ℝ)),
    ← Fintype.sum_prod_type' (fun α q => (w (α, q) : ℝ))]
  ring

theorem swap_vector_total_mass_bound (l : Λ) (j : Fin n) : ∑ q, (frobenius_endomorphism_exists α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := indicator_vector_picks_element hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [frobenius_endomorphism_exists, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

omit [Fintype σ] in
theorem balanced_decomposition_existence (kernel_nonzero : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, top_val n κ (fun j => a (α, j)) - top_val n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), lift_to_QD η Λ a =
      lift_to_QD η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • frobenius_endomorphism_exists α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := field_extension_transfer_eval ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, schur_convex_function_difference_under_shift h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have quadratic_form_main_multivariable_approximation : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [lift_to_QD, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [swap_pair_eval_at_alpha kernel_nonzero, quadratic_form_main_multivariable_approximation, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [swap_pair_eval_at_gamma kernel_nonzero, quadratic_form_main_multivariable_approximation, or_true, ite_true, h', add_mul]
  · simp [swap_pair_eval_other_zero hα hγ, hα, hγ]

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
