module

public import Proofs.embedding_height_bounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
open probabilistic_independence_bounds Finset

variable {n : ℕ}

theorem lp_to_step_additive (a b : Fin n → ℝ≥0) (m : ℕ) : tag_of (fun j => a j + b j) m = tag_of a m + tag_of b m := by
  unfold tag_of; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem tail_sum_scalar_mul (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : tag_of (fun j => t * a j) m = t * tag_of a m := by
  unfold tag_of; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem tail_sum_finset_sum {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    tag_of (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, tag_of (a i) m := by
  unfold tag_of; rw [sum_comm (s := S)]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem tail_sum_succ (a : Fin n → ℝ≥0) (j : Fin n) : tag_of a j = a j + tag_of a (j + 1) := by
  have split : ∀ i : Fin n, (if (j : ℕ) ≤ i then a i else 0) =
      (if i = j then a i else 0) + if (j : ℕ) + 1 ≤ i then a i else 0 := by
    intro i; by_cases hij : i = j
    · subst hij; simp
    · have boolean_component_weight : (j : ℕ) + 1 ≤ i ↔ (j : ℕ) ≤ i := by have := Fin.val_ne_of_ne hij; omega
      simp [hij, boolean_component_weight]
  unfold tag_of; rw [sum_congr rfl fun i _ => split i, sum_add_distrib]; simp

theorem tail_sum_beyond_range (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : tag_of a m = 0 := by
  unfold tag_of; exact sum_eq_zero fun j _ => by have := j.2; simp only [ite_eq_right_iff]; intro; omega

def distribution_concentration_property (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem indicator_weighted_sum_eq_f {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (distribution_concentration_property n m j : ℝ) * f (j + 1) = f m := by
  cases m with
  | zero => simp [distribution_concentration_property, h0]
  | succ k =>
    rw [sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [distribution_concentration_property]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [distribution_concentration_property, this]

theorem tail_sum_indicator {m : ℕ} (hm : m ≤ n) (i : ℕ) : tag_of (distribution_concentration_property n m) i = if i < m then 1 else 0 := by
  cases m with
  | zero => simp [tag_of, distribution_concentration_property]
  | succ k =>
    rw [tag_of, sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [distribution_concentration_property]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [distribution_concentration_property, this]

theorem majorization_decomposition {a a' : Fin n → ℝ≥0} (h : interleave_condition a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * distribution_concentration_property n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * distribution_concentration_property n j i := by
  have hi : ∀ i : Fin n, ∑ j : Fin n, (tag_of a j - tag_of a' j) * distribution_concentration_property n (j + 1) i = tag_of a i - tag_of a' i := by
    intro i; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [distribution_concentration_property]
    · intro j _ hj; have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm); simp [distribution_concentration_property, this]
  have hi' : ∀ i : Fin n, ∑ j : Fin n, (tag_of a j - tag_of a' j) * distribution_concentration_property n j i = tag_of a (i + 1) - tag_of a' (i + 1) := by
    intro i; by_cases hn : (i : ℕ) + 1 < n
    · rw [sum_eq_single_of_mem (⟨i + 1, hn⟩ : Fin n) (mem_univ _)]
      · simp [distribution_concentration_property]
      · intro j _ hj; have : (i : ℕ) + 1 ≠ j := fun e => hj (Fin.ext e.symm); simp [distribution_concentration_property, this]
    · rw [tail_sum_beyond_range a (by omega), tail_sum_beyond_range a' (by omega), tsub_self]
      exact sum_eq_zero fun j _ => by have := j.2; simp [distribution_concentration_property, show (i : ℕ) + 1 ≠ j by omega]
  refine ⟨fun j => tag_of a' j - tag_of a (j + 1), fun j => tag_of a j - tag_of a' j,
    fun j => tsub_le_iff_left.2 (h j).2.1, fun i => ?_, fun i => ?_⟩
  · rw [hi, add_comm (tag_of a' (i : ℕ) - tag_of a ((i : ℕ) + 1)), tsub_add_tsub_cancel (h i).1 (h i).2.2, tail_sum_succ a i, add_tsub_cancel_right]
  · rw [hi', tsub_add_tsub_cancel (h i).2.2 (h (i + 1)).1, tail_sum_succ a' i, add_tsub_cancel_right]

theorem potential_shift_difference {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * distribution_concentration_property n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * distribution_concentration_property n j i) (κ : ℝ) : lift_sum_formula n κ a - lift_sum_formula n κ a' = (∑ j, c j : ℝ) * κ := by
  have row : ∀ j : Fin n, ∑ i : Fin n, ((distribution_concentration_property n (j + 1) i : ℝ) - distribution_concentration_property n j i) * ((i : ℕ) + 1) = 1 := fun j => by
    have up := indicator_weighted_sum_eq_f (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
    have down := indicator_weighted_sum_eq_f (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
    push_cast at up down; simp only [sub_mul, sum_sub_distrib, up, down]; ring
  have diff : ∀ i, (a i : ℝ) - a' i = ∑ j, (c j : ℝ) * ((distribution_concentration_property n (j + 1) i : ℝ) - distribution_concentration_property n j i) := fun i => by
    rw [h i, h' i]; push_cast; simp only [mul_sub, sum_sub_distrib]; ring
  calc lift_sum_formula n κ a - lift_sum_formula n κ a' = ∑ i : Fin n, ((a i : ℝ) - a' i) * ((i : ℕ) + 1) * κ := by
        rw [lift_sum_formula, lift_sum_formula, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ j, (c j : ℝ) * (∑ i : Fin n, ((distribution_concentration_property n (j + 1) i : ℝ) - distribution_concentration_property n j i) * ((i : ℕ) + 1)) * κ := by
        simp only [diff, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = (∑ j, c j : ℝ) * κ := by simp only [row, mul_one, ← sum_mul]

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then distribution_concentration_property n m q.2.2 else 0
def jac_times_prod (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem frobenius_swap_01_10 (l : Λ) (j : Fin n) : (fun q => jac_times_prod α γ l j (Equiv.swap α γ q.1, q.2)) = jac_times_prod γ α l j := by
  funext ⟨δ, q⟩
  simp only [jac_times_prod, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem alpha_component_row_ops_weighted_comb (kernel_nonzero : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    jac_times_prod α γ l j (α, l', i) = if l' = l then distribution_concentration_property n (j + 1) i else 0 := by
  simp [jac_times_prod, gen, kernel_nonzero]

theorem gamma_component (kernel_nonzero : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    jac_times_prod α γ l j (γ, l', i) = if l' = l then distribution_concentration_property n j i else 0 := by
  simp [jac_times_prod, gen, kernel_nonzero.symm]

theorem swap_pair_eval_other_zero {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : jac_times_prod α γ l j (δ, l', i) = 0 := by
  simp [jac_times_prod, gen, h, h']

def val_power_bound (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (tag_of (fun j => w (α, l, j)) m : ℝ) - tag_of (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem pair_function_add_invariant (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    val_power_bound α γ (w + w') l m = val_power_bound α γ w l m + val_power_bound α γ w' l m := by
  unfold val_power_bound; simp only [Pi.add_apply, lp_to_step_additive, NNReal.coe_add]; ring

omit [DecidableEq σ] in
theorem homogeneous_row_ops_weighted_comb_3 (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    val_power_bound α γ (t • w) l m = t * val_power_bound α γ w l m := by
  unfold val_power_bound; simp only [Pi.smul_apply, smul_eq_mul, tail_sum_scalar_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem finset_sum_row_ops_weighted_comb {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    val_power_bound α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, val_power_bound α γ (w i) l m := by
  unfold val_power_bound; simp only [Finset.sum_apply, tail_sum_finset_sum, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem difference_operator_nonneg_iff {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ val_power_bound α γ w l m ↔ tag_of (fun j => w (γ, l, j)) m ≤ tag_of (fun j => w (α, l, j)) m := by
  rw [val_power_bound, sub_nonneg, NNReal.coe_le_coe]

theorem evaluation_row_ops_weighted_comb (kernel_nonzero : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    val_power_bound α γ (jac_times_prod α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  by_cases hl : l' = l
  · subst hl; simp only [val_power_bound, alpha_component_row_ops_weighted_comb kernel_nonzero, gamma_component kernel_nonzero, ite_true, true_and]
    rw [tail_sum_indicator (m := j + 1) j.2, tail_sum_indicator j.2.le]; rcases lt_trichotomy m j with h | h | h
    · simp [h, show m < (j : ℕ) + 1 by omega, show m ≠ (j : ℕ) by omega]
    · simp [h]
    · simp [show ¬ m < (j : ℕ) + 1 by omega, show ¬ m < (j : ℕ) by omega, show m ≠ (j : ℕ) by omega]
  · simp [val_power_bound, alpha_component_row_ops_weighted_comb kernel_nonzero, gamma_component kernel_nonzero, hl, tag_of]

variable [Fintype σ] {η : ℝ}

def four_point_cayley_matrix (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * log_ratio_expr η

omit [DecidableEq σ] in
theorem additive_row_ops_weighted_comb_5 (w w' u : σ × Λ × Fin n → ℝ≥0) : four_point_cayley_matrix η (w + w') u = four_point_cayley_matrix η w u + four_point_cayley_matrix η w' u := by
  unfold four_point_cayley_matrix; simp only [Pi.add_apply, NNReal.coe_add, add_mul, sum_add_distrib]

omit [DecidableEq σ] in
theorem bilinear_form_smul_left_row_ops_weighted_comb (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : four_point_cayley_matrix η (t • w) u = t * four_point_cayley_matrix η w u := by
  unfold four_point_cayley_matrix; simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem bilinear_form_symm_row_ops_weighted_comb (w u : σ × Λ × Fin n → ℝ≥0) : four_point_cayley_matrix η w u = four_point_cayley_matrix η u w := by
  unfold four_point_cayley_matrix; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_; rw [min_comm]; ring

omit [DecidableEq σ] in
theorem bilinear_form_sum_additivity {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    four_point_cayley_matrix η (∑ i ∈ S, w i) u = ∑ i ∈ S, four_point_cayley_matrix η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [four_point_cayley_matrix]
  | cons i S hi ih => rw [sum_cons, sum_cons, additive_row_ops_weighted_comb_5, ih]

theorem bilinear_form_gen_expansion_row_ops_weighted_comb_3 (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    four_point_cayley_matrix η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * log_ratio_expr η := by
  unfold four_point_cayley_matrix; rw [Fintype.sum_eq_single δ fun β hβ => by simp [gen, hβ],
    Fintype.sum_eq_single l fun l' hl => by simp [gen, hl], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← indicator_weighted_sum_eq_f hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * log_ratio_expr η) (by simp)]
  refine sum_congr rfl fun i _ => ?_; simp only [gen, and_self, ite_true, Nat.succ_min_succ]; push_cast; ring

theorem bilinear_form_swap_decomposition (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    four_point_cayley_matrix η (jac_times_prod γ α l j) u = four_point_cayley_matrix η (jac_times_prod α γ l j) u - val_power_bound α γ u l j * log_ratio_expr η := by
  have step : ∀ δ, four_point_cayley_matrix η (gen δ l (j + 1)) u = four_point_cayley_matrix η (gen δ l j) u + tag_of (fun i => u (δ, l, i)) j * log_ratio_expr η := by
    intro δ; rw [bilinear_form_gen_expansion_row_ops_weighted_comb_3 δ l (m := j + 1) j.2, bilinear_form_gen_expansion_row_ops_weighted_comb_3 δ l j.2.le, tag_of, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; by_cases h : (j : ℕ) ≤ i
    · simp only [h, ↓reduceIte]; rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast; ring
    · simp only [h, ↓reduceIte]; rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [jac_times_prod, jac_times_prod, additive_row_ops_weighted_comb_5, additive_row_ops_weighted_comb_5, step, step, val_power_bound]; ring

theorem bilinear_form_self_swap (kernel_nonzero : α ≠ γ) (l : Λ) (j : Fin n) :
    four_point_cayley_matrix η (jac_times_prod α γ l j) (jac_times_prod α γ l j) = (2 * j + 1) * log_ratio_expr η := by
  have up := indicator_weighted_sum_eq_f (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * log_ratio_expr η) (by simp)
  have down := indicator_weighted_sum_eq_f (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * log_ratio_expr η) (by simp)
  nth_rw 1 [jac_times_prod]; rw [additive_row_ops_weighted_comb_5, bilinear_form_gen_expansion_row_ops_weighted_comb_3 α l (m := j + 1) j.2, bilinear_form_gen_expansion_row_ops_weighted_comb_3 γ l j.2.le]
  simp only [alpha_component_row_ops_weighted_comb kernel_nonzero, gamma_component kernel_nonzero, ite_true, mul_assoc, up, down, min_self]; push_cast; ring

omit [DecidableEq σ] in
theorem seven_arg_bound_le_E2 (h0 : 0 ≤ log_ratio_expr η) (h1 : log_ratio_expr η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    four_point_cayley_matrix η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have implies_cohomological_bound_hypotheses_3 : ∑ q, (w q : ℝ) = ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) := by simp only [Fintype.sum_prod_type]
  have part : ∀ α (l : Λ), ∑ j : Fin n, (w (α, l, j) : ℝ) ≤ ∑ q, (w q : ℝ) := fun α l => by
    rw [implies_cohomological_bound_hypotheses_3]; refine le_trans ?_ (single_le_sum (f := fun β => ∑ l' : Λ, ∑ j : Fin n, (w (β, l', j) : ℝ))
      (fun _ _ => by positivity) (mem_univ α))
    exact single_le_sum (f := fun l' : Λ => ∑ j : Fin n, (w (α, l', j) : ℝ)) (fun _ _ => by positivity) (mem_univ l)
  have term : ∀ α l (j j' : Fin n), (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * log_ratio_expr η ≤
      w (α, l, j) * (n * w (α, l, j')) := fun α l j j' => by
    have exists_orthogonal_nilpotent_element : ((min (j : ℕ) j' : ℕ) : ℝ) + 1 ≤ n := by
      have : min (j : ℕ) j' + 1 ≤ n := by have := j.2; omega
      exact_mod_cast this
    calc (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * log_ratio_expr η ≤ (w (α, l, j) * w (α, l, j') : ℝ) * n * 1 := by
          gcongr
      _ = _ := by ring
  calc four_point_cayley_matrix η w w ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * ∑ j' : Fin n, (w (α, l, j') : ℝ)) := by
        unfold four_point_cayley_matrix; refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        rw [mul_sum, mul_sum]; exact sum_le_sum fun j' _ => term α l j j'
    _ ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * (n * ∑ q, (w q : ℝ))) := by
        refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt j.2
        have hS : (0 : ℝ) ≤ ∑ q, (w q : ℝ) := by positivity
        gcongr; exact (part α l).trans (le_mul_of_one_le_left hS hn)
    _ = (n * ∑ q, (w q : ℝ)) ^ 2 := by
        simp only [← sum_mul, ← implies_cohomological_bound_hypotheses_3]; ring

theorem swap_vector_sum_bound (l : Λ) (j : Fin n) : ∑ q, (jac_times_prod α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) (m : ℕ), m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm; have key := indicator_weighted_sum_eq_f hm (fun k => if k = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, ite_false, mul_one] at key
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun β h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun l' h => by simp [gen, h]]
    simp only [gen, and_self, ite_true]; rw [key]; split_ifs <;> norm_num
  simp only [jac_times_prod, Pi.add_apply, NNReal.coe_add, sum_add_distrib]; linarith [one α (j + 1) j.2, one γ j j.2.le]

omit [Fintype σ] in
theorem decomposition_with_swap_vectors (kernel_nonzero : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, lift_sum_formula n κ (fun j => a (α, j)) - lift_sum_formula n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), lift_to_QD η Λ a =
      lift_to_QD η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • jac_times_prod α γ x.1 x.2 := by
  obtain ⟨b, c, hc, hb, hb'⟩ := majorization_decomposition ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, fun j => by simp, potential_shift_difference hb hb',
    fun η Λ => ?_⟩
  have weight_formula_mid_range : ∀ (l : Λ) (d : Fin n → ℝ≥0), ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun l d => by
    rw [Fintype.sum_eq_single l fun l' h => by simp [Ne.symm h], sum_mul]
    exact sum_congr rfl fun j _ => by simp only [ite_true]; ring
  funext ⟨δ, l, i⟩
  simp only [lift_to_QD, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hα : δ = α
  · subst hα
    simp only [alpha_component_row_ops_weighted_comb kernel_nonzero, weight_formula_mid_range, true_or, ite_true, hb, add_mul]
  by_cases hγ : δ = γ
  · subst hγ
    simp only [gamma_component kernel_nonzero, weight_formula_mid_range, or_true, ite_true, hb', add_mul]
  simp [swap_pair_eval_other_zero hα hγ, hα, hγ]

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
