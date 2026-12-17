module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo h_destructured v_family : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_destructured v)] [∀ v, Fintype (v_family v)]

def has_bounded_moments (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : is_integer_matrix_integer_matrix_properties v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def product_split_function (S : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (T : (∀ v, h_destructured v × v_family v) → ℚ)
    (x : ∀ v, (is_integer_matrix_integer_matrix_properties v × h_destructured v) × (Wo v × v_family v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def n_fold_product_function (n : ℕ) (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (x : ∀ v, (Fin n → is_integer_matrix_integer_matrix_properties v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace truncated_pattern_sum_bounds
set_option linter.unusedSectionVars false

private theorem function_update_commutes_with_map {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) := by
  exact funext fun w => Function.apply_update g x v a w

theorem additivity_of_measure_property {S : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {T : (∀ v, h_destructured v × v_family v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : has_bounded_moments S ord h) (hT : has_bounded_moments T ord h') : has_bounded_moments (product_split_function S T) ord (h + h') := by
  obtain ⟨p, hp0, hpd, hps, hpT⟩ := hS
  obtain ⟨q, zero_character_bounded_denominator, h_fourth_component, hqs, h_q_exists_4⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (hp0 _ _) (zero_character_bounded_denominator _ _), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ (· * ·) (hpd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl)
      (h_fourth_component v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl)
  · refine le_of_eq_of_le ?_ (mul_le_one₀ (hps v fun w => ((x w).1.1, (x w).2.1))
      (sum_nonneg fun _ _ => zero_character_bounded_denominator _ _) (hqs v fun w => ((x w).1.2, (x w).2.2)))
    rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg₂ (· * ·)
      (congrArg (p v) (function_update_commutes_with_map (fun _ y => (y.1.1, y.2.1)) x v _))
      (congrArg (q v) (function_update_commutes_with_map (fun _ y => (y.1.2, y.2.2)) x v _))
  · simp only [product_split_function, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hpT _) (h_q_exists_4 _) (abs_nonneg _) ((abs_nonneg _).trans (hpT _))

theorem scalar_multiple_height {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : has_bounded_moments T ord h)
    (n : ℕ) :
    has_bounded_moments (n_fold_product_function n T) ord (n * h) := by
  obtain ⟨p, hp0, hpd, hps, hpT⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i),
    fun v x => prod_nonneg fun i _ => hp0 _ _, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => hpd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl
  · refine le_of_eq_of_le ?_ (prod_le_one₀ (s := univ) (fun i _ => sum_nonneg fun _ _ => hp0 _ _)
      fun i _ => hps v fun w => ((x w).1 i, (x w).2 i))
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun a _ => prod_congr rfl fun i _ => congrArg (p v)
      (function_update_commutes_with_map (fun _ y => (y.1 i, y.2 i)) x v _)
  · simp only [n_fold_product_function, Rat.cast_prod, abs_prod, Real.exp_nat_mul]
    rw [prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hpT _

section row_at_label
variable (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def lift_sum_formula (k : ℕ) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) : ℝ :=
  ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem weighted_sum_nonnegativity (k : ℕ) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) : 0 ≤ lift_sum_formula T ord k x := by
  exact sum_nonneg fun _ _ => abs_nonneg _

private theorem partial_sum_indep_of_agreement {k k' : ℕ} {x y : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : lift_sum_formula T ord k x = lift_sum_formula T ord k' y := by
  unfold lift_sum_formula; congr 1; ext x'
  simp only [mem_filter, mem_univ, true_and, ← hk]
  exact forall_congr' fun u => imp_congr_right fun hu => by rw [h u hu]

private theorem partial_sum_monotone_decreasing (k : ℕ) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) :
    lift_sum_formula T ord (k + 1) x ≤ lift_sum_formula T ord k x := by
  unfold lift_sum_formula
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (by omega)

private theorem log_weighted_polynomial_bound (v : V) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) :
    ∑ a : is_integer_matrix_integer_matrix_properties v, lift_sum_formula T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤
      lift_sum_formula T ord (ord v) x := by
  classical
  unfold lift_sum_formula
  conv_rhs => rw [← sum_fiberwise _ fun x' : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_)
    fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (by omega)]⟩
  rw [hx' u (by omega), Function.update_of_ne (by rintro rfl; omega)]

private theorem abs_T_bounded_by_partial_sum (k : ℕ) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) : |(T x : ℝ)| ≤ lift_sum_formula T ord k x := by
  exact single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem predicate_from_pointwise_bound (add_order_eq_n_2 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (is_integer_matrix_integer_matrix_properties t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : has_bounded_moments T ord h := by
  have h_ord_unique : ∀ u, ord u < ord t + 1 → u = t := fun u hu => by
    by_contra kernel_nonzero; have := ht u kernel_nonzero; omega
  refine ⟨fun v x => if v = t then 1 else lift_sum_formula T ord (ord v + 1) x / lift_sum_formula T ord (ord v) x,
    fun v x => ?_, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    exacts [zero_le_one, div_nonneg (weighted_sum_nonnegativity T ord _ x) (weighted_sum_nonnegativity T ord _ x)]
  · dsimp only
    split_ifs with boolean_component_weight
    · rfl
    rw [partial_sum_indep_of_agreement T ord (fun _ => Iff.rfl) fun u hu => ?_, partial_sum_indep_of_agreement T ord (fun _ => Iff.rfl) h2]
    rcases eq_or_ne u v with rfl | huv
    exacts [Prod.ext h1 (@Subsingleton.elim _ (hW u boolean_component_weight) _ _),
      h2 u (by have := add_order_eq_n_2.ne huv; omega)]
  · by_cases boolean_component_weight : v = t
    · subst boolean_component_weight
      simpa using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have hd (a : is_integer_matrix_integer_matrix_properties v) : lift_sum_formula T ord (ord v) (Function.update x v (a, (x v).2)) =
        lift_sum_formula T ord (ord v) x := partial_sum_indep_of_agreement T ord (fun _ => Iff.rfl) fun u hu =>
      Function.update_of_ne (by rintro rfl; omega) _ _
    simp only [if_neg boolean_component_weight, hd, ← sum_div]
    exact div_le_one_of_le₀ (log_weighted_polynomial_bound T ord v x) (weighted_sum_nonnegativity T ord _ x)
  · have key : ∀ k, ord t + 1 ≤ k → lift_sum_formula T ord k x ≤ Real.exp h *
        ∏ v with ord v < k,
          if v = t then 1 else lift_sum_formula T ord (ord v + 1) x / lift_sum_formula T ord (ord v) x := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [eq_singleton_iff_unique_mem.2 ⟨by simp, fun u hu => h_ord_unique u (mem_filter.1 hu).2⟩,
          prod_singleton, if_pos rfl, mul_one]
        refine le_trans (le_of_eq ?_) (hh (x t))
        unfold lift_sum_formula; congr 1; ext x'
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun g => g t (by omega), fun g u hu => by obtain rfl := h_ord_unique u hu; exact g⟩
      | succ k hk ih =>
        by_cases boolean_component_weight : ∃ v, ord v = k
        · obtain ⟨v, rfl⟩ := boolean_component_weight
          have hvt : v ≠ t := by rintro rfl; omega
          have hf : univ.filter (ord · < ord v + 1) = insert v (univ.filter (ord · < ord v)) := by
            ext u
            simp only [mem_filter, mem_univ, true_and, mem_insert, Nat.lt_succ_iff_lt_or_eq,
              add_order_eq_n_2.eq_iff]
            exact or_comm
          rw [hf, prod_insert (by simp), if_neg hvt, mul_left_comm]
          exact le_of_eq_of_le (div_mul_cancel_of_imp fun h0 => le_antisymm
            (h0 ▸ partial_sum_monotone_decreasing T ord _ x) (weighted_sum_nonnegativity T ord _ x)).symm
            (mul_le_mul_of_nonneg_left ih
              (div_nonneg (weighted_sum_nonnegativity T ord _ x) (weighted_sum_nonnegativity T ord _ x)))
        · push_neg at boolean_component_weight
          have hk' : ∀ u, ord u < k + 1 ↔ ord u < k :=
            fun u => by have := boolean_component_weight u; omega
          rw [partial_sum_indep_of_agreement T ord hk' fun _ _ => rfl, filter_congr fun u _ => hk' u]
          exact ih
    have hK := key (univ.sup ord + 1) (by have := le_sup (f := ord) (mem_univ t); omega)
    rw [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (le_sup (mem_univ v))] at hK
    exact (abs_T_bounded_by_partial_sum T ord _ x).trans hK

end row_at_label
end truncated_pattern_sum_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
