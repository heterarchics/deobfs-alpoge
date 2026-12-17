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

private theorem update_commutes_with_map {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w

theorem bounded_moments_product {S : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {T : (∀ v, h_destructured v × v_family v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : has_bounded_moments S ord h) (hT : has_bounded_moments T ord h') : has_bounded_moments (product_split_function S T) ord (h + h') := by
  obtain ⟨p, p0, extend_function_sum_elim, psum, pS⟩ := hS
  obtain ⟨q, q0, h_exists_q, computable_list_sum_computable_function_closure_2, nonzero_label⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (extend_function_sum_elim v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (h_exists_q v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [update_commutes_with_map (X := fun w => (is_integer_matrix_integer_matrix_properties w × h_destructured w) × (Wo w × v_family w)) fun w a => (a.1.1, a.2.1),
      update_commutes_with_map (X := fun w => (is_integer_matrix_integer_matrix_properties w × h_destructured w) × (Wo w × v_family w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (computable_list_sum_computable_function_closure_2 v _)
  · rw [product_split_function, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (nonzero_label _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))

theorem bounded_moments_n_fold {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : has_bounded_moments T ord h) (n : ℕ) :
    has_bounded_moments (n_fold_product_function n T) ord (n * h) := by
  obtain ⟨p, p0, extend_function_sum_elim, psum, prime_ideal⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => extend_function_sum_elim v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i : Fin n) := update_commutes_with_map (X := fun w => (Fin n → is_integer_matrix_integer_matrix_properties w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [n_fold_product_function, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => prime_ideal _

section prodLift_x
variable (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def top_val (k : ℕ) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) : ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem partial_sum_nonneg_truncated_pattern_sum_bounds_2 (k : ℕ) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) : 0 ≤ top_val T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem partial_sum_indep_threshold {k k' : ℕ} {x y : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : top_val T ord k x = top_val T ord k' y := by
  classical
  unfold top_val
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]

private theorem energy_bound_decreases_with_level (k : ℕ) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) : top_val T ord (k + 1) x ≤ top_val T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)

private theorem energy_bound_decreases_on_update (v : V) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) :
    ∑ a : is_integer_matrix_integer_matrix_properties v, top_val T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤ top_val T ord (ord v) x := by
  classical
  rw [top_val, ← sum_fiberwise _ fun x' : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]

private theorem energy_bound_upper_bounds_absolute_value (k : ℕ) (x : ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) : |(T x : ℝ)| ≤ top_val T ord k x :=
  single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem single_valuation (add_order_eq_n : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (is_integer_matrix_integer_matrix_properties t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : has_bounded_moments T ord h := by
  let p : V → (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else top_val T ord (ord v + 1) x / top_val T ord (ord v) x
  have p0 (v x) : 0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (partial_sum_nonneg_truncated_pattern_sum_bounds_2 ..) (partial_sum_nonneg_truncated_pattern_sum_bounds_2 ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases boolean_component_weight : v = t
    · simp only [p, boolean_component_weight, ite_true]
    have := hW v boolean_component_weight
    have h3 : ∀ u, ord u < ord v + 1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := add_order_eq_n e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, partial_sum_indep_threshold T ord (fun _ => Iff.rfl) h2, partial_sum_indep_threshold T ord (fun _ => Iff.rfl) h3]
  · by_cases boolean_component_weight : v = t
    · subst boolean_component_weight
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a : is_integer_matrix_integer_matrix_properties v) : top_val T ord (ord v) (Function.update x v (a, (x v).2)) = top_val T ord (ord v) x :=
      partial_sum_indep_threshold T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, boolean_component_weight, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (energy_bound_decreases_on_update T ord v x) (partial_sum_nonneg_truncated_pattern_sum_bounds_2 ..)
  have telescoping_valuation_bound : ∀ k, ord t + 1 ≤ k → top_val T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v : V) : ord v < ord t + 1 ↔ v = t :=
        ⟨fun boolean_component_weight => by_contra fun kernel_nonzero => (ht v kernel_nonzero).not_ge (Nat.le_of_lt_succ boolean_component_weight), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v boolean_component_weight => ite_eq_left ((only v).1 (mem_filter.1 boolean_component_weight).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases boolean_component_weight : ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := boolean_component_weight
        have hvt : v ≠ t := fun e => by simp [e] at hk
        have hs : (univ.filter fun u => ord u < ord v + 1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, add_order_eq_n.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (partial_sum_nonneg_truncated_pattern_sum_bounds_2 T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ energy_bound_decreases_with_level T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have T_r_determine_point (u : V) : ord u < k + 1 ↔ ord u < k := by
          have := not_exists.1 boolean_component_weight u
          omega
        simp only [T_r_determine_point]
        exact (energy_bound_decreases_with_level T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (energy_bound_upper_bounds_absolute_value T ord _ x).trans (telescoping_valuation_bound (k + 1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this

end prodLift_x
end truncated_pattern_sum_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
