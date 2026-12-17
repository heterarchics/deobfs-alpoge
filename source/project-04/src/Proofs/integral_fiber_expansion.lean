module

public import Proofs.tensor_balance_index
public import Proofs.entropy_valuation_growth

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding.polynomial_data_structure
variable {g k : ℕ} {Q : Type}

def update_pair (i : Fin 2) (a n : Fin g) : transcendence_data_transcendence_height_bounds_2 g := fun t => if t = i then a else n

theorem update_pair_succ (i : Fin 2) (a n : Fin g) (b : Bool) :
    expand_pair_to_triple (update_pair i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi : i.rev ≠ i := by revert i; decide
  simp [expand_pair_to_triple, update_pair, hi]

theorem exists_decomposition_of_triple_fin_product (v : joint_entropy_with_auxiliary g) : ∃ s l, expand_pair_to_triple s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨update_pair i a n, (i, false), by simp [update_pair_succ]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨update_pair i (Fin.last g) n, (i, true), by simp [update_pair_succ]⟩

theorem independence_equivalence (e : joint_entropy_with_auxiliary g → Q) :
    (∀ s i, e (expand_pair_to_triple s (i, true)) = e (expand_pair_to_triple s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (update_pair i a n) i
      simp only [update_pair_succ, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem integral_identity_coloring_fiber_product_expansion : tensor_product_sum (fun _ : transcendence_data_transcendence_height_bounds_2 g => tensor_balance_indicator Q) = random_matrix_product_filter g Q := by
  funext x
  have log_height_bound : ∀ e : joint_entropy_with_auxiliary g → Q,
      (if ∀ p, e (contract_triple_to_pair p) = x p then ∏ s : transcendence_data_transcendence_height_bounds_2 g, tensor_balance_indicator Q (fun l => e (expand_pair_to_triple s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then random_matrix_product_filter g Q x else 0 := by
    intro e
    simp only [tensor_balance_indicator, Fintype.prod_boole, independence_equivalence, random_matrix_product_filter, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [tensor_product_sum, log_height_bound, sum_ite_eq', mem_univ, ite_true]

theorem sum_exchange {ι : Type} [Fintype ι] [DecidableEq ι] (B : transcendence_data_transcendence_height_bounds_2 g → ι → (augmented_label → Q) → ℚ) :
    tensor_product_sum (fun s => ∑ i, B s i) = ∑ i : transcendence_data_transcendence_height_bounds_2 g → ι, tensor_product_sum fun s => B s (i s) := by
  funext x
  simp only [tensor_product_sum, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem integral_zero_of_vanishing {B : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ} {s : transcendence_data_transcendence_height_bounds_2 g} (h : B s = 0) : tensor_product_sum B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem integral_if_condition (c : transcendence_data_transcendence_height_bounds_2 g → Prop) [DecidablePred c] (B : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) :
    tensor_product_sum (fun s => if c s then B s else 0) = if ∀ s, c s then tensor_product_sum B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact integral_zero_of_vanishing (s := s) (by simp [hs])

theorem integral_bound_product (B : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) (x) : |(tensor_product_sum B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : joint_entropy_with_auxiliary g → Q) (s : transcendence_data_transcendence_height_bounds_2 g) (l : augmented_label) => e (expand_pair_to_triple s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := exists_decomposition_of_triple_fin_product v
    exact congrFun (congrFun h s) l
  calc |(tensor_product_sum B x : ℝ)| ≤ ∑ e : joint_entropy_with_auxiliary g → Q, ∏ s, |(B s (fun l => e (expand_pair_to_triple s l)) : ℝ)| := by
        rw [tensor_product_sum, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : transcendence_data_transcendence_height_bounds_2 g → augmented_label → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : transcendence_data_transcendence_height_bounds_2 g → augmented_label → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem push_integral_relation (B : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) :
    integer_representable (push contract_triple_to_pair (tensor_product_sum B)) (indexed_mul fun s => push (expand_pair_to_triple s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, contract_triple_to_pair p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [contraction_sum_decomposition fun (v : joint_entropy_with_auxiliary g) (q : Q) (x : weighted_family g → Q) (y : transcendence_data_transcendence_height_bounds_2 g → augmented_label → Q) =>
    if y = fun _ _ => q then (if ∀ p, contract_triple_to_pair p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, tensor_product_sum, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (contraction_delta_kernel (Y := fun _ => transcendence_data_transcendence_height_bounds_2 g → augmented_label → Q)
    (fun (v : joint_entropy_with_auxiliary g) (x : weighted_family g → Q) => if ∀ p, contract_triple_to_pair p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem convex_bound_integral {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) (B : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) (Φ : joint_entropy_with_auxiliary g → P) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (tensor_product_sum B) (Φ ∘ contract_triple_to_pair)) ≤ ∑ s, F.val (mk_valuation_data_entropy_decomposition_determinant (B s) (Φ ∘ expand_pair_to_triple s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.project_2 (push_integral_relation B).project_2 Φ).trans_eq ?_
    rw [F.indexed_mul _ fun s => push_nonzero (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [integral_zero_of_vanishing (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.nonneg_s _

omit [Fintype Q] in
theorem indicator_independence (n : ℕ) (x : weighted_family g → Fin n → Q) :
    power_2 n (random_matrix_product_filter g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [power_2, random_matrix_product_filter, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem reindexing_of_multivariate_polynomial [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : weighted_family (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : weighted_family a → Fin n → Q,
      power_2 n (random_matrix_product_filter a Q) x = power_2 j (random_matrix_product_filter (a * h) (Fin k → Q)) fun e => r e (x (edge_div_nat_map e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [indicator_independence, indicator_independence]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [edge_div_nat_map]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [edge_div_nat_map, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end weierstrass_curve_lattice_embedding.polynomial_data_structure

end entropy_decomposition_determinant
