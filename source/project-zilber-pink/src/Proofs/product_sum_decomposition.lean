module

public import Proofs.tensor_balance_index
public import Proofs.flow_val_entropy_growth

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding.polynomial_data_structure
variable {g k : ℕ} {Q : Type}

def update_pair (i : Fin 2) (a n : Fin g) : dense_embedding_data g := fun t => if t = i then a else n

theorem pair_construction_formula (i : Fin 2) (a n : Fin g) (b : Bool) :
    expand_pair_to_triple (update_pair i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have : i.rev ≠ i := by fin_cases i <;> decide
  simp [expand_pair_to_triple, update_pair, this]

theorem triple_fin_product_surjectivity (v : joint_entropy_with_auxiliary g) : ∃ s l, expand_pair_to_triple s l = v := by
  obtain ⟨i, p, n⟩ := v
  induction p using Fin.lastCases with
  | last =>
    obtain _ | g := g
    · exact n.elim0
    exact ⟨update_pair i (Fin.last g) n, (i, true), by simp [pair_construction_formula]⟩
  | cast a => exact ⟨update_pair i a n, (i, false), by simp [pair_construction_formula]⟩

theorem boolean_independent_characterization (e : joint_entropy_with_auxiliary g → Q) :
    (∀ s i, e (expand_pair_to_triple s (i, true)) = e (expand_pair_to_triple s (i, false))) ↔
      ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  refine ⟨fun h i a n => ?_, fun h s i => (h i _ _).trans (h i _ _).symm⟩
  induction a using Fin.induction with
  | zero => rfl
  | succ b ih =>
    exact (by simpa [pair_construction_formula] using h (update_pair i b n) i :
      e (i, b.succ, n) = e (i, b.castSucc, n)).trans ih

variable [Fintype Q] [DecidableEq Q]

theorem constant_function_product_reduction : tensor_product_sum (fun _ : dense_embedding_data g => tensor_balance_indicator Q) = tensor_balance_indicator_extended g Q := by
  funext x
  have key : ∀ e : joint_entropy_with_auxiliary g → Q, ((∀ p, e (contract_triple_to_pair p) = x p) ∧
      ∀ s i, e (expand_pair_to_triple s (i, true)) = e (expand_pair_to_triple s (i, false))) ↔
      e = (fun v => x (v.1, false, v.2.2)) ∧ ∀ i j, x (i, true, j) = x (i, false, j) := by
    intro e
    rw [boolean_independent_characterization]
    constructor
    · rintro ⟨hp, ha⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun ⟨i, a, n⟩ => (ha i a n).trans (h0 i n), fun i j => ?_⟩
      rw [← hp (i, true, j), ← h0]
      exact ha i _ j
    · rintro ⟨rfl, hx⟩
      refine ⟨fun ⟨i, b, n⟩ => ?_, fun _ _ _ => rfl⟩
      cases b
      · rfl
      · exact (hx i n).symm
  simp only [tensor_product_sum, tensor_balance_indicator, Fintype.prod_boole, ← ite_and]
  rw [Finset.sum_congr rfl fun e _ => if_congr (key e) rfl rfl]
  simp [ite_and, tensor_balance_indicator_extended]

theorem sum_exchange {ι : Type} [Fintype ι] [DecidableEq ι] (B : dense_embedding_data g → ι → (augmented_label → Q) → ℚ) :
    tensor_product_sum (fun s => ∑ i, B s i) = ∑ i : dense_embedding_data g → ι, tensor_product_sum fun s => B s (i s) := by
  funext x
  simp only [tensor_product_sum, Finset.sum_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem vanishing_product_from_zero_factor {B : dense_embedding_data g → (augmented_label → Q) → ℚ} {s : dense_embedding_data g} (h : B s = 0) : tensor_product_sum B = 0 := by
  funext x
  refine Finset.sum_eq_zero fun e _ => ite_eq_right_iff.2 fun _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h])

theorem conditional_product_evaluation (c : dense_embedding_data g → Prop) [DecidablePred c] (B : dense_embedding_data g → (augmented_label → Q) → ℚ) :
    tensor_product_sum (fun s => if c s then B s else 0) = if ∀ s, c s then tensor_product_sum B else 0 := by
  split_ifs with h
  · exact congrArg tensor_product_sum (funext fun s => if_pos (h s))
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact vanishing_product_from_zero_factor (s := s) (if_neg hs)

theorem product_triangle_inequality_bound (B : dense_embedding_data g → (augmented_label → Q) → ℚ) (x) :
    |(tensor_product_sum B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  let φ : (joint_entropy_with_auxiliary g → Q) → dense_embedding_data g → augmented_label → Q := fun e s l => e (expand_pair_to_triple s l)
  have hφ : Function.Injective φ := fun e e' h => funext fun v => by
    obtain ⟨s, l, rfl⟩ := triple_fin_product_surjectivity v
    exact congrFun (congrFun h s) l
  have h1 : |(tensor_product_sum B x : ℝ)| ≤ ∑ e : joint_entropy_with_auxiliary g → Q, ∏ s, |(B s (φ e s) : ℝ)| := by
    simp only [tensor_product_sum, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    split_ifs
    · exact le_of_eq (by rw [Rat.cast_prod, abs_prod])
    · rw [Rat.cast_zero, abs_zero]
      exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h2 := Finset.sum_image (f := fun w : dense_embedding_data g → augmented_label → Q => ∏ s, |(B s (w s) : ℝ)|)
    (s := Finset.univ) fun e _ e' _ h => hφ h
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : dense_embedding_data g → augmented_label → Q =>
    ∏ s, |(B s (w s) : ℝ)|) (Finset.subset_univ (Finset.univ.image φ))
    fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.prod_sum]
  exact h1.trans (h2.symm.trans_le h3)

theorem pushforward_compatibility_coloring_fiber_product_expansion (B : dense_embedding_data g → (augmented_label → Q) → ℚ) :
    integer_factorizable (push contract_triple_to_pair (tensor_product_sum B)) (indexed_mul fun s => push (expand_pair_to_triple s) (B s)) := by
  refine ⟨fun v a b => ∑ q : Q, if b = (fun _ _ => q) ∧ ∀ p, contract_triple_to_pair p = v → a p = q then 1 else 0,
    fun x => ?_⟩
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_and]
  rw [sum_decomposition_entropy_decomposition_determinant]
  simp only [Finset.sum_apply, indicator_matrix_entropy_decomposition_determinant_4, push, indexed_mul, tensor_product_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => by subst hp; exact (h p).symm, fun h p => (h _ p rfl).symm⟩
    rfl rfl

theorem convex_functional_product_bound {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) (B : dense_embedding_data g → (augmented_label → Q) → ℚ) (Φ : joint_entropy_with_auxiliary g → P) :
    F.val (approx_of_leq_R (tensor_product_sum B) (Φ ∘ contract_triple_to_pair)) ≤ ∑ s, F.val (approx_of_leq_R (B s) (Φ ∘ expand_pair_to_triple s)) := by
  by_cases hB : ∀ s, B s ≠ 0
  · rw [← F.push' contract_triple_to_pair (tensor_product_sum B) Φ]
    refine (F.lift_zmod_equidistribution_approximation (pushforward_compatibility_coloring_fiber_product_expansion B).lift_zmod_equidistribution_approximation Φ).trans_eq ?_
    rw [F.indexed_mul _ (fun s => push_nonzero_2 (hB s) _) Φ]
    exact Finset.sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall_not.1 hB
    rw [vanishing_product_from_zero_factor hs, F.zero]
    exact Finset.sum_nonneg fun _ _ => F.s_nonneg _

omit [Fintype Q] in
theorem boolean_independence_indicator (n : ℕ) (x : weighted_family g → Fin n → Q) :
    nat_poly_bound_growth_bound_predicates n (tensor_balance_indicator_extended g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [nat_poly_bound_growth_bound_predicates, tensor_balance_indicator_extended, Fintype.prod_boole]
  congr 1

omit [Fintype Q] in
theorem reindexing_of_multivariate_polynomial [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : weighted_family (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : weighted_family a → Fin n → Q,
      nat_poly_bound_growth_bound_predicates n (tensor_balance_indicator_extended a Q) x = nat_poly_bound_growth_bound_predicates j (tensor_balance_indicator_extended (a * h) (Fin k → Q)) fun e => r e (x (edge_div_nat_map e)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin h × Fin j × Fin k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]
        linarith [show h * k * j = h * (j * k) by ring])
  refine ⟨fun e u j' k' =>
    Function.extend ι u (fun _ => Classical.arbitrary Q) (e.2.2.modNat, j', k'),
    fun x => ?_⟩
  rw [boolean_independence_indicator, boolean_independence_indicator]
  refine if_congr ⟨fun hx j' d L => funext fun k' => ?_, fun hx i d l => ?_⟩ rfl rfl
  · simp only [edge_div_nat_map]
    rw [show x (d, true, L.divNat) = x (d, false, L.divNat) from funext fun i => hx i d _]
  · have H := congrFun (hx (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have e := finProdFinEquiv.symm_apply_apply (l, (ι i).1)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    simp only [edge_div_nat_map, e.1, e.2, Prod.mk.eta, ι.injective.extend_apply] at H
    exact H

end weierstrass_curve_lattice_embedding.polynomial_data_structure

end entropy_decomposition_determinant
