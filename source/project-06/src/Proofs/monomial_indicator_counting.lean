import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

variable {n : ℕ} {σ : Type}

private theorem sum_indicator_eq_single_main_estimates_and_descent {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem sum_omega_mul_f_eq_single (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (index_indicator o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sum_indicator_eq_single_main_estimates_and_descent ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [index_indicator]
  split_ifs <;> simp

private theorem omega_count_eq_indicator (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    tag_of (fun j : Fin n => index_indicator o (α, j)) l = if l < o α then 1 else 0 := by
  rw [tag_of, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [index_indicator]; split_ifs <;> rfl,
    sum_indicator_eq_single_main_estimates_and_descent ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem weighted_sum_indicator_eq_mul (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    measure_minkowski_constructions.top_val n κ (fun j : Fin n => index_indicator o (α, j)) = o α * κ := by
  rw [measure_minkowski_constructions.top_val, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sum_omega_mul_f_eq_single o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

private theorem pairing_two_indicators_eq_min_sum [Fintype σ] [DecidableEq σ] {A : masking_structure} (S : algebraic_cocycle_data A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    atom_collection S (fun q => (index_indicator o q : ℝ)) (fun q => (index_indicator o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [atom_collection, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (index_indicator o (α, i) : ℝ) * inner_product_of_up_maps_formula σ n S.κ (α, i) (β, j) * index_indicator o' (β, j) =
        (index_indicator o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [inner_product_of_up_maps_formula, Ne.symm hβ]) (by simp),
      ← sum_omega_mul_f_eq_single o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [inner_product_of_up_maps_formula, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    sum_omega_mul_f_eq_single o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]

theorem main_result_monomial_ordering_counting : hypothesis_single := by
  intro A n S σ _ _ o ho
  have drop_first_var_aeval := S.kappa_nonneg
  refine ⟨?_, ?_, fun α l => omega_count_eq_indicator o (ho α) l, fun o' ho' => pairing_two_indicators_eq_min_sum S ho ho', ?_⟩
  · simp only [kernel_induced_distance, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [pairing_two_indicators_eq_min_sum S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (index_indicator o (α, i) : ℝ)).symm,
      sum_omega_mul_f_eq_single o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [omega_count_eq_indicator o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [weighted_sum_indicator_eq_mul o (ho _), nonzero_order_count, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
