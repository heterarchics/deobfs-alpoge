module

public import Proofs.coloring_entropy_bound
import Proofs.lagrange_basis_interpolation

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.chain_of_boxes

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P)

noncomputable def finset_sum_over_subtype (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem weight_sum_equals_global_weight (y : V → P) : finset_sum_over_subtype F y univ = F.g y :=
  F.entropy_range_equal (Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩)

def consistent_selection_sum (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem constant_second_component_simplification {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ)
    {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : consistent_selection_sum S T z = T m fun v => (z v).1 := by
  obtain ⟨u₀, h_u0_le_u⟩ := hS
  have e : ∀ m', (∀ u ∈ S, (z u).2 = m') ↔ m = m' := fun m' =>
    ⟨fun h' => (h u₀ h_u0_le_u).symm.trans (h' u₀ h_u0_le_u), fun e u hu => e ▸ h u hu⟩
  simp [consistent_selection_sum, e]

theorem distinct_second_components_vanishing {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V}
    (hu : u ∈ S) (boolean_component_weight : v ∈ S) (h : (z u).2 ≠ (z v).2) : consistent_selection_sum S T z = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h' => h ((h' u hu).trans (h' v boolean_component_weight).symm)

theorem weight_bound_insertion (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (q : V) :
    F.val (approx_of_leq_R (consistent_selection_sum (insert q S) T) y) ≤
      F.val (approx_of_leq_R (consistent_selection_sum S T) y) +
        (finset_sum_over_subtype F y (insert q S) - finset_sum_over_subtype F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ x, consistent_selection_sum S T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 :=
    fun x hx u hu v boolean_component_weight => by_contra fun h => hx (distinct_second_components_vanishing T hu boolean_component_weight h)
  refine le_trans ?_ (F.coloring_entropy_bound_general (consistent_selection_sum S T) y S hS (fun _ a => a.2) hc q)
  refine F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a, a.2)) fun x => ?_) y
  dsimp only
  split_ifs with hq
  · unfold consistent_selection_sum
    refine sum_congr rfl fun m _ => if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu),
      fun h u hu => ?_⟩ rfl rfl
    obtain rfl | hu := mem_insert.1 hu
    · obtain ⟨u₀, h₀⟩ := hS
      exact (hq u₀ h₀).symm.trans (h u₀ h₀)
    · exact h u hu
  · exact sum_eq_zero fun _ _ => if_neg fun h => hq fun u hu =>
      (h u (mem_insert_of_mem hu)).trans (h q (mem_insert_self q S)).symm

theorem weight_bound_union (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (B : Finset V) :
    F.val (approx_of_leq_R (consistent_selection_sum (B ∪ S) T) y) ≤
      F.val (approx_of_leq_R (consistent_selection_sum S T) y) +
        (finset_sum_over_subtype F y (B ∪ S) - finset_sum_over_subtype F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    rw [insert_union]
    have := weight_bound_insertion F T y (S := B ∪ S) (hS.mono subset_union_right) q
    linarith

theorem permutation_summation_transfer_identity [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    approximation_data_structure_inner_product_convergence (proj_second_component (of_finset_x (A := Equiv.Perm M) univ) (indexed_mul (X := fun _ : M => X) T))
      (indexed_mul (X := fun (_ : M) v => X v × M) fun _ => consistent_selection_sum univ T) := by
  refine approximation_data_structure_inner_product_convergence.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  dsimp only [proj_second_component, indexed_mul, of_finset_x]
  split_ifs with h
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [one_mul, ← Equiv.prod_comp (z v₀).1 fun m => T m fun v => (z v).2 m]
    refine prod_congr rfl fun i _ => ?_
    rw [constant_second_component_simplification univ_nonempty T (z := fun v => ((z v).2 ((z v).1 i), (z v).1 i))
      (m := (z v₀).1 i) fun u _ => by rw [h u (mem_univ _) v₀ (mem_univ _)]]
    exact congrArg _ (funext fun v => by dsimp only; rw [h v (mem_univ _) v₀ (mem_univ _)])
  · push_neg at h
    obtain ⟨u, -, v, -, huv⟩ := h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 huv
    rw [zero_mul]
    refine Eq.symm (prod_eq_zero (mem_univ i) (distinct_second_components_vanishing T (mem_univ u) (mem_univ v) ?_))
    exact hi

theorem log_factorial_lower_bound_coupling_measure_entropy_3 (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h := Real.log_le_log (div_pos hp hf) (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N)
  rw [Real.log_div hp.ne' hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem valuation_bound_with_log_card_minus_one [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (approx_of_leq_R (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (approx_of_leq_R (consistent_selection_sum univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (hT m)
  have hs : consistent_selection_sum univ T ≠ 0 := fun h0 => hx (by
    simpa [h0] using (constant_second_component_simplification univ_nonempty T (z := fun v => (x v, m)) fun _ _ => rfl).symm)
  have key := F.lift_zmod_equidistribution_approximation (permutation_summation_transfer_identity T) y
  rw [F.mul _ _ y (basis_element_nonzero_entropy_decomposition_determinant _) (tensor_product_nonzero_entropy_decomposition_determinant hT), F.subset_uniform_entropy, F.indexed_mul _ hT,
    F.indexed_mul _ fun _ => hs, Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul,
    show (F.g fun v : (univ : Finset V) => y v) = F.g y from weight_sum_equals_global_weight F y] at key
  have hsum : (Fintype.card M : ℝ) * s ≤ ∑ m, F.val (approx_of_leq_R (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (approx_of_leq_R (T m) y)) s fun m _ => (h m).2
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hM
  linarith [mul_le_mul_of_nonneg_left (log_factorial_lower_bound_coupling_measure_entropy_3 (Fintype.card M)) (F.g_is_nonneg y)]

theorem finite_product_summation_identity [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    approximation_data_structure_inner_product_convergence (consistent_selection_sum univ fun w : Fin n → M => indexed_mul (X := fun _ : Fin n => X) fun i => T (w i))
      (nat_poly_bound_growth_bound_predicates n (consistent_selection_sum univ T)) := by
  refine approximation_data_structure_inner_product_convergence.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z v₀).2
  · rw [constant_second_component_simplification univ_nonempty _ fun u _ => h u]
    dsimp only [indexed_mul, nat_poly_bound_growth_bound_predicates]
    exact prod_congr rfl fun i _ =>
      (constant_second_component_simplification univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) (m := (z v₀).2 i)
        fun u _ => congrFun (h u) i).symm
  · push_neg at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [distinct_second_components_vanishing _ (mem_univ u) (mem_univ v₀) hu]
    dsimp only [nat_poly_bound_growth_bound_predicates]
    refine Eq.symm (prod_eq_zero (mem_univ i) (distinct_second_components_vanishing T (mem_univ u) (mem_univ v₀) ?_))
    exact hi

theorem valuation_bound_with_log_card [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (approx_of_leq_R (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (approx_of_leq_R (consistent_selection_sum univ T) y) := by
  refine lagrange_interp_polynomials.linear_inequality_cancel_lagrange_interp_polynomials (c := F.g y) fun n => ?_
  have hw : ∀ w : Fin n → M, indexed_mul (X := fun _ : Fin n => X) (fun i => T (w i)) ≠ 0 ∧
      n * s ≤ F.val (approx_of_leq_R (indexed_mul (X := fun _ : Fin n => X) fun i => T (w i)) y) := fun w => by
    refine ⟨tensor_product_nonzero_entropy_decomposition_determinant fun i => (h (w i)).1, ?_⟩
    rw [F.indexed_mul _ fun i => (h (w i)).1]
    simpa using card_nsmul_le_sum univ (fun i => F.val (approx_of_leq_R (T (w i)) y)) s fun i _ => (h (w i)).2
  have h1 := valuation_bound_with_log_card_minus_one F _ y hw
  have h2 := F.lift_zmod_equidistribution_approximation (finite_product_summation_identity T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem valuation_bound_over_finset [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V}
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (approx_of_leq_R (T m) y)) :
    s + finset_sum_over_subtype F y S * Real.log (Fintype.card M) ≤ F.val (approx_of_leq_R (consistent_selection_sum S T) y) := by
  haveI : Nonempty V := ⟨hS.choose⟩
  have h1 := weight_bound_union F T y hS univ
  rw [union_eq_left.2 (subset_univ S), weight_sum_equals_global_weight] at h1
  linarith [valuation_bound_with_log_card F T y h]

end entropy_decomposition_determinant.chain_of_boxes
