import Proofs.adelic_height_polynomial
import Proofs.graded_det_inequalities

noncomputable section
open Matrix MvPolynomial Function
namespace ideal_saturation_main_theorems.K
namespace basis_existence_decomposition
variable {E L ι σ Λ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {m : ℕ}
theorem integral_closure_span_bound (A : adelic_data E L) (x : E) : (support fun p => Real.log (A.v p (A.e p x))).Finite := ((A.fin x).union (A.fin x⁻¹)).subset fun p h => by
  rcases lt_trichotomy (A.v p (A.e p x)) 1 with l | l | l
  · refine .inr ?_
    rw [Set.mem_setOf_eq, map_inv₀, map_inv₀]
    exact (one_lt_inv₀ (((A.v p).nonneg _).lt_of_ne' fun z => h ((congrArg Real.log z).trans Real.log_zero))).2 l
  · exact (h ((congrArg Real.log l).trans Real.log_one)).elim
  · exact .inl l
theorem log_sup_valuation_support_finite (lo : modular_action_structure) {A : adelic_data E L} {g : A.P → Matrix ι ι L} (mollified_bound : adelic_gauge_condition A g) (x : (Fin m → ι) → E) :
    (support fun p => Real.log (⨆ I, A.v p (H_det_one (g p) (A.e p ∘ x) I))).Finite := (mollified_bound.2.union (Set.finite_iUnion fun I => integral_closure_span_bound A (x I))).subset fun p h => by
  refine or_iff_not_imp_left.2 fun u => ?_
  rw [mem_support, (((lo L ι ι ι _ (A.nonarchimedean_valuation_sum_bound p)).1 (g p) 1 1).1 (not_not.1 u)).2.2] at h
  rcases isEmpty_or_nonempty (Fin m → ι) with c | c
  · rw [Real.iSup_of_isEmpty, Real.log_zero] at h
    exact (h rfl).elim
  · obtain ⟨I, e⟩ := exists_eq_ciSup_of_finite (f := fun I => A.v p ((A.e p ∘ x) I))
    rw [← e] at h
    exact Set.mem_iUnion.2 ⟨I, h⟩
theorem hensel_derivative_val_one_factorization [CharZero E] [IsAlgClosed L] (lo : modular_action_structure) (dl : height_function_existence_with_finiteness) {A : adelic_data E L} {g k b : A.P → Matrix ι ι L} (mollified_bound : adelic_gauge_condition A g) (e : ∀ p, g p = k p * b p) (u : ∀ p, is_initial_value (A.v p) (k p))
    {T : Set ι} {a : ℝ} (sl : height_bound_condition_derivation_valuation_framework A g T a) (f : σ → ι) (proper_subgroup_existence : Injective f) (param_power : ∀ s, f s ∈ T) (z : ∀ p, ∀ i ∉ Set.range f, ∀ s, b p i (f s) = 0) :
    (support fun p => Real.log (A.v p ((b p).submatrix f f).det)).Finite ∧ -∑ᶠ p, Real.log (A.v p ((b p).submatrix f f).det) ≤ a * Fintype.card σ := by
  let q := (Fintype.equivFin σ).symm
  let S : Matrix ι (Fin (Fintype.card σ)) E := (1 : Matrix ι ι E).submatrix id (f ∘ q)
  have li : LinearIndependent E Sᵀ := (linearIndependent_cols_iff_isUnit.2 (isUnit_one (M := Matrix ι ι E))).comp _ (proper_subgroup_existence.comp q.injective)
  have h : (fun p => Real.log (hermitian_norm (A.v p) (g p * S.map (A.e p)))) = fun p => Real.log (A.v p ((b p).submatrix f f).det) := _root_.funext fun p => by
    have : b p * S.map (A.e p) = (b p).submatrix id (f ∘ q) := Matrix.ext fun i j => by simp [S, mul_apply, one_apply, apply_ite (A.e p)]
    have l := (lo L ι _ ι _ (A.nonarchimedean_valuation_sum_bound p)).1 (k p) ((b p).submatrix id (f ∘ q)) 1
    rw [e, Matrix.mul_assoc, this, (l.1 (u p)).1, l.2.2.2 (f ∘ q) fun i c => _root_.funext fun s => z p i (by rwa [q.surjective.range_comp] at c) _,
      ← det_submatrix_equiv_self q ((b p).submatrix f f)]
    rfl
  obtain ⟨δ, -, -, d⟩ := dl E L ι A g mollified_bound
  rw [← h]
  exact ⟨(d _ S li).2, sl _ S li fun i c => _root_.funext fun s => one_apply_ne fun w => c (Eq.subst (motive := (· ∈ T)) w.symm (param_power _))⟩
end basis_existence_decomposition
open basis_existence_decomposition in
theorem theorem_implication_chain_derivation_valuation_framework : modular_action_structure → weighted_determinant_axioms → height_function_existence_with_finiteness → height_bound_via_homogeneous_polynomial := by
  intro lo al dl E L ι _ _ _ _ _ _ A g mollified_bound Λ κ a m d i n x f _ make_tuple sl d0 i0 relation_to_sigma_equivariant_maps_and_constructible_functions_2 hf pair_zero_eq_eq inv
  classical
  choose k b e u _ local_pairing_log t using fun p => (lo L ι ι Λ _ (A.nonarchimedean_valuation_sum_bound p)).2 ⊤ κ n (g p) (make_tuple p) fun _ _ => trivial
  have st := fun (s : ℕ) (l : Λ) => hensel_derivative_val_one_factorization lo dl mollified_bound e u (sl l) (fun j : {j : {j // s < n j} // κ j = l} => j.1.1) (Subtype.val_injective.comp Subtype.val_injective) (fun j => j.2) fun p r c j => by
    by_cases h : s < n r
    · exact local_pairing_log p _ _ fun w => c ⟨⟨⟨r, h⟩, w.trans j.2⟩, rfl⟩
    · exact (t p _ _).2.2 ((not_lt.1 h).trans_lt j.1.2)
  have key := to_finsupp_monomial_lemmas ((Finset.range (∑ j, n j)).sigma fun s => Finset.univ.image fun j : {j // s < n j} => κ j) _ _ _ i (i * d : ℕ) (fun s _ => (st s.1 s.2).1)
    (integral_closure_span_bound A (aeval (lead d n x) f)) (log_sup_valuation_support_finite lo mollified_bound x) fun p => by
    have : CharZero L := (RingHom.charZero_iff (A.e p).injective).1 inferInstance
    let h : Matrix ι ι L := of fun i j => if n i = n j then b p i j else 0
    have hn : partition_block n h := fun _ _ c => if_neg c
    have h0 : h.det ≠ 0 := (triangular_map fun i j => (t p i j).2.2).trans_ne (right_ne_zero_of_mul ((det_mul ..).symm.trans_ne (e p ▸ mollified_bound.1 p)))
    have l := al L ι m d n (b p) h (A.e p ∘ x)
    obtain ⟨c1, c2⟩ := l.2.2.2.2.2 (fun i j => (t p i j).2.2) fun _ _ => rfl
    have c0 : chi_extended n (b p) ≠ 0 := c1.trans_ne ((l.2.2.2.1 hn).2.2 (IsUnit.mk0 _ h0)).ne_zero
    have matrix_divisibility_implies_subspace_preservation : lead d n (A.e p ∘ x) = fun I => (A.e p).toRatAlgHom (lead d n x I) := _root_.funext fun I => by simp [lead, apply_ite (A.e p)]
    have four_element_fin_vector := inv L h (lead d n (A.e p ∘ x)) (fun i j c => (ite_eq_right_iff.2 fun _ => local_pairing_log p i j c)) hn h0
    rw [← (c2 (fun I c => relation_to_sigma_equivariant_maps_and_constructible_functions_2 I fun z => c ((congrArg (A.e p) z).trans (map_zero _))) d0).1, matrix_divisibility_implies_subspace_preservation, ← comp_aeval_apply, ← c1] at four_element_fin_vector
    have shifted_cl_index := bound (A.nonarchimedean_valuation_sum_bound p) (A.nat p) hf (z := lead d n (H_det_one (b p) (A.e p ∘ x))) (Real.iSup_nonneg fun I => (A.v p).nonneg (H_det_one (b p) (A.e p ∘ x) I)) fun I => by
      refine le_trans ?_ (Finite.le_ciSup _ I)
      rw [lead]
      split_ifs
      exacts [le_rfl, (A.v p).map_zero.trans_le ((A.v p).nonneg _)]
    have n1 := (A.v p).pos c0
    have real_combined_power_bound := (A.v p).pos ((map_ne_zero (A.e p)).2 pair_zero_eq_eq)
    rw [four_element_fin_vector, map_mul, map_pow] at shifted_cl_index
    have main_result_104 := Real.log_le_log (mul_pos (pow_pos n1 i) real_combined_power_bound) shifted_cl_index
    rw [Real.log_mul (pow_pos n1 i).ne' real_combined_power_bound.ne', Real.log_pow, Real.log_pow, chi_extended, iterate_F_R _ _ _ c0] at main_result_104
    rw [e, (al L ι m d n _ _ _).1, (((lo L ι ι ι _ (A.nonarchimedean_valuation_sum_bound p)).1 (k p) 1 1).1 (u p)).2.2, Finset.sum_sigma]
    refine le_of_eq_of_le (congrArg₂ (· + ·) (congrArg ((i : ℝ) * ·) (Finset.sum_congr rfl fun s w => ?_)) rfl) main_result_104
    have main_classification_result := main_existence_theorem_homogeneous_approximation_4 (κ := fun j : {j // s < n j} => κ j) (b := (b p).submatrix Subtype.val Subtype.val) fun i j c => local_pairing_log p _ _ c
    rw [main_classification_result, iterate_F_R _ _ _ (main_classification_result.symm.trans_ne (Finset.prod_ne_zero_iff.1 c0 s w))]
    rfl
  rw [A.prod _ pair_zero_eq_eq, add_zero, Nat.cast_mul, mul_assoc, mul_le_mul_iff_right₀ (Nat.cast_pos.2 i0), Finset.sum_sigma] at key
  rw [adelic_polynomial_height, mul_neg, ← fiber_card]
  refine (neg_le_neg key).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun l _ => (st s l).2
end ideal_saturation_main_theorems.K
