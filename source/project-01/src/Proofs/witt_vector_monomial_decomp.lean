import Proofs.graded_support_derivations

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework_2.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section
variable {d n : ℕ}

private theorem l_injective_map (l : Fin d) : Function.Injective (lift_to_multivariate (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, ratio_le_sum_cross⟩ h
  have hj : j = j' := congrArg (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem integer_shift_injective (l : Fin d) (b : spanning_communicator_condition (const_fin_fun d n)) :
    Function.Injective fun I : spanning_communicator_condition (const_fin_fun 1 n) => b + mapDomain (lift_to_multivariate l) I :=
  (add_right_injective b).comp (mapDomain_injective (l_injective_map l))

private theorem mapDomain_single_eq_zero_when_index_differs {l : Fin d} (I : spanning_communicator_condition (const_fin_fun 1 n)) {v : tree_node_tree_pullback_submodule (const_fin_fun d n)} (ratio_le_sum_cross : v.1.1 ≠ l) :
    mapDomain (lift_to_multivariate l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => ratio_le_sum_cross (hu ▸ rfl)

private theorem mapDomain_single_injective_decomposition {l : Fin d} {e b : spanning_communicator_condition (const_fin_fun d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : spanning_communicator_condition (const_fin_fun 1 n)} :
    e + mapDomain (lift_to_multivariate l) J = b + mapDomain (lift_to_multivariate l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : spanning_communicator_condition (const_fin_fun d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (lift_to_multivariate l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have left_kernel_of_one_minus_eps : J = I := by
    ext u
    have := DFunLike.congr_fun h (lift_to_multivariate l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (l_injective_map l)] using this
  subst left_kernel_of_one_minus_eps
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem coeff_monomial_mul_rename_single {K : Type} [Field K] {l : Fin d} {e b : spanning_communicator_condition (const_fin_fun d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : computable_with_exp_bound K (const_fin_fun 1 n))
    (I : spanning_communicator_condition (const_fin_fun 1 n)) :
    (monomial e r * rename (lift_to_multivariate l) R).coeff (b + mapDomain (lift_to_multivariate l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    mapDomain_single_injective_decomposition he hb]
  by_cases h_remainder_30 : e = b
  · simp only [h_remainder_30, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [h_remainder_30]

private theorem multivariate_decompose_along_variable (l : Fin d) (a : spanning_communicator_condition (const_fin_fun d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (lift_to_multivariate l) (comapDomain (lift_to_multivariate l) a (l_injective_map l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases ratio_le_sum_cross : v.1.1 = l
  · let u : tree_node_tree_pullback_submodule (const_fin_fun 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : lift_to_multivariate l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at ratio_le_sum_cross
      subst ratio_le_sum_cross
      rfl
    simp only [ratio_le_sum_cross, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (l_injective_map l), comapDomain_apply]
  · simp only [ratio_le_sum_cross, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [mapDomain_single_eq_zero_when_index_differs _ ratio_le_sum_cross, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem wittVector_single_fixes_X {l : Fin d} (z : ℤ) {v : tree_node_tree_pullback_submodule (const_fin_fun d n)} (ratio_le_sum_cross : v.1.1 ≠ l) :
    sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (Pi.single l z)) (X v) = X v := by
  rw [sqrt_eight_lambda_eta, ev_X_eq, Pi.add_apply, valuation_ring_structure.witt_map_teichmuller_graded_ideal_witt_constructions, int_to_witt_vector, Pi.single_eq_of_ne ratio_le_sum_cross, Int.cast_zero, zero_add, teichm_ller_lift,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem wittVector_single_fixes_monomial {l : Fin d} (z : ℤ) {e : spanning_communicator_condition (const_fin_fun d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v ratio_le_sum_cross => by rw [map_pow, wittVector_single_fixes_X z (he v ratio_le_sum_cross)]

private theorem wittVector_single_commutes_with_rename (l : Fin d) (z : ℤ) (R : computable_with_exp_bound K (const_fin_fun 1 n)) :
    sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (Pi.single l z)) (rename (lift_to_multivariate l) R) =
      rename (lift_to_multivariate l) (sqrt_eight_lambda_eta _ K (int_to_witt_vector p K fun _ => z) R) := by
  have key : (sqrt_eight_lambda_eta (const_fin_fun d n) K (int_to_witt_vector p K (Pi.single l z))).comp (rename (lift_to_multivariate (n := n) l)) =
      (rename (lift_to_multivariate (n := n) l)).comp (sqrt_eight_lambda_eta (const_fin_fun 1 n) K (int_to_witt_vector p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, ev_X_eq, ev_X_eq]
    have hw : WittVector.map (rename (lift_to_multivariate (n := n) l) : computable_with_exp_bound K (const_fin_fun 1 n) →ₐ[K] computable_with_exp_bound K (const_fin_fun d n)).toRingHom
        ((valuation_ring_structure.map (C : K →+* computable_with_exp_bound K (const_fin_fun 1 n)) (int_to_witt_vector p K fun _ => z) + teichm_ller_lift p (const_fin_fun 1 n) K : valuation_ring_structure p (Fin 1) _) u.1.1) =
        (valuation_ring_structure.map (C : K →+* computable_with_exp_bound K (const_fin_fun d n)) (int_to_witt_vector p K (Pi.single l z)) + teichm_ller_lift p (const_fin_fun d n) K : valuation_ring_structure p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, valuation_ring_structure.witt_map_teichmuller_graded_ideal_witt_constructions, valuation_ring_structure.witt_map_teichmuller_graded_ideal_witt_constructions, int_to_witt_vector, int_to_witt_vector, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, teichm_ller_lift, teichm_ller_lift, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (lift_to_multivariate l) _
      · exact map_zero (rename (lift_to_multivariate (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem coefficient_extraction_linear_map_exists : coefficient_extraction_linear_map := by
  intro p _ K _ d n l b hb
  let c : computable_with_exp_bound K (const_fin_fun d n) →ₗ[K] computable_with_exp_bound K (const_fin_fun 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : spanning_communicator_condition (const_fin_fun 1 n) => b + mapDomain (lift_to_multivariate l) I) (integer_shift_injective l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : spanning_communicator_condition (const_fin_fun d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : computable_with_exp_bound K (const_fin_fun 1 n)),
      c (monomial e r * rename (lift_to_multivariate l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (lift_to_multivariate l) R).coeff (b + mapDomain (lift_to_multivariate l) I) = _
    rw [coeff_monomial_mul_rename_single he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := multivariate_decompose_along_variable l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v ratio_le_sum_cross
      rw [support_filter, Finset.mem_filter] at ratio_le_sum_cross
      exact ratio_le_sum_cross.2
    have h_nat_degree_bound_3 : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (lift_to_multivariate l) (monomial (comapDomain (lift_to_multivariate l) a (l_injective_map l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [h_nat_degree_bound_3, map_mul, wittVector_single_fixes_monomial z hoff, wittVector_single_commutes_with_rename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end bounded_height_framework_2.weighted_degree_support
