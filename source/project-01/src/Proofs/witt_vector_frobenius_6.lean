import Proofs.witt_frobenius_weighted
import Proofs.witt_vector_evaluation_3
import Auxiliary.witt_vector_map_ev

open MvPolynomial
noncomputable section
namespace bounded_height_framework_2.witt_vector_weighted_frobenius
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem verschiebung_power_factorization_witt_vector_weighted_frobenius_2 [CharP S p] {N : WittVector p S} (hN : N.coeff 0 = 0)
    (k : ℕ) : ∃ y, N ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hV : N = WittVector.verschiebung^[1] (N.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hN
    have h := WittVector.iterate_verschiebung_mul y (N.shift 1) k 1
    rw [← hV, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem truncate_verschiebung_product_zero_witt_vector_weighted_frobenius_2 [CharP S p] (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 := by
  rw [WittVector.iterate_verschiebung_mul_left, ← map_zero (WittVector.truncate n)]
  exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => by
    rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hj, WittVector.zero_coeff]

private theorem teichmuller_truncation_decomposition [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hN : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := verschiebung_power_factorization_witt_vector_weighted_frobenius_2 hN (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, truncate_verschiebung_product_zero_witt_vector_weighted_frobenius_2, add_zero, mul_comm c]

private theorem map_preserves_truncation_equality {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S}
    (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 h j hj]

end Witt

section ultrafilter_limit_structure_reduction_valuation_roth
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem teichmuller_monomial_evaluation_witt_vector_weighted_frobenius_2 {ι : Type} {dep : ι → ℕ} (a : S) (J : spanning_communicator_condition dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * teichm_ller_lift p dep S l) (monomial J 1) =
      monomial J (a ^ J.sum fun v k => p ^ v.1.2 * k) := by
  have h : ∀ v : tree_node_tree_pullback_submodule dep, (WittVector.teichmuller p (C a) * teichm_ller_lift p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [valuation_weight_filtration.teichmuller_times_witt_coeff, variable_filtration_witt_coefficient.witt_polynomial_coeff]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

private theorem matrix_scalar_commute_witt_vector_weighted_frobenius {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K)) (t : WittVector p S)
    (z : Fin n → WittVector p S) : valuation_weight_filtration.H_det_one B (fun i => t * z i) = fun i => t * valuation_weight_filtration.H_det_one B z i := by
  funext i
  simp only [valuation_weight_filtration.H_det_one, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end ultrafilter_limit_structure_reduction_valuation_roth

private theorem sum_decomposition_two_parts (p m : ℕ) (J : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    (J.sum fun v k => p ^ v.1.2 * k) = iterated_power_tower_bounded_height_finiteness p J 0 + iterated_power_tower_bounded_height_finiteness p J 1 := by
  rw [iterated_power_tower_bounded_height_finiteness, iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [mul_comm]

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private theorem alg_hom_evaluation_formula (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1)),
      φ (X (eval_unit_family m)) = C (X (eval_unit_family m)) ∧ ∀ Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1)),
        φ (ev K _ (valuation_weight_filtration.H_det_one B' (new_structure_instance p K m e)) Q) =
          ev K _ (valuation_ring_structure.map (IsScalarTower.toAlgHom K (computable_with_exp_bound K (const_fin_fun 3 (m + 1)))
              (computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) : _ →+* _) (valuation_weight_filtration.H_det_one B' (new_structure_instance p K m e)) +
            fun l => WittVector.teichmuller p
                (C (X (eval_unit_family m) ^ (e + m)) : computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) *
              teichm_ller_lift p (const_fin_fun 2 (m + 1)) (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) l) Q := by
  obtain ⟨c, hc⟩ := teichmuller_truncation_decomposition (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1) e m
  have hu : (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1).coeff 0 = X (eval_unit_family m) := variable_filtration_witt_coefficient.witt_polynomial_coeff (eval_unit_family m)
  rw [hu] at hc
  set combined_param := IsScalarTower.toAlgHom K (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1)))
    with hermitian_matrix_eq
  set ε := teichm_ller_lift p (const_fin_fun 2 (m + 1)) (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) with hε
  set t := WittVector.teichmuller p (C (X (eval_unit_family m) ^ (e + m)) : computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1)))
    with ht
  have htc : WittVector.truncate (m + 1) t =
      WittVector.truncate (m + 1) (WittVector.map (combined_param : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) (teichm_ller_lift p _ K 1) ^ e *
        WittVector.map (combined_param : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) c) := by
    have h := map_preserves_truncation_equality (combined_param : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hermitian_matrix_eq, algebraMap_eq]
  set z : valuation_ring_structure p (Fin 3) (computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) :=
    ![WittVector.map (combined_param : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) (teichm_ller_lift p _ K 0) + t * valuation_weight_filtration.H_det_one B ε 1,
      WittVector.map (combined_param : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) (teichm_ller_lift p _ K 1),
      WittVector.map (combined_param : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) (teichm_ller_lift p _ K 2) + WittVector.map (combined_param : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun 3 (m + 1))) (const_fin_fun 2 (m + 1))) c * valuation_weight_filtration.H_det_one B ε 0]
    with hz
  have hzu : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (const_fin_fun 3 (m + 1)) z : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* _) (teichm_ller_lift p _ K l)) =
        WittVector.truncate (m + 1) (z l) := truncate_n_map_ghostComp_eq z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [ev_X_eq]
    show (z 1).coeff 0 = _
    rw [hz]
    simp [WittVector.map_coeff, hu, hermitian_matrix_eq]
  rw [ev_map_commute]
  refine DFunLike.congr_fun (eval_congr_on_vars fun l => ?_) Q
  show WittVector.truncate (m + 1) (WittVector.map _ (valuation_weight_filtration.H_det_one B' (new_structure_instance p K m e) l)) =
    WittVector.truncate (m + 1) (WittVector.map _ (valuation_weight_filtration.H_det_one B' (new_structure_instance p K m e) l) + t * ε l)
  have hη : t * ε l = valuation_weight_filtration.H_det_one B' (fun i => t * valuation_weight_filtration.H_det_one B ε i) l := by
    rw [matrix_scalar_commute_witt_vector_weighted_frobenius, valuation_weight_filtration.matrix_apply_mul, hB, valuation_weight_filtration.mulVec_one_x]
  rw [valuation_weight_filtration.matrix_apply_map_commute, valuation_weight_filtration.matrix_apply_map_commute, hη, ← congrFun (valuation_weight_filtration.mulVec_add_2 B' _ _) l]
  refine valuation_weight_filtration.matrix_apply_truncate_congruence B' (fun i => ?_) l
  fin_cases i
  · show WittVector.truncate (m + 1) (WittVector.map _ (teichm_ller_lift p _ K 1 ^ e * teichm_ller_lift p _ K 2)) =
      WittVector.truncate (m + 1) (WittVector.map _ (teichm_ller_lift p _ K 1 ^ e * teichm_ller_lift p _ K 2) + t * valuation_weight_filtration.H_det_one B ε 0)
    simp only [map_mul, map_pow, map_add, hzu, htc]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero,
      map_add, map_mul]
    ring
  · show WittVector.truncate (m + 1) (WittVector.map _ (teichm_ller_lift p _ K 0)) =
      WittVector.truncate (m + 1) (WittVector.map _ (teichm_ller_lift p _ K 0) + t * valuation_weight_filtration.H_det_one B ε 1)
    rw [hzu, hz]
    rfl

end Subst

theorem final_result_witt_vector_weighted_frobenius : derivative_divisibility_preservation_witt_vector_weighted_frobenius_2 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, h_phi_coeff_eq, hφ⟩ := alg_hom_evaluation_formula (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, h_phi_coeff_eq, hφ P, eval_difference_jacobian _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← ev_map_commute, teichmuller_monomial_evaluation_witt_vector_weighted_frobenius_2, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [sum_decomposition_two_parts, ← pow_mul, mul_comm] at h
  · rw [D_eq_coeff, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end bounded_height_framework_2.witt_vector_weighted_frobenius
