import Proofs.homogeneous_ideal_membership_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

open MvPolynomial

namespace linear_multivariate_polynomial

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

def linear_mv_polynomial (w : ι → L) : MvPolynomial ι L := ∑ a, C (w a) * X a

theorem linear_mv_polynomial_eval (w x : ι → L) : eval x (linear_mv_polynomial w) = ∑ a, w a * x a := by
  simp [linear_mv_polynomial]

theorem linear_mv_polynomial_ne_zero {w : ι → L} (hw : w ≠ 0) : linear_mv_polynomial w ≠ 0 := by
  classical
  intro h
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  apply hb
  have := congrArg (eval (Pi.single b 1)) h
  simpa [linear_mv_polynomial_eval, Pi.single_apply] using this

theorem linear_mv_polynomial_degree_le_one (w : ι → L) (i : ι) : (linear_mv_polynomial w).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> omega

end linear_multivariate_polynomial

open linear_multivariate_polynomial in
theorem linear_polynomial_bundle : linear_multivariate_polynomial := by
  classical
  intro K L _ _ _ ι _ m s c hc h0
  let e : K ↪ L := ⟨algebraMap K L, (algebraMap K L).injective⟩
  let P : MvPolynomial ι L := ∏ w ∈ c, linear_mv_polynomial w
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
    linear_mv_polynomial_ne_zero fun h => h0 (h ▸ hw)
  have total_coeff_degree : ∀ i, P.degreeOf i < (Finset.univ.map (s.trans e)).card := fun i => by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((degreeOf_prod_le i c _).trans ?_)
    exact (Finset.sum_le_card_nsmul c _ 1 fun w _ => linear_mv_polynomial_degree_le_one w i).trans (by simpa using hc)
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  refine hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ.map (s.trans e)) total_coeff_degree fun x hx => ?_)
  choose u hu using fun a => Finset.mem_map.mp (hx a)
  obtain ⟨w, hw, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := kernel_nonzero u
  rw [map_prod]
  refine Finset.prod_eq_zero hw ?_
  rw [linear_mv_polynomial_eval]
  rw [← house_zero_eq_zero_house_function_and_theta_polynomials]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, ← (hu a).2]
  rfl

end bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership
