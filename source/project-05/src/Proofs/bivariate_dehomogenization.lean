module
public import Proofs.hilbert_irreducibility_chain
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

namespace homogeneous_bivariate_dehomogenization

variable {F : Type} [Field F]

def coeff_bi_deg (D : MvPolynomial (Fin 2) F) (n i : ℕ) : F :=
  D.coeff (Finsupp.single 0 i + Finsupp.single 1 (n - i))

def specialized_aeval (D : MvPolynomial (Fin 2) F) (n m : ℕ) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (coeff_bi_deg D n i) * Polynomial.X ^ (i : ℕ)

theorem homogeneous_support_decomp {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ D.support) :
    d 0 ≤ n ∧ d = Finsupp.single 0 (d 0) + Finsupp.single 1 (n - d 0) := by
  have h := hD (mem_support_iff.mp hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype] at h
  refine ⟨by omega, ?_⟩
  ext j
  fin_cases j
  · simp
  · simp; omega

theorem eval_homogeneous_bivariate {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F) :
    eval y D = ∑ i : Fin (n + 1), coeff_bi_deg D n i * (y 0 ^ (i : ℕ) * y 1 ^ (n - i)) := by
  classical
  set g : Fin (n + 1) → Fin 2 →₀ ℕ := fun i => Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (n - i) with hg
  have hinj : Function.Injective g := by
    intro i j hij
    have := congrArg (fun d => d 0) hij
    simpa [g, Fin.val_inj] using this
  have hsub : D.support ⊆ Finset.univ.image g := by
    intro d hd
    obtain ⟨hle, pairing_eval⟩ := homogeneous_support_decomp hD hd
    exact Finset.mem_image.mpr ⟨⟨d 0, by omega⟩, Finset.mem_univ _, pairing_eval.symm⟩
  rw [eval_eq', Finset.sum_subset hsub (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_mul]),
    Finset.sum_image (fun i _ j _ h => hinj h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [g, coeff_bi_deg, Fin.prod_univ_two]

theorem coeffs_zero_implies_zero {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n)
    (h : ∀ i : Fin (n + 1), coeff_bi_deg D n i = 0) : D = 0 := by
  ext d
  by_contra kernel_nonzero
  obtain ⟨hle, pairing_eval⟩ := homogeneous_support_decomp hD (mem_support_iff.mpr kernel_nonzero)
  exact kernel_nonzero (by rw [AddMonoidAlgebra.coeff_zero]; rw [pairing_eval]; exact h ⟨d 0, by omega⟩)

theorem restriction_coefficient_formula (D : MvPolynomial (Fin 2) F) (n m : ℕ) (j : Fin m) :
    (specialized_aeval D n m).coeff j = coeff_bi_deg D n j := by
  classical
  simp [specialized_aeval, Polynomial.finsetSum_coeff, Fin.val_inj]

theorem eval_dehomogenize {D : MvPolynomial (Fin 2) F} {n : ℕ} (hD : D.IsHomogeneous n) (y : Fin 2 → F)
    (hy : y 1 ≠ 0) : eval y D = y 1 ^ n * (specialized_aeval D n (n + 1)).eval (y 0 / y 1) := by
  rw [eval_homogeneous_bivariate hD, specialized_aeval, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have house_pow_le_pow_house : y 1 ^ n = y 1 ^ (i : ℕ) * y 1 ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)]
  rw [house_pow_le_pow_house]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  field_simp

theorem dehomogenize_truncate {D : MvPolynomial (Fin 2) F} {n : ℕ} (h : coeff_bi_deg D n n = 0) :
    specialized_aeval D n (n + 1) = specialized_aeval D n n := by
  simp [specialized_aeval, Fin.sum_univ_castSucc, h]

theorem distinct_ratios {y z : Fin 2 → F} (hy : y 1 ≠ 0) (hz : z 1 ≠ 0)
    (h : differential_resultant_numerator y z ≠ 0) : y 0 / y 1 ≠ z 0 / z 1 := by
  intro heq
  rw [div_eq_div_iff hy hz] at heq
  exact h (by unfold differential_resultant_numerator; linear_combination heq)

end homogeneous_bivariate_dehomogenization

open homogeneous_bivariate_dehomogenization in
theorem hilbert_irreducibility_property_height_conjectures_and_cross_ratio_3 : homogeneous_bivariate_dehomogenization := by
  intro F _ n D hD x hx hz
  classical
  refine coeffs_zero_implies_zero hD ?_
  set s : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => x k 1 ≠ 0) with hs
  have hinj : Set.InjOn (fun k => x k 0 / x k 1) s := by
    intro j hj k hk hjk
    by_contra kernel_nonzero
    exact distinct_ratios (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2 (hx j k kernel_nonzero) hjk
  have heval : ∀ k ∈ s, (specialized_aeval D n (n + 1)).eval (x k 0 / x k 1) = 0 := by
    intro k hk
    have from_membership := (Finset.mem_filter.mp hk).2
    have := hz k
    rw [eval_dehomogenize hD _ from_membership] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ from_membership)
  by_cases hinf : ∃ k, x k 1 = 0
  · obtain ⟨k₀, hk₀⟩ := hinf
    have pointwise_eq_hyp : ∀ j, j ≠ k₀ → x k₀ 0 ≠ 0 ∧ x j 1 ≠ 0 := by
      intro j hj
      have h := hx k₀ j (Ne.symm hj)
      simp only [differential_resultant_numerator, hk₀, zero_mul, sub_zero] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hlast : coeff_bi_deg D n n = 0 := by
      have h := hz k₀
      rw [eval_homogeneous_bivariate hD, Fin.sum_univ_castSucc] at h
      have h_upper_bound : ∀ i : Fin n, coeff_bi_deg D n (Fin.castSucc i) *
          (x k₀ 0 ^ ((Fin.castSucc i : Fin (n + 1)) : ℕ) * x k₀ 1 ^ (n - (Fin.castSucc i : Fin (n + 1)))) = 0 := by
        intro i
        rw [hk₀, zero_pow (by simp; omega), mul_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => h_upper_bound i), zero_add] at h
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simpa using h
      · have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨j, hj⟩ := exists_ne k₀
        have : x k₀ 0 ≠ 0 := (pointwise_eq_hyp j hj).1
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ this)
    have house_zero_eq_zero_house_function_and_theta_polynomials : specialized_aeval D n n = 0 := by
      rw [← dehomogenize_truncate hlast]
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [dehomogenize_truncate hlast]
      refine (Polynomial.degree_sum_fin_lt _).trans_le ?_
      have hcard : (Finset.univ.erase k₀).card ≤ s.card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (pointwise_eq_hyp j (Finset.ne_of_mem_erase hj)).2⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel] at hcard
      exact_mod_cast hcard
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [Fin.val_castSucc, ← restriction_coefficient_formula D n n i', house_zero_eq_zero_house_function_and_theta_polynomials, Polynomial.coeff_zero]
    · simpa using hlast
  · push Not at hinf
    have h_filter_univ : s = Finset.univ := Finset.filter_true_of_mem fun k _ => hinf k
    have house_zero_eq_zero_house_function_and_theta_polynomials : specialized_aeval D n (n + 1) = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero s hinj ?_ heval
      rw [h_filter_univ, Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_sum_fin_lt _
    intro i
    rw [← restriction_coefficient_formula D n (n + 1) i, house_zero_eq_zero_house_function_and_theta_polynomials, Polynomial.coeff_zero]

end bounded_height_framework.height_conjectures_and_cross_ratio
