module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace minpoly_binary_substitution
open MvPolynomial

def minpoly_binary_form (a : ℝ) : lie_adjoint_and_bilinear_forms :=
  X 0 ^ 2 + C ((minpoly ℚ a).coeff 1) * X 0 * X 1 + C ((minpoly ℚ a).coeff 0) * X 1 ^ 2

theorem fin_two_support_degree (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem fin2_finsupp_eq_of_sum_eq_and_fst_eq (m n : Fin 2 →₀ ℕ) (h : m 0 + m 1 = n 0 + n 1) (h0 : m 0 = n 0) :
    m = n := by
  ext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    omega

theorem wt_one_eq_sum (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m = 2 * k) : m 0 + m 1 = 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

theorem wt_one_le_sum (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m ≤ 2 * k) : m 0 + m 1 ≤ 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

def specialized_aeval : lie_adjoint_and_bilinear_forms →ₐ[ℚ] Polynomial ℚ := aeval ![Polynomial.X, 1]

theorem aeval_X_one_monomial (m : Fin 2 →₀ ℕ) (r : ℚ) :
    specialized_aeval (monomial m r) = Polynomial.monomial (m 0) r := by
  rw [specialized_aeval, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem monomial_sum_coeff_eq (S : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → ℚ) (d : ℕ)
    (hS : ∀ n ∈ S, n 0 + n 1 = d) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = d) :
    (∑ n ∈ S, Polynomial.monomial (n 0) (g n)).coeff (m 0) = if m ∈ S then g m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h_mem_filter_2
  · rw [Finset.sum_eq_single_of_mem m h_mem_filter_2]
    · simp
    · intro n hn kernel_nonzero
      split_ifs with h0
      · exact absurd (fin2_finsupp_eq_of_sum_eq_and_fst_eq n m (by rw [hS n hn, hm]) h0) kernel_nonzero
      · rfl
  · refine Finset.sum_eq_zero fun n hn => ?_
    split_ifs with h0
    · exact absurd (fin2_finsupp_eq_of_sum_eq_and_fst_eq n m (by rw [hS n hn, hm]) h0 ▸ hn) h_mem_filter_2
    · rfl

theorem coeff_aeval_X_one_homogeneous (G : lie_adjoint_and_bilinear_forms) (d : ℕ) (hG : G.IsHomogeneous d) (m : Fin 2 →₀ ℕ)
    (hm : m 0 + m 1 = d) : (specialized_aeval G).coeff (m 0) = G.coeff m := by
  conv_lhs => rw [G.as_sum, map_sum]
  simp only [aeval_X_one_monomial]
  rw [monomial_sum_coeff_eq G.support (fun n => G.coeff n) d _ m hm]
  · split_ifs with h
    · rfl
    · exact (notMem_support_iff.mp h).symm
  · intro n hn
    have := hG.degree_eq_sum_deg_support hn
    rw [← Finsupp.degree_apply, fin_two_support_degree] at this
    omega

theorem coeff_trunc_even_degree (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2 * k) :
    (of_option f 1 (2 * k)).coeff (m 0) = f.coeff m := by
  unfold of_option
  rw [monomial_sum_coeff_eq _ _ (2 * k) (fun n hn => wt_one_eq_sum n k (Finset.mem_filter.mp hn).2)
    m hm]
  split_ifs with h
  · rfl
  · by_contra kernel_nonzero
    apply h
    refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr (Ne.symm kernel_nonzero), ?_⟩
    simp only [wt, mul_one]
    exact_mod_cast hm

theorem natDegree_trunc_even_degree (f : lie_adjoint_and_bilinear_forms) (k : ℕ) : (of_option f 1 (2 * k)).natDegree ≤ 2 * k := by
  unfold of_option
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  have := wt_one_eq_sum n k (Finset.mem_filter.mp hn).2
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem minpoly_pow_divides_if_root_multiplicity (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) (i : ℕ) :
    ∀ Q : Polynomial ℚ, Q ≠ 0 → i ≤ (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a →
      minpoly ℚ a ^ i ∣ Q := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  induction i with
  | zero => intro Q _ _; simp
  | succ i ih =>
    intro Q hQ hi
    have bounded_integral_power_and_root : Polynomial.aeval a Q = 0 := by
      have hpos : 0 < (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a := by omega
      rw [Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hQ)] at hpos
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hpos
    obtain ⟨Q', rfl⟩ := minpoly.dvd ℚ a bounded_integral_power_and_root
    have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
    have hsep : ((minpoly ℚ a).map (algebraMap ℚ ℝ)).Separable :=
      (minpoly.irreducible hint).separable.map
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable hsep a
    rw [Polynomial.map_mul, Polynomial.rootMultiplicity_mul
      (by rw [← Polynomial.map_mul]; exact Polynomial.map_ne_zero hQ)] at hi
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih Q' hQ' (by omega))

theorem homogeneous_poly_with_root_multiplicity (E : Polynomial ℚ) (a : ℝ) (k : ℕ)
    (ha : (minpoly ℚ a).natDegree = 2) (hE : E ≠ 0) (total_coeff_degree : E.natDegree ≤ 2 * k)
    (hm : (E.map (algebraMap ℚ ℝ)).rootMultiplicity a = k) :
    ∃ c : ℚ, c ≠ 0 ∧ E = Polynomial.C c * minpoly ℚ a ^ k := by
  obtain ⟨Q, rfl⟩ := minpoly_pow_divides_if_root_multiplicity a ha k E hE hm.ge
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hE
  have hp : minpoly ℚ a ^ k ≠ 0 := left_ne_zero_of_mul hE
  rw [Polynomial.natDegree_mul hp hQ, Polynomial.natDegree_pow, ha] at total_coeff_degree
  have h0 : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0, ?_, ?_⟩
  · intro h
    apply hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
  · rw [mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero h0]

theorem aeval_X_one_of (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) :
    specialized_aeval (minpoly_binary_form a) = minpoly ℚ a := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  have h_nat_degree_bound : (minpoly ℚ a).Monic := minpoly.monic hint
  conv_rhs => rw [h_nat_degree_bound.as_sum, ha]
  simp [minpoly_binary_form, specialized_aeval, Finset.sum_range_succ]
  ring

theorem is_homogeneous_two (a : ℝ) : (minpoly_binary_form a).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow _ _).add ((isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X _ _))).add
    (isHomogeneous_C_mul_X_pow _ _ _)

theorem decomposition_with_minpoly_power (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (a : ℝ) (hk : 1 ≤ k) (htop : good_configuration_coupling_entropy_bounds f 1 (2 * k))
    (ha : (minpoly ℚ a).natDegree = 2) (hm : summand_weight f 1 (2 * k) a = k) :
    ∃ (c : ℚ) (R : lie_adjoint_and_bilinear_forms), c ≠ 0 ∧ R.totalDegree < 2 * k ∧ f = C c * minpoly_binary_form a ^ k + R := by
  have h_e_eq_zero : of_option f 1 (2 * k) ≠ 0 := by
    obtain ⟨m, hm, hw⟩ := htop.2
    intro h
    have := coeff_trunc_even_degree f k m (wt_one_eq_sum m k hw)
    rw [h, Polynomial.coeff_zero] at this
    exact (mem_support_iff.mp hm) this.symm
  obtain ⟨c, hc, h_special_derivation⟩ := homogeneous_poly_with_root_multiplicity _ a k ha h_e_eq_zero (natDegree_trunc_even_degree f k) hm
  refine ⟨c, f - C c * minpoly_binary_form a ^ k, hc, ?_, by ring⟩
  have hF : (C c * minpoly_binary_form a ^ k : lie_adjoint_and_bilinear_forms).IsHomogeneous (2 * k) :=
    ((is_homogeneous_two a).pow k).C_mul c
  have h_g_bound_2 : specialized_aeval (C c * minpoly_binary_form a ^ k) = of_option f 1 (2 * k) := by
    rw [map_mul, map_pow, aeval_X_one_of a ha, h_special_derivation]
    simp [specialized_aeval]
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (f - C c * minpoly_binary_form a ^ k).coeff m ≠ 0 → m 0 + m 1 < 2 * k := by
    intro m hm'
    rw [coeff_sub] at hm'
    by_contra hlt
    rcases (not_lt.mp hlt).lt_or_eq with hgt | heq
    · apply hm'
      have h1 : f.coeff m = 0 := by
        by_contra h
        have := wt_one_le_sum m k (htop.1 m (mem_support_iff.mpr h))
        omega
      have h2 : (C c * minpoly_binary_form a ^ k : lie_adjoint_and_bilinear_forms).coeff m = 0 :=
        hF.coeff_eq_zero (by rw [fin_two_support_degree]; omega)
      rw [h1, h2, sub_zero]
    · apply hm'
      rw [← coeff_aeval_X_one_homogeneous _ (2 * k) hF m heq.symm, h_g_bound_2, coeff_trunc_even_degree f k m heq.symm, sub_self]
  rw [totalDegree, Finset.sup_lt_iff (by rw [bot_eq_zero]; omega)]
  intro m hm'
  have := hcoeff m (mem_support_iff.mp hm')
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

end minpoly_binary_substitution
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
