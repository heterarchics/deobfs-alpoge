module
public import Proofs.poly_squarefree_conjecture

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures MvPolynomial

private theorem finsupp_fin2_decomposition (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

private theorem mvpoly_degree_bound {e : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : bounded_height_number_field_structure e H) {m : Fin 2 →₀ ℕ} (hm : m ∈ H.support) (i : Fin 2) : m i ≤ e := by
  have h := (le_totalDegree hm).trans hH.1
  have hsum : m.sum (fun _ k => k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> simp <;> omega

private theorem coeff_natAbs_bounded_by_2_pow_e {e : ℕ} {H : MvPolynomial (Fin 2) ℤ} (hH : bounded_height_number_field_structure e H)
    (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ 2 ^ e := by
  by_cases hm : m ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hH.2
  · simp [notMem_support_iff.mp hm]

private theorem bounded_degree_mvpoly_finite (e : ℕ) :
    {H : MvPolynomial (Fin 2) ℤ | bounded_height_number_field_structure e H}.Finite := by
  let f : MvPolynomial (Fin 2) ℤ → Fin (e + 1) → Fin (e + 1) → ℤ :=
    fun H i j => H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
      Set.finite_Icc (-2 ^ e : ℤ) (2 ^ e)).subset ?_
    rintro _ ⟨H, hH, rfl⟩ i - j -
    have h : |H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast coeff_natAbs_bounded_by_2_pow_e hH _
    exact abs_le.mp h
  · intro H₁ h₁ H₂ h₂ h
    ext m
    by_cases hm : m 0 ≤ e ∧ m 1 ≤ e
    · rw [finsupp_fin2_decomposition m]
      exact congrFun (congrFun h ⟨m 0, by omega⟩) ⟨m 1, by omega⟩
    · have house_zero_eq_zero_house_function_and_theta_polynomials (H : MvPolynomial (Fin 2) ℤ) (hH : bounded_height_number_field_structure e H) : H.coeff m = 0 := by
        by_contra hc
        have hm' := mem_support_iff.mpr hc
        exact hm ⟨mvpoly_degree_bound hH hm' 0, mvpoly_degree_bound hH hm' 1⟩
      rw [house_zero_eq_zero_house_function_and_theta_polynomials _ h₁, house_zero_eq_zero_house_function_and_theta_polynomials _ h₂]

private theorem existence_nonzero_vanishing_mvpoly (e : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ ∀ t : Fin 2 → K, bounded_algebraic_dependence e t → eval t Q = 0 := by
  let s := (bounded_degree_mvpoly_finite e).toFinset.filter (· ≠ 0)
  refine ⟨map (Int.castRingHom K) (∏ H ∈ s, H), fun hQ => ?_, ?_⟩
  · have H_product_rule : ∏ H ∈ s, H = 0 :=
      map_injective _ (RingHom.injective_int _) (hQ.trans (map_zero _).symm)
    exact Finset.prod_ne_zero_iff.mpr (fun H hH => (Finset.mem_filter.mp hH).2) H_product_rule
  · rintro t ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def, map_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨(bounded_degree_mvpoly_finite e).mem_toFinset.mpr h_second_component_16, h_alg_indep_apply⟩) h_def_eq

private def auxiliary_bound_D_R_c (P : Fin 4 → ℚ × ℚ) : ℕ :=
  ∑ i, ((P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)

private theorem coordinate_rationality_bound (P : Fin 4 → ℚ × ℚ) (i : Fin 4) :
    prop_rational_bounded_by_g (auxiliary_bound_D_R_c P) (P i).1 ∧ prop_rational_bounded_by_g (auxiliary_bound_D_R_c P) (P i).2 := by
  have h := Finset.single_le_sum
    (f := fun i => (P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [prop_rational_bounded_by_g, auxiliary_bound_D_R_c] at h ⊢
  omega

theorem coprime_and_elementary_condition_algebraic_height_bounds_2_3 : coprime_and_elementary_condition_algebraic_height_bounds_2_2 := by
  refine ⟨fun B => ⟨fun h P hP => ?_, fun h P hP hl => ?_⟩, fun b h => ?_⟩
  · obtain ⟨Q, hQ, hz⟩ := existence_nonzero_vanishing_mvpoly (B (auxiliary_bound_D_R_c P)) ℚ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP (coordinate_rationality_bound P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := existence_nonzero_vanishing_mvpoly (B (auxiliary_bound_D_R_c P)) ℝ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP hl (coordinate_rationality_bound P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := existence_nonzero_vanishing_mvpoly b ℝ
    exact ⟨Q, hQ, fun x y h₁ h₂ h₃ h₄ => hz _ (h x y h₁ h₂ h₃ h₄)⟩

end valuation_height_bounds_4.algebraic_height_bounds
