module
public import Proofs.algebraic_independence_bounding_2

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding
open diophantine_approximation_height_bounds MvPolynomial

private theorem support_multidegree_bounded_by_total_degree {m b : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : bounded_height_number_field_structure b H)
    {d : Fin m →₀ ℕ} (hd : d ∈ H.support) (i : Fin m) : d i ≤ b :=
  ((Finsupp.le_degree i d).trans (le_totalDegree hd)).trans hH.1

private theorem bounded_poly_coeff_bound {m b : ℕ} {H : MvPolynomial (Fin m) ℤ} (hH : bounded_height_number_field_structure b H)
    (d : Fin m →₀ ℕ) : |H.coeff d| ≤ 2 ^ b := by
  by_cases hd : d ∈ H.support
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · simp [notMem_support_iff.1 hd]

private theorem bounded_height_polynomials_finite (m b : ℕ) :
    {H : MvPolynomial (Fin m) ℤ | bounded_height_number_field_structure b H}.Finite := by
  let φ : MvPolynomial (Fin m) ℤ → (Fin m → Fin (b + 1)) → ℤ :=
    fun H f => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ))
  refine Set.Finite.of_finite_image (f := φ) ((Set.Finite.pi
    (t := fun _ : Fin m → Fin (b + 1) => Set.Icc (-(2 ^ b : ℤ)) (2 ^ b))
    fun _ => Set.finite_Icc _ _).subset ?_) fun H hH H' h_apply_27 h => ?_
  · rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun f => abs_le.1 (bounded_poly_coeff_bound hH _)
  · ext d
    by_cases hb : ∀ i, d i ≤ b
    · have := congrFun h fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩
      simpa [φ] using this
    · obtain ⟨i, hi⟩ := not_forall.1 hb
      rw [notMem_support_iff.1 fun hd => hi (support_multidegree_bounded_by_total_degree hH hd i),
        notMem_support_iff.1 fun hd => hi (support_multidegree_bounded_by_total_degree h_apply_27 hd i)]

private theorem sum_vars_not_divides_renamed {m : ℕ} {G : MvPolynomial (Fin m) ℤ} (hG : G ≠ 0) :
    ¬ (∑ i, X i : MvPolynomial (Fin (m + 1)) ℤ) ∣ rename Fin.castSucc G := by
  rintro ⟨Q, hQ⟩
  have h := congrArg (aeval (Fin.lastCases (-∑ j, X j) X : Fin (m + 1) → MvPolynomial (Fin m) ℤ)) hQ
  rw [aeval_rename, map_mul, map_sum, Fin.sum_univ_castSucc] at h
  simp only [Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last, aeval_X,
    add_neg_cancel, zero_mul] at h
  exact hG (by simpa [aeval_X_left_apply] using h)

private theorem radical_lower_bound (k : ℕ) : 1 ≤ radical_diophantine_approximation_height_bounds k :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem kernel_property_implies_diophantine_approximation_bound : kernel_property_implies_diophantine_bound := by
  intro e K hK n hn ε hε
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  set g := m + N
  set S := {H : MvPolynomial (Fin m) ℤ | H ≠ 0 ∧ (∃ k, H.IsHomogeneous k) ∧ bounded_height_number_field_structure (e g) H}
  have hS : S.Finite := (bounded_height_polynomials_finite m (e g)).subset fun H hH => hH.2.2
  have hG : (∏ H ∈ hS.toFinset, H) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun H hH => ((hS.mem_toFinset).1 hH).1
  refine ⟨rename Fin.castSucc (∏ H ∈ hS.toFinset, H), ∑ H ∈ hS.toFinset, H.totalDegree, K g,
    (IsHomogeneous.prod _ _ _ fun H hH => ?_).rename_isHomogeneous, sum_vars_not_divides_renamed hG, ?_⟩
  · obtain ⟨kernel_nonzero, ⟨k, hk⟩, -⟩ := (hS.mem_toFinset).1 hH
    rwa [hk.totalDegree kernel_nonzero]
  intro a hsum hgcd _ ha i
  rcases hK g m (by omega) a hsum hgcd with ⟨H, k, kernel_nonzero, hk, hb, hH⟩ | h
  · obtain ⟨Q, hQ⟩ :=
      Finset.dvd_prod_of_mem (fun H => H) ((hS.mem_toFinset).2 ⟨kernel_nonzero, ⟨k, hk⟩, hb⟩)
    refine absurd ?_ ha
    rw [eval_rename, hQ, map_mul]
    exact mul_eq_zero_of_left hH _
  · refine (h i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast radical_lower_bound _) ?_) (Nat.cast_nonneg _))
    have hN' : (0 : ℝ) < N := (inv_pos.2 hε).trans hN
    have : (1 : ℝ) / (g + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (inv_lt_iff_one_lt_mul₀ hε).1 hN
      push_cast [g]
      nlinarith
    linarith

end bounded_height_framework.V.algebraic_independence_bounding
