module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

namespace bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem constant_coeff_bound {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : main_estimates_and_descent e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [mem_support_iff, not_not] at hs
    simp [hs]

private theorem coeff_in_interval_by_height {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : main_estimates_and_descent e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast constant_coeff_bound hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem support_count_degree_bound {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : main_estimates_and_descent e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans hH.1)

theorem bounded_height_polynomials_finite (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | main_estimates_and_descent e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact coeff_in_interval_by_height hH _
  · intro H hH H' h_apply_9 h_extra_16
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => support_count_degree_bound hH h i) fun h => support_count_degree_bound h_apply_9 h i)
      have h := congrFun h_extra_16 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, mem_support_iff, mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

theorem exists_degree_bound_for_mvPolynomial {σ : Type} (p : MvPolynomial σ ℤ) : ∃ g, main_estimates_and_descent g p := by
  refine ⟨p.totalDegree + ∑ a ∈ p.support, (p.coeff a).natAbs, Nat.le_add_right _ _, ?_⟩
  exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le

end bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness
