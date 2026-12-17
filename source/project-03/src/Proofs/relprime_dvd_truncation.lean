module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure

theorem relprime_pow_dvd_cancel {R : Type*} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
      | (induction m with
          | zero => simpa using isRelPrime_one_left
          | succ n ih => rw [pow_succ]; exact ih.mul_left hx.symm)
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)

theorem relprime_prod_dvd_cancel {R ι : Type*} [CommRing R] [DecompositionMonoid R] {h y : R}
    (m : ℕ) (x : ι → R) (t : Finset ι) (hx : ∀ k ∈ t, IsRelPrime (x k) h)
    (hd : h ^ m ∣ (∏ k ∈ t, x k) * y) : h ^ m ∣ y := by
  classical
  revert hx hd
  refine Finset.induction_on t ?_ ?_
  · intro _ hd
    simpa using hd
  · intro a t ha ih hx hd
    rw [Finset.prod_insert ha, mul_assoc] at hd
    exact ih (fun k hk => hx k (Finset.mem_insert_of_mem hk))
      (relprime_pow_dvd_cancel m (hx a (Finset.mem_insert_self a t)) hd)

theorem polynomial_sum_degree_truncation {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (c : ℕ → R) (n T : ℕ)
    (total_coeff_degree : (∑ j ∈ Finset.range (n + 1),
      Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).natDegree ≤ T) :
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j =
      ∑ j ∈ Finset.range (T + 1),
        Polynomial.C (if j ≤ n then c j else 0) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  classical
  set om : Polynomial R := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have h_last_component_22 : om.natDegree ≤ 1 := by
    first
      | exact Polynomial.natDegree_linear_le
      | (rw [hom]; compute_degree)
  have h_val_bound_12 : om.coeff 1 = u := by simp [hom]
  have ideal_restriction_norm_bound : ∀ j l : ℕ, j < l → (om ^ j).coeff l = 0 := by
    intro j l hjl
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : (om ^ j).natDegree ≤ j * om.natDegree := Polynomial.natDegree_pow_le
    have h2 : j * om.natDegree ≤ j := by simpa using Nat.mul_le_mul_left j h_last_component_22
    omega
  have hdiag : ∀ j : ℕ, (om ^ j).coeff j = u ^ j := by
    intro j
    have := Polynomial.coeff_pow_of_natDegree_le (m := j) h_last_component_22
    simpa [h_val_bound_12] using this
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j, T < j → j ≤ n → c j = 0 := by
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    let S := (Finset.range (n + 1)).filter (fun j => T < j ∧ c j ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨j, h1, h2, h3⟩ := kernel_nonzero
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1, h3⟩⟩
    have left_kernel_of_one_minus_eps := Finset.mem_filter.1 (S.max'_mem hS)
    have hmax : ∀ j ∈ S, j ≤ S.max' hS := fun j hj => S.le_max' j hj
    have hc0 : (∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j).coeff (S.max' hS) =
        c (S.max' hS) * u ^ (S.max' hS) := by
      rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single (S.max' hS)]
      · rw [Polynomial.coeff_C_mul, hdiag]
      · intro j hj witness_exists
        rw [Polynomial.coeff_C_mul]
        rcases lt_or_gt_of_ne witness_exists with hlt | hgt
        · rw [ideal_restriction_norm_bound j _ hlt, mul_zero]
        · have hcj : c j = 0 := by
            by_contra hcj
            have h_mem_filter_7 : j ∈ S := Finset.mem_filter.2 ⟨hj, by omega, hcj⟩
            have := hmax j h_mem_filter_7
            omega
          rw [hcj, zero_mul]
      · intro h_j_le_pow_n
        exact absurd left_kernel_of_one_minus_eps.1 h_j_le_pow_n
    have hc1 : (∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j).coeff (S.max' hS) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt total_coeff_degree left_kernel_of_one_minus_eps.2.1)
    rw [hc0] at hc1
    exact mul_ne_zero left_kernel_of_one_minus_eps.2.2 (pow_ne_zero _ hu) hc1
  have e1 : ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp [this]
  have e2 : ∀ N, n ≤ N → ∑ j ∈ Finset.range (n + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    intro N hN
    refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro j _ hj'
    simp only [Finset.mem_range] at hj'
    have : ¬ j ≤ n := by omega
    simp [this]
  have eval_rename_sum_inr_eq_aeval_map : ∀ N, T ≤ N → ∑ j ∈ Finset.range (T + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    intro N hN
    refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro j _ hj'
    simp only [Finset.mem_range] at hj'
    by_cases hjn : j ≤ n
    · simp [hjn, house_zero_eq_zero_house_function_and_theta_polynomials j (by omega) hjn]
    · simp [hjn]
  rw [e1, e2 (max n T) (le_max_left _ _), eval_rename_sum_inr_eq_aeval_map (max n T) (le_max_right _ _)]

theorem divisibility_of_determinant_holds (h_step_down : step_down_one) (h_lev_derivation : lev_and_derivation) : divisibility_of_determinant := by
  classical
  intro p _ a b T r m h om Q hom hQ hind hm
  haveI : DecompositionMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
  obtain ⟨u, v, g, w, rfl, -, hu, -⟩ := id hom
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (hu0 ▸ dvd_zero h) dvd_rfl
    exact (hh.pow m).dvd
  have height_bound_bilinear : ∀ k : ℕ, coprime_factorization_condition p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) (r - k) ((twisted_derivative_operator p b)^[k] Q) ∧
      ((twisted_derivative_operator p b)^[k] Q).natDegree ≤ T := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hind, by simpa using hQ⟩
    | succ k ih =>
      rw [show (twisted_derivative_operator p b)^[k + 1] Q = twisted_derivative_operator p b ((twisted_derivative_operator p b)^[k] Q) from Function.iterate_succ_apply' _ _ _,
        show r - (k + 1) = r - k - 1 by omega]
      exact ⟨h_step_down p a b (r - k) h _ _ hom ih.1, ((h_lev_derivation p a b 0 ((twisted_derivative_operator p b)^[k] Q) 0).2.1).trans ih.2⟩
  have hrep : ∀ k : Fin (T + 1), ∃ (s : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (c : ℕ → mv_poly_ring_weighted_homogeneity_frobenius_approximation p), IsRelPrime s h ∧
      (∀ j, h ^ (r - (k : ℕ) - p * j) ∣ c j) ∧
      Polynomial.C s * (twisted_derivative_operator p b)^[(k : ℕ)] Q = ∑ j ∈ Finset.range (T + 1),
        Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
    intro k
    obtain ⟨hI, hd⟩ := height_bound_bilinear k
    obtain ⟨s, w', n, c, -, hs, hc, heq⟩ := hI
    refine ⟨s, fun j => if j ≤ n then c j else 0, hs, fun j => ?_, ?_⟩
    · by_cases hjn : j ≤ n
      · simpa [hjn] using hc j
      · simp [hjn]
    · rw [heq]
      exact polynomial_sum_degree_truncation u v hu0 c n T
        (by rw [← heq]; exact (Polynomial.natDegree_C_mul_le _ _).trans hd)
  choose s c hs hc heq using hrep
  have h_matrix_def : Matrix.diagonal s * iteration_coefficient_matrix p b T Q =
      (Matrix.of fun k j : Fin (T + 1) => c k j) *
        (Matrix.of fun j l : Fin (T + 1) =>
          ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff l) := by
    refine Matrix.ext fun k l => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    show s k * ((twisted_derivative_operator p b)^[(k : ℕ)] Q).coeff l = ∑ j : Fin (T + 1),
      c k j * ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff l
    rw [← Polynomial.coeff_C_mul, heq k, Polynomial.finset_sum_coeff]
    have hF := Fin.sum_univ_eq_sum_range
      (fun j => (Polynomial.C (c k j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).coeff (l : ℕ)) (T + 1)
    try simp only at hF
    rw [← hF]
    simp only [Polynomial.coeff_C_mul]
  have det_bound_divisibility : (∏ k, s k) * (iteration_coefficient_matrix p b T Q).det =
      (Matrix.of fun k j : Fin (T + 1) => c k j).det *
        (Matrix.of fun j l : Fin (T + 1) =>
          ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff l).det := by
    rw [← Matrix.det_diagonal, ← Matrix.det_mul, h_matrix_def, Matrix.det_mul]
  have sum_fin_eq_triangular : ∑ i : Fin (T + 1), (i : ℕ) = T * (T + 1) / 2 := by
    have hF := Fin.sum_univ_eq_sum_range (fun i => i) (T + 1)
    try simp only at hF
    rw [hF, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have h_sum_rewrite : ∑ i : Fin (T + 1), (r - p * (i : ℕ)) = ∑ j ∈ Finset.range (T + 1), (r - p * j) := by
    have hF := Fin.sum_univ_eq_sum_range (fun j => r - p * j) (T + 1)
    try simp only at hF
    exact hF
  have hle : ∀ σ : Equiv.Perm (Fin (T + 1)), m ≤ ∑ i, (r - ((σ i : Fin (T + 1)) : ℕ) - p * (i : ℕ)) := by
    intro σ
    have e1 : ∑ i : Fin (T + 1), ((σ i : Fin (T + 1)) : ℕ) = ∑ i : Fin (T + 1), (i : ℕ) :=
      Equiv.sum_comp σ (fun i => (i : ℕ))
    have bounded_rational_projection_from_linear_map : ∑ i : Fin (T + 1), (r - p * (i : ℕ)) ≤
        ∑ i, (r - ((σ i : Fin (T + 1)) : ℕ) - p * (i : ℕ)) + ∑ i : Fin (T + 1), ((σ i : Fin (T + 1)) : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      generalize p * (i : ℕ) = q
      omega
    generalize T * (T + 1) / 2 = K at hm sum_fin_eq_triangular
    omega
  have hC : h ^ m ∣ (Matrix.of fun k j : Fin (T + 1) => c k j).det := by
    rw [Matrix.det_apply']
    refine Finset.dvd_sum fun σ _ => ?_
    refine Dvd.dvd.mul_left ?_ _
    refine (pow_dvd_pow h (hle σ)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by simpa using hc (σ i) i
  have h1 : h ^ m ∣ (∏ k, s k) * (iteration_coefficient_matrix p b T Q).det := by
    rw [det_bound_divisibility]
    exact hC.mul_right _
  exact relprime_prod_dvd_cancel m s Finset.univ (fun k _ => hs k) h1

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
