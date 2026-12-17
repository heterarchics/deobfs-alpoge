module
public import Proofs.dual_derivations_polynomial

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_derivations_frobenius
open MvPolynomial
open scoped NNReal

private theorem frobenius_expansion_mod_p_dual_derivations_frobenius {R ι : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (y : ι → R) : ∃ r, (∑ i ∈ s, y i) ^ p = ∑ i ∈ s, y i ^ p + p * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hp.ne_zero]⟩
  | insert a s ha ih =>
    obtain ⟨r₁, hr₁⟩ := ih
    obtain ⟨r₂, hr₂⟩ := exists_add_pow_prime_eq hp (y a) (∑ i ∈ s, y i)
    refine ⟨r₁ + y a * (∑ i ∈ s, y i) * r₂, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr₂, hr₁]
    ring

public theorem dual_polynomial_reduction_claim : dual_polynomial_reduction := by
  intro F _ _ s v g T P hconst hT h_coeff_product h_deg hunit log_height_division_bound total_coeff_degree hP
  classical
  have hp : s.p.Prime := s.prime
  have hvp : v (s.p : F) < 1 := by
    have h := hconst (s.p : dual_algebraic_closure_Q)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hmono : ∀ (m : Fin g →₀ ℕ) (a : dual_algebraic_closure_Q), v (aeval T (monomial m a)) ≤ s.v a := by
    intro m a
    rw [aeval_monomial, map_mul, hconst, Finsupp.prod, map_prod]
    calc s.v a * ∏ i ∈ m.support, v (T i ^ m i) ≤ s.v a * 1 := by
          gcongr
          exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hT i) _
      _ = s.v a := mul_one _
  choose N hN nf_exists using fun m => h_coeff_product (P.coeff m) (h_deg m)
  set p := s.p with poly_map_exists
  let e : (Fin g →₀ ℕ) → dual_algebraic_closure_Q := fun m => P.coeff m ^ p ^ (N m - 1)
  have h_coeff_pow : ∀ m, e m ^ p = P.coeff m ^ p ^ N m := fun m => by
    simp only [e]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (hN m)]
  have dominating_seq_bound : ∀ m, s.v (e m) ≤ 1 := fun m => by
    simp only [e]
    rw [map_pow]
    exact pow_le_one' (h_deg m) _
  let U := P.support.filter fun m => s.v (P.coeff m) = 1
  let pair_of_fin2 : (Fin g →₀ ℕ) → (Fin g →₀ ℕ) := fun m => Finsupp.mapRange (· / p) (Nat.zero_div p) m
  have half_r_s_eq : ∀ m ∈ U, p • pair_of_fin2 m = m := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    ext j
    simp only [pair_of_fin2, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (log_height_division_bound m hm' j)
  have hinj : ∀ m ∈ U, ∀ m' ∈ U, pair_of_fin2 m = pair_of_fin2 m' → m = m' := by
    intro m hm m' hm' h
    rw [← half_r_s_eq m hm, ← half_r_s_eq m' hm', h]
  let Q : MvPolynomial (Fin g) dual_algebraic_closure_Q := ∑ m ∈ U, monomial (pair_of_fin2 m) (e m)
  have one_minus_eps_commutes_with_ad : ∀ m', Q.coeff m' = ∑ m ∈ U, if pair_of_fin2 m = m' then e m else 0 := by
    intro m'
    simp only [Q, coeff_sum, coeff_monomial]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro m'
    rw [one_minus_eps_commutes_with_ad]
    refine s.v.map_sum_le fun m _ => ?_
    split_ifs
    · exact dominating_seq_bound m
    · rw [map_zero]
      exact zero_le_one
  · obtain ⟨m₀, hm₀⟩ := hunit
    have m0_in_u : m₀ ∈ U := Finset.mem_filter.2
      ⟨mem_support_iff.2 fun h => by rw [h, map_zero] at hm₀; exact zero_ne_one hm₀, hm₀⟩
    refine ⟨pair_of_fin2 m₀, ?_⟩
    rw [one_minus_eps_commutes_with_ad, Finset.sum_eq_single m₀ (fun m hm kernel_nonzero => if_neg fun h => kernel_nonzero (hinj m hm m₀ m0_in_u h))
      (fun h => absurd m0_in_u h), if_pos rfl]
    simp only [e]
    rw [map_pow, hm₀, one_pow]
  · refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_lt_iff (by simpa using total_coeff_degree)]
    intro m hm
    refine lt_of_le_of_lt (totalDegree_monomial_le _ _) ?_
    have mul_le_mul_right_8 : (m.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree (Finset.mem_filter.1 hm).1
    have hsum : ∑ j, m j = p * ∑ j, (m j / p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (Nat.mul_div_cancel' (log_height_division_bound m (Finset.mem_filter.1 hm).2 j)).symm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at mul_le_mul_right_8
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [pair_of_fin2, Finsupp.mapRange_apply, id]
    have h2 : 2 ≤ p := hp.two_le
    by_contra hcon
    push_neg at hcon
    nlinarith
  · have h_val_le_one : ∀ m, v (aeval T (monomial (pair_of_fin2 m) (e m))) ≤ 1 := fun m => (hmono _ _).trans (dominating_seq_bound m)
    let y : (Fin g →₀ ℕ) → v.integer := fun m => ⟨aeval T (monomial (pair_of_fin2 m) (e m)), h_val_le_one m⟩
    obtain ⟨r, hr⟩ := frobenius_expansion_mod_p_dual_derivations_frobenius hp U y
    have hr' : (aeval T Q) ^ p = ∑ m ∈ U, aeval T (monomial (pair_of_fin2 m) (e m)) ^ p + p * (r : F) := by
      have h := congrArg Subtype.val hr
      push_cast at h
      rw [show aeval T Q = ∑ m ∈ U, aeval T (monomial (pair_of_fin2 m) (e m)) from map_sum _ _ _]
      exact h
    have h_aeval_pow_eq : ∀ m ∈ U, aeval T (monomial (pair_of_fin2 m) (e m)) ^ p = aeval T (monomial m (e m ^ p)) := by
      intro m hm
      rw [← map_pow, monomial_pow, half_r_s_eq m hm]
    have h_product_factorization : aeval T P = ∑ m ∈ U, aeval T (monomial m (P.coeff m)) +
        ∑ m ∈ P.support.filter (fun m => ¬ s.v (P.coeff m) = 1), aeval T (monomial m (P.coeff m)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, Finset.sum_filter_add_sum_filter_not]
    have hdiff : aeval T Q ^ p = aeval T P + ((∑ m ∈ U, aeval T (monomial m (e m ^ p - P.coeff m)) +
        -∑ m ∈ P.support.filter (fun m => ¬ s.v (P.coeff m) = 1), aeval T (monomial m (P.coeff m))) +
        p * (r : F)) := by
      rw [hr', h_product_factorization, Finset.sum_congr rfl h_aeval_pow_eq]
      simp only [map_sub, Finset.sum_sub_distrib]
      ring
    have hlt : v (aeval T Q ^ p) < 1 := by
      rw [hdiff]
      refine v.map_add_lt hP (v.map_add_lt (v.map_add_lt ?_ ?_) ?_)
      · refine v.map_sum_lt one_ne_zero fun m _ => lt_of_le_of_lt (hmono _ _) ?_
        rw [h_coeff_pow]
        exact nf_exists m
      · rw [Valuation.map_neg]
        refine v.map_sum_lt one_ne_zero fun m hm => lt_of_le_of_lt (hmono _ _) ?_
        exact lt_of_le_of_ne (h_deg m) (Finset.mem_filter.1 hm).2
      · rw [map_mul]
        calc v (p : F) * v (r : F) ≤ v (p : F) * 1 := by gcongr; exact r.2
          _ < 1 := by rw [mul_one]; exact hvp
    rw [map_pow] at hlt
    by_contra h
    push_neg at h
    exact absurd hlt (not_lt.2 (one_le_pow₀ h))

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_derivations_frobenius
