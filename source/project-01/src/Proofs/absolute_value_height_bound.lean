module
public import Proofs.height_discriminant_bounds_3
import Proofs.height_degree_formula

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma abs_val_int_le_abs (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  have hn : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [v.map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using hn m

private lemma abs_val_monoid_prod_bound [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma abs_val_poly_eval_bound (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (abs_val_int_le_abs v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma abs_val_poly_eval_nonarch_bound {v : AbsoluteValue K ℝ} (ratio_le_sum_cross : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine ratio_le_sum_cross.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    ratio_le_sum_cross.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section global_stability_from_local

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma sup_abs_val_finite_mul_support {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma mul_height_bound_via_power {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (gauss_theta_result : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have lie_algebra_slice_axioms_bundle := sup_abs_val_finite_mul_support hx
  have normalized_ratio_power := sup_abs_val_finite_mul_support hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v ratio_le_sum_cross => Real.iSup_le (gauss_theta_result v ratio_le_sum_cross) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow lie_algebra_slice_axioms_bundle]
    exact finprod_le_finprod₀ normalized_ratio_power (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (lie_algebra_slice_axioms_bundle.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end global_stability_from_local

section Norm

variable {σ τ : Type*}

private def sum_abs_coeffs_bounded_complexity_framework (G : MvPolynomial σ ℤ) : ℝ := ∑ d ∈ G.support, |(G.coeff d : ℝ)|

private lemma poly_coeff_l1_norm_nonneg (G : MvPolynomial σ ℤ) : 0 ≤ sum_abs_coeffs_bounded_complexity_framework G :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (G : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : G.support ⊆ s) : sum_abs_coeffs_bounded_complexity_framework G = ∑ d ∈ s, |(G.coeff d : ℝ)| :=
  Finset.sum_subset hs fun d _ hd => by rw [MvPolynomial.notMem_support_iff.mp hd]; simp

private lemma nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (G H : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (G + H) ≤ sum_abs_coeffs_bounded_complexity_framework G + sum_abs_coeffs_bounded_complexity_framework H := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors G (Finset.subset_union_left (s₂ := H.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors H (Finset.subset_union_right (s₁ := G.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (G + H) support_add, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [show (G + H).coeff d = G.coeff d + H.coeff d by simp]
  push_cast
  exact abs_add_le _ _

private lemma coeff_norm_finset_sum_le {ι : Type*} (s : Finset ι) (G : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, G i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (add_le_add le_rfl ih)

private lemma poly_coeff_l1_norm_monomial_le (m : σ →₀ ℕ) (a : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial m a) ≤ |(a : ℝ)| := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors _ support_monomial_subset]
  simp

private lemma norm_mul_le_gaussian_theta_transformations (G H : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (G * H) ≤ sum_abs_coeffs_bounded_complexity_framework G * sum_abs_coeffs_bounded_complexity_framework H := by
  conv_lhs => rw [G.as_sum, H.as_sum, Finset.sum_mul_sum]
  refine (coeff_norm_finset_sum_le _ _).trans ?_
  rw [sum_abs_coeffs_bounded_complexity_framework, sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun d _ => (coeff_norm_finset_sum_le _ _).trans
    (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial]
  refine (poly_coeff_l1_norm_monomial_le _ _).trans (le_of_eq ?_)
  push_cast
  rw [abs_mul]

private lemma norm_rename_le_gaussian_theta_transformations (f : σ → τ) (G : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (rename f G) ≤ sum_abs_coeffs_bounded_complexity_framework G := by
  conv_lhs => rw [G.as_sum, map_sum]
  refine (coeff_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact poly_coeff_l1_norm_monomial_le _ _

private lemma norm_X_pow_le_one_gaussian_theta_transformations (s : σ) (i : ℕ) : sum_abs_coeffs_bounded_complexity_framework (X s ^ i : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  simpa using poly_coeff_l1_norm_monomial_le (Finsupp.single s i) (1 : ℤ)

private lemma norm_weighted_homogeneous_component_le (w : σ → ℕ) (m : ℕ)
    (G : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (weightedHomogeneousComponent w m G) ≤ sum_abs_coeffs_bounded_complexity_framework G := by
  have hs : (weightedHomogeneousComponent w m G).support ⊆ G.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd
    · exact MvPolynomial.mem_support_iff.mpr hd
    · exact absurd rfl hd
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors _ hs, sum_abs_coeffs_bounded_complexity_framework]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private lemma norm_bound_by_coeff_and_degree [Fintype σ] (G : MvPolynomial σ ℤ) {M D : ℕ}
    (hc : ∀ d, |G.coeff d| ≤ M) (hd : ∀ d ∈ G.support, ∀ i, d i ≤ D) :
    sum_abs_coeffs_bounded_complexity_framework G ≤ M * (D + 1) ^ Fintype.card σ := by
  classical
  let S : Finset (σ →₀ ℕ) := (Fintype.piFinset fun _ : σ => Finset.range (D + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding
  have hS : G.support ⊆ S := by
    intro d d_hyp
    simp only [S, Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset, Finset.mem_range,
      Finsupp.equivFunOnFinite_apply]
    exact fun i => Nat.lt_succ_of_le (hd d d_hyp i)
  have hcard : S.card = (D + 1) ^ Fintype.card σ := by simp [S, Fintype.card_piFinset]
  calc sum_abs_coeffs_bounded_complexity_framework G ≤ ∑ _d ∈ S, (M : ℝ) := by
        rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors G hS]
        exact Finset.sum_le_sum fun d _ => by exact_mod_cast hc d
    _ = M * (D + 1) ^ Fintype.card σ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

private lemma support_exponent_le_total_degree_polynomial_l1_norm_height {G : MvPolynomial σ ℤ} {d : σ →₀ ℕ} (hd : d ∈ G.support)
    (i : σ) : d i ≤ G.totalDegree :=
  (Finsupp.le_degree i d).trans (le_totalDegree hd)

end Norm

section Cone

variable (𝒞 : Cone)

private lemma finsupp_weight_sum_decomposition (d : 𝒞.θ ⊕ 𝒞.η →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => 1) 𝒞.wt) d =
      ∑ a, d (.inl a) + ∑ b, d (.inr b) * 𝒞.wt b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [smul_eq_mul]

private lemma division_remainder_weighted_homogeneous (b : 𝒞.η) (q : Polynomial (MvPolynomial 𝒞.θ ℤ))
    (hq : q.Monic) (h_q_bound_4 : q.eval₂ (rename Sum.inl).toRingHom (X (.inr b)) ∈ 𝒞.I) :
    ∃ R : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, X (.inr b) ^ q.natDegree + R ∈ 𝒞.I ∧
      R.IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (q.natDegree * 𝒞.wt b) ∧
      (∀ d ∈ R.support, d (.inr b) < q.natDegree ∧ ∀ b', b' ≠ b → d (.inr b') = 0) ∧
      sum_abs_coeffs_bounded_complexity_framework R ≤ ∑ i ∈ Finset.range q.natDegree, sum_abs_coeffs_bounded_complexity_framework (q.coeff i) := by
  classical
  set ω : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt with hω
  set n := q.natDegree
  set E := q.eval₂ (rename Sum.inl).toRingHom (X (.inr b) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  have h_span_bound : (X (.inr b) ^ n : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ).IsWeightedHomogeneous ω
      (n * 𝒞.wt b) := by
    rw [X_pow_eq_monomial]
    apply isWeightedHomogeneous_monomial
    simp [ω, Finsupp.weight_apply, Finsupp.sum_single_index]
  have hE : E - X (.inr b) ^ n =
      ∑ i ∈ Finset.range n, rename Sum.inl (q.coeff i) * X (.inr b) ^ i := by
    have h := congrArg
      (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (.inr b) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
      hq.as_sum
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h
    rw [show E = _ from h, add_sub_cancel_left]
    rfl
  refine ⟨weightedHomogeneousComponent ω (n * 𝒞.wt b) (E - X (.inr b) ^ n), ?_,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_, ?_⟩
  · have := 𝒞.adjusted_value E h_q_bound_4 (n * 𝒞.wt b)
    rwa [show E = (E - X (.inr b) ^ n) + X (.inr b) ^ n by ring, map_add,
      h_span_bound.weightedHomogeneousComponent_same, add_comm] at this
  · intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd with hw
    · rw [hE, coeff_sum] at hd
      obtain ⟨i, hi, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [X_pow_eq_monomial, coeff_mul_monomial'] at kernel_nonzero
      split_ifs at kernel_nonzero with hle
      · have hmem : d - Finsupp.single (Sum.inr b) i ∈ (rename Sum.inl (q.coeff i)).support :=
          MvPolynomial.mem_support_iff.mpr (by simpa using kernel_nonzero)
        rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hmem
        obtain ⟨u, -, hu⟩ := hmem
        have key : ∀ b', d (.inr b') - Finsupp.single (Sum.inr b) i (.inr b') = 0 := fun b' => by
          rw [← Finsupp.tsub_apply, ← hu, Finsupp.mapDomain_of_notMem_range]
          simp
        have hib : i ≤ d (.inr b) := by simpa using hle (Sum.inr b)
        have opaque_X_property_from_group_data : i < n := Finset.mem_range.mp hi
        refine ⟨?_, fun b' hb' => ?_⟩
        · have := key b
          simp at this
          omega
        · have := key b'
          simpa [Finsupp.single_apply, Ne.symm hb'] using this
      · exact absurd rfl kernel_nonzero
    · exact absurd rfl hd
  · refine (norm_weighted_homogeneous_component_le _ _ _).trans ?_
    rw [hE]
    refine (coeff_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_mul_le_gaussian_theta_transformations _ _).trans ?_
    calc sum_abs_coeffs_bounded_complexity_framework (rename Sum.inl (q.coeff i)) * sum_abs_coeffs_bounded_complexity_framework (X (Sum.inr b) ^ i :
          MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ≤ sum_abs_coeffs_bounded_complexity_framework (q.coeff i) * 1 :=
          mul_le_mul (norm_rename_le_gaussian_theta_transformations _ _) (norm_X_pow_le_one_gaussian_theta_transformations _ _) (poly_coeff_l1_norm_nonneg _)
            (poly_coeff_l1_norm_nonneg _)
      _ = sum_abs_coeffs_bounded_complexity_framework (q.coeff i) := mul_one _

end Cone

section Bounds

variable (𝒞 : Cone) {K : Type*} [Field K]

private lemma aeval_bound_single_eta (v : AbsoluteValue K ℝ) {κ : ℝ} (x : 𝒞.θ ⊕ 𝒞.η → K) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : ∀ a, v (x (.inl a)) ≤ μ) (b : 𝒞.η) (n : ℕ)
    (R : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (r_nonneg : aeval x (X (.inr b) ^ n + R) = 0)
    (h_choose_r : R.IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (n * 𝒞.wt b))
    (hRs : ∀ d ∈ R.support, d (.inr b) < n ∧ ∀ b', b' ≠ b → d (.inr b') = 0)
    (hsum : ∀ β, 0 ≤ β → (∀ d ∈ R.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
      v (aeval x R) ≤ κ * β) :
    v (x (.inr b)) ≤ max 1 κ * μ ^ 𝒞.wt b := by
  set w := 𝒞.wt b
  set x_var_high := v (x (.inr b)) with hyv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    have hR : R = 0 := by
      rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      have := (hRs d hd).1
      omega
    simp [hR, hn] at r_nonneg
  have hy : x_var_high ^ n = v (aeval x R) := by
    rw [map_add, map_pow, aeval_X, add_eq_zero_iff_eq_neg] at r_nonneg
    rw [hyv, ← map_pow, r_nonneg, AbsoluteValue.map_neg]
  by_cases hle : x_var_high ≤ μ ^ w
  · exact hle.trans (le_mul_of_one_le_left (pow_nonneg hμ0 _) (le_max_left _ _))
  rw [not_le] at hle
  have hy0 : 0 < x_var_high := lt_of_le_of_lt (pow_nonneg hμ0 _) hle
  have log_height_bound_2 : ∀ d ∈ R.support, v (∏ i ∈ d.support, x i ^ d i) ≤ μ ^ w * x_var_high ^ (n - 1) := by
    intro d hd
    obtain ⟨hk, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := hRs d hd
    have hwt : ∑ a, d (.inl a) + d (.inr b) * w = n * w := by
      have := h_choose_r (MvPolynomial.mem_support_iff.mp hd)
      rw [finsupp_weight_sum_decomposition] at this
      rw [← this, Fintype.sum_eq_single b (fun b' hb' => by rw [house_zero_eq_zero_house_function_and_theta_polynomials b' hb', zero_mul])]
    let ρ : 𝒞.θ ⊕ 𝒞.η → ℝ := Sum.elim (fun _ => μ) (fun b' => v (x (.inr b')))
    refine (abs_val_monoid_prod_bound v (ρ := ρ) (fun i => ?_) d).trans ?_
    · cases i with
      | inl a => exact hμ a
      | inr b' => exact le_rfl
    rw [Fintype.prod_sum_type, Fintype.prod_eq_single b (fun b' hb' => by simp [house_zero_eq_zero_house_function_and_theta_polynomials b' hb'])]
    simp only [ρ, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum]
    set k := d (.inr b)
    have hs : ∑ a, d (.inl a) = w * (n - k) := by
      rw [Nat.mul_sub, mul_comm w n, mul_comm w k]
      omega
    obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
    rw [hs, pow_mul, hj, pow_succ', mul_assoc]
    gcongr
    calc (μ ^ w) ^ j * x_var_high ^ k ≤ x_var_high ^ j * x_var_high ^ k := by gcongr
      _ = x_var_high ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have h1 := hsum _ (mul_nonneg (pow_nonneg hμ0 _) (pow_nonneg hy0.le _)) log_height_bound_2
  rw [← hy] at h1
  have h2 : x_var_high * x_var_high ^ (n - 1) ≤ (κ * μ ^ w) * x_var_high ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
    linarith
  have h3 := le_of_mul_le_mul_right h2 (pow_pos hy0 _)
  exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hμ0 _))

private lemma aeval_bound_W_f (v : AbsoluteValue K ℝ) {κ c μ : ℝ} (hc : 1 ≤ c) (hμ0 : 0 ≤ μ)
    (x : 𝒞.θ ⊕ 𝒞.η → K) (hμ : ∀ a, v (x (.inl a)) ≤ μ)
    (hy : ∀ b, v (x (.inr b)) ≤ c * μ ^ 𝒞.wt b) (f : 𝒞.Φ)
    (hsum : ∀ β, 0 ≤ β → (∀ d ∈ (𝒞.W f).support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
      v (aeval x (𝒞.W f)) ≤ κ * β) :
    v (aeval x (𝒞.W f)) ≤ κ * (c ^ (𝒞.W f).totalDegree * μ ^ 𝒞.k₁) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine hsum _ (by positivity) fun d hd => ?_
  let ρ : 𝒞.θ ⊕ 𝒞.η → ℝ := Sum.elim (fun _ => μ) (fun b => c * μ ^ 𝒞.wt b)
  refine (abs_val_monoid_prod_bound v (ρ := ρ) (fun i => ?_) d).trans ?_
  · cases i with
    | inl a => exact hμ a
    | inr b => exact hy b
  have hwt := (𝒞.is_weighted_homogeneous_2 f) (MvPolynomial.mem_support_iff.mp hd)
  rw [finsupp_weight_sum_decomposition] at hwt
  have total_coeff_degree := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at total_coeff_degree
  rw [Fintype.prod_sum_type]
  simp only [ρ, Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← pow_mul]
  have e : ∑ b, 𝒞.wt b * d (.inr b) = ∑ b, d (.inr b) * 𝒞.wt b :=
    Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [e]
  calc μ ^ (∑ a, d (.inl a)) * (c ^ (∑ b, d (.inr b)) * μ ^ (∑ b, d (.inr b) * 𝒞.wt b))
      = c ^ (∑ b, d (.inr b)) * μ ^ 𝒞.k₁ := by rw [← hwt, pow_add]; ring
    _ ≤ c ^ (𝒞.W f).totalDegree * μ ^ 𝒞.k₁ := by
      gcongr
      omega

end Bounds

private lemma mulHeight_algebraMap_pow_finrank {L L' ι : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] [Finite ι] (t : ι → L) :
    mulHeight (fun a => algebraMap L L' (t a)) = mulHeight t ^ finrank L L' := by
  let e := Finite.equivFin ι
  have h1 : (fun a => algebraMap L L' (t a)) =
      (fun i => algebraMap L L' ((t ∘ e.symm) i)) ∘ e := by
    funext a
    simp
  rw [h1, mulHeight_comp_equiv, bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions.mul_height_degree, mulHeight_comp_equiv]

private lemma logHeight_bound_cone (𝒞 : Cone) (n : 𝒞.η → ℕ)
    (R : 𝒞.η → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (hRI : ∀ b, X (.inr b) ^ n b + R b ∈ 𝒞.I)
    (h_choose_r : ∀ b, (R b).IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (n b * 𝒞.wt b))
    (hRs : ∀ b, ∀ d ∈ (R b).support, d (.inr b) < n b ∧ ∀ b', b' ≠ b → d (.inr b') = 0)
    {c B : ℝ} (hc : 1 ≤ c) (hB : 1 ≤ B) (h_coeff_bounded_2 : ∀ b, sum_abs_coeffs_bounded_complexity_framework (R b) ≤ c)
    (coeff_sum_bounded : ∀ f, sum_abs_coeffs_bounded_complexity_framework (𝒞.W f) * c ^ (𝒞.W f).totalDegree ≤ B)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) :
    logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L' ≤
      𝒞.k₁ * logHeight t / finrank ℚ L + Real.log B := by
  set x := 𝒞.cone_combined_map t y with hx
  set t' : 𝒞.θ → L' := fun a => algebraMap L L' (t a) with ht'
  set z : 𝒞.Φ → L' := fun f => aeval x (𝒞.W f) with hz
  have hloc : ∀ (v : AbsoluteValue L' ℝ) (κ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → ℝ) (c' : ℝ),
      1 ≤ c' → (∀ b, κ (R b) ≤ c') →
      (∀ G β, 0 ≤ β → (∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
        v (aeval x G) ≤ κ G * β) →
      ∀ f, v (z f) ≤ κ (𝒞.W f) * (c' ^ (𝒞.W f).totalDegree * (⨆ a, v (t' a)) ^ 𝒞.k₁) := by
    intro v κ c' hc' h_coeff_5 hsum f
    have hμ0 : 0 ≤ ⨆ a, v (t' a) := Real.iSup_nonneg_of_nonnegHomClass v _
    have hμ : ∀ a, v (x (.inl a)) ≤ ⨆ a, v (t' a) := fun a => Finite.le_ciSup (fun a => v (t' a)) a
    have hy : ∀ b, v (x (.inr b)) ≤ c' * (⨆ a, v (t' a)) ^ 𝒞.wt b := fun b =>
      (aeval_bound_single_eta 𝒞 v x hμ0 hμ b (n b) (R b) (hI _ (hRI b)) (h_choose_r b) (hRs b) (hsum (R b))).trans
        (mul_le_mul_of_nonneg_right (max_le hc' (h_coeff_5 b)) (pow_nonneg hμ0 _))
    exact aeval_bound_W_f 𝒞 v hc' hμ0 x hμ hy f (hsum (𝒞.W f))
  have gauss_theta_result : ∀ v : AbsoluteValue L' ℝ, ∀ f, v (z f) ≤ B * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by
    intro v f
    have h := hloc v sum_abs_coeffs_bounded_complexity_framework c hc h_coeff_bounded_2 (fun G β _ h => abs_val_poly_eval_bound v G x h) f
    have hμ0 : 0 ≤ ⨆ a, v (t' a) := Real.iSup_nonneg_of_nonnegHomClass v _
    calc v (z f) ≤ sum_abs_coeffs_bounded_complexity_framework (𝒞.W f) * (c ^ (𝒞.W f).totalDegree * (⨆ a, v (t' a)) ^ 𝒞.k₁) := h
      _ = (sum_abs_coeffs_bounded_complexity_framework (𝒞.W f) * c ^ (𝒞.W f).totalDegree) * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by ring
      _ ≤ B * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by gcongr; exact coeff_sum_bounded f
  have hnon : ∀ v : AbsoluteValue L' ℝ, IsNonarchimedean v → ∀ f,
      v (z f) ≤ (⨆ a, v (t' a)) ^ 𝒞.k₁ := by
    intro v ratio_le_sum_cross f
    have h := hloc v (fun _ => 1) 1 le_rfl (fun _ => le_rfl)
      (fun G β hβ h => by rw [one_mul]; exact abs_val_poly_eval_nonarch_bound ratio_le_sum_cross G x hβ h) f
    simpa using h
  have tower_degree_lower_bound : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_finrank_pos_6 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have log_b_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB
  by_cases ht : t = 0
  · have h0 : ∀ v : AbsoluteValue L' ℝ, (⨆ a, v (t' a)) ^ 𝒞.k₁ ≤ 1 := by
      intro v
      have : ∀ a, v (t' a) = 0 := fun a => by simp [ht', ht]
      simp only [this, Real.iSup_const_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    have h := mul_height_bound_via_power (x := fun _ : Unit => (1 : L'))
      (fun h => one_ne_zero (congr_fun h ())) z 0 hB
      (fun v _ f => by simpa using (gauss_theta_result v f).trans (mul_le_of_le_one_right (by linarith) (h0 v)))
      (fun v ratio_le_sum_cross f => by
        simpa using (hnon v (AdmissibleAbsValues.isNonarchimedean v ratio_le_sum_cross) f).trans (h0 v))
    rw [pow_zero, mul_one, totalWeight_eq_finrank] at h
    have h_eval_vanishes : logHeight z ≤ finrank ℚ L' * Real.log B := by
      rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
      exact Real.log_le_log (mulHeight_pos _) h
    rw [ht, logHeight_zero, mul_zero, zero_div, zero_add, div_le_iff₀ h_finrank_pos_6]
    linarith
  · have h_t_prime_ne_zero : t' ≠ 0 := fun h => ht (funext fun a =>
      (algebraMap L L').injective (by simpa [ht'] using congr_fun h a))
    have h := mul_height_bound_via_power h_t_prime_ne_zero z 𝒞.k₁ hB (fun v _ f => gauss_theta_result v f)
      (fun v ratio_le_sum_cross f => hnon v (AdmissibleAbsValues.isNonarchimedean v ratio_le_sum_cross) f)
    rw [totalWeight_eq_finrank, ht', mulHeight_algebraMap_pow_finrank] at h
    have h_eval_vanishes : logHeight z ≤
        finrank ℚ L' * Real.log B + 𝒞.k₁ * (finrank L L' * logHeight t) := by
      rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
      calc _ ≤ Real.log (B ^ finrank ℚ L' * (mulHeight t ^ finrank L L') ^ 𝒞.k₁) :=
            Real.log_le_log (mulHeight_pos _) h
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow]
    rw [div_le_iff₀ h_finrank_pos_6]
    have e : (𝒞.k₁ * logHeight t / finrank ℚ L + Real.log B) * finrank ℚ L' =
        finrank ℚ L' * Real.log B + 𝒞.k₁ * (finrank L L' * logHeight t) := by
      rw [hfin]
      field_simp
      ring
    linarith

private def height_bound_expression_gaussian_theta_transformations (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

private theorem primrec2_pow_gaussian_theta_transformations : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_height_bound_expression_gaussian_theta_transformations : Computable height_bound_expression_gaussian_theta_transformations := by
  have ha : Primrec fun N : ℕ => N * (N + 1) ^ (2 * N) :=
    Primrec.nat_mul.comp Primrec.id (primrec2_pow_gaussian_theta_transformations.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  exact (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp ha
    (primrec2_pow_gaussian_theta_transformations.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.id ha)) Primrec.id))).to_comp

public theorem main_theorem_gaussian_theta_transformations_2 : exists_computable_growth_gaussian_theta_transformations_2 := by
  refine ⟨height_bound_expression_gaussian_theta_transformations, computable_height_bound_expression_gaussian_theta_transformations, ?_⟩
  intro 𝒞 N hN L L' _ _ _ _ _ t y hI
  obtain ⟨-, q, -, -, -, hq, hθ, hη, -, -, -, -, hW, -, -⟩ := hN
  choose R hRI h_choose_r hRs hRA using fun b => division_remainder_weighted_homogeneous 𝒞 b (q b) (hq b).1 (hq b).2.1
  set a : ℝ := N * (N + 1) ^ (2 * N) with ha
  have valuation_bound_submodule : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ N + 1 := by linarith
  have ha0 : 0 ≤ a := by positivity
  have h_coeff_bounded : ∀ b k, sum_abs_coeffs_bounded_complexity_framework ((q b).coeff k) ≤ a := by
    intro b k
    obtain ⟨total_coeff_degree, h_deg⟩ := (hq b).2.2.2 k
    refine (norm_bound_by_coeff_and_degree _ (M := N) (D := N) h_deg
      (fun d hd i => (support_exponent_le_total_degree_polynomial_l1_norm_height hd i).trans total_coeff_degree)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) valuation_bound_submodule
  have h_complexity_bound : ∀ f, sum_abs_coeffs_bounded_complexity_framework (𝒞.W f) ≤ a := by
    intro f
    refine (norm_bound_by_coeff_and_degree _ (M := N) (D := N) (hW f).2
      (fun d hd i => (support_exponent_le_total_degree_polynomial_l1_norm_height hd i).trans (hW f).1)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by rw [Fintype.card_sum]; omega)) valuation_bound_submodule
  set c : ℝ := 1 + N * a with h_c_def
  have hc : 1 ≤ c := by linarith [mul_nonneg valuation_bound_submodule ha0]
  have h_coeff_bounded_2 : ∀ b, sum_abs_coeffs_bounded_complexity_framework (R b) ≤ c := by
    intro b
    refine (hRA b).trans ?_
    calc ∑ i ∈ Finset.range (q b).natDegree, sum_abs_coeffs_bounded_complexity_framework ((q b).coeff i)
        ≤ ∑ _i ∈ Finset.range (q b).natDegree, a := Finset.sum_le_sum fun i _ => h_coeff_bounded b i
      _ = (q b).natDegree * a := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ N * a := by gcongr; exact_mod_cast (hq b).2.2.1
      _ ≤ c := by linarith
  have h_bound_exponent_eq : (height_bound_expression_gaussian_theta_transformations N : ℝ) = 1 + a * c ^ N := by
    rw [h_c_def, ha, height_bound_expression_gaussian_theta_transformations]
    push_cast
    ring
  have pow_le_house_pow : 0 ≤ a * c ^ N := mul_nonneg ha0 (pow_nonneg (zero_le_one.trans hc) N)
  have hB : 1 ≤ (height_bound_expression_gaussian_theta_transformations N : ℝ) := by rw [h_bound_exponent_eq]; linarith
  have coeff_sum_bounded : ∀ f, sum_abs_coeffs_bounded_complexity_framework (𝒞.W f) * c ^ (𝒞.W f).totalDegree ≤ height_bound_expression_gaussian_theta_transformations N := by
    intro f
    rw [h_bound_exponent_eq]
    have := mul_le_mul (h_complexity_bound f) (pow_le_pow_right₀ hc (hW f).1)
      (pow_nonneg (zero_le_one.trans hc) _) ha0
    linarith
  have h := logHeight_bound_cone 𝒞 (fun b => (q b).natDegree) R hRI h_choose_r hRs hc hB h_coeff_bounded_2
    coeff_sum_bounded L L' t y hI
  have nonvanishing_log_representation : Real.log (height_bound_expression_gaussian_theta_transformations N) ≤ height_bound_expression_gaussian_theta_transformations N :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
