module
public import Proofs.no_points_zero_divisor
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

namespace derivation_lift_etale_smooth

universe w

open MvPolynomial

section Factorisation

variable {A σ : Type*} [CommRing A] [Finite σ]

noncomputable def finsupp_bounded_finset (σ : Type*) [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).toFinset

lemma mem_finsupp_bounded_iff {n : ℕ} {m : σ →₀ ℕ} :
    m ∈ finsupp_bounded_finset σ n ↔ (m.sum fun _ e => e) ≤ n := by
  simp only [finsupp_bounded_finset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

abbrev two_sided_index_type (σ : Type*) [Finite σ] (n : ℕ) : Type _ :=
  finsupp_bounded_finset σ n ⊕ finsupp_bounded_finset σ n

noncomputable def bivariate_monomial_poly (A σ : Type*) [CommRing A] [Finite σ] (n : ℕ)
    (side : finsupp_bounded_finset σ n → two_sided_index_type σ n) : MvPolynomial σ (MvPolynomial (two_sided_index_type σ n) A) :=
  ∑ m : finsupp_bounded_finset σ n, monomial (m : σ →₀ ℕ) (X (side m))

open Classical in
lemma bivariate_monomial_coeff (n : ℕ) (side : finsupp_bounded_finset σ n → two_sided_index_type σ n) (m : σ →₀ ℕ) :
    (bivariate_monomial_poly A σ n side).coeff m = if h : m ∈ finsupp_bounded_finset σ n then X (side ⟨m, h⟩) else 0 := by
  classical
  simp only [bivariate_monomial_poly, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      exact fun e => (hb (Subtype.ext e)).elim
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact (h b.2).elim

omit [Finite σ] in
lemma map_totalDegree_le_number_field_main_result {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

lemma bivariate_monomial_total_degree_le (n : ℕ) (side : finsupp_bounded_finset σ n → two_sided_index_type σ n) :
    (bivariate_monomial_poly A σ n side).totalDegree ≤ n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  exact (totalDegree_monomial_le _ _).trans (mem_finsupp_bounded_iff.1 m.2)

noncomputable def factorization_ideal (F : MvPolynomial σ A) (n : ℕ) :
    Ideal (MvPolynomial (two_sided_index_type σ n) A) :=
  Ideal.span (Set.range fun m =>
    (bivariate_monomial_poly A σ n Sum.inl * bivariate_monomial_poly A σ n Sum.inr - map C F).coeff m)

abbrev factorization_quotient (F : MvPolynomial σ A) (n : ℕ) : Type _ :=
  MvPolynomial (two_sided_index_type σ n) A ⧸ factorization_ideal F n

lemma factorization_quotient_gives_factorization {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A) (n : ℕ)
    (φ : factorization_quotient F n →ₐ[A] K) :
    ∃ G H : MvPolynomial σ K, G * H = map (algebraMap A K) F ∧ G.totalDegree ≤ n ∧
      H.totalDegree ≤ n := by
  set ψ : MvPolynomial (two_sided_index_type σ n) A →+* K :=
    (φ.comp (Ideal.Quotient.mkₐ A (factorization_ideal F n))).toRingHom
  refine ⟨map ψ (bivariate_monomial_poly A σ n Sum.inl), map ψ (bivariate_monomial_poly A σ n Sum.inr), ?_,
    (map_totalDegree_le_number_field_main_result _ _).trans (bivariate_monomial_total_degree_le _ _),
    (map_totalDegree_le_number_field_main_result _ _).trans (bivariate_monomial_total_degree_le _ _)⟩
  have h_fixes : ψ.comp C = algebraMap A K := by
    ext a
    exact (φ.comp (Ideal.Quotient.mkₐ A (factorization_ideal F n))).commutes a
  rw [← sub_eq_zero, ← map_mul, ← h_fixes, ← map_map, ← map_sub]
  ext m
  rw [coeff_map]
  have hm : (bivariate_monomial_poly A σ n Sum.inl * bivariate_monomial_poly A σ n Sum.inr - map C F).coeff m ∈
      factorization_ideal F n := Ideal.subset_span ⟨m, rfl⟩
  change φ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
  simp

lemma factorization_from_factorization {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A)
    (n : ℕ) (G H : MvPolynomial σ K) (hGH : G * H = map (algebraMap A K) F)
    (hG : G.totalDegree ≤ n) (hH : H.totalDegree ≤ n) :
    Nonempty (factorization_quotient F n →ₐ[A] K) := by
  classical
  set ψ : MvPolynomial (two_sided_index_type σ n) A →ₐ[A] K :=
    aeval (Sum.elim (fun m => G.coeff (m : σ →₀ ℕ)) (fun m => H.coeff (m : σ →₀ ℕ)))
  have key : ∀ (P : MvPolynomial σ K) (side : finsupp_bounded_finset σ n → two_sided_index_type σ n),
      P.totalDegree ≤ n → (∀ m, ψ (X (side m)) = P.coeff (m : σ →₀ ℕ)) →
      map ψ.toRingHom (bivariate_monomial_poly A σ n side) = P := by
    intro P side hP depth_bound_hypothesis
    ext m
    rw [coeff_map, bivariate_monomial_coeff]
    split_ifs with h
    · exact depth_bound_hypothesis _
    · symm
      by_contra kernel_nonzero
      exact h (mem_finsupp_bounded_iff.2 ((le_totalDegree (mem_support_iff.2 kernel_nonzero)).trans hP))
  have key_application := key G Sum.inl hG fun m => by simp [ψ]
  have key_application_2 := key H Sum.inr hH fun m => by simp [ψ]
  have h_fixes : ψ.toRingHom.comp C = algebraMap A K := by
    ext a
    simp
  refine ⟨Ideal.Quotient.liftₐ _ ψ fun x hx => ?_⟩
  have hle : factorization_ideal F n ≤ RingHom.ker ψ.toRingHom := by
    refine (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).2 ?_
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, map_sub, map_mul, key_application, key_application_2, map_map,
      h_fixes, hGH, sub_self]
    simp
  exact hle hx

end Factorisation

lemma unit_implies_zero_degree {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : IsUnit P) : P.totalDegree = 0 :=
  (isUnit_iff_totalDegree_of_isReduced.1 h).2

lemma positive_degree_not_unit {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : 0 < P.totalDegree) : ¬IsUnit P := fun hu => by
  rw [unit_implies_zero_degree hu] at h
  exact h.false

lemma zero_degree_nonzero_is_unit {K σ : Type*} [Field K] {P : MvPolynomial σ K} (h0 : P ≠ 0)
    (h : P.totalDegree = 0) : IsUnit P := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at h0 ⊢
  exact (Ne.isUnit fun hc => h0 (by rw [hc, C_0])).map C

lemma map_preserves_total_degree_derivation_lift_etale_smooth {A σ K : Type*} [CommRing A] [Field K] (f : A →+* K)
    (F : MvPolynomial σ A) (m : σ →₀ ℕ) (hm : (m.sum fun _ e => e) = F.totalDegree)
    (hc : f (F.coeff m) ≠ 0) : (map f F).totalDegree = F.totalDegree :=
  le_antisymm (map_totalDegree_le_number_field_main_result f F)
    (hm ▸ le_totalDegree (mem_support_iff.2 (by rwa [coeff_map])))

theorem irreducible_preserved_by_nonzero_coefficient {A σ : Type*} (Ω : Type*) [CommRing A] [Finite σ] [Field Ω]
    [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] (F : MvPolynomial σ A)
    (hF : Irreducible (MvPolynomial.map (algebraMap A Ω) F)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      Irreducible (MvPolynomial.map (algebraMap A k) F) := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective A Ω
  set d := F.totalDegree with hd
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF.ne_zero (map_zero _)
  obtain ⟨m, isderm_implies_homogeneity, hm⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF0)
    (fun s => s.sum fun _ e => e)
  have h_half_dim : (m.sum fun _ e => e) = d := hm.symm
  set c := F.coeff m
  have hc : c ≠ 0 := mem_support_iff.1 isderm_implies_homogeneity
  have h_mem_omega_3 : algebraMap A Ω c ≠ 0 := fun h => hc (hinj (by rw [h, map_zero]))
  have h_total_degree_eq_d : (map (algebraMap A Ω) F).totalDegree = d := map_preserves_total_degree_derivation_lift_etale_smooth _ F m h_half_dim h_mem_omega_3
  have moller_column_decomposition : 0 < d := by
    rw [← h_total_degree_eq_d, Nat.pos_iff_ne_zero]
    exact fun h => hF.not_isUnit (zero_degree_nonzero_is_unit hF.ne_zero h)
  have hempty : IsEmpty (factorization_quotient F (d - 1) →ₐ[A] Ω) := by
    refine ⟨fun φ => ?_⟩
    obtain ⟨G, H, hGH, hG, hH⟩ := factorization_quotient_gives_factorization F (d - 1) φ
    have h_min_spec : G ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, zero_mul])
    have h_alg_indep_apply : H ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, mul_zero])
    have hsum := totalDegree_mul_of_isDomain h_min_spec h_alg_indep_apply
    rw [hGH, h_total_degree_eq_d] at hsum
    rcases hF.isUnit_or_isUnit hGH.symm with hu | hu <;>
      · rw [unit_implies_zero_degree hu] at hsum
        omega
  obtain ⟨a₁, ha₁, h_zero_divisor⟩ := no_points_implies_zero_divisor A
    (factorization_quotient F (d - 1)) Ω hempty
  refine ⟨c * a₁, fun h => ?_, fun k _ _ hk => ?_⟩
  · have := congrArg (algebraMap A Ω) h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero h_mem_omega_3 (fun h' => ha₁ (hinj (by rw [h', map_zero]))) this
  rw [map_mul] at hk
  have h_pair_elim : algebraMap A k c ≠ 0 := left_ne_zero_of_mul hk
  have algebra_map_ne_zero : algebraMap A k a₁ ≠ 0 := right_ne_zero_of_mul hk
  have hdk : (map (algebraMap A k) F).totalDegree = d := map_preserves_total_degree_derivation_lift_etale_smooth _ F m h_half_dim h_pair_elim
  have hP0 : map (algebraMap A k) F ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdk
    omega
  refine ⟨positive_degree_not_unit (hdk ▸ moller_column_decomposition), fun G H hGH => ?_⟩
  by_contra kernel_nonzero
  rw [not_or] at kernel_nonzero
  have h_min_spec : G ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, zero_mul])
  have h_alg_indep_apply : H ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, mul_zero])
  have hsum := totalDegree_mul_of_isDomain h_min_spec h_alg_indep_apply
  rw [← hGH, hdk] at hsum
  have norm_pos_2 : G.totalDegree ≠ 0 := fun h => kernel_nonzero.1 (zero_degree_nonzero_is_unit h_min_spec h)
  have h_h_pos : H.totalDegree ≠ 0 := fun h => kernel_nonzero.2 (zero_degree_nonzero_is_unit h_alg_indep_apply h)
  obtain ⟨φ⟩ := factorization_from_factorization F (d - 1) G H hGH.symm (by omega) (by omega)
  apply algebra_map_ne_zero
  rw [← φ.commutes, h_zero_divisor, map_zero]

end derivation_lift_etale_smooth
