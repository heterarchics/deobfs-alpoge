module
public import Proofs.transcendence_setup
public import Proofs.poly_eval_and_good_basis

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace integral_element_polynomial_decomposition

theorem independent_aeval_powers {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
    [Algebra k Ω] [IsScalarTower k K Ω]
    (halg : ∀ c : K, IsAlgebraic k c → c ∈ Set.range (algebraMap k K)) {α : Ω} (hα : IsIntegral k α)
    (c : ℕ → K) (h0 : ∑ i ∈ Finset.range (minpoly k α).natDegree, algebraMap K Ω (c i) * α ^ i = 0) :
    ∀ i < (minpoly k α).natDegree, c i = 0 := by
  classical
  set n := (minpoly k α).natDegree
  let R : Polynomial K := ∑ i ∈ Finset.range n, Polynomial.monomial i (c i)
  have h_transform_set_2 : ∀ i, R.coeff i = if i < n then c i else 0 := by
    intro i
    simp only [R, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range n) i c]
    simp [Finset.mem_range]
  have r_nonneg : Polynomial.aeval α R = 0 := by
    simpa [R, map_sum, Polynomial.aeval_monomial] using h0
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  obtain ⟨i, hi, hci⟩ := kernel_nonzero
  have r_exists_3 : R ≠ 0 := fun h => hci (by
    have := h_transform_set_2 i
    rw [h, Polynomial.coeff_zero, if_pos hi] at this
    exact this.symm)
  have h_sign_order_bounds : R.natDegree < n := by
    rw [Polynomial.natDegree_lt_iff_degree_lt r_exists_3, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [h_transform_set_2, if_neg (by omega)]
  have h_is_integral_10 : IsIntegral K α := hα.tower_top
  have hdvd := minpoly.dvd_map_of_isScalarTower k K α
  obtain ⟨g, hg⟩ := Polynomial.mem_lifts _ |>.1 ((Polynomial.lifts_iff_coeff_lifts (minpoly K α)).2 fun m =>
    halg _ (Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hα) (minpoly.monic h_is_integral_10) hdvd m).isAlgebraic)
  have hg0 : Polynomial.aeval α g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, hg, minpoly.aeval]
  have hgne : g ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hg
    exact minpoly.ne_zero h_is_integral_10 hg.symm
  have h1 : n ≤ g.natDegree := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k α hgne hg0)
  have h2 : g.natDegree = (minpoly K α).natDegree := by
    rw [← hg, Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective]
  have h3 : (minpoly K α).natDegree ≤ R.natDegree :=
    Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K α r_exists_3 r_nonneg)
  omega

theorem mvpoly_adjoin_decomposition {k E σ : Type} [Field k] [Field E] [Algebra k E] {α : E} (hα : IsIntegral k α)
    (q : MvPolynomial σ E) (hq : ∀ d, q.coeff d ∈ IntermediateField.adjoin k {α}) :
    ∃ Q : ℕ → MvPolynomial σ k, (∀ i, (Q i).support ⊆ q.support) ∧
      q = ∑ i ∈ Finset.range (minpoly k α).natDegree, C (α ^ i) * map (algebraMap k E) (Q i) := by
  classical
  have coefficients_realizable_as_mvpolynomials : ∀ d, ∃ h : Polynomial k, Polynomial.aeval α h = q.coeff d := by
    intro d
    have hd := hq d
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨h, hh⟩ := hd
    exact ⟨h, hh⟩
  choose h hh using coefficients_realizable_as_mvpolynomials
  let Q : ℕ → MvPolynomial σ k := fun i => ∑ d ∈ q.support, monomial d ((h d %ₘ minpoly k α).coeff i)
  have one_minus_eps_commutes_with_ad : ∀ i d, (Q i).coeff d = if d ∈ q.support then (h d %ₘ minpoly k α).coeff i else 0 := by
    intro i d
    simp only [Q, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' q.support d _
  refine ⟨Q, fun i d hd => ?_, ?_⟩
  · rw [mem_support_iff, one_minus_eps_commutes_with_ad] at hd
    by_contra hds
    exact hd (if_neg hds)
  · ext d
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map, one_minus_eps_commutes_with_ad]
    by_cases hds : d ∈ q.support
    · simp only [if_pos hds]
      rw [← hh d, ← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval k α),
        Polynomial.aeval_eq_sum_range'
          (Polynomial.natDegree_modByMonic_lt _ (minpoly.monic hα) (minpoly.ne_one k α))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
    · simp only [if_neg hds, map_zero, mul_zero, Finset.sum_const_zero]
      simpa using hds

end integral_element_polynomial_decomposition

theorem number_field_setup.existence_of_special_extension_derivation_height_main (hC : divisibility_closure_condition) (S : number_field_setup) {K : Type} [Field K]
    [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K} (hgen : S.ω.good_point_condition_good_points_derivations o ζ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.pointed_stalk_hom K₀), S.is_denominator Z ∧ S.lifted_data_construction Z = Set.univ := by
  classical
  obtain ⟨opaque_X_property_from_group_data, hadj, cubic_diophantine_bound_for_helper_fn⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ζ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ζ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ζ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ζ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have h_val_bound_8 : S.ω.base_point_condition o fun l => ι (ζ l) :=
    ⟨opaque_X_property_from_group_data.1, show ι (ζ o) = 1 by rw [opaque_X_property_from_group_data.2.1, map_one], fun i => by
      rw [derivation_extension_and_dependence.aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings, opaque_X_property_from_group_data.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.pointed_stalk_hom K₁, P.compatibility_condition_extension_data_boundedness fun l => ι (ζ l) :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_val_bound_8.2.2 ⟨o, opaque_X_property_from_group_data.1, by rw [h_val_bound_8.2.1]; exact one_ne_zero⟩
  have h_integral_mod_ideal : S.is_denominator P := by
    refine ⟨o, _, h_val_bound_8, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.pointed_stalk_hom S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hP (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
    rw [hx, derivation_extension_and_dependence.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu),
      derivation_extension_and_dependence.aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings, map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact cubic_diophantine_bound_for_helper_fn S.E p q m hq h0
  obtain ⟨H, hH, l_prime_exists⟩ := derivation_extension_and_dependence.galois_stable_subgroup S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.lifted_data_construction P, S.base_tag_true τ p ∈ S.lifted_data_construction P := by
    rw [hH]
    exact l_prime_exists
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => derivation_extension_and_dependence.adjoin_membership_in_base_field S hstab ι opaque_X_property_from_group_data hadj hP hc
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, inferInstance, P, h_integral_mod_ideal,
    Set.eq_univ_of_forall fun p => ?_⟩
  intro q e hq h0
  obtain ⟨u, hu, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hP (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hx, derivation_extension_and_dependence.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)] at h0
  have h2 : aeval (fun l => algebraMap K Ω (ζ l)) q = 0 := by
    have h := congrArg K₁.val h0
    rw [map_zero, ← derivation_extension_and_dependence.aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings] at h
    exact h
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  let A : IntermediateField S.k S.E := IntermediateField.adjoin S.k (q.coeffs : Set S.E)
  haveI : FiniteDimensional S.k A :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element S.k A
  have norm_bound_3 : IntermediateField.adjoin S.k {(α₀ : S.E)} = A := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congr_arg IntermediateField.lift hα₀
  have h_all_integral : IsIntegral S.k (α₀ : S.E) := Algebra.IsIntegral.isIntegral _
  have hcoeff : ∀ d, q.coeff d ∈ IntermediateField.adjoin S.k {(α₀ : S.E)} := by
    intro d
    rw [norm_bound_3]
    by_cases hd : q.coeff d = 0
    · rw [hd]
      exact A.zero_mem
    · exact IntermediateField.subset_adjoin _ _ (coeff_mem_coeffs d hd)
  obtain ⟨Q, hQs, hQ⟩ := integral_element_polynomial_decomposition.mvpoly_adjoin_decomposition h_all_integral q hcoeff
  have log_height_bound_2 : ∀ i, (Q i).IsHomogeneous e := fun i d hd =>
    hq (mem_support_iff.1 (hQs i (mem_support_iff.2 hd)))
  have heval : ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (x : Fin (S.r + 1) → L), aeval x q = ∑ i ∈ Finset.range (minpoly S.k (α₀ : S.E)).natDegree,
        algebraMap S.E L ((α₀ : S.E) ^ i) * aeval x (Q i) := by
    intro L _ _ _ _ x
    conv_lhs => rw [hQ]
    simp only [map_sum, map_mul, aeval_C, aeval_map_algebraMap]
  have h_aeval_zero_11 : ∀ i < (minpoly S.k (α₀ : S.E)).natDegree, aeval ζ (Q i) = 0 := by
    have is_integral_j : IsIntegral S.k (j α₀) := h_all_integral.map j
    have total_coeff_degree : minpoly S.k (j α₀) = minpoly S.k (α₀ : S.E) := minpoly.algHom_eq j j.injective _
    have h3 := integral_element_polynomial_decomposition.independent_aeval_powers halg is_integral_j (fun i => aeval ζ (Q i)) (by
      rw [total_coeff_degree, ← h2, heval Ω]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : aeval (fun l => algebraMap K Ω (ζ l)) (Q i) = algebraMap K Ω (aeval ζ (Q i)) :=
        derivation_extension_and_dependence.aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings (IsScalarTower.toAlgHom S.k K Ω) ζ (Q i)
      rw [mul_comm, e1, map_pow]
      rfl)
    rwa [total_coeff_degree] at h3
  rw [heval S.E]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [cubic_diophantine_bound_for_helper_fn S.E p (Q i) e (log_height_bound_2 i) (h_aeval_zero_11 i (Finset.mem_range.1 hi)), mul_zero]

end valuation_height_bounds_3.derivation_height_main
