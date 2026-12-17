module
public import Proofs.homogeneous_scaling_integral_closure
public import Proofs.degree_predicate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

variable {g : ℕ}

private theorem aeval_monomial_univariate {σ : Type*} (v : σ → ℂ) (m : σ →₀ ℕ) (c : ℚ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) (monomial m c) : Polynomial ℂ) =
      Polynomial.C (aeval v (monomial m c)) * Polynomial.X ^ m.degree := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply]
  simp only [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, Finset.prod_pow_eq_pow_sum,
    Polynomial.algebraMap_apply, map_mul, map_prod, mul_assoc]

private theorem coeff_aeval_homogeneous_component_gaussian_theta_transformations {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (k : ℕ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).coeff k =
      aeval v (homogeneousComponent k P) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial_univariate, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m.degree = k
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

private theorem eval_aeval_scaling {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (t : ℂ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).eval t =
      aeval (fun a => t * v a) P := by
  have h := comp_aeval_apply (f := fun a => Polynomial.C (v a) * Polynomial.X)
    ((Polynomial.aeval t).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun w => aeval w P) (funext fun a => ?_)
  simp only [AlgHom.restrictScalars_apply, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact mul_comm _ _

private theorem proj_aeval {M : ℕ} (P : MvPolynomial (derivation_rank_kernel_structure g M) ℚ) (x : invertible_matrix_opens g) :
    (aeval (theta_series_with_characteristic M) P).1 x = aeval (fun a => x.1 none * theta_series_zero_linear_term M (matrix_from_extended_function x.1) a) P := by
  have h := comp_aeval_apply (f := theta_series_with_characteristic (g := g) M) ((smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply] at h
  change smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x _ = _
  rw [h]
  exact congrArg (fun w => aeval w P) (funext fun a => eval_of_single_coefficient M a x)

private theorem exists_monic_homogeneous_vanishing_poly {M : ℕ} {s : Finset (localized_ring_gaussian_theta_transformations g)}
    (hs : (generated_subalgebra_closure g M : Set (localized_ring_gaussian_theta_transformations g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))) (s : Set (localized_ring_gaussian_theta_transformations g)))
    (f : Frame g M) :
    ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (dimension_formula_g g * (q.natDegree - i))) ∧
      ∀ τ, symmetric_positive_definite_complex_matrix τ →
        (q.map (aeval (R := ℚ) (theta_series_zero_linear_term M τ)).toRingHom).eval (extended_frame_determinant M τ f) = 0 := by
  classical
  set A := Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))
  have hint : IsIntegral A (frame_polynomial_gaussian_theta_transformations M f) := by
    refine isIntegral_of_smul_mem_submodule (Submodule.span A (s : Set (localized_ring_gaussian_theta_transformations g))) ?_
      (Submodule.fg_span s.finite_toSet) _ fun n hn => ?_
    · intro h
      have h1 : (1 : localized_ring_gaussian_theta_transformations g) ∈ (generated_subalgebra_closure g M : Set (localized_ring_gaussian_theta_transformations g)) := (generated_subalgebra_closure g M).one_mem
      rw [hs, h] at h1
      exact one_ne_zero ((Submodule.mem_bot A).mp h1)
    · have hn' : n ∈ (generated_subalgebra_closure g M : Set (localized_ring_gaussian_theta_transformations g)) := by rw [hs]; exact hn
      rw [← SetLike.mem_coe, ← hs, smul_eq_mul]
      exact (generated_subalgebra_closure g M).mul_mem (frame_product_in_lattice                  M f) hn'
  obtain ⟨p, pm_intertwining_2, hp⟩ := hint
  have hrep : ∀ i, ∃ P : MvPolynomial (derivation_rank_kernel_structure g M) ℚ,
      aeval (theta_series_with_characteristic M) P = ((p.coeff i : A) : localized_ring_gaussian_theta_transformations g) := by
    intro i
    have h : ((p.coeff i : A) : localized_ring_gaussian_theta_transformations g) ∈ Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M)) :=
      (p.coeff i).2
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP⟩
  choose P hP using hrep
  set n := p.natDegree with hn
  set d := dimension_formula_g g with hd
  let P' : ℕ → MvPolynomial (derivation_rank_kernel_structure g M) ℚ := fun i => if i = n then 1 else P i
  have hP' : ∀ i, aeval (theta_series_with_characteristic M) (P' i) = ((p.coeff i : A) : localized_ring_gaussian_theta_transformations g) := by
    intro i
    by_cases hi : i = n
    · rw [hi]
      show aeval (theta_series_with_characteristic M) (if n = n then 1 else P n) = _
      simp only [↓reduceIte, map_one]
      rw [hn, pm_intertwining_2.coeff_natDegree, OneMemClass.coe_one]
    · simp only [P', hi, ↓reduceIte, hP]
  set q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (homogeneousComponent (d * (n - i)) (P' i)) with hq_def
  have hq : ∀ j, q.coeff j =
      if j ∈ Finset.range (n + 1) then homogeneousComponent (d * (n - j)) (P' j) else 0 := by
    intro j
    rw [hq_def, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have ext_implies_cohomological_dimension_growth_bound : q.coeff n = 1 := by
    rw [hq]
    simp [P']
  have logHeight_nat_bound : q.natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [ext_implies_cohomological_dimension_growth_bound]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hq]
    simp only [Finset.mem_range, ite_eq_right_iff]
    intro h
    omega
  refine ⟨q, ?_, fun j => ?_, fun τ hτ => ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, logHeight_nat_bound, ext_implies_cohomological_dimension_growth_bound]
  · rw [hq, logHeight_nat_bound]
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  · set v := theta_series_zero_linear_term M τ
    set J := extended_frame_determinant M τ f
    let Φ : MvPolynomial (derivation_rank_kernel_structure g M) ℚ → Polynomial ℂ :=
      fun Q => aeval (fun a => Polynomial.C (v a) * Polynomial.X) Q
    have hR : ∑ i ∈ Finset.range (n + 1), Φ (P' i) * (Polynomial.C J * Polynomial.X ^ d) ^ i = 0 := by
      refine Polynomial.funext fun t => ?_
      obtain ⟨x, h_decomposition_11, hxt⟩ := extend_invertible_matrix hτ t
      have h0 := congrArg (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x) hp
      rw [Polynomial.eval₂_eq_sum_range, map_sum, map_zero] at h0
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, eval_aeval_scaling, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
      have h1 := proj_aeval (P' i) x
      rw [h_decomposition_11, hxt, hP'] at h1
      have h2 := eval_of_frame_construction M f x
      rw [h_decomposition_11, hxt] at h2
      change _ = (((p.coeff i : A) : localized_ring_gaussian_theta_transformations g)).1 x * ((frame_polynomial_gaussian_theta_transformations M f).1 x) ^ i
      rw [h1, h2, mul_comm (t ^ d)]
    have hc := congrArg (fun r : Polynomial ℂ => r.coeff (d * n)) hR
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum, ← hc]
    refine Finset.sum_congr rfl fun i hi => ?_
    have opaque_X_property_from_group_data : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, ← mul_tsub, coeff_aeval_homogeneous_component_gaussian_theta_transformations]
    simp only [Nat.mul_le_mul_left d opaque_X_property_from_group_data, ↓reduceIte]
    rfl

theorem of_gaussian_theta_transformations_2 {g M : ℕ} (hfin : finite_generation_property_gaussian_theta_transformations g M) : frame_lift_property g M := by
  obtain ⟨s, hs⟩ := hfin
  exact integral_closure_weighted_homogeneous.frame_implies_main_property fun f => exists_monic_homogeneous_vanishing_poly hs f

theorem of_gaussian_theta_transformations_3 (hf : all_properties_hold_eventually) : integral_closure_weighted_homogeneous.frame_integral_dependence := by
  intro g _
  obtain ⟨M₁, hM₁⟩ := hf g
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM hdvd f => ?_⟩
  have h_matroid_closure_2 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : M₁ ≤ M := (by omega : M₁ ≤ 4 * (M₁ + 1)).trans (Nat.le_of_dvd hM hdvd)
  obtain ⟨s, hs⟩ := (hM₁ M hM hle h_matroid_closure_2).1
  exact exists_monic_homogeneous_vanishing_poly hs f

theorem of_gaussian_theta_transformations_4 (hf : all_properties_hold_eventually) : uniform_frame_lifting_existence :=
  integral_closure_weighted_homogeneous.main_implication_result_integral_closure_weighted_homogeneous (of_gaussian_theta_transformations_3 hf)

end bounded_height_framework_2.gaussian_theta_transformations
