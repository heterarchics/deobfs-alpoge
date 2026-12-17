module
public import Proofs.filtered_submodule_degree_3
public import Proofs.homogeneous_linear_substitution
public import Proofs.derivation_alg_independence
public import Proofs.theta_norm_lower_bound
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def adjoin_theta_series_subalgebra (g M : ℕ) : Subalgebra ℂ (localized_ring_gaussian_theta_transformations g) := Algebra.adjoin ℂ (generated_subalgebra_closure g M : Set (localized_ring_gaussian_theta_transformations g))

structure integral_frame_structure (g M : ℕ) where
  coeff : extended_domain_as_option g → derivation_rank_kernel_structure g M → ℚ
  implies_algebraic_independence : AlgebraicIndependent ℂ fun i => ∑ a, (coeff i a : ℂ) • theta_series_with_characteristic (g := g) M a
  integral : ∀ a, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (extended_domain_as_option g) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
    theta_series_with_characteristic M a ^ m + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun i => ∑ b, (coeff i b : ℂ) • theta_series_with_characteristic (g := g) M b) (Q (m - i)) * theta_series_with_characteristic M a ^ i = 0

def integral_frame_structure.eval_2 {M : ℕ} (N : integral_frame_structure g M) (i : extended_domain_as_option g) : localized_ring_gaussian_theta_transformations g :=
  ∑ a, (N.coeff i a : ℂ) • theta_series_with_characteristic M a

private theorem valuation_homogeneous_aeval {σ : Type*} (y : σ → localized_ring_gaussian_theta_transformations g) (hy : ∀ i, is_polynomial_of_degree 1 (y i))
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) : is_polynomial_of_degree k (MvPolynomial.aeval y P) := by
  classical
  have house_pow_le_pow_house : ∀ i (e : ℕ), is_polynomial_of_degree e (y i ^ e) := by
    intro i e
    induction e with
    | zero => simpa using degree_algebraMap_eq_zero (g := g) 1
    | succ e ih => rw [pow_succ]; exact ih.mul (hy i)
  have H_product_rule : ∀ (m : σ →₀ ℕ) (s : Finset σ), is_polynomial_of_degree (∑ i ∈ s, m i) (∏ i ∈ s, y i ^ m i) := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simpa using degree_algebraMap_eq_zero (g := g) 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (house_pow_le_pow_house a (m a)).mul ih
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (is_polynomial_of_degree k) (fun _ _ ha hb => ha.add hb) (zero_element_has_degree_zero_in_localized_ring k) ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h := (degree_algebraMap_eq_zero (g := g) (P.coeff m)).mul (H_product_rule m m.support)
  rwa [zero_add, ← hP.degree_eq_sum_deg_support hm] at h

private theorem homogeneous_component_vanishes_gaussian_theta_transformations (M : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ)
    (hP : MvPolynomial.aeval (theta_series_with_characteristic (g := g) M) P = 0) (k : ℕ) :
    MvPolynomial.aeval (theta_series_with_characteristic (g := g) M) (MvPolynomial.homogeneousComponent k P) = 0 := by
  have hG : ∀ d, is_polynomial_of_degree d (MvPolynomial.aeval (theta_series_with_characteristic (g := g) M)
      (MvPolynomial.homogeneousComponent d P)) := fun d =>
    valuation_homogeneous_aeval _ (degree_of_generator M) (MvPolynomial.homogeneousComponent_isHomogeneous d P)
  have hs : ∑ d ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval (theta_series_with_characteristic (g := g) M) (MvPolynomial.homogeneousComponent d P) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  rcases lt_or_ge k (P.totalDegree + 1) with hk | hk
  · exact sum_zero_implies_each_zero hG hs k hk
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero]

private theorem algebraic_independence_integral_bound {A J ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Fintype ι]
    (y : J → A) {r : ℕ} (w : Fin r → A) (hw : ∀ i, w i ∈ Algebra.adjoin ℂ (Set.range y))
    (hint : ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ),
      y j ^ m + ∑ i ∈ Finset.range m, MvPolynomial.aeval w (Q (m - i)) * y j ^ i = 0)
    (f : ι → J) (hf : AlgebraicIndependent ℂ fun s => y (f s)) : Fintype.card ι ≤ r := by
  classical
  set T := Algebra.adjoin ℂ (Set.range y)
  let y' : J → T := fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin r → T := fun i => ⟨w i, hw i⟩
  let R := Algebra.adjoin ℂ (Set.range w')
  have complex_sign_to_zmod2 : ∀ P, ((MvPolynomial.aeval w' P : T) : A) = MvPolynomial.aeval w P := fun P =>
    MvPolynomial.comp_aeval_apply (f := w') T.val P
  have hmem : ∀ P : MvPolynomial (Fin r) ℂ, MvPolynomial.aeval w' P ∈ R := fun P => by
    show _ ∈ Algebra.adjoin ℂ (Set.range w')
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have h_decomp_2 : ∀ j, IsIntegral R (y' j) := by
    intro j
    obtain ⟨m, Q, hQ⟩ := hint j
    refine ⟨Polynomial.X ^ m + ∑ i : Fin m,
      Polynomial.C (⟨MvPolynomial.aeval w' (Q (m - i)), hmem _⟩ : R) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply Subtype.val_injective
    rw [show ((0 : T) : A) = 0 from rfl, ← hQ, ← Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.aeval w (Q (m - i)) * y j ^ i)]
    simp [Polynomial.eval₂_finsetSum, y', complex_sign_to_zmod2]
  have cubic_diophantine_bound_for_helper_fn : Algebra.IsIntegral R T := by
    constructor
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h_decomp_2 j
    | algebraMap c =>
      show IsIntegral R (algebraMap ℂ T c)
      rw [IsScalarTower.algebraMap_apply ℂ R T]
      exact isIntegral_algebraMap
    | add x z hx hz ihx ihz => exact ihx.add ihz
    | mul x z hx hz ihx ihz => exact ihx.mul ihz
  have : Algebra.IsAlgebraic R T := Algebra.IsIntegral.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w')
  have h2 : Cardinal.mk (Set.range w') ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
  have h3 := (AlgebraicIndependent.of_comp T.val (x := fun s => y' (f s)) hf).cardinalMk_le_trdeg
  have h4 := h3.trans (h1.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h4
  exact_mod_cast h4

private theorem exists_algebraically_independent_frame {M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∃ f : Frame g M, AlgebraicIndependent ℂ fun s => theta_series_with_characteristic (g := g) M (f s) := by
  obtain ⟨K, -, ideal_restriction_norm_bound⟩ := theta_lower_bound_all_m g hL.good_pair_c_positive
  obtain ⟨C, hC, norm_bound_7⟩ := ideal_restriction_norm_bound M hL.to_nat_primrec hL.prop_gives_prop_M
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.good_pair_subproperty le_rfl _ ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (norm_bound_7 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, extended_frame_determinant M (Γ.act (matrix_from_symmetric_function t)) f ≠ 0 := by
    by_contra! H
    have h0 : extended_frame_determinant M (Γ.act (matrix_from_symmetric_function t)) = 0 := funext H
    rw [h0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := extend_invertible_matrix hΓ.1 1
  have group_convolution_form : frame_polynomial_gaussian_theta_transformations M f ≠ 0 := by
    intro h0
    have h := eval_of_frame_construction M f x
    rw [h0, hx, hx1, one_pow, one_mul] at h
    exact hf (h.symm.trans rfl)
  have det_ratio_eq : smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => theta_series_with_characteristic (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply group_convolution_form
    rw [frame_polynomial_gaussian_theta_transformations, residue_integral_transform, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (invertible_matrix_opens g : Set (extended_domain_as_option g → ℂ)) :=
    fun x hx y hy a b ha hb hab => positive_definite_set_is_convex hx hy ha hb hab
  exact ⟨f, smooth_function_subalgebra_ring_localization_derivation.algebraic_independence_on_preconnected hconv.isPreconnected det_ratio_eq⟩

theorem nonempty_integral_frame {M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    Nonempty (integral_frame_structure g M) := by
  classical
  have pred_trace := transcendence_result hL
  obtain ⟨f, hf⟩ := exists_algebraically_independent_frame hL
  obtain ⟨r, l, hind, hint⟩ :=
    noether_normalization_with_integral_dependence (theta_series_with_characteristic (g := g) M) (homogeneous_component_vanishes_gaussian_theta_transformations M)
  have hle : r ≤ Fintype.card (extended_domain_as_option g) := by
    have hmem : ∀ i, ∑ a, (l i a : ℂ) • theta_series_with_characteristic (g := g) M a ∈ generated_subalgebra_closure g M := fun i =>
      Subalgebra.sum_mem _ fun a _ => by
        rw [Rat.cast_smul_eq_qsmul ℂ]
        exact Subalgebra.smul_mem _ (eisenstein_series_in_lattice M a) _
    let v : Fin r → generated_subalgebra_closure g M := fun i => ⟨_, hmem i⟩
    have hq : AlgebraicIndependent ℚ v :=
      AlgebraicIndependent.of_comp (generated_subalgebra_closure g M).val
        (hind.restrictScalars (K := ℂ) (algebraMap ℚ ℂ).injective)
    have h1 := hq.cardinalMk_le_trdeg.trans pred_trace
    rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
    exact_mod_cast h1
  have independent_on_Z : Fintype.card (extended_domain_as_option g) ≤ r := by
    refine algebraic_independence_integral_bound (theta_series_with_characteristic (g := g) M) (fun i => ∑ j, (l i j : ℂ) • theta_series_with_characteristic (g := g) M j)
      (fun i => ?_) (fun j => ?_) f hf
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
    · obtain ⟨m, Q, -, -, hQ⟩ := hint j
      exact ⟨m, Q, hQ⟩
  have hr : Fintype.card (extended_domain_as_option g) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  let e : extended_domain_as_option g ≃ Fin r := Fintype.equivOfCardEq hr
  refine ⟨⟨fun i a => l (e i) a, hind.comp e e.injective, fun a => ?_⟩⟩
  obtain ⟨m, Q, hm, hQ, hQe⟩ := hint a
  refine ⟨m, fun i => MvPolynomial.rename e.symm (Q i), hm, fun i => (hQ i).rename_isHomogeneous, ?_⟩
  rw [← hQe]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_rename, Function.comp_def, Equiv.apply_symm_apply]

theorem eventually_nonempty_integral_frame (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Nonempty (integral_frame_structure g M) := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 => nonempty_integral_frame (h_continuous_bound M hM omega1_relation h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
