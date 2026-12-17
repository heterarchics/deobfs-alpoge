module
public import Proofs.gaussian_theta_transform_6
public import Proofs.integral_closure_trdeg
public import Proofs.krull_dim_height_formula
public import Proofs.theta_norm_lower_bound
public import Proofs.pderiv_degree_ideal
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

section Dimension

private theorem integral_extension_krull_dim_le (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum A => (⟨P.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R))
    fun _ _ hPQ => Ideal.IsIntegral.under_lt_under (R := R) hPQ

private theorem injective_integral_extension_krull_dim_ge (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (h : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) l.head.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ h)
  have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

private theorem finite_type_krull_dim_le_trdeg (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : Algebra.trdeg k A ≤ m) : ringKrullDim A ≤ m := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have hs : s ≤ m := by
    have hx := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
    have := hx.cardinalMk_le_trdeg.trans h
    simpa using this
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := integral_extension_krull_dim_le _ _
    _ = s := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ m := by exact_mod_cast hs

private theorem trdeg_lower_bound_krull_dim (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : (m : Cardinal) ≤ Algebra.trdeg k A) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have pred_trace := trdeg_add_eq (R := k) (S := MvPolynomial (Fin s) k) (A := A)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at pred_trace
  have hs : m ≤ s := by
    have := h.trans pred_trace.ge
    simpa using this
  calc (m : WithBot ℕ∞) ≤ s := by exact_mod_cast hs
    _ = ringKrullDim (MvPolynomial (Fin s) k) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim A := injective_integral_extension_krull_dim_ge  _ _ hinj

end Dimension

section Jacobian

variable {k L H ι : Type*} [Field k] [CommRing L] [CommRing H] [Algebra k L] [Algebra L H]
  [Algebra k H] [IsScalarTower k L H]

private theorem derivation_commutes_with_aeval [Fintype ι] (D : Derivation L H H) (x : ι → H) (p : MvPolynomial ι k) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply k L H, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X]
    simp only [Derivation.leibniz, map_mul, map_add, pderiv_X, aeval_X, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    simp only [apply_ite (aeval x), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring_nf

private theorem jacobian_criterion_algebraic_independence_gaussian_theta_transformations [CharZero k] [IsDomain H] [Fintype ι] [DecidableEq ι]
    (x : ι → H) (d : ι → Derivation L H H) (det_bound_divisibility : (Matrix.of fun s t => d t (x s)).det ≠ 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x).toRingHom).mpr ?_
  by_contra kernel_nonzero
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (aeval (R := k) x).toRingHom,
      pderiv i p ∈ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change aeval x p = 0 at hp
    change aeval x (pderiv i p) = 0
    set J : Matrix ι ι H := Matrix.of fun s t => d t (x s) with left_kernel_of_one_minus_eps
    set v : ι → H := fun s => aeval x (pderiv s p) with ratio_le_sum_cross
    have h_vec_mul_zero : Matrix.vecMul v J = 0 := by
      funext t
      have h := derivation_commutes_with_aeval (d t) x p
      rw [hp, map_zero] at h
      simp only [Matrix.vecMul, dotProduct, left_kernel_of_one_minus_eps, Matrix.of_apply, Pi.zero_apply, ratio_le_sum_cross]
      exact h.symm
    have h2 : J.det • v = 0 := by
      have h3 := congrArg (fun w => Matrix.vecMul w J.adjugate) h_vec_mul_zero
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h3
      rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h4
    exact h4.resolve_left det_bound_divisibility
  have h1 := (Ideal.eq_top_iff_one _).mp (derivation_lift_etale_smooth.pderiv_closed_ideal_is_top _ hstab kernel_nonzero)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end Jacobian

section subalgebra_extension_existence

variable {g : ℕ}

private theorem degree_zero_element_gaussian_theta_transformations (d : ℕ) : is_polynomial_of_degree d (0 : localized_ring_gaussian_theta_transformations g) :=
  ⟨0, fun x => by simp⟩

private theorem degree_one_element : is_polynomial_of_degree 0 (1 : localized_ring_gaussian_theta_transformations g) := by
  simpa using degree_algebraMap_eq_zero (g := g) 1

private theorem degree_pow_gaussian_theta_transformations {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) (n : ℕ) :
    is_polynomial_of_degree (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using degree_one_element (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem degree_monomial_eval {σ : Type*} {w : σ → ℕ} {v : σ → localized_ring_gaussian_theta_transformations g}
    (ratio_le_sum_cross : ∀ s, is_polynomial_of_degree (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    is_polynomial_of_degree (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : is_polynomial_of_degree (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using degree_one_element (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (degree_pow_gaussian_theta_transformations (ratio_le_sum_cross a) (u a)).mul ih
  have hc : is_polynomial_of_degree 0 (algebraMap ℚ (localized_ring_gaussian_theta_transformations g) c) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (localized_ring_gaussian_theta_transformations g)]
    exact degree_algebraMap_eq_zero _
  simpa using hc.mul h

private theorem weighted_homogeneous_eval_preserves_divisibility {σ : Type*} {w : σ → ℕ} {v : σ → localized_ring_gaussian_theta_transformations g}
    (ratio_le_sum_cross : ∀ s, is_polynomial_of_degree (w s) (v s)) {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : is_polynomial_of_degree m (aeval v p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (is_polynomial_of_degree m) (fun _ _ h₁ h₂ => h₁.add h₂)
    (degree_zero_element_gaussian_theta_transformations m) ?_
  intro u hu
  rw [← hp (mem_support_iff.mp hu)]
  exact degree_monomial_eval ratio_le_sum_cross u _

private theorem decompose_weighted_homogeneous {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    ∑ m ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w m p = p := by
  classical
  have hsub : (Function.support fun m => weightedHomogeneousComponent w m p) ⊆
      ((p.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro m hm
    by_contra hmt
    exact hm (weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdm⟩)))
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem weighted_homogeneous_component_vanishes_on_zero_eval {σ : Type*} {w : σ → ℕ}
    {v : σ → localized_ring_gaussian_theta_transformations g} (ratio_le_sum_cross : ∀ s, is_polynomial_of_degree (w s) (v s)) {p : MvPolynomial σ ℚ}
    (hp : aeval v p = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m p) = 0 := by
  classical
  set s := p.support.image (Finsupp.weight w)
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k p) = 0 := by
      rw [← map_sum, decompose_weighted_homogeneous, hp]
    exact is_polynomial_of_degree.degree_independent_sum_zero
      (fun k _ => weighted_homogeneous_eval_preserves_divisibility ratio_le_sum_cross (weightedHomogeneousComponent_isWeightedHomogeneous k p))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end subalgebra_extension_existence

section Degenerate

variable {g' M : ℕ}

private theorem derivative_of_X_divisible_by_weight (s : permutation_power_pair_type (g' + 1) M) (j : Fin (g' + 1))
    (o : Option (derivation_rank_kernel_structure (g' + 1) M)) :
    is_polynomial_of_degree (option_degree_one (g' + 1) M o) (restrict_j_th_algebra_hom M j (permutation_power_endomorphism s (X o))) := by
  cases o with
  | none =>
    simpa [permutation_power_endomorphism, restrict_j_th_algebra_hom, option_degree_one] using degree_algebraMap_eq_zero (g := g') (root_of_unity_exponential M)
  | some a =>
    have h1 : is_polynomial_of_degree 0 (algebraMap ℂ (localized_ring_gaussian_theta_transformations g') (root_of_unity_exponential M) ^ (s.2 a : ℕ)) := by
      rw [← map_pow]
      exact degree_algebraMap_eq_zero _
    have h2 : is_polynomial_of_degree 1 (if ((s.1 a).1 j : ℕ) = 0 then theta_series_with_characteristic M ((s.1 a).erase j) else 0) := by
      split_ifs
      · exact degree_of_generator M _
      · exact degree_zero_element_gaussian_theta_transformations 1
    simpa [permutation_power_endomorphism, restrict_j_th_algebra_hom, option_degree_one] using h1.mul h2

private theorem derivative_vanishes_on_weighted_homogeneous_component (s : permutation_power_pair_type (g' + 1) M) (j : Fin (g' + 1))
    {r : mv_poly_option_type (g' + 1) M} (hr : restrict_j_th_algebra_hom M j (permutation_power_endomorphism s r) = 0) (m : ℕ) :
    restrict_j_th_algebra_hom M j (permutation_power_endomorphism s (weightedHomogeneousComponent (option_degree_one (g' + 1) M) m r)) = 0 := by
  have hφ := MvPolynomial.aeval_unique ((restrict_j_th_algebra_hom M j).comp (permutation_power_endomorphism s))
  have hr' : ((restrict_j_th_algebra_hom M j).comp (permutation_power_endomorphism s)) r = 0 := hr
  rw [hφ] at hr'
  have := weighted_homogeneous_component_vanishes_on_zero_eval
    (fun o => derivative_of_X_divisible_by_weight s j o) hr' m
  change ((restrict_j_th_algebra_hom M j).comp (permutation_power_endomorphism s)) _ = 0
  rw [hφ]
  exact this

private theorem derivative_as_composed_evaluation (j : Fin (g' + 1)) :
    restrict_j_th_algebra_hom M j = (aeval_to_cyclotomic g' M).comp (aeval fun o : Option (derivation_rank_kernel_structure (g' + 1) M) =>
      o.elim (X none) fun a => if (a.1 j : ℕ) = 0 then X (some (a.erase j)) else 0) := by
  refine MvPolynomial.algHom_ext fun o => ?_
  cases o with
  | none => simp [restrict_j_th_algebra_hom, aeval_to_cyclotomic]
  | some a =>
    by_cases h : (a.1 j : ℕ) = 0 <;> simp [restrict_j_th_algebra_hom, aeval_to_cyclotomic, h]

private theorem derivative_lies_in_ideal (j : Fin (g' + 1)) (r : mv_poly_option_type (g' + 1) M) :
    restrict_j_th_algebra_hom M j r ∈ generated_subalgebra_closure g' M := by
  rw [derivative_as_composed_evaluation]
  exact weighted_homogeneous_in_submodule M _

end Degenerate

private theorem cardinality_of_triangular_set (g : ℕ) : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem cardinality_recurrence (g' : ℕ) :
    Fintype.card (extended_domain_as_option (g' + 1)) = Fintype.card (extended_domain_as_option g') + (g' + 1) := by
  simp only [Fintype.card_option, cardinality_of_triangular_set]
  have h : (g' + 1) * (g' + 1 + 1) = g' * (g' + 1) + (g' + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]
  ring

private theorem exists_nonzero_frame {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∃ f : Frame g M, frame_polynomial_gaussian_theta_transformations M f ≠ 0 := by
  obtain ⟨K, -, left_kernel_of_one_minus_eps⟩ := theta_lower_bound_all_m g hL.good_pair_c_positive
  obtain ⟨C, hC, h_nonneg_prod_3⟩ := left_kernel_of_one_minus_eps M hL.to_nat_primrec hL.prop_gives_prop_M
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.good_pair_subproperty le_rfl (matrix_from_symmetric_function t) ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (h_nonneg_prod_3 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, extended_frame_determinant M (Γ.act (matrix_from_symmetric_function t)) f ≠ 0 := by
    by_contra! h0
    have k_nonneg_2 : extended_frame_determinant M (Γ.act (matrix_from_symmetric_function t)) = 0 := funext h0
    rw [k_nonneg_2, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := extend_invertible_matrix hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h := eval_of_frame_construction M f x
  rw [h0, hx, hx1, one_pow, one_mul] at h
  exact h.symm

private theorem frame_implies_algebraic_independence {g M : ℕ} (f : Frame g M) (hf : frame_polynomial_gaussian_theta_transformations M f ≠ 0) :
    AlgebraicIndependent ℚ fun t => theta_series_with_characteristic M (f t) := by
  classical
  refine jacobian_criterion_algebraic_independence_gaussian_theta_transformations (L := ℂ) _
    (fun t => base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1)) fun h0 => hf ?_
  have h1 : base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun t => theta_series_with_characteristic M (f t)) = 0 := by
    rw [base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def]
    convert h0
  simp [frame_polynomial_gaussian_theta_transformations, residue_integral_transform, h1]

private theorem prime_ideal_height_lower_bound_gaussian_theta_transformations (hB : integral_closure_weighted_homogeneous.height_bound_from_codimension_two) {g' M : ℕ} (hg' : 1 ≤ g')
    (delta_bound_hypothesis : ∀ r : permutation_power_pair_type (g' + 1) M → Fin (g' + 1) → mv_poly_option_type (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (option_degree_one (g' + 1) M) d) →
        (∀ s j, restrict_j_th_algebra_hom M j (permutation_power_endomorphism s (r s j)) = 0) →
        (⟨aeval_to_cyclotomic (g' + 1) M (∏ s, ∏ j, r s j), weighted_homogeneous_in_submodule M _⟩ : generated_subalgebra_closure (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : derivation_rank_kernel_structure (g' + 1) 2 → derivation_rank_kernel_structure (g' + 1) M //
            parity_preserving_map σ} => product_over_parity_maps M σ.1)).radical)
    (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 (g' + 1) M) (h_trace_eq_rank : transcendence_degree_bound_gaussian_theta_transformations_4 g' M)
    (f : Frame (g' + 1) M) (hf : frame_polynomial_gaussian_theta_transformations M f ≠ 0) (P : structure_weighted_generators (g' + 1) M)
    (Q : Ideal P.ring) (hQ : Q.IsPrime)
    (h_parity_preserving : ∀ σ, parity_preserving_map σ → ∀ x : P.ring,
      (x : fraction_ring_of_integral_domain (g' + 1)) = algebraMap (localized_ring_gaussian_theta_transformations (g' + 1)) (fraction_ring_of_integral_domain (g' + 1)) (product_over_parity_maps M σ).1 →
        x ∈ Q) :
    2 ≤ Q.height := by
  classical
  set ι := IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations (g' + 1)) (fraction_ring_of_integral_domain (g' + 1)) with hι
  have infimum_related_value : ∀ F ∈ generated_subalgebra_closure (g' + 1) M, ι F ∈ P.ring := fun F hF =>
    P.adjoin_bound (Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩)
  let Θ : mv_poly_option_type (g' + 1) M →ₐ[ℚ] P.ring :=
    (ι.comp (aeval_to_cyclotomic (g' + 1) M)).codRestrict P.ring fun r => infimum_related_value _ (weighted_homogeneous_in_submodule M r)
  let S : Subalgebra ℚ P.ring := Θ.range
  let split_module_type : mv_poly_option_type (g' + 1) M →ₐ[ℚ] S := Θ.rangeRestrict
  have h_split_surjective : Function.Surjective split_module_type := Θ.rangeRestrict_surjective
  have h_embed_in_ring : ∀ a : derivation_rank_kernel_structure (g' + 1) M, embed_into_ring_of_integers M a ∈ P.ring := fun a =>
    Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
  let θ' : derivation_rank_kernel_structure (g' + 1) M → P.ring := fun a => ⟨embed_into_ring_of_integers M a, h_embed_in_ring a⟩
  have h_theta_maps_to_s : ∀ a, θ' a ∈ S := fun a =>
    ⟨X (some a), Subtype.ext (by simp [Θ, θ', aeval_to_cyclotomic, embed_into_ring_of_integers, ι])⟩
  have : Algebra.FiniteType ℚ P.ring := Algebra.FiniteType.adjoin_of_finite (Set.finite_range P.eval_map_cyclotomic_quotient_ring_construction)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.of_surjective split_module_type h_split_surjective
  have h_mv_poly : ∀ p : MvPolynomial (derivation_rank_kernel_structure (g' + 1) M) ℤ,
      eval₂Hom (Int.castRingHom P.ring) θ' p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p a hp => simpa using mul_mem hp (h_theta_maps_to_s a)
  let φ : MvPolynomial (derivation_rank_kernel_structure (g' + 1) M) ℤ →+* S :=
    (eval₂Hom (Int.castRingHom P.ring) θ').codRestrict S h_mv_poly
  have hφ : P.ring.val.toRingHom.comp ((algebraMap S P.ring).comp φ) =
      eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain (g' + 1))) (embed_into_ring_of_integers M) :=
    MvPolynomial.ringHom_ext (fun n => by simp [φ]) (fun a => by simp [φ, θ'])
  have : Algebra.IsIntegral S P.ring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x
    change y ∈ Algebra.adjoin ℚ (Set.range P.eval_map_cyclotomic_quotient_ring_construction) at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      cases i with
      | inl a => exact isIntegral_algebraMap (x := (⟨θ' a, h_theta_maps_to_s a⟩ : S))
      | inr e =>
        obtain ⟨q, hq, zero_character_bounded_denominator⟩ := P.integral e
        refine ⟨q.map φ, hq.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h := Polynomial.hom_eval₂ q ((algebraMap S P.ring).comp φ) P.ring.val.toRingHom
          ⟨P.eval_map_cyclotomic_quotient_ring_construction (Sum.inr e), Algebra.subset_adjoin ⟨Sum.inr e, rfl⟩⟩
        rw [hφ] at h
        exact h.trans zero_character_bounded_denominator
    | algebraMap q => exact isIntegral_algebraMap (x := algebraMap ℚ S q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hind : AlgebraicIndependent ℚ fun t => split_module_type (X (some (f t))) := by
    have h := (frame_implies_algebraic_independence f hf).map' (f := ι) (IsFractionRing.injective _ _)
    refine AlgebraicIndependent.of_comp (P.ring.val.comp S.val) ?_
    convert h using 1
    funext t
    change ι (aeval_to_cyclotomic (g' + 1) M (X (some (f t)))) = ι (theta_series_with_characteristic M (f t))
    simp [aeval_to_cyclotomic]
  have ideal_restriction_norm_bound : (Fintype.card (extended_domain_as_option (g' + 1)) : WithBot ℕ∞) ≤ ringKrullDim S := by
    refine trdeg_lower_bound_krull_dim ℚ S ?_
    simpa using hind.cardinalMk_le_trdeg
  have homogeneous_poly_norm_bound_variety_ideal_tools : ringKrullDim S ≤ Fintype.card (extended_domain_as_option (g' + 1)) :=
    finite_type_krull_dim_le_trdeg ℚ S
      ((trdeg_le_of_injective S.val Subtype.val_injective).trans (P.trdeg_ring_bound pred_trace))
  have := hQ
  have key : ∃ (s : permutation_power_pair_type (g' + 1) M) (j : Fin (g' + 1)),
      ∀ r, restrict_j_th_algebra_hom M j (permutation_power_endomorphism s r) = 0 → Θ r ∈ Q := by
    by_contra hcon
    push Not at hcon
    have hhom : ∀ s j, ∃ r : mv_poly_option_type (g' + 1) M, (∃ d, r.IsWeightedHomogeneous (option_degree_one (g' + 1) M) d) ∧
        restrict_j_th_algebra_hom M j (permutation_power_endomorphism s r) = 0 ∧ Θ r ∉ Q := by
      intro s j
      obtain ⟨r, hr0, h_con_seq⟩ := hcon s j
      by_contra! cubic_diophantine_bound_for_helper_fn
      apply h_con_seq
      rw [← decompose_weighted_homogeneous (option_degree_one (g' + 1) M) r, map_sum]
      exact Ideal.sum_mem _ fun m _ =>
        cubic_diophantine_bound_for_helper_fn _ ⟨m, weightedHomogeneousComponent_isWeightedHomogeneous m r⟩
          (derivative_vanishes_on_weighted_homogeneous_component s j hr0 m)
    choose r r_exists hr0 h_con_seq using hhom
    obtain ⟨n, hn⟩ := delta_bound_hypothesis r r_exists hr0
    let ψ : generated_subalgebra_closure (g' + 1) M →ₐ[ℚ] P.ring :=
      (ι.comp (generated_subalgebra_closure (g' + 1) M).val).codRestrict P.ring fun F => infimum_related_value _ F.2
    have h_deformation : Ideal.span (Set.range fun σ : {σ : derivation_rank_kernel_structure (g' + 1) 2 → derivation_rank_kernel_structure (g' + 1) M //
        parity_preserving_map σ} => product_over_parity_maps M σ.1) ≤ Q.comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      exact h_parity_preserving σ.1 σ.2 _ rfl
    have house_pow_le_pow_house := h_deformation hn
    rw [Ideal.mem_comap, map_pow] at house_pow_le_pow_house
    have H_product_rule := hQ.mem_of_pow_mem n house_pow_le_pow_house
    have heq : ψ ⟨aeval_to_cyclotomic (g' + 1) M (∏ s, ∏ j, r s j), weighted_homogeneous_in_submodule M _⟩ =
        ∏ s, ∏ j, Θ (r s j) := by
      change Θ (∏ s, ∏ j, r s j) = _
      simp only [map_prod]
    rw [heq] at H_product_rule
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.mp H_product_rule
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hs
    exact h_con_seq s j hj
  obtain ⟨s, j, hsj⟩ := key
  let Ψ := (restrict_j_th_algebra_hom M j).comp (permutation_power_endomorphism s)
  let I : Ideal S := (RingHom.ker Ψ).map split_module_type
  have hIQ : I.map (algebraMap S P.ring) ≤ Q := by
    change ((RingHom.ker Ψ).map split_module_type).map (algebraMap S P.ring) ≤ Q
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact hsj r hr
  have hquot : ringKrullDim (S ⧸ I) ≤ ringKrullDim (mv_poly_option_type (g' + 1) M ⧸ RingHom.ker Ψ) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (RingHom.ker Ψ) ((Ideal.Quotient.mk I).comp split_module_type.toRingHom)
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
      (Ideal.Quotient.lift_surjective_of_surjective (I := RingHom.ker Ψ) _
        (Ideal.Quotient.mk_surjective.comp h_split_surjective))
  have h_ker_lift_mem : ∀ q : mv_poly_option_type (g' + 1) M ⧸ RingHom.ker Ψ, Ideal.kerLiftAlg Ψ q ∈ generated_subalgebra_closure g' M := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact derivative_lies_in_ideal j _
  let ker_cod_restrict := (Ideal.kerLiftAlg Ψ).codRestrict (generated_subalgebra_closure g' M) h_ker_lift_mem
  have injectivity_proof : Function.Injective ker_cod_restrict := fun a b h =>
    Ideal.kerLiftAlg_injective Ψ (congrArg Subtype.val h)
  have : Nontrivial (mv_poly_option_type (g' + 1) M ⧸ RingHom.ker Ψ) := RingHom.domain_nontrivial ker_cod_restrict.toRingHom
  have h_krull_dim_le_2 : ringKrullDim (mv_poly_option_type (g' + 1) M ⧸ RingHom.ker Ψ) ≤ Fintype.card (extended_domain_as_option g') :=
    finite_type_krull_dim_le_trdeg ℚ _ ((trdeg_le_of_injective ker_cod_restrict injectivity_proof).trans h_trace_eq_rank)
  have hcard := cardinality_recurrence g'
  have hdim : ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S := by
    calc ringKrullDim (S ⧸ I) + 2 ≤ (Fintype.card (extended_domain_as_option g') : WithBot ℕ∞) + 2 := by
          gcongr
          exact hquot.trans h_krull_dim_le_2
      _ ≤ Fintype.card (extended_domain_as_option (g' + 1)) := by
          rw [hcard]
          norm_cast
          omega
      _ ≤ ringKrullDim S := ideal_restriction_norm_bound
  have hI : I ≠ ⊥ := by
    intro hI0
    have h1 : ringKrullDim (S ⧸ I) = ringKrullDim S := by
      rw [hI0]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)
    have h2 : ringKrullDim S = Fintype.card (extended_domain_as_option (g' + 1)) := le_antisymm homogeneous_poly_norm_bound_variety_ideal_tools ideal_restriction_norm_bound
    rw [h1, h2] at hdim
    norm_cast at hdim
    omega
  exact hB ℚ S P.ring I Subtype.val_injective hI hdim Q hQ hIQ

theorem structure_weighted_generators.height_bound_by_induction (hB : integral_closure_weighted_homogeneous.height_bound_from_codimension_two) {g M : ℕ} {c : ℝ}
    (hg : 2 ≤ g) (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) (hF : ∀ g' ≤ g, all_properties_at_M g' M) :
    ∀ (P : structure_weighted_generators g M) (Q : Ideal P.ring), Q.IsPrime →
      (∀ σ, parity_preserving_map σ → ∀ x : P.ring,
        (x : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1 → x ∈ Q) →
      2 ≤ Q.height := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro P Q hQ h_parity_preserving
  obtain ⟨f, rational_in_zmultiples_implies_zero⟩ := exists_nonzero_frame hL
  exact prime_ideal_height_lower_bound_gaussian_theta_transformations hB (by omega) (product_in_radical_of_span (by omega) hL hF)
    (hF (g' + 1) le_rfl).2.1 (hF g' (by omega)).2.1 f rational_in_zmultiples_implies_zero P Q hQ h_parity_preserving

theorem structure_weighted_generators.height_bound_for_large_divisible_M (hB : integral_closure_weighted_homogeneous.height_bound_from_codimension_two) (hr : global_uniform_bound_gaussian_theta_transformations) (hf : all_properties_hold_eventually)
    {g : ℕ} (hg : 2 ≤ g) : ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∀ (P : structure_weighted_generators g M)
      (Q : Ideal P.ring), Q.IsPrime →
        (∀ σ, parity_preserving_map σ → ∀ x : P.ring,
          (x : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1 → x ∈ Q) →
        2 ≤ Q.height := by
  obtain ⟨c, M₁, hM₁⟩ := prop_holds_for_divisible_M hr g
  choose N hN using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup N), fun M hM h_continuous_bound h4 => ?_⟩
  refine structure_weighted_generators.height_bound_by_induction hB hg (hM₁ M (le_of_max_le_left h_continuous_bound) hM h4)
    fun g' hg' => hN g' M hM ?_ h4
  exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_of_max_le_right h_continuous_bound)

end bounded_height_framework_2.gaussian_theta_transformations
