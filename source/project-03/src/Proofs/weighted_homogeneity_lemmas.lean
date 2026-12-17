module
public import Proofs.algebra_map_adjoin
public import Proofs.integral_closure_localization

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem weight_zero_of_zero_simultaneous_vanishing_lift (d : ℕ) : is_d_integral_element d (0 : fraction_ring_of_integral_domain g) := by
  simpa using algebra_map_preserves_degree_gaussian_theta_transformations (g := g) (zero_element_has_degree_zero_in_localized_ring d)

private theorem weight_zero_of_one_simultaneous_vanishing_lift : is_d_integral_element 0 (1 : fraction_ring_of_integral_domain g) := by
  simpa using algebra_map_preserves_degree_gaussian_theta_transformations (g := g) (degree_algebraMap_eq_zero (g := g) 1)

private theorem is_d_integral_element.weight_scalar_mul {d : ℕ} (q : ℚ) {x : fraction_ring_of_integral_domain g}
    (hx : is_d_integral_element d x) : is_d_integral_element d (algebraMap ℚ (fraction_ring_of_integral_domain g) q * x) := by
  have hq : algebraMap ℚ (fraction_ring_of_integral_domain g) q = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)
      (algebraMap ℂ (mv_polynomial_over_mv g) (algebraMap ℚ ℂ q)) :=
    congrArg (fun f : ℚ →+* fraction_ring_of_integral_domain g => f q) (RingHom.ext_rat _
      ((algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)).comp ((algebraMap ℂ (mv_polynomial_over_mv g)).comp (algebraMap ℚ ℂ))))
  have h := (algebra_map_preserves_degree_gaussian_theta_transformations (degree_algebraMap_eq_zero (g := g) (algebraMap ℚ ℂ q))).mul hx
  rwa [zero_add, ← hq] at h

private theorem is_d_integral_element.weight_pow_simultaneous_vanishing_lift {w : ℕ} {x : fraction_ring_of_integral_domain g} (hx : is_d_integral_element w x)
    (n : ℕ) : is_d_integral_element (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact weight_zero_of_one_simultaneous_vanishing_lift
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

private theorem is_d_integral_element.weight_prod {ι : Type*} (t : Finset ι) (deg : ι → ℕ)
    (x : ι → fraction_ring_of_integral_domain g) (hx : ∀ i ∈ t, is_d_integral_element (deg i) (x i)) :
    is_d_integral_element (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact weight_zero_of_one_simultaneous_vanishing_lift
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem is_d_integral_element.weight_sum_simultaneous_vanishing_lift {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → fraction_ring_of_integral_domain g)
    (hx : ∀ i ∈ t, is_d_integral_element d (x i)) : is_d_integral_element d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact weight_zero_of_zero_simultaneous_vanishing_lift d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem weight_aeval_weighted_homogeneous {σ : Type*} {w : σ → ℕ} {x : σ → fraction_ring_of_integral_domain g}
    (hx : ∀ s, is_d_integral_element (w s) (x s)) {G : MvPolynomial σ ℚ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : is_d_integral_element d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine is_d_integral_element.weight_sum_simultaneous_vanishing_lift _ _ fun m hm => ?_
  refine is_d_integral_element.weight_scalar_mul _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact is_d_integral_element.weight_prod _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact is_d_integral_element.weight_pow_simultaneous_vanishing_lift (hx i) (m i)

private theorem is_d_integral_element.div_dvd_of_dvd_2 {m d : ℕ} {a b : fraction_ring_of_integral_domain g}
    (ha : is_d_integral_element m a) (hb : is_d_integral_element d b) (corollary_Q : b ≠ 0) (hdm : d ≤ m) :
    is_d_integral_element (m - d) (a / b) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hae⟩ := ha
  obtain ⟨e₂, P', Q', hQ', hP', h_prime_decomposition, hbe⟩ := hb
  have hinj := IsFractionRing.injective (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)
  have p_ne_zero : P' ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hbe
    exact hbe.elim corollary_Q ((map_ne_zero_iff _ hinj).mpr hQ')
  refine ⟨e₁ + (d + e₂), P * Q', Q * P', mul_ne_zero hQ p_ne_zero, ?_, hQf.mul hP', ?_⟩
  · convert hP.mul h_prime_decomposition using 1
    omega
  · rw [map_mul, map_mul, ← hae, ← hbe]
    field_simp

private theorem weight_dvd_evaluation
    (o : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) :
    is_d_integral_element (option_sum_to_nat_simultaneous_vanishing_lift g M o) (algebra_map_option_sum g M o) := by
  rcases o with _ | a | f | E
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_algebraMap_eq_zero _)
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_of_generator M a)
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (frame_element_has_degree_bound M f)
  · exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_of_relation_element M E)

private theorem decompose_weighted_homogeneous {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private theorem weighted_component_preserves_ker {P : MvPolynomial
    (Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) ℚ}
    (hP : P ∈ RingHom.ker (aeval (R := ℚ) (algebra_map_option_sum g M))) (m : ℕ) :
    weightedHomogeneousComponent (option_sum_to_nat_simultaneous_vanishing_lift g M) m P ∈ RingHom.ker (aeval (R := ℚ) (algebra_map_option_sum g M)) := by
  classical
  rw [RingHom.mem_ker] at hP ⊢
  have hsum : ∑ k ∈ P.support.image (Finsupp.weight (option_sum_to_nat_simultaneous_vanishing_lift g M)),
      aeval (algebra_map_option_sum g M) (weightedHomogeneousComponent (option_sum_to_nat_simultaneous_vanishing_lift g M) k P) = 0 := by
    rw [← map_sum, decompose_weighted_homogeneous, hP]
  by_cases hm : m ∈ P.support.image (Finsupp.weight (option_sum_to_nat_simultaneous_vanishing_lift g M))
  · exact is_d_integral_element.kernel_coefficients_vanish (fun k _ => weight_aeval_weighted_homogeneous
      weight_dvd_evaluation (weightedHomogeneousComponent_isWeightedHomogeneous k P)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hm (Finset.mem_image.2 ⟨d, hd, hdm⟩),
      map_zero]

private theorem low_weight_component_of_product_zero {σ : Type*} {w : σ → ℕ}
    (P : MvPolynomial σ ℚ) {H : MvPolynomial σ ℚ} {D k : ℕ} (hH : H.IsWeightedHomogeneous w D)
    (hk : k < D) : weightedHomogeneousComponent w k (P * H) = 0 := by
  classical
  ext μ
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hμ
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun index_map_fin2_to_fin7 hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : H.coeff index_map_fin2_to_fin7.2 = 0
    · rw [hb, mul_zero]
    · have h1 := hH hb
      have h2 : Finsupp.weight w μ = Finsupp.weight w index_map_fin2_to_fin7.1 + Finsupp.weight w index_map_fin2_to_fin7.2 := by
        rw [← hab, map_add]
      omega
  · rfl

private theorem prime_ideal_weighted_integral_criterion {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] (h_intro_var_13 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s H : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hH : H.IsWeightedHomogeneous w d) (h_alg_indep_apply : H ∉ 𝔭) (h_half_dim : m < d)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 s) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H))) :
    s ∈ 𝔭 := by
  classical
  obtain ⟨p, hp, hpe⟩ := hint
  have hinj := IsFractionRing.injective (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have h_apply_10 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact h_alg_indep_apply
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p)
    (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 s) /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H)) (Ideal.Quotient.mk 𝔭 H)
  rw [mul_div_cancel₀ _ h_apply_10, hpe, mul_zero, Polynomial.eval₂_at_apply, map_eq_zero_iff _ hinj,
    Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
  choose Q hQ using fun i => Ideal.Quotient.mk_surjective (I := 𝔭) (p.coeff i)
  have hmem : ∑ i ∈ Finset.range p.natDegree, Q i * (H ^ (p.natDegree - i) * s ^ i) +
      s ^ p.natDegree ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, map_pow, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_scaleRoots, map_mul, map_mul, map_pow, map_pow, hQ, mul_assoc]
  have hsn : (s ^ p.natDegree).IsWeightedHomogeneous w (p.natDegree * m) := by
    simpa using hs.pow p.natDegree
  have hc := h_intro_var_13 _ hmem (p.natDegree * m)
  rw [map_add, map_sum, Finset.sum_eq_zero fun i hi => ?_, zero_add,
    hsn.weightedHomogeneousComponent_same] at hc
  · exact ‹𝔭.IsPrime›.mem_of_pow_mem _ hc
  · rw [Finset.mem_range] at hi
    refine low_weight_component_of_product_zero _ ((hH.pow _).mul (hs.pow _)) ?_
    have h3 : (p.natDegree - i) * m < (p.natDegree - i) * d :=
      Nat.mul_lt_mul_of_pos_left h_half_dim (Nat.sub_pos_of_lt hi)
    have h4 : p.natDegree * m = (p.natDegree - i) * m + i * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi.le]
    rw [smul_eq_mul, smul_eq_mul]
    omega

private theorem aeval_in_subring_simultaneous_vanishing_lift (P : MvPolynomial
    (Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) ℚ) :
    aeval (algebra_map_option_sum g M) P ∈ subfield_closure_from_range g M := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [aeval_C, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem hP hQ
  | mul_X P o hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (Subfield.subset_closure ⟨o, rfl⟩)

theorem integral_element_decomposition_simultaneous_vanishing_lift {x : fraction_ring_of_integral_domain g} (hx : x ∈ subfield_closure_from_range g M)
    (hint : IsIntegral (adjoin_subalgebra_from_range g M) x) : ∃ (D : ℕ) (xs : ℕ → fraction_ring_of_integral_domain g),
    (∀ d, is_d_integral_element d (xs d) ∧ xs d ∈ subfield_closure_from_range g M ∧ IsIntegral (adjoin_subalgebra_from_range g M) (xs d)) ∧
      x = ∑ d ∈ Finset.range D, xs d := by
  classical
  set ev : MvPolynomial (Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) ℚ →ₐ[ℚ]
    fraction_ring_of_integral_domain g := aeval (algebra_map_option_sum g M) with homogeneous_form_eval_diophantine_approximation_main_2
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hκ : Function.Injective (Ideal.kerLiftAlg ev) := Ideal.kerLiftAlg_injective ev
  let ψ : FractionRing (MvPolynomial (Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) ℚ ⧸
      RingHom.ker ev) →+* fraction_ring_of_integral_domain g := IsFractionRing.lift hκ
  have hψ : ∀ a, ψ (algebraMap _ _ a) = (Ideal.kerLiftAlg ev) a := IsFractionRing.lift_algebraMap hκ
  have h_quotient_lift_eq : ∀ P, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) P)) = ev P := fun P =>
    (hψ _).trans (Ideal.kerLiftAlg_mk ev P)
  have hA : ∀ P, ev P ∈ adjoin_subalgebra_from_range g M := fun P => by
    rw [adjoin_subalgebra_from_range, Algebra.adjoin_range_eq_range_aeval, homogeneous_form_eval_diophantine_approximation_main_2]
    exact ⟨P, rfl⟩
  have h_kappa : ∀ a, (Ideal.kerLiftAlg ev) a ∈ adjoin_subalgebra_from_range g M := fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.kerLiftAlg_mk ev]
    exact hA P
  let e₀ := (Ideal.kerLiftAlg ev).codRestrict (adjoin_subalgebra_from_range g M) h_kappa
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun a => ?_⟩
    have ha : (a : fraction_ring_of_integral_domain g) ∈ ev.range := by
      rw [homogeneous_form_eval_diophantine_approximation_main_2, ← Algebra.adjoin_range_eq_range_aeval]
      exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨Ideal.Quotient.mk _ P, Subtype.ext hP⟩
  let e := RingEquiv.ofBijective e₀ he₀
  have he : ∀ a, ((e a : adjoin_subalgebra_from_range g M) : fraction_ring_of_integral_domain g) = (Ideal.kerLiftAlg ev) a := fun _ => rfl
  have hrange : subfield_closure_from_range g M ≤ ψ.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    exact ⟨_, (h_quotient_lift_eq (X o)).trans (aeval_X _ o)⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (hrange hx)
  have hcomp : (algebraMap (adjoin_subalgebra_from_range g M) (fraction_ring_of_integral_domain g)).comp e.toRingHom =
      ψ.comp (algebraMap _ _) := RingHom.ext fun a => (he a).trans (hψ a).symm
  have hy : IsIntegral (MvPolynomial (Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) ℚ ⧸
      RingHom.ker ev) y := by
    obtain ⟨p, hp, hpe⟩ := hint
    refine ⟨p.map (e.symm : adjoin_subalgebra_from_range g M →+* _), hp.map _, ψ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert hpe using 2
    ext a
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hψ]
    rw [← he, e.apply_symm_apply]
    rfl
  obtain ⟨H, d, hH, h_alg_indep_apply, T, s, hs, second_component_2, h_last_6⟩ :=
    bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space.main_implication_chain bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space.integral_closure_full_properties_integral_closure_weighted_homogeneous_2
      bounded_height_framework.gaussian_theta_transformations.admissible_family_coefficient_space.placeholder_linear_independence_submodule _ (option_sum_to_nat_simultaneous_vanishing_lift g M) (RingHom.ker ev)
      (fun P hP m => weighted_component_preserves_ker hP m) y hy
  have h_ev_zero_2 : ev H ≠ 0 := fun h0 => h_alg_indep_apply (RingHom.mem_ker.mpr h0)
  have h_quotient_map : ∀ m, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) (s m)) /
      algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) H)) = ev (s m) / ev H := fun m => by
    rw [map_div₀, h_quotient_lift_eq, h_quotient_lift_eq]
  have integrable_on_prod : ∀ m ∈ T, IsIntegral (adjoin_subalgebra_from_range g M) (ev (s m) / ev H) := fun m hm => by
    rw [← h_quotient_map]
    exact (h_last_6 m hm).map_of_comp_eq _ ψ hcomp
  have h_ev_zero : ∀ m ∈ T, m < d → ev (s m) / ev H = 0 := fun m hm h_half_dim => by
    rw [RingHom.mem_ker.mp (prime_ideal_weighted_integral_criterion
      (fun P hP k => weighted_component_preserves_ker hP k) (hs m) hH h_alg_indep_apply h_half_dim (h_last_6 m hm)),
      zero_div]
  have h_approx_5 : ∀ m, d ≤ m → is_d_integral_element (m - d) (ev (s m) / ev H) := fun m hdm =>
    is_d_integral_element.div_dvd_of_dvd_2 (weight_aeval_weighted_homogeneous weight_dvd_evaluation (hs m))
      (weight_aeval_weighted_homogeneous weight_dvd_evaluation hH) h_ev_zero_2 hdm
  have h_weight_le : ∀ m, ev (s m) / ev H ∈ subfield_closure_from_range g M := fun m =>
    div_mem (aeval_in_subring_simultaneous_vanishing_lift _) (aeval_in_subring_simultaneous_vanishing_lift _)
  refine ⟨T.sup id + 1, fun k => if k + d ∈ T then ev (s (k + d)) / ev H else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with hk
    · refine ⟨?_, h_weight_le _, integrable_on_prod _ hk⟩
      simpa using h_approx_5 (k + d) (Nat.le_add_left d k)
    · exact ⟨weight_zero_of_zero_simultaneous_vanishing_lift k, zero_mem _, isIntegral_zero⟩
  · rw [second_component_2, map_sum, Finset.sum_congr rfl fun m _ => h_quotient_map m]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k + d) (fun k _ hk => ?_) (fun a _ _ b _ _ hab => by omega)
      (fun m hm hm0 => ?_) (fun k _ hk => ?_)
    · by_contra h_length_bound_4
      exact hk (ite_eq_right h_length_bound_4)
    · have hdm : d ≤ m := by
        by_contra hlt
        exact hm0 (h_ev_zero m hm (by omega))
      refine ⟨m - d, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le m d).trans
        (Finset.le_sup (f := id) hm))), ?_, by omega⟩
      rwa [Nat.sub_add_cancel hdm, ite_eq_left hm]
    · have h_length_bound_4 : k + d ∈ T := by
        by_contra h_length_bound_4
        exact hk (ite_eq_right h_length_bound_4)
      exact ite_eq_left h_length_bound_4

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
