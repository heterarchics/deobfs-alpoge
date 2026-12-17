module
public import Proofs.theta_function_bidegree_pair
public import Proofs.gaussian_theta_ideals
public import Proofs.gaussian_summability_theta_3
public import Proofs.gaussian_theta_homogeneous

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private lemma ideal_membership_via_evaluation_gaussian_theta_transformations_2 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  rw [extended_vanishing_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P) z = eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma polynomial_divisibility_lift {L : Type} [Field L] (p : MvPolynomial (Fin g) L) :
    ∃ (H : MvPolynomial (Option (Fin g)) L) (D : ℕ), ∀ (K : Type) [Field K] (φ : L →+* K)
      (u : Option (Fin g) → K), u none ≠ 0 →
        eval₂ φ u H = u none ^ D * eval₂ φ (fun j => u (some j) / u none) p := by
  refine ⟨∑ m ∈ p.support, C (p.coeff m) * X none ^ (p.totalDegree - ∑ j, m j) *
      ∏ j, X (some j) ^ m j, p.totalDegree, fun K _ φ u hu => ?_⟩
  rw [eval₂_eq' φ _ p, Finset.mul_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : ∑ j, m j ≤ p.totalDegree := by
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

private lemma continuous_linear_map_expansion {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin n → ℂ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma mvpolynomial_vanishes_on_open_set {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (kernel_nonzero : U.Nonempty) (h : ∀ w ∈ U, eval w p = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := kernel_nonzero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf : ∀ j : Fin n, (Metric.ball (a j) ε).Infinite := fun j =>
    infinite_of_mem_nhds (a j) (Metric.ball_mem_nhds (a j) hε)
  refine MvPolynomial.funext_set (fun j => Metric.ball (a j) ε) hinf fun x hx => ?_
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi a hε]))

private lemma continuous_gaussian_theta_transformations {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) : Continuous fun z => extended_jacobian_determinant M τ z I := by
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Set.univ :=
    fun c => theta_function_analytic_on_univ g M τ hτ c
  unfold extended_jacobian_determinant
  refine Continuous.matrix_det ?_
  refine continuous_pi fun s => continuous_pi fun t => ?_
  cases t with
  | none => simpa using continuousOn_univ.mp (hA (I s)).continuousOn
  | some j =>
    simpa using (continuousOn_univ.mp (hA (I s)).fderiv.continuousOn).clm_apply continuous_const

private lemma dehomogenized_polynomial_vanishes {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) (hW : ∃ z, extended_jacobian_determinant M τ z I ≠ 0)
    (p : MvPolynomial (Fin g) ℂ)
    (hp : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I none) ≠ 0 →
      eval (fun j => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I (some j)) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I none)) p = 0) :
    p = 0 := by
  classical
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Set.univ :=
    fun c => theta_function_analytic_on_univ g M τ hτ c
  have hcont : ∀ c, Continuous fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c :=
    fun c => continuousOn_univ.mp (hA c).continuousOn
  obtain ⟨z0, norm_nonneg_z⟩ := hW
  have hopen : IsOpen {z | extended_jacobian_determinant M τ z I ≠ 0} :=
    isOpen_ne_fun (continuous_gaussian_theta_transformations hτ I) continuous_const
  obtain ⟨derivation_pair_in_closure, implies_sum_bounds, height_zero_one_bound⟩ :
      ∃ derivation_pair_in_closure, extended_jacobian_determinant M τ derivation_pair_in_closure I ≠ 0 ∧ theta_series_with_shift_gaussian_theta_transformations_3 M τ derivation_pair_in_closure (I none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I none)) =ᶠ[nhds z0] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds norm_nonneg_z] with z hz using hcon z hz
    apply norm_nonneg_z
    unfold extended_jacobian_determinant
    apply Matrix.det_eq_zero_of_row_eq_zero none
    intro t
    cases t with
    | none => simpa using homogeneous_form_eval_diophantine_approximation_main_2.eq_of_nhds
    | some k => simp [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq]
  set lattice_height_bound : (Fin g → ℂ) → ℂ := fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I none) with hθ₀
  set R : (Fin g → ℂ) → Fin g → ℂ := fun z j =>
    theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I (some j)) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I none) with hR
  have analytic_derivation : AnalyticAt ℂ R derivation_pair_in_closure :=
    AnalyticAt.pi fun j => ((hA _) derivation_pair_in_closure (Set.mem_univ _)).div ((hA _) derivation_pair_in_closure (Set.mem_univ _)) height_zero_one_bound
  set D := fderiv ℂ R derivation_pair_in_closure with hD
  have h_has_fderiv : HasFDerivAt R D derivation_pair_in_closure := analytic_derivation.differentiableAt.hasFDerivAt
  have injective_d : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v boolean_component_weight
    by_contra h_v_ne_zero_2
    have height_bound_bilinear : ∀ j : Fin g, lattice_height_bound derivation_pair_in_closure * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I (some j))) derivation_pair_in_closure v =
        theta_series_with_shift_gaussian_theta_transformations_3 M τ derivation_pair_in_closure (I (some j)) * fderiv ℂ lattice_height_bound derivation_pair_in_closure v := by
      intro j
      have has_fderiv_proj : HasFDerivAt (fun w => R w j) ((ContinuousLinearMap.proj j).comp D) derivation_pair_in_closure :=
        hasFDerivAt_pi'.1 h_has_fderiv j
      have h0d : HasFDerivAt lattice_height_bound (fderiv ℂ lattice_height_bound derivation_pair_in_closure) derivation_pair_in_closure :=
        ((hA _) derivation_pair_in_closure (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have H_product_rule : HasFDerivAt (fun w => R w j * lattice_height_bound w)
          (R derivation_pair_in_closure j • fderiv ℂ lattice_height_bound derivation_pair_in_closure + lattice_height_bound derivation_pair_in_closure • (ContinuousLinearMap.proj j).comp D) derivation_pair_in_closure :=
        has_fderiv_proj.mul h0d
      have heq : (fun w => R w j * lattice_height_bound w) =ᶠ[nhds derivation_pair_in_closure]
          fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I (some j)) := by
        filter_upwards [(isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds height_zero_one_bound]
          with w hw
        simp only [hR, hθ₀]
        exact div_mul_cancel₀ _ hw
      rw [← heq.fderiv_eq, H_product_rule.fderiv]
      have h_j_bound : (D v) j = 0 := by rw [boolean_component_weight]; rfl
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h_j_bound, smul_eq_mul,
        mul_zero, add_zero]
      simp only [hR, hθ₀]
      field_simp
    apply implies_sum_bounds
    unfold extended_jacobian_determinant
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => t.elim (-(fderiv ℂ lattice_height_bound derivation_pair_in_closure v)) fun k => lattice_height_bound derivation_pair_in_closure * v k, ?_, ?_⟩
    · intro h0
      apply h_v_ne_zero_2
      funext k
      have := congr_fun h0 (some k)
      simpa [height_zero_one_bound, hθ₀] using this
    · funext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
        Option.elim, Pi.zero_apply]
      have hsum : ∑ k : Fin g, fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I s)) derivation_pair_in_closure (Pi.single k 1) *
          (lattice_height_bound derivation_pair_in_closure * v k) = lattice_height_bound derivation_pair_in_closure * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I s)) derivation_pair_in_closure v := by
        rw [continuous_linear_map_expansion _ v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      cases s with
      | none => simp only [hθ₀]; ring
      | some j => rw [height_bound_bilinear j]; ring
  have surjective_d : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ))).mp injective_d
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr injective_d)
    (LinearMap.range_eq_top.mpr surjective_d)
  have hstrict : HasStrictFDerivAt R (E : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) derivation_pair_in_closure := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact analytic_derivation.hasStrictFDerivAt
  have hV : {z | lattice_height_bound z ≠ 0} ∈ nhds derivation_pair_in_closure :=
    (isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds height_zero_one_bound
  have h_zero_locus_prop : R '' {z | lattice_height_bound z ≠ 0} ∈ nhds (R derivation_pair_in_closure) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hV
  obtain ⟨U, h_mem_set_3, hUo, h_nhds_subset⟩ := mem_nhds_iff.mp h_zero_locus_prop
  refine mvpolynomial_vanishes_on_open_set p U hUo ⟨_, h_nhds_subset⟩ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := h_mem_set_3 hw
  exact hp z hz

private def apply_add_hom_to_coeffs {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ L :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private lemma map_coeff_apply {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ)
    (n : σ →₀ ℕ) : (apply_add_hom_to_coeffs φ p).coeff n = φ (p.coeff n) := by
  classical
  unfold apply_add_hom_to_coeffs
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private lemma map_coeffs_additive_gaussian_theta_transformations {L σ : Type} [Field L] (φ : ℂ →+ L) (p q : MvPolynomial σ ℂ) :
    apply_add_hom_to_coeffs φ (p + q) = apply_add_hom_to_coeffs φ p + apply_add_hom_to_coeffs φ q := by
  ext n
  simp [map_coeff_apply]

private lemma map_coeffs_monomial {L σ : Type} [Field L] (φ : ℂ →+ L) (m : σ →₀ ℕ) (a : ℂ) :
    apply_add_hom_to_coeffs φ (monomial m a) = monomial m (φ a) := by
  classical
  ext n
  rw [map_coeff_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma map_coeffs_mul_compat {L σ : Type} [Field L] (i : L →+* ℂ) (φ : ℂ →+ L)
    (hφ : ∀ a l, φ (a * i l) = φ a * l) (h : MvPolynomial σ ℂ) (q : MvPolynomial σ L) :
    apply_add_hom_to_coeffs φ (h * MvPolynomial.map i q) = apply_add_hom_to_coeffs φ h * q := by
  classical
  ext n
  rw [map_coeff_apply, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, hφ, map_coeff_apply]

private lemma map_coeffs_rename_commutes {L σ ι : Type} [Field L] (φ : ℂ →+ L) (f : σ → ι)
    (p : MvPolynomial σ ℂ) : apply_add_hom_to_coeffs φ (rename f p) = rename f (apply_add_hom_to_coeffs φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [rename_monomial, map_coeffs_monomial, map_coeffs_monomial, rename_monomial]
  | add p q hp hq => rw [map_add, map_coeffs_additive_gaussian_theta_transformations, map_coeffs_additive_gaussian_theta_transformations, hp, hq, map_add]

private lemma ideal_membership_lift_gaussian_theta_transformations {L : Type} [Field L] (i : L →+* ℂ) {σ ι : Type}
    (f : σ → ι) (J : Ideal (MvPolynomial ι L)) (G : MvPolynomial σ ℂ) (hG : G ≠ 0)
    (hmem : rename f G ∈ Ideal.map (MvPolynomial.map i) J) :
    ∃ G' : MvPolynomial σ L, G' ≠ 0 ∧ rename f G' ∈ J := by
  classical
  let _ : Algebra L ℂ := i.toAlgebra
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hG
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L ℂ, ψ (G.coeff m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm ((Module.forall_dual_apply_eq_zero_iff L (G.coeff m)).mp hcon)
  set φ : ℂ →+ L := ψ.toAddMonoidHom with phi_def
  have hφ : ∀ a l, φ (a * i l) = φ a * l := by
    intro a l
    have implies_hecke_eigenvec_and_sl2_triple_3 : a * i l = l • a := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp only [phi_def, LinearMap.toAddMonoidHom_coe, implies_hecke_eigenvec_and_sl2_triple_3, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ x ∈ Ideal.map (MvPolynomial.map i) J, ∀ h, apply_add_hom_to_coeffs φ (h * x) ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro h
      rw [map_coeffs_mul_compat i φ hφ]
      exact J.mul_mem_left _ hq
    | zero =>
      intro h
      have : apply_add_hom_to_coeffs φ (h * 0) = 0 := by
        ext n
        simp [map_coeff_apply]
      rw [this]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      intro h
      rw [mul_add, map_coeffs_additive_gaussian_theta_transformations]
      exact J.add_mem (hx h) (hy h)
    | smul a x _ hx =>
      intro h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * a)
  refine ⟨apply_add_hom_to_coeffs φ G, fun h0 => hψ ?_, ?_⟩
  · have := congrArg (fun p => p.coeff m) h0
    simpa [map_coeff_apply, phi_def] using this
  · rw [← map_coeffs_rename_commutes]
    simpa using key _ hmem 1

private lemma homogeneous_component_rename_commutes_gaussian_theta_transformations {R : Type} [CommSemiring R] {σ ι : Type} (f : σ → ι)
    (P : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (rename f P) = rename f (homogeneousComponent d P) :=
  (rename_homogeneousComponent d P).symm

private lemma aeval_homogeneous_scaling_weighted_dehomogenization_cone {L K σ : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial σ L} {d : ℕ} (hH : H.IsHomogeneous d) (t : K) (u : σ → K) :
    aeval (fun o => t * u o) H = t ^ d * aeval u H := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : ∑ i ∈ m.support, m i = d := by
    have := hH (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private lemma aeval_dehomogenize_homogeneous {L K ι : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial (Option ι) L} {d : ℕ} (hH : H.IsHomogeneous d) (u : Option ι → K)
    (hu : u none ≠ 0) :
    aeval (fun j => u (some j) / u none)
        (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      (u none)⁻¹ ^ d * aeval u H := by
  have hcomp : aeval (fun j => u (some j) / u none)
      (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      aeval (fun o => (u none)⁻¹ * u o) H := by
    change aeval _ (bind₁ _ H) = _
    rw [aeval_bind₁]
    congr 2
    funext o
    cases o <;> simp [div_eq_inv_mul, hu]
  rw [hcomp, aeval_homogeneous_scaling_weighted_dehomogenization_cone hH]

private lemma dehomogenize_nonvanishing {L : Type} [Field L] [Infinite L] {ι K : Type} [Field K]
    [Algebra L K] (H : MvPolynomial (Option ι) L) (d : ℕ) (hH : H.IsHomogeneous d)
    (kernel_nonzero : H ≠ 0) (u : Option ι → K) (hu : u none ≠ 0) (h : aeval u H = 0) :
    ∃ p : MvPolynomial ι L, p ≠ 0 ∧ aeval (fun j => u (some j) / u none) p = 0 := by
  refine ⟨aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H, fun hp => kernel_nonzero ?_,
    by rw [aeval_dehomogenize_homogeneous hH u hu, h, mul_zero]⟩
  have hX : (X none : MvPolynomial (Option ι) L) * H = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, map_mul, eval_X]
    by_cases boolean_component_weight : v none = 0
    · rw [boolean_component_weight, zero_mul]
    · have h1 := aeval_dehomogenize_homogeneous (K := L) hH v boolean_component_weight
      rw [hp, map_zero] at h1
      have h2 : aeval v H = 0 := by
        have := h1.symm
        rwa [mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero boolean_component_weight))] at this
      have h3 : eval v H = 0 := h2
      rw [h3, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

private def double_index (c : derivation_rank_kernel_structure g M) : derivation_rank_kernel_structure g (2 * M) :=
  (fun j => ⟨2 * (c.1 j : ℕ), by have := (c.1 j).2; omega⟩,
    fun j => ⟨2 * (c.2 j : ℕ), by have := (c.2 j).2; omega⟩)

private lemma doubling_invariance (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 (2 * M) τ z (double_index c) = theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
  unfold theta_series_with_shift_gaussian_theta_transformations_3 double_index
  refine tsum_congr fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma cone_nonvanishing_X {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} (hcone : kernel_equals_evaluation_ideal L i τ M F ρ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) (hW : ∃ z, extended_jacobian_determinant M τ z I ≠ 0) :
    ρ (X (I none)) ≠ 0 := by
  obtain ⟨z, hz⟩ := hW
  intro h0
  have hrel : X (I none) ∈ extended_vanishing_ideal L i τ M := by
    rw [← hcone]; exact RingHom.mem_ker.mpr h0
  rw [ideal_membership_via_evaluation_gaussian_theta_transformations_2] at hrel
  have hθ : (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I none)) = fun _ => 0 :=
    funext fun w => by simpa using hrel w
  apply hz
  apply Matrix.det_eq_zero_of_row_eq_zero none
  intro t
  cases t with
  | none => simpa using hrel z
  | some k => simp [hθ]

theorem transcendence_degree_implies_basis_existence (h : transcendence_degree_exact) : transcendence_basis_existence_from_ideal := by
  intro g M hM τ hτ L _ _ i F _ _ ρ hcone h_log_height_nonneg_4 hgen I hW
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hc0 : ρ (X (I none)) ≠ 0 := cone_nonvanishing_X hcone I hW
  have hρ : ∀ P, ρ P = aeval (fun c => ρ (X c)) P := fun P => by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  have hmem : ∀ c, ρ (X c) / ρ (X (I none)) ∈ intermediate_field_from_ratio hM ρ := by
    intro c
    have e : ρ (X c) / ρ (X (I none)) = (ρ (X c) / ρ (X (zero_cocycle hM))) /
        (ρ (X (I none)) / ρ (X (zero_cocycle hM))) := by
      field_simp
    rw [e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨I none, rfl⟩)
  let s : derivation_rank_kernel_structure g M → intermediate_field_from_ratio hM ρ := fun c => ⟨_, hmem c⟩
  let x : Fin g → intermediate_field_from_ratio hM ρ := fun j => s (I (some j))
  refine ⟨x, fun j => rfl, ?_⟩
  have h_alg_indep_3 : AlgebraicIndependent L
      (fun j : Fin g => ρ (X (I (some j))) / ρ (X (I none))) := by
    rw [algebraicIndependent_iff]
    intro p hp
    obtain ⟨H, D, hH⟩ := polynomial_divisibility_lift p
    have hrel : rename I H ∈ extended_vanishing_ideal L i τ M := by
      rw [← hcone, RingHom.mem_ker, hρ, aeval_rename, aeval_def]
      rw [hH F (algebraMap L F) ((fun c => ρ (X c)) ∘ I) hc0]
      rw [aeval_def] at hp
      simp only [Function.comp_apply]
      rw [hp, mul_zero]
    rw [ideal_membership_via_evaluation_gaussian_theta_transformations_2] at hrel
    have hpi : p.map i = 0 := by
      refine dehomogenized_polynomial_vanishes hτ I hW _ fun z hz => ?_
      have h1 := hrel z
      rw [eval₂_rename, hH ℂ i _ hz] at h1
      rw [eval_map]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hz)
    exact (MvPolynomial.map_injective i i.injective) (by rw [hpi, map_zero])
  have hind : AlgebraicIndependent L x :=
    AlgebraicIndependent.of_comp (intermediate_field_from_ratio hM ρ).val h_alg_indep_3
  have halg : ∀ c, IsAlgebraic (IntermediateField.adjoin L (Set.range x)) (s c) := by
    intro c
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_cases hcc : c = I none
    · subst hcc
      have : s (I none) = 1 := Subtype.ext (div_self hc0)
      rw [this]; exact isAlgebraic_one
    by_contra hc
    have h_alg_independent_4 : AlgebraicIndependent L (fun o : Option (Fin g) => o.elim (s c) x) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, hc⟩
    have hF := h_alg_independent_4.map' (f := (intermediate_field_from_ratio hM ρ).val) Subtype.val_injective
    let cs : Option (Option (Fin g)) → derivation_rank_kernel_structure g M :=
      fun o => o.elim (I none) fun o' => o'.elim c fun j => I (some j)
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact absurd (Subsingleton.elim _ _) hcc
      · exact hg
    set J := evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ (2 * M) (Equiv.refl _) (fun _ => 1)
      with def_j_eq
    have left_kernel_of_one_minus_eps : J = extended_vanishing_ideal ℂ (RingHom.id ℂ) τ (2 * M) := by
      simp only [def_j_eq, evaluation_ideal_gaussian_theta_transformations_4, extended_vanishing_ideal, Equiv.refl_apply, one_mul]
    let e : Fin (g + 2) ≃ Option (Option (Fin g)) :=
      (_root_.finSuccEquiv (g + 1)).trans (Equiv.optionCongr (_root_.finSuccEquiv g))
    let f2 : Option (Option (Fin g)) → derivation_rank_kernel_structure g (2 * M) :=
      fun o => double_index (cs o)
    let v : Option (Option (Fin g)) → MvPolynomial (derivation_rank_kernel_structure g (2 * M)) ℂ ⧸ J :=
      fun o => Ideal.Quotient.mk J (X (f2 o))
    have not_indep_x := (h g (2 * M) τ (Equiv.refl _) (fun _ => 1) hg (by omega) (dvd_mul_right 2 M)
      hτ fun _ => one_ne_zero).2 (v ∘ e)
    rw [algebraicIndependent_equiv, algebraicIndependent_iff] at not_indep_x
    push Not at not_indep_x
    obtain ⟨G, h_group, hG⟩ := not_indep_x
    have boolean_component_weight : aeval v G = Ideal.Quotient.mkₐ ℂ J (rename f2 G) := by
      rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℂ J), aeval_rename]
      rfl
    have rename_f2_in_j : rename f2 G ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← boolean_component_weight, h_group]
    rw [left_kernel_of_one_minus_eps, ideal_membership_via_evaluation_gaussian_theta_transformations_2] at rename_f2_in_j
    have h_in_vanishing_ideal_2 : rename cs G ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M := by
      rw [ideal_membership_via_evaluation_gaussian_theta_transformations_2]
      intro z
      have := rename_f2_in_j z
      rw [eval₂_rename] at this ⊢
      simpa only [f2, Function.comp_def, doubling_invariance] using this
    obtain ⟨G', hG', membership_lift_result⟩ := ideal_membership_lift_gaussian_theta_transformations i cs _ G hG (hgen h_in_vanishing_ideal_2)
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G' ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply hG'
      rw [← sum_homogeneousComponent G']
      exact Finset.sum_eq_zero fun d _ => cubic_diophantine_bound_for_helper_fn d
    have h_homogeneous_in_ideal := homogeneous_component_in_ideal_gaussian_theta_transformations_3 g M hg L i τ hτ _ membership_lift_result d
    rw [homogeneous_component_rename_commutes_gaussian_theta_transformations, ← hcone, RingHom.mem_ker, hρ, aeval_rename] at h_homogeneous_in_ideal
    obtain ⟨p, hp, hp0⟩ := dehomogenize_nonvanishing _ d (homogeneousComponent_isHomogeneous d G')
      hd ((fun c => ρ (X c)) ∘ cs) hc0 h_homogeneous_in_ideal
    rw [algebraicIndependent_iff] at hF
    apply hp
    apply hF
    have h_sum_elim_eq : (⇑(intermediate_field_from_ratio hM ρ).val ∘ fun o : Option (Fin g) => o.elim (s c) x) =
        fun j => ((fun c => ρ (X c)) ∘ cs) (some j) / ((fun c => ρ (X c)) ∘ cs) none := by
      funext o
      cases o <;> rfl
    rw [h_sum_elim_eq]
    exact hp0
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L (Set.range x)
  have cubic_diophantine_bound_for_helper_fn : ∀ k : intermediate_field_from_ratio hM ρ, k ∈ algebraicClosure E (intermediate_field_from_ratio hM ρ) := by
    intro k
    have h_ratio_well_def : ∀ c, (⟨ρ (X c) / ρ (X (zero_cocycle hM)),
        IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediate_field_from_ratio hM ρ) ∈
          algebraicClosure E (intermediate_field_from_ratio hM ρ) := by
      intro c
      have e : (⟨ρ (X c) / ρ (X (zero_cocycle hM)),
          IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediate_field_from_ratio hM ρ) =
            s c / s (zero_cocycle hM) := by
        apply Subtype.ext
        simp only [s, IntermediateField.coe_div]
        field_simp
      rw [e]
      exact div_mem (mem_algebraicClosure_iff.mpr (halg c))
        (mem_algebraicClosure_iff.mpr (halg _))
    let T := ((algebraicClosure E (intermediate_field_from_ratio hM ρ)).restrictScalars L).map
      (intermediate_field_from_ratio hM ρ).val
    have hle : intermediate_field_from_ratio hM ρ ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨_, h_ratio_well_def c, rfl⟩
    obtain ⟨y, hy, hyk⟩ := hle k.2
    have : y = k := Subtype.ext hyk
    exact this ▸ hy
  exact ⟨fun k => mem_algebraicClosure_iff.mp (cubic_diophantine_bound_for_helper_fn k)⟩

end bounded_height_framework.gaussian_theta_transformations
