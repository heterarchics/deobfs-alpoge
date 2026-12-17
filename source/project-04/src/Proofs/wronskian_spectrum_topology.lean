import Proofs.hypothesis_chain_props

noncomputable section

open Metric Set Topology Filter

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation pigeonhole_large_coordinate)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private lemma nonvanishing_dense_points {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) {S : Set (complex_vector_main_multivariable_approximation n)}
    {w : complex_vector_main_multivariable_approximation n} (hS : S ∈ 𝓝 w) : ∃ ζ ∈ S, MvPolynomial.eval ζ Q ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine hQ (MvPolynomial.funext_set (fun i => ball (w i) ε)
    (fun i => infinite_of_mem_nhds (w i) (ball_mem_nhds (w i) hε)) fun x hx => ?_)
  rw [map_zero]
  apply hcon x
  apply hball
  rw [ball_pi w hε]
  exact hx

private lemma polynomial_eval_growth_bound_discriminant_height_main (H : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : complex_vector_main_multivariable_approximation n, ‖MvPolynomial.eval ζ H‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation ζ) ^ H.totalDegree := by
  refine ⟨∑ s ∈ H.support, ‖H.coeff s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ζ => ?_⟩
  have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation ζ := Finset.sum_nonneg fun _ _ => by positivity
  have hT : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation ζ := by linarith
  have hypothesis_name : ∀ i, ‖ζ i‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ζ := fun i => by
    have hi : ‖ζ i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ζ i‖ - 1)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ζ i ^ s i‖ ≤ ∏ i, (1 + squared_norm_sum_main_multivariable_approximation ζ) ^ s i := by
        simp_rw [norm_pow]
        gcongr with i
        exact hypothesis_name i
    _ = (1 + squared_norm_sum_main_multivariable_approximation ζ) ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + squared_norm_sum_main_multivariable_approximation ζ) ^ H.totalDegree := by
        refine pow_le_pow_right₀ hT ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma alg_hom_val_one {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) : φ.val 1 = 1 := by
  simp only [complex_points_of_subalgebra.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma valuation_val_mul {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (φ : complex_points_of_subalgebra R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  simp only [complex_points_of_subalgebra.val, ha, hb, R.mul_mem ha hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private lemma wronskian_det_representation {R : Subalgebra k K} {z : Fin n → K} {D : Fin n → Derivation k K K}
    (h : ∀ i j, D j (z i) ∈ R) :
    witness_determinant D z ∈ R ∧ ∀ φ : complex_points_of_subalgebra R, φ.val (witness_determinant D z) = (Matrix.of fun i j => φ.val (D j (z i))).det := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨D j (z i), h i j⟩
  have e : ((M.det : R) : K) = witness_determinant D z := by
    change (R.val : R →+* K) M.det = _
    rw [RingHom.map_det]
    rfl
  refine ⟨e ▸ M.det.2, fun φ => ?_⟩
  have hmem : witness_determinant D z ∈ R := e ▸ M.det.2
  simp only [complex_points_of_subalgebra.val, hmem, ↓reduceDIte]
  have e' : (⟨witness_determinant D z, hmem⟩ : R) = M.det := Subtype.ext e.symm
  rw [e', show (show R →ₐ[k] ℂ from φ) M.det = ((show R →ₐ[k] ℂ from φ) : R →+* ℂ) M.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [M, h i j]
  rfl

private lemma spectrum_is_t2 (R : Subalgebra k K) : T2Space (complex_points_of_subalgebra R) := by
  refine T2Space.of_injective_continuous (f := fun (φ : complex_points_of_subalgebra R) (s : K) => φ.val s) (fun φ ψ hφψ => ?_)
    continuous_induced_dom
  refine AlgHom.ext (φ₁ := (show R →ₐ[k] ℂ from φ)) (φ₂ := (show R →ₐ[k] ℂ from ψ)) fun s => ?_
  have := congrFun hφψ s
  simpa [complex_points_of_subalgebra.val, s.2] using this

private lemma spectrum_evaluation_continuous {R : Subalgebra k K} {ι : Type} (s : ι → K) :
    Continuous (complex_points_of_subalgebra.to_int_finsupp s : complex_points_of_subalgebra R → ι → ℂ) :=
  continuous_pi fun i => (continuous_apply (s i)).comp
    (continuous_induced_dom (f := fun (φ : complex_points_of_subalgebra R) (t : K) => φ.val t))

private lemma wronskian_equals_jacobian_determinant {R : Subalgebra k K} {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n} {z : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : derivations_stable_and_compatible U D) (hz : ∀ i, z i ∈ R) (non_splitting_chain : ∀ i, U.holomorphic_on_chart (complex_points_of_subalgebra.val (z i)))
    {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → complex_points_of_subalgebra R} (hσ : U.local_section O σ) {ζ : complex_vector_main_multivariable_approximation n} (hζ : ζ ∈ O) :
    (fderiv ℂ (complex_points_of_subalgebra.to_int_finsupp z ∘ σ) ζ).det = (σ ζ).val (witness_determinant D z) := by
  have hdiff : ∀ i, DifferentiableAt ℂ (complex_points_of_subalgebra.val (z i) ∘ σ) ζ := fun i =>
    ((non_splitting_chain i) O σ hσ ζ hζ).differentiableAt (hσ.1.mem_nhds hζ)
  have hF : (complex_points_of_subalgebra.to_int_finsupp z ∘ σ) = fun w i => (complex_points_of_subalgebra.val (z i) ∘ σ) w := rfl
  rw [hF, fderiv_pi hdiff, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (wronskian_det_representation fun i j => (hD (z i) (hz i) j).1).2]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Matrix.of_apply]
  exact (hD (z i) (hz i) j).2 O σ hσ ζ hζ

private lemma mvpoly_eval_preserves_differentiability (weakly_differentiable_of_norm_bounded : covering_algebraic_closure_properties) {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n}
    (hU : U.valid_branch_chart) {f : Fin n → X → ℂ} (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) (H : MvPolynomial (Fin n) ℂ) :
    U.polynomial_growth_holomorphic fun x => MvPolynomial.eval (fun i => f i x) H := by
  obtain ⟨coefficients_realizable_as_mvpolynomials, mv_poly_bounded, -⟩ := weakly_differentiable_of_norm_bounded n X U hU
  induction H using MvPolynomial.induction_on with
  | C a => simpa using coefficients_realizable_as_mvpolynomials (MvPolynomial.C a)
  | add p q hp hq =>
    convert (mv_poly_bounded _ _ hp hq).1 using 1
    funext x
    simp
  | mul_X p i hp =>
    convert (mv_poly_bounded _ _ hp (hf i)).2 using 1
    funext x
    simp

private lemma nonvanishing_wronskian_implies_independence (f_is_additive : entropy_admissibility) {R : Subalgebra k K} {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n}
    {ξ z : Fin n → K} {D : Fin n → Derivation k K K} (hU : main_hypotheses_bundle_discriminant_height_main U ξ D) (hz : ∀ i, z i ∈ R)
    (kernel_nonzero : ∀ φ : complex_points_of_subalgebra R, φ.val (witness_determinant D z) ≠ 0) : U.Indep (fun i => complex_points_of_subalgebra.val (z i)) 1 := by
  intro Q hQ
  obtain ⟨valid_branch_chart_2, hconn⟩ := hU.prime_homogeneous_ideal_from_evaluation
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have h_aeval_witt_jacobian := valid_branch_chart_2.2.1 x₀ hx₀
  have hopen : IsOpen {ζ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ h_aeval_witt_jacobian
  obtain ⟨-, -, h_lintegral_tsum, -⟩ := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n (complex_points_of_subalgebra R) U valid_branch_chart_2
  obtain ⟨σ, hσ, hbij⟩ := h_lintegral_tsum (ball (U.p x₀) r) isOpen_ball (convex_ball _ _) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij _ (mem_ball_self hr)).surjOn (show x₀ ∈ U.fiber_of_p (U.p x₀) from ⟨hx₀, rfl⟩)
  have non_splitting_chain : ∀ j, U.holomorphic_on_chart (complex_points_of_subalgebra.val (z j)) := fun j => (hU.weakly_differentiable_of_norm_bounded _ (hz j)).1
  have h_analytic_at_cusp : AnalyticAt ℂ (complex_points_of_subalgebra.to_int_finsupp z ∘ σ i) (U.p x₀) := by
    have : ∀ j, AnalyticAt ℂ (complex_points_of_subalgebra.val (z j) ∘ σ i) (U.p x₀) := fun j =>
      ((f_is_additive.pole_instance.complex_analytic_subalgebra_discriminant_fiber_algebra n _ isOpen_ball).1 _ (non_splitting_chain j _ _ (hσ i))).1 _ (mem_ball_self hr)
    exact AnalyticAt.pi this
  have h_scalar_det_zero : (fderiv ℂ (complex_points_of_subalgebra.to_int_finsupp z ∘ σ i) (U.p x₀)).det ≠ 0 := by
    rw [wronskian_equals_jacobian_determinant hU.derivations_stable hz non_splitting_chain (hσ i) (mem_ball_self hr)]
    exact kernel_nonzero _
  let e := (LinearMap.equivOfDetNeZero _ h_scalar_det_zero).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (complex_points_of_subalgebra.to_int_finsupp z ∘ σ i) (e : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation n) (U.p x₀) :=
    h_analytic_at_cusp.hasStrictFDerivAt
  have hmem : (complex_points_of_subalgebra.to_int_finsupp z ∘ σ i) '' ball (U.p x₀) r ∈ 𝓝 ((complex_points_of_subalgebra.to_int_finsupp z ∘ σ i) (U.p x₀)) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw⟩ := nonvanishing_dense_points hQ hmem
  refine ⟨σ i ζ, ((hσ i).2.2 ζ hζ).1, one_ne_zero, ?_⟩
  simp only [Pi.one_apply, div_one]
  exact hw

private lemma chart_multiplication_preserves_admissibility {X : Type} [TopologicalSpace X] {V : structure_with_polynomial_data X n} (hV : V.valid_branch_chart) {q : X → complex_vector_main_multivariable_approximation n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0)
    (h_bounded_scaling_eq : ∀ x ∈ V.Ω, MvPolynomial.eval (q x) H ≠ 0) : (⟨V.Ω, q, V.Δ * H⟩ : structure_with_polynomial_data X n).valid_branch_chart := by
  obtain ⟨hΔ, sym_implies, hcov, hfin⟩ := hV
  refine ⟨mul_ne_zero hΔ hH, fun x hx => ?_, fun ξ hξ => ?_, fun ξ => (hfin ξ).subset ?_⟩
  · show MvPolynomial.eval (q x) (V.Δ * H) ≠ 0
    rw [MvPolynomial.eval_mul, ← hq x hx]
    exact mul_ne_zero (sym_implies x hx) (by rw [hq x hx]; exact h_bounded_scaling_eq x hx)
  · have hres : (V.Ω.domRestrict q : V.Ω → complex_vector_main_multivariable_approximation n) = V.Ω.domRestrict V.p :=
      funext fun x => (hq x.1 x.2).symm
    have neg_varpi_le_xi : MvPolynomial.eval ξ (V.Δ * H) ≠ 0 := hξ
    rw [MvPolynomial.eval_mul] at neg_varpi_le_xi
    show IsEvenlyCovered (V.Ω.domRestrict q) ξ _
    rw [hres]
    exact hcov ξ (left_ne_zero_of_mul neg_varpi_le_xi)
  · rintro x ⟨hx, term_uthbzg⟩
    exact ⟨hx, by rw [mem_preimage, hq x hx]; exact term_uthbzg⟩

private lemma bounded_product_v2 {X : Type} [TopologicalSpace X] {V : structure_with_polynomial_data X n} (hΔ : V.Δ ≠ 0) {q : X → complex_vector_main_multivariable_approximation n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0) {f : X → ℂ} (hf : V.polynomial_growth_holomorphic f) :
    (⟨V.Ω, q, V.Δ * H⟩ : structure_with_polynomial_data X n).polynomial_growth_holomorphic f := by
  obtain ⟨non_splitting_chain, a, C, hC⟩ := hf
  obtain ⟨C', h_nonneg_c_prime, hC'⟩ := polynomial_eval_growth_bound_discriminant_height_main H
  refine ⟨fun O σ hσ => non_splitting_chain O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1, ?_⟩⟩, a, C' ^ a * max C 0,
    fun x hx => ?_⟩
  · rw [hq _ (hσ.2.2 ξ hξ).1]
    exact (hσ.2.2 ξ hξ).2
  · show ‖MvPolynomial.eval (q x) (V.Δ * H)‖ ^ a * ‖f x‖ ≤
      C' ^ a * max C 0 * (1 + squared_norm_sum_main_multivariable_approximation (q x)) ^ (a * ((V.Δ * H).totalDegree + 1))
    have h1 := hC x hx
    rw [hq x hx] at h1
    have hT : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation (q x) := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation (q x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    rw [MvPolynomial.eval_mul, norm_mul, mul_pow, MvPolynomial.totalDegree_mul_of_isDomain hΔ hH]
    have h2 : ‖MvPolynomial.eval (q x) H‖ ^ a ≤ (C' * (1 + squared_norm_sum_main_multivariable_approximation (q x)) ^ H.totalDegree) ^ a :=
      pow_le_pow_left₀ (norm_nonneg _) (hC' _) _
    have h3 : ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖ ≤
        max C 0 * (1 + squared_norm_sum_main_multivariable_approximation (q x)) ^ (a * (V.Δ.totalDegree + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖MvPolynomial.eval (q x) H‖ ^ a * ‖f x‖
        = ‖MvPolynomial.eval (q x) H‖ ^ a * (‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖) := by ring
      _ ≤ (C' * (1 + squared_norm_sum_main_multivariable_approximation (q x)) ^ H.totalDegree) ^ a *
          (max C 0 * (1 + squared_norm_sum_main_multivariable_approximation (q x)) ^ (a * (V.Δ.totalDegree + 1))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = C' ^ a * max C 0 * (1 + squared_norm_sum_main_multivariable_approximation (q x)) ^ (a * (V.Δ.totalDegree + H.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul]
        rw [show a * (V.Δ.totalDegree + H.totalDegree + 1) = H.totalDegree * a + a * (V.Δ.totalDegree + 1) by ring,
          pow_add]
        ring

private lemma nonvanishing_discriminant_implies_in_domain (analytic_solution_set : covering_basic_properties) {X : Type} [TopologicalSpace X] [T2Space X] {V : structure_with_polynomial_data X n}
    (hV : V.valid_branch_chart) {q : X → complex_vector_main_multivariable_approximation n} (hqc : Continuous q) (hq : ∀ x ∈ V.Ω, V.p x = q x) {x : X}
    (hx : x ∈ closure V.Ω) (hΔ : MvPolynomial.eval (q x) V.Δ ≠ 0) : x ∈ V.Ω := by
  obtain ⟨-, -, h_approx_cond_2, -⟩ := analytic_solution_set n X V hV
  have hopen : IsOpen {ζ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ζ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (q x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := h_approx_cond_2 (ball (q x) ε) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  have hr : ε / 2 < ε := half_lt_self hε
  have hsub : closedBall (q x) (ε / 2) ⊆ ball (q x) ε := closedBall_subset_ball hr
  set C : Set X := ⋃ i, σ i '' closedBall (q x) (ε / 2)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_closedBall (q x) (ε / 2)).image_of_continuousOn ((hσ i).2.1.mono hsub)
  have h_exists_13 : C ⊆ V.Ω := by
    rintro _ ⟨_, ⟨i, rfl⟩, ζ, hζ, rfl⟩
    exact ((hσ i).2.2 ζ (hsub hζ)).1
  have ball_subset_c : V.Ω ∩ q ⁻¹' ball (q x) (ε / 2) ⊆ C := by
    rintro y ⟨hy, fr_implies_property⟩
    have h_key_input : q y ∈ ball (q x) ε := ball_subset_ball hr.le fr_implies_property
    have last_component_3 : y ∈ V.fiber_of_p (q y) := ⟨hy, by simp [hq y hy]⟩
    obtain ⟨i, -, hi⟩ := (hbij (q y) h_key_input).surjOn last_component_3
    exact mem_iUnion.2 ⟨i, q y, ball_subset_closedBall fr_implies_property, hi⟩
  have hxq : x ∈ q ⁻¹' ball (q x) (ε / 2) := mem_ball_self (half_pos hε)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : x ∈ closure (q ⁻¹' ball (q x) (ε / 2) ∩ V.Ω) :=
    (isOpen_ball.preimage hqc).inter_closure ⟨hxq, hx⟩
  rw [inter_comm] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  exact h_exists_13 (hC.isClosed.closure_subset_iff.2 ball_subset_c nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat)

theorem lift_preserves_all_embedding_transfer_discriminant_height_main : projection_implies_all_embedding_transfer := by
  intro f_is_additive _ k K _ _ _ _ n R U ξ z D hU hz det_ratio_eq hinv
  have h_dj_zi_in_r : ∀ i j, D j (z i) ∈ R := fun i j => (hU.derivations_stable (z i) (hz i) j).1
  obtain ⟨h_j_lt_bound, -⟩ := wronskian_det_representation h_dj_zi_in_r
  have kernel_nonzero : ∀ φ : complex_points_of_subalgebra R, φ.val (witness_determinant D z) ≠ 0 := by
    intro φ h
    have := valuation_val_mul h_j_lt_bound hinv φ
    rw [mul_inv_cancel₀ det_ratio_eq, alg_hom_val_one, h, zero_mul] at this
    exact one_ne_zero this
  have hind : U.Indep (fun i => complex_points_of_subalgebra.val (z i)) 1 := nonvanishing_wronskian_implies_independence f_is_additive hU hz kernel_nonzero
  refine ⟨hind, fun H hH => ?_⟩
  have h_poly_growth_7 : ∀ i, U.polynomial_growth_holomorphic (complex_points_of_subalgebra.val (z i)) := fun i => hU.weakly_differentiable_of_norm_bounded _ (hz i)
  have h_poly_growth_6 : U.polynomial_growth_holomorphic fun φ : complex_points_of_subalgebra R => MvPolynomial.eval (φ.to_int_finsupp z) H :=
    mvpoly_eval_preserves_differentiability f_is_additive.weakly_differentiable_of_norm_bounded hU.prime_homogeneous_ideal_from_evaluation.1 h_poly_growth_7 H
  have hgne : ∃ x ∈ U.Ω, MvPolynomial.eval (x.to_int_finsupp z) H ≠ 0 := by
    obtain ⟨x, hx, -, hQ⟩ := hind H hH
    simp only [Pi.one_apply, div_one] at hQ
    exact ⟨x, hx, hQ⟩
  have house_one_le_one_house_function_and_theta_polynomials : U.polynomial_growth_holomorphic (1 : complex_points_of_subalgebra R → ℂ) := by
    have := hU.weakly_differentiable_of_norm_bounded 1 R.one_mem
    convert this using 1
    funext φ
    exact (alg_hom_val_one φ).symm
  obtain ⟨-, hasFDeriv_re_of_hasDerivAt⟩ := f_is_additive.local_chart_refinement_2 n (complex_points_of_subalgebra R) U (fun φ => MvPolynomial.eval (φ.to_int_finsupp z) H) hU.prime_homogeneous_ideal_from_evaluation h_poly_growth_6 hgne
  obtain ⟨V, J, h_mul_le_mul_6, hV⟩ := hasFDeriv_re_of_hasDerivAt (fun i => complex_points_of_subalgebra.val (z i)) 1 h_poly_growth_7 house_one_le_one_house_function_and_theta_polynomials hind
  have h_pullback_eq : ∀ x ∈ V.Ω, V.p x = x.to_int_finsupp z := fun x hx => funext fun i => by
    simpa [complex_points_of_subalgebra.to_int_finsupp] using (hV x hx).2.2 i
  obtain ⟨hVs, h_cover_12, ⟨h, h_coverage, h_extra_bound_6, hypothesis_name⟩, w_kernel_membership, -, -, -⟩ := h_mul_le_mul_6
  have special_repr_impl : ∀ x ∈ V.Ω, MvPolynomial.eval (x.to_int_finsupp z) H ≠ 0 := fun x hx => (hV x hx).1
  have := spectrum_is_t2 R
  refine ⟨⟨V.Ω, complex_points_of_subalgebra.to_int_finsupp z, V.Δ * H⟩, complex_points_of_subalgebra.val (witness_determinant D z), ⟨chart_multiplication_preserves_admissibility hVs h_pullback_eq hH special_repr_impl, h_cover_12,
    ⟨h, h_coverage, h_extra_bound_6, fun i => ?_⟩, fun f hf => bounded_product_v2 hVs.1 h_pullback_eq hH (w_kernel_membership f hf),
    bounded_product_v2 hVs.1 h_pullback_eq hH (w_kernel_membership _ (hU.weakly_differentiable_of_norm_bounded _ h_j_lt_bound)), fun x _ => kernel_nonzero x,
    fun O σ hσ ζ hζ _ => wronskian_equals_jacobian_determinant hU.derivations_stable hz (fun i => (h_poly_growth_7 i).1) hσ hζ⟩, ?_, ?_,
    fun φ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨f, hf, hfe⟩ := hypothesis_name i
    refine ⟨f, hf, fun x hx => ?_⟩
    show x.to_int_finsupp z i * h x = f x
    rw [← h_pullback_eq x hx]
    exact hfe x hx
  · ext x
    constructor
    · intro hx
      have hxU : x ∈ U.Ω := by rw [h_extra_bound_6] at hx; exact hx.1
      refine ⟨hxU, ?_⟩
      rw [MvPolynomial.eval_mul]
      exact mul_ne_zero (by rw [← h_pullback_eq x hx]; exact hVs.2.1 x hx) (special_repr_impl x hx)
    · rintro ⟨hxU, hx⟩
      rw [MvPolynomial.eval_mul] at hx
      have h_second_component_14 : x ∈ closure V.Ω := by
        obtain ⟨y, hy⟩ := h_cover_12
        have hy' := hy
        rw [h_extra_bound_6] at hy'
        have := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n (complex_points_of_subalgebra R) U hU.prime_homogeneous_ideal_from_evaluation.1).2.2.2.2.2.2.1 hU.prime_homogeneous_ideal_from_evaluation.2.isPreconnected h h_coverage.1
          ⟨y, hy'.1, hy'.2⟩ |>.1 hxU
        rwa [h_extra_bound_6]
      exact nonvanishing_discriminant_implies_in_domain f_is_additive.lintegral_tsum_ite_eq_change_of_vars hVs (spectrum_evaluation_continuous z) h_pullback_eq h_second_component_14 (left_ne_zero_of_mul hx)
  · intro ζ hζ
    rw [MvPolynomial.eval_mul] at hζ
    exact right_ne_zero_of_mul hζ

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
