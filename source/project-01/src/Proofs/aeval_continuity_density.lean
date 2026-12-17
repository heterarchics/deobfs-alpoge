import Proofs.scheme_ideal_approximation
import Proofs.root_norm_approximation
import Proofs.poly_nonvanishing_dense
import Proofs.integral_ring_hom_extension
import Proofs.finite_extension_separation
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial

open Filter Topology Polynomial

namespace bounded_height_framework_2.main_multivariable_approximation.integral_element_approximation

variable {k A : Type*} [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A] {s : ℕ}
  [Algebra (MvPolynomial (Fin s) k) A] [IsScalarTower k (MvPolynomial (Fin s) k) A]

noncomputable abbrev ring_hom_from_pq (y : Fin s → ℂ) : MvPolynomial (Fin s) k →+* ℂ :=
  (MvPolynomial.aeval y : MvPolynomial (Fin s) k →ₐ[k] ℂ).toRingHom

omit [Algebra k A] in
theorem aeval_continuous_integral_element_approximation_3 (p : MvPolynomial (Fin s) k) :
    Continuous fun y : Fin s → ℂ => ring_hom_from_pq y p := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def]
  simp_rw [← MvPolynomial.eval_map]
  exact MvPolynomial.continuous_eval _

omit [IsDomain A] in
theorem aeval_factors_through_algebra_map (z : A →ₐ[k] ℂ) :
    (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      ring_hom_from_pq (fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i))) := by
  refine MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_)
  · simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    simp
  · simp

theorem approximation_by_integral_element_gaussian_theta_transformations {ι : Type*} [Finite ι] [IsDomain (MvPolynomial (Fin s) k)]
    [IsIntegrallyClosed (MvPolynomial (Fin s) k)] [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) k) A)) (z : A →ₐ[k] ℂ) (u : A)
    (hu : ∀ w : A →ₐ[k] ℂ, (w : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) → w u = z u → w = z)
    (h : A) (N : MvPolynomial (Fin s) k) (hN : N ≠ 0) (h_nonneg_mul : h ∣ algebraMap _ A N)
    (a : ι → A) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε := by
  classical
  set c : Fin s → ℂ := fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i)) with hc
  have coeff_complex_height_bound := aeval_factors_through_algebra_map (s := s) z
  have u_is_integral : IsIntegral (MvPolynomial (Fin s) k) u := Algebra.IsIntegral.isIntegral u
  set Q := minpoly (MvPolynomial (Fin s) k) u with hQ
  have h_witness_exists_2 : Q.Monic := minpoly.monic u_is_integral
  have one_minus_eps_commutes_with_ad : (Q.map (ring_hom_from_pq c)).eval (z u) = 0 := by
    have := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial (Fin s) k) A) (z : A →+* ℂ) u
    rw [coeff_complex_height_bound] at this
    rw [eval_map, RingHom.coe_coe] at *
    rw [← this, ← aeval_def, minpoly.aeval, map_zero]
  have hF : Continuous fun y : Fin s → ℂ => (Q.map (ring_hom_from_pq y)).eval (z u) := by
    simp only [eval_map, eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun i _ => (aeval_continuous_integral_element_approximation_3 _).mul continuous_const
  have hN' : N.map (algebraMap k ℂ) ≠ 0 := fun h0 =>
    hN (MvPolynomial.map_injective _ (algebraMap k ℂ).injective (by simpa using h0))
  have reduce_polynomial_identity_to_S : ∀ m : ℕ, ∃ y : Fin s → ℂ, ∃ r : ℂ, dist y c < 1 / (m + 1) ∧
      MvPolynomial.eval y (N.map (algebraMap k ℂ)) ≠ 0 ∧ (Q.map (ring_hom_from_pq y)).IsRoot r ∧
        dist r (z u) < 1 / (m + 1) := by
    intro m
    have hδ : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hU : {y | ‖(Q.map (ring_hom_from_pq y)).eval (z u)‖ < (1 / (m + 1) : ℝ) ^ Q.natDegree} ∩
        Metric.ball c (1 / (m + 1)) ∈ 𝓝 c := by
      refine Filter.inter_mem ?_ (Metric.ball_mem_nhds c hδ)
      refine (isOpen_lt (continuous_norm.comp hF) continuous_const).mem_nhds ?_
      simp only [Set.mem_ofPred_eq, Function.comp_apply, one_minus_eps_commutes_with_ad, norm_zero]
      positivity
    obtain ⟨y, ⟨hy1, hy2⟩, h_recursion_snd⟩ := nonvanishing_dense_points hN' hU
    obtain ⟨r, hr1, norm_inv_two_real_le_one⟩ := roots_close_to_approximate_roots (h_witness_exists_2.map (ring_hom_from_pq y)) (z u) hδ
      (by rwa [h_witness_exists_2.natDegree_map])
    exact ⟨y, r, hy2, h_recursion_snd, hr1, by rwa [dist_eq_norm]⟩
  choose y r hyc h_16 hr h_reduce using reduce_polynomial_identity_to_S
  have hlift : ∀ m, ∃ w : A →ₐ[k] ℂ, (w : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      ring_hom_from_pq (y m) ∧ w u = r m := by
    intro m
    obtain ⟨ψ, hψ, h_period_pair_eq_2⟩ := integral_hom_extension_with_root hinj u (ring_hom_from_pq (y m)) (r m) (hr m)
    refine ⟨{ ψ with commutes' := fun t => ?_ }, hψ, h_period_pair_eq_2⟩
    have := congrArg (fun f => f (algebraMap k (MvPolynomial (Fin s) k) t)) hψ
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) A, MvPolynomial.algebraMap_eq]
    simpa using this
  choose w hw hwu using hlift
  have hyT : Tendsto y atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun m => (hyc m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have two_r_t_eq_rho : Tendsto r atTop (𝓝 (z u)) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun m => (h_reduce m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hlim : ∀ x : A, ∃ L, Tendsto (fun m => w m x) U (𝓝 L) := by
    intro x
    have hx : IsIntegral (MvPolynomial (Fin s) k) x := Algebra.IsIntegral.isIntegral x
    set P := minpoly (MvPolynomial (Fin s) k) x
    have p_eq_maximal_ideal : P.Monic := minpoly.monic hx
    let b : (Fin s → ℂ) → ℝ := fun y => 1 + ∑ i ∈ Finset.range P.natDegree, ‖ring_hom_from_pq y (P.coeff i)‖
    have hb : Continuous b :=
      continuous_const.add (continuous_finsetSum _ fun i _ => (aeval_continuous_integral_element_approximation_3 _).norm)
    have hbound : ∀ m, ‖w m x‖ ≤ b (y m) := by
      intro m
      have bounded_integral_power_and_root : (P.map (ring_hom_from_pq (y m))).IsRoot (w m x) := by
        have := Polynomial.hom_eval₂ P (algebraMap (MvPolynomial (Fin s) k) A) (w m : A →+* ℂ) x
        rw [hw m, RingHom.coe_coe] at this
        rw [IsRoot, eval_map, ← this, ← aeval_def, minpoly.aeval, map_zero]
      have := root_norm_bound_monic_poly_integral_element_approximation_3 (p_eq_maximal_ideal.map (ring_hom_from_pq (y m))) bounded_integral_power_and_root
      simpa only [p_eq_maximal_ideal.natDegree_map, coeff_map] using this
    have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ m in (U : Filter ℕ), w m x ∈ Metric.closedBall (0 : ℂ) (b c + 1) := by
      have : ∀ᶠ m in atTop, b (y m) < b c + 1 :=
        ((hb.tendsto c).comp hyT).eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [hU this] with m hm
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hbound m).trans hm.le
    obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) (b c + 1)).ultrafilter_le_nhds'
      (U.map fun m => w m x) (Ultrafilter.mem_map.2 aeval_homogeneous_scaling_independence_valuation)
    exact ⟨L, hL⟩
  choose L hL using hlim
  have huniq : ∀ x v, Tendsto (fun m => w m x) U (𝓝 v) → L x = v :=
    fun x v ratio_le_sum_cross => tendsto_nhds_unique (hL x) ratio_le_sum_cross
  let power_series_to_laurent : A →ₐ[k] ℂ :=
    { toFun := L
      map_one' := huniq 1 1 (by simp)
      map_mul' := fun x x' => huniq _ _ (by simpa using (hL x).mul (hL x'))
      map_zero' := huniq 0 0 (by simp)
      map_add' := fun x x' => huniq _ _ (by simpa using (hL x).add (hL x'))
      commutes' := fun t => huniq _ _ (by simp) }
  have hLc : (power_series_to_laurent : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) := by
    rw [aeval_factors_through_algebra_map z, aeval_factors_through_algebra_map power_series_to_laurent]
    refine congrArg ring_hom_from_pq (funext fun i => huniq _ _ ?_)
    refine (((continuous_apply i).tendsto c).comp (hyT.mono_left hU)).congr fun m => ?_
    simpa using (congrArg (fun f => f (MvPolynomial.X i)) (hw m)).symm
  have h_lo : power_series_to_laurent u = z u := huniq u _ ((two_r_t_eq_rho.mono_left hU).congr fun m => (hwu m).symm)
  have ps_eq_z : power_series_to_laurent = z := hu power_series_to_laurent hLc h_lo
  have hconv : ∀ i, Tendsto (fun m => w m (a i)) U (𝓝 (z (a i))) := fun i => by
    simpa only [show L (a i) = z (a i) from congrArg (fun f : A →ₐ[k] ℂ => f (a i)) ps_eq_z] using
      hL (a i)
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ m in (U : Filter ℕ), ∀ i, ‖w m (a i) - z (a i)‖ < ε :=
    Filter.eventually_all.2 fun i => by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 (hconv i) ε hε
  obtain ⟨m, hm⟩ := aeval_homogeneous_scaling_independence_valuation.exists
  refine ⟨w m, fun h0 => h_16 m ?_, hm⟩
  obtain ⟨g, hg⟩ := h_nonneg_mul
  have h1 := congrArg (fun f => f N) (hw m)
  simp only [RingHom.comp_apply, hg, map_mul, RingHom.coe_coe, h0, zero_mul] at h1
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  simpa using h1.symm

end bounded_height_framework_2.main_multivariable_approximation.integral_element_approximation

namespace bounded_height_framework_2.main_multivariable_approximation

open integral_element_approximation in
theorem density_of_nonvanishing_homomorphisms_main_multivariable_approximation_2 : density_of_nonvanishing_homomorphisms_main_multivariable_approximation_3 := by
  intro k A ι _ _ _ _ _ _ _ h a z hh ε hε
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun t => (g.commutes t).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : CharZero k := charZero_of_inj_zero fun n hn => by
    simpa using congrArg (algebraMap k ℂ) hn
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨u, hu⟩ := separating_integral_element_exists k A z (fiber_of_polynomial_is_finite k (MvPolynomial (Fin s) k) A
    ((z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A)))
  obtain ⟨N, hN, h_nonneg_mul⟩ :=
    exists_nonzero_ring_elem_divisible_by_integral_element hh (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) h)
  exact approximation_by_integral_element_gaussian_theta_transformations hinj z u (fun w hw hwu => by_contra fun kernel_nonzero => hu w hw kernel_nonzero hwu) h N hN h_nonneg_mul a hε

end bounded_height_framework_2.main_multivariable_approximation
