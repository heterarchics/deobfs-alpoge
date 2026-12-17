import Proofs.bivariate_poly_homogenization

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

private def univariate_to_bivariate_eval_height_bound_transcendence {R : Type*} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem involution_of_transform {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    univariate_to_bivariate_eval_height_bound_transcendence (mv_to_univariate_eval_height_bound_transcendence G) = G := by
  have h : univariate_to_bivariate_eval_height_bound_transcendence.comp (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))
      ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [univariate_to_bivariate_eval_height_bound_transcendence]
    · intro j
      fin_cases j <;> simp [univariate_to_bivariate_eval_height_bound_transcendence]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K] [NumberField K]

theorem transform_nat_degree_positive {G : MvPolynomial (Fin 2) K} {i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hG : good_polynomial_height_bound_transcendence (MvPolynomial.map i G)) :
    0 < (mv_to_univariate_eval_height_bound_transcendence G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : mv_to_univariate_eval_height_bound_transcendence G = C ((mv_to_univariate_eval_height_bound_transcendence G).coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  set a := (mv_to_univariate_eval_height_bound_transcendence G).coeff 0
  have w_analytic_at : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← involution_of_transform G, hc]
    simp [univariate_to_bivariate_eval_height_bound_transcendence]
  have key : ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] Ω) :
      MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] Ω) : algebraic_closure_Q_galois_stabilizer_arithmetic[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← w_analytic_at]
    exact hxy
  have is_unit_preserved_under_ring_map : a.map i = 0 := by
    by_contra kernel_nonzero
    exact hx ⟨_, kernel_nonzero, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp is_unit_preserved_under_ring_map
  apply hirr.ne_zero
  rw [w_analytic_at, ha0]
  simp

theorem transform_map_nonzero {G : MvPolynomial (Fin 2) K} {i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hG : good_polynomial_height_bound_transcendence (MvPolynomial.map i G))
    (x₀ : K) : (mv_to_univariate_eval_height_bound_transcendence G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ mv_to_univariate_eval_height_bound_transcendence G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have h_extra_21 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd univariate_to_bivariate_eval_height_bound_transcendence hdvd
    rw [involution_of_transform] at this
    simpa [univariate_to_bivariate_eval_height_bound_transcendence] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) h_extra_21
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have kernel_nonzero : MvPolynomial.aeval ![x, y] q ≠ 0 := (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (i x₀) = 0 := by
      simpa [kernel_nonzero] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
