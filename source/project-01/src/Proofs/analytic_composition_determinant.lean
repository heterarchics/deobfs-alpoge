import Proofs.local_analytic_factorization
import Proofs.schwarz_pick_form_properties
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace state_sequence_bound
variable {m n r N : ℕ}

theorem linear_map_preserves_reduction (B : E n →L[ℂ] E n) (w : E n) (b : Fin n) : B w b = ∑ k, w k * B (Pi.single k 1) b := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp [map_sum, Finset.sum_apply]

theorem main_existence_theorem_homogeneous_approximation_4 (A : Fin r → E (r * n) →L[ℂ] E n) (B : Fin r → E n →L[ℂ] E n) (D : E (r * n) →L[ℝ] E (r * n))
    (hD : ∀ w, D w = lift_concat fun i => A i w) :
    (Matrix.of fun a b : Fin r × Fin n => B b.1 (A b.1 (Pi.single (finProdFinEquiv a) 1)) b.2).det =
      (∏ i, (Matrix.of fun a b => B i (Pi.single a 1) b).det) * (to_matrix D).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm (Fin r) (Fin n)) (blockDiagonal _),
    ← det_transpose (to_matrix D), ← det_submatrix_equiv_self finProdFinEquiv (to_matrix D)ᵀ, mul_comm (_ : ℂ), ← det_mul]
  congr 1
  ext a b
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b.1, of_apply, linear_map_preserves_reduction]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [to_matrix, hD, lift_concat, blockDiagonal_apply, -finProdFinEquiv_symm_apply]
  · intro i _ h
    simp [blockDiagonal_apply, h]
  · simp

theorem fderiv_real_of_analytic_composition {τ : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, AnalyticAt ℂ (τ i) y) (w : E (r * n)) :
    fderiv ℝ (fun y => lift_concat fun i => τ i y) y w = lift_concat fun i => fderiv ℂ (τ i) y w := by
  have d : HasFDerivAt (fun y => lift_concat fun i => τ i y) _ y := hasFDerivAt_pi.2 fun a =>
    hasFDerivAt_pi'.1 ((h (finProdFinEquiv.symm a).1).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      (finProdFinEquiv.symm a).2
  rw [d.fderiv]
  rfl

theorem chain_rule_analytic_component {F : E m → E N} {τ : E m → E n} {κ : E n → E n} {y : E m} {j : Fin N} {b : Fin n} (bound_A_by_F : AnalyticAt ℂ F y)
    (pt_second_component : AnalyticAt ℂ τ y) (h_last_2 : AnalyticAt ℂ κ (τ y)) (e : ∀ᶠ z in 𝓝 y, F z j = κ (τ z) b) (k : Fin m) :
    primrec_encode_pair_iff F y k j = fderiv ℂ κ (τ y) (fderiv ℂ τ y (Pi.single k 1)) b :=
  congrArg (· (Pi.single k 1)) ((hasFDerivAt_pi'.1 bound_A_by_F.differentiableAt.hasFDerivAt j).unique
    ((hasFDerivAt_pi'.1 (h_last_2.differentiableAt.hasFDerivAt.comp y pt_second_component.differentiableAt.hasFDerivAt) b).congr_of_eventuallyEq e))

theorem analytic_at_matrix_vector_product (g : sq_matrix N) {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (j : Fin N) :
    AnalyticAt ℂ (fun z => (g *ᵥ p z) j) y :=
  analyticAt_pi_iff.1 (((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp h) j

theorem eval_analytic_at {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (f : hermitian_complex_structure N) : AnalyticAt ℂ (fun z => eval (p z) f) y :=
  AnalyticAt.comp (g := fun x => eval x f) (AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)) h

end state_sequence_bound

open state_sequence_bound in
theorem cramer_determinant_implies_inverse_section_transfer : full_hypothesis_bundle_spectral_sl2_analytic → cramer_determinant_formula → invertible_matrix_section_property → inverse_matrix_section_transfer := by
  intro o t1 rho_inv_mul_eq_one σ J J' G G' P Z ε hP pj G₁ X ε₁ g Ω h_epsilon_2 g_at_base hg sym_implies
  obtain ⟨⟨e, he⟩, hl⟩ := rho_inv_mul_eq_one σ J J' G G' P Z ε hP pj g⁻¹ (isUnit_nonsing_inv_det g (Ne.isUnit g_at_base)).ne_zero
  obtain ⟨l_ne_one, path_extension_with_constraints⟩ := hl e he
  have gg : ∀ x, g *ᵥ (g⁻¹ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit g_at_base), one_mulVec]
  have ex : ∀ i z, ∃ x, ε₁ x = e i z := fun i z => by
    obtain ⟨x, m, r⟩ := pj.lines.2.le ⟨z, rfl⟩
    obtain ⟨⟨β, b⟩, h⟩ := hP.matrix_factorization_consequence ℂ (RingHom.id ℂ) x ((o.trace_product_vanishing_contraction _ _ _ _).1.2 m)
    refine h_epsilon_2.lines.2.ge ⟨_, (hg _).2 ?_, (he x m β z i b r.symm).symm⟩
    rw [gg]
    exact (o.trace_product_vanishing_contraction _ _ _ _).1.1 ((h β b).1 i)
  choose ψ hψ using ex
  obtain rfl : (fun i z => ε₁ (ψ i z)) = e := funext fun i => funext (hψ i)
  have n_complement : ∀ i, Continuous (ψ i) := fun i => h_epsilon_2.lines.1.continuous_iff.2 (continuous_iff_continuousAt.2 fun z => by
    obtain ⟨c, q, -, m, h⟩ := l_ne_one i z
    have h0 := h.self_of_nhds
    have : ContinuousAt (fun x => proj_comp_distrib (q (c x))) z := ContinuousAt.comp (g := proj_comp_distrib) (f := fun x => q (c x))
      ((o.trace_product_vanishing_contraction _ J G _).2.2.2.1 h0.2.1).1 (ContinuousAt.comp (g := q) h0.1.continuousAt (c.continuousAt m))
    refine this.congr ?_
    filter_upwards [(c.continuousAt m).eventually h, c.open_source.mem_nhds m] with x a b
    rw [a.2.2, c.left_inv b]
    rfl)
  refine ⟨ψ, he, n_complement, fun z => ?_⟩
  obtain ⟨c, p₀, hc, hp⟩ : ∃ (c : refined_local_solution_data (σ.r * σ.n) Z.M), ∃ p₀, complex_differentiable_chart c ∧ sieve_parameter_conditions G' ε c p₀ z :=
    ((pj.c_prime_is_valid _).1 (Z.c_prime_is_valid z) z (mem_chart_source _ z)).elim fun p h => ⟨_, p, Z.c_prime_is_valid z, h⟩
  have ex : ∀ i, ∃ (c' : refined_local_solution_data σ.n X.M), ∃ p₁, complex_differentiable_chart c' ∧ sieve_parameter_conditions G₁ ε₁ c' p₁ (ψ i z) := fun i =>
    ((h_epsilon_2.c_prime_is_valid _).1 (X.c_prime_is_valid (ψ i z)) _ (mem_chart_source _ _)).elim fun p h => ⟨_, p, X.c_prime_is_valid _, h⟩
  choose c' p₁ hc' hp₁ using ex
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) (P.h β) ≠ 0 := (hP.matrix_factorization_consequence ℂ (RingHom.id ℂ) _ ((o.trace_product_vanishing_contraction _ _ _ _).1.2 h0.2.1)).1
  have algebra_extension_property_valuation_approximation_main := (eval_analytic_at h0.1.1 (P.h β)).continuousAt.eventually_ne hβ
  let κ : Fin σ.r → E σ.n → E σ.n := fun i u b => (g *ᵥ p₁ i u) (σ.S β i b) / (g *ᵥ p₁ i u) (σ.l β i)
  have k : ∀ i, AnalyticAt ℂ (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i)) (c z) ∧ AnalyticAt ℂ (κ i) (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) (c z)) ∧
      ∀ᶠ y in 𝓝 (c z), ∀ b, P.scaled_y0 (RingHom.id ℂ) β (p₀ y) i (σ.S β i b) = κ i (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) y) b := fun i => by
    have h_intro_68 : local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) (c z) = c' i (ψ i z) := congrArg (fun x => c' i (ψ i x)) (c.left_inv hp.1)
    have bound_card_product_function_space : Tendsto (fun y => ψ i (c.symm y)) (𝓝 (c z)) (𝓝 (ψ i z)) :=
      (n_complement i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
    have card_complement_singleton_eq_d : Tendsto (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i)) (𝓝 (c z)) (𝓝 (c' i (ψ i z))) :=
      ((c' i).continuousAt (hp₁ i).1).tendsto.comp bound_card_product_function_space
    have im : nondegenerate_analytic_point (p₁ i) (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) (c z)) := by
      rw [h_intro_68]
      exact (hp₁ i).2.self_of_nhds.1
    have hq := (path_extension_with_constraints c p₀ z β i hc hp hβ).2.2
    obtain ⟨pt_second_component, s, -, e_operator_linear_combination⟩ := (o.analytic_ratio_divisor _ _ _ (p₁ i) _ _ _ im hq.self_of_nhds.1).1 (by rw [ContinuousAt, h_intro_68]; exact card_complement_singleton_eq_d)
      hq.self_of_nhds.2.1 (by
        filter_upwards [hq, card_complement_singleton_eq_d.eventually (hp₁ i).2, bound_card_product_function_space.eventually ((c' i).open_source.mem_nhds (hp₁ i).1)] with y a b l
        exact a.2.2.trans (b.2.2.1.trans (congrArg ε₁ ((c' i).left_inv l))).symm)
    have e2 : ∀ᶠ y in 𝓝 (c z), s y * (g *ᵥ p₁ i (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) y)) (σ.l β i) = 1 ∧
        ∀ j, P.scaled_y0 (RingHom.id ℂ) β (p₀ y) i j = s y * (g *ᵥ p₁ i (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) y)) j := by
      filter_upwards [e_operator_linear_combination, algebra_extension_property_valuation_approximation_main] with y a b
      have t := congrArg (g *ᵥ ·) a.2
      simp only [gg, mulVec_smul] at t
      refine ⟨(congrFun t _).symm.trans ?_, congrFun t⟩
      rw [algebraic_patch_data.scaled_y0, ((hP.hom β).2.2 i).1]
      exact div_self b
    refine ⟨pt_second_component, analyticAt_pi_iff.2 fun b => (analytic_at_matrix_vector_product g im.1 _).div (analytic_at_matrix_vector_product g im.1 _)
      (right_ne_zero_of_mul_eq_one e2.self_of_nhds.1), e2.mono fun y a b => ?_⟩
    rw [a.2, eq_inv_of_mul_eq_one_left a.1, inv_mul_eq_div]
  refine ⟨c, c', fun y => eval (p₀ y) (P.u β) / eval (p₀ y) (P.h β) *
    ∏ i, (Matrix.of fun a b => fderiv ℂ (κ i) (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) y) (Pi.single a 1) b).det, hc, hp.1,
    (AnalyticAt.eventually_analyticAt ?_).mono fun _ h => h.differentiableAt,
    fun i => ⟨hc' i, (hp₁ i).1, (k i).1.eventually_analyticAt.mono fun _ h => h.differentiableAt⟩, ?_⟩
  · refine ((eval_analytic_at h0.1.1 _).div (eval_analytic_at h0.1.1 _) hβ).mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
    refine (zero_not_in_domain_I.det_contdiff (k := ω) fun a b => AnalyticAt.contDiffAt ?_).analyticAt
    exact analyticAt_pi_iff.1 (AnalyticAt.comp (g := fun u => primrec_encode_pair_iff (κ i) u a) (zero_not_in_domain_I.analytic_at_component (k i).2.1 a) (k i).1) b
  · filter_upwards [((o.torsion_bound_explicit _ _ 0 _ _ G' ε c c p₀ p₀ z).1 hp).2, c.eventually_right_inverse' hp.1, algebra_extension_property_valuation_approximation_main, hp.2,
      eventually_all.2 fun i => (k i).1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).1.continuousAt.eventually (k i).2.1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).2.2.eventually_nhds] with y a b h1 h2 h3 h4 h5
    have t := sym_implies.2 c p₀ _ β hc a (by rw [b]; exact h1)
    rw [b] at t
    obtain ⟨u1, primrec_snd_unpair⟩ := (t1 σ J J' G G' P Z ε hP pj).2.2 p₀ y β h2.1.1 h1
    rw [t, primrec_snd_unpair, mul_assoc, ← main_existence_theorem_homogeneous_approximation_4 _ _ _ (fderiv_real_of_analytic_composition h3)]
    congr 2
    ext a b
    exact chain_rule_analytic_component (u1 b.1) (h3 b.1) (h4 b.1) ((h5 b.1).mono fun _ h => h b.2) _

end ideal_saturation_main_theorems.spectral_sl2_analytic
