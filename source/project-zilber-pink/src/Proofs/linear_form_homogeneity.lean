import Proofs.polynomial_function_degree_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation
open MvPolynomial Matrix W W.weighted_homogeneous_constructions smoothness_elimination_density.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
def linear_map_lift (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : ℂ := ∑ i, a (o, i) * x i
def L (a : σ × κ → ℂ) (o : σ) : MvPolynomial κ ℂ := ∑ i, C (a (o, i)) * X i
theorem linear_form_is_homogeneous_one_algebraic_dependence_evaluation (a : σ × κ → ℂ) (o : σ) : (L a o).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _
theorem eval_linear_form_eq_linear_form_eval (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : eval x (L a o) = linear_map_lift a x o := by
  simp [L, linear_map_lift]
theorem aeval_linear_form_commutes (a : σ × κ → ℂ) (x : κ → ℂ) (F : MvPolynomial σ ℂ) : eval x (aeval (L a) F) = eval (linear_map_lift a x) F := by
  simp only [aeval_evaluation_formula, eval_linear_form_eq_linear_form_eval]
theorem aeval_preserves_homogeneity_algebraic_dependence_evaluation (a : σ × κ → ℂ) {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) : (aeval (L a) F).IsHomogeneous d := by
  exact scaled_power_adjoin_integral.aeval_preserves_weighted_homogeneity_homogeneous_scaling_and_integral_coefficients (w := 1) (w' := 1) (linear_form_is_homogeneous_one_algebraic_dependence_evaluation a) h
theorem homogeneous_composition_is_homogeneous {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (x : κ → ℂ) : polynomial_function_family d fun a => eval (linear_map_lift a x) F := by
  refine ⟨aeval (fun o => ∑ i, C (x i) * X (o, i)) F, IsHomogeneous.totalDegree_le (scaled_power_adjoin_integral.aeval_preserves_weighted_homogeneity_homogeneous_scaling_and_integral_coefficients (w := 1) (w' := 1)
    (fun o => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _) h), fun a => ?_⟩
  rw [aeval_evaluation_formula]
  exact congrArg (eval · F) (funext fun o => by simp [linear_map_lift, mul_comm])
theorem homogeneous_eval_scalar_mul {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (t : ℂ) (x : σ → ℂ) : eval (t • x) F = t ^ d * eval x F := by
  exact scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) h t x
theorem linear_form_scaling (a : σ × κ → ℂ) (t : ℂ) (x : κ → ℂ) : linear_map_lift a (t • x) = t • linear_map_lift a x := by
  funext o
  simp [linear_map_lift, Finset.mul_sum, mul_left_comm]
theorem linear_form_continuous_algebraic_dependence_evaluation (a : σ × κ → ℂ) : Continuous (linear_map_lift a) := by
  unfold linear_map_lift; fun_prop

section
omit [Fintype κ]
theorem swap_sum_components {P : MvPolynomial κ ℂ} (h : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z P = 0) (j : ℕ) (y : A) (hy : y ∈ Y) : eval (z y) (homogeneousComponent j P) = 0 := by
  refine (co_set_is_cone Y 1 z P ⟨y, hy⟩ j).symm.trans ?_
  rw [height_ratio_of_proportional.1 h]; rfl
theorem variety_as_common_zeros : polynomial_closure Y 1 z = {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ Y, eval (z y) P = 0) → eval x P = 0} := by
  refine Set.ext fun x => ⟨fun h j P hP h0 => weighted_homogeneous_vanishes_on_zero_set hP h0 h, fun h P hP => ?_⟩
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun j _ => h j _ (homogeneousComponent_isHomogeneous j P) (swap_sum_components (cayley_transform_equation.2 hP) j)
theorem vanishing_iff_on_variety {P : MvPolynomial κ ℂ} : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z P = 0 ↔ ∀ x ∈ polynomial_closure Y 1 z, eval x P = 0 := by
  exact cayley_transform_equation.trans ⟨fun h x hx => hx P h, fun h x hx => h x fun P hP => hP x hx⟩
theorem int_matrix_to_R_smul (x : κ → ℂ) (hx : x ∈ polynomial_closure Y 1 z) (t : ℂ) : t • x ∈ polynomial_closure Y 1 z := by
  rw [variety_as_common_zeros] at hx ⊢
  exact fun j P hP h0 => (scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) hP t x).trans (mul_eq_zero_of_right _ (hx j P hP h0))
theorem eval_nonvanishing_implies_closure : IsClosed (polynomial_closure Y 1 z) := by
  simp only [polynomial_closure, Set.ofPred_forall]
  exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_eq P.continuous_eval continuous_const
theorem scaled_y0 {x : κ → ℂ} (hx : x ∈ polynomial_closure Y 1 z) : ∃ χ : PerfectoidData Y 1 z →+* ℂ, ∀ P, χ (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z P) = eval x P := by
  exact ⟨(approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z).toRingHom.liftOfSurjective weighted_eval_alg_hom_surjective ⟨eval x, fun P hP => vanishing_iff_on_variety.1 hP x hx⟩, fun P =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
end

variable (Y z) in
def respects_quadratic_scaling (a : σ × κ → ℂ) (F : MvPolynomial σ ℂ) : Prop := ∀ x ∈ polynomial_closure Y 1 z, eval (linear_map_lift a x) F = 0
theorem vanishing_iff_conditions {a : σ × κ → ℂ} {F : MvPolynomial σ ℂ} : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (aeval (L a) F) = 0 ↔ respects_quadratic_scaling Y z a F := by
  simp only [vanishing_iff_on_variety, aeval_linear_form_commutes, respects_quadratic_scaling]
variable (Y z) in
def e2_matrix_product (a : Option τ × κ → ℂ) (j : τ) : PerfectoidData Y 1 z := approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (L a (some j))
variable (Y z) in
def topologically_generates (a : Option τ × κ → ℂ) : Prop := ∀ T, compatible_subring_structure T → (∀ j, e2_matrix_product Y z a j ∈ T) → ∀ x, x ∈ T
theorem character_evaluates_aeval {x : κ → ℂ} {χ : PerfectoidData Y 1 z →+* ℂ} (h : ∀ P, χ (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z P) = eval x P) (a : Option τ × κ → ℂ) (F : MvPolynomial τ ℂ) :
    χ (aeval (e2_matrix_product Y z a) F) = eval (linear_map_lift a x ∘ some) F := by
  rw [show aeval (e2_matrix_product Y z a) F = _ from (comp_aeval_apply _ (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) F).symm, h, aeval_evaluation_formula]
  simp only [eval_linear_form_eq_linear_form_eval]
  rfl
theorem topologically_generates.int {a : Option τ × κ → ℂ} (h : topologically_generates Y z a) : (aeval (e2_matrix_product Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.IsIntegral := by
  let _ := (aeval (e2_matrix_product Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (PerfectoidData Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  exact integrally_closed_implies_integral _ h (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X _ j⟩
theorem topologically_generates.box_sum_over_finite_set {a : Option τ × κ → ℂ} (h : topologically_generates Y z a) (c : τ → ℂ) : {x ∈ polynomial_closure Y 1 z | linear_map_lift a x ∘ some = c}.Finite := by
  choose p p1 p2 using fun i => h.int (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (X i))
  refine (Set.Finite.pi' fun i => Polynomial.finite_setOfPred_isRoot ((p1 i).map (eval c)).ne_zero).subset ?_
  rintro x ⟨hx, rfl⟩ i
  obtain ⟨χ, hχ⟩ := scaled_y0 hx
  have := congrArg χ (p2 i)
  rw [Polynomial.hom_eval₂, map_zero, hχ, eval_X, show χ.comp _ = eval (linear_map_lift a x ∘ some) from RingHom.ext (character_evaluates_aeval hχ a)] at this
  exact (Polynomial.eval_map _ _).trans this
theorem topologically_generates.integrable_zero_2 {a : Option τ × κ → ℂ} (h : topologically_generates Y z a) (x : κ → ℂ) (hx : x ∈ polynomial_closure Y 1 z) (h0 : linear_map_lift a x = 0) : x = 0 := by
  by_contra hn
  exact (h.box_sum_over_finite_set 0).not_infinite (Set.infinite_of_injective_forall_mem (smul_left_injective ℂ hn)
    fun t => ⟨int_matrix_to_R_smul x hx t, by rw [linear_form_scaling, h0, smul_zero]; rfl⟩)

def rho_of_Dw (a : Option τ × κ → ℂ) (b : κ → ℂ) : Option τ × κ → ℂ := fun p => p.1.elim (b p.2) fun j => a (some j, p.2)
omit [Fintype κ] in
theorem recombine_none_recovers_original (a : Option τ × κ → ℂ) : rho_of_Dw a (fun i => a (none, i)) = a := by
  funext ⟨o, i⟩; cases o <;> rfl
theorem recombine_differentiable [Fintype τ] (a : Option τ × κ → ℂ) : Differentiable ℂ (rho_of_Dw a) := by
  refine differentiable_pi.2 fun ⟨o, i⟩ => ?_
  cases o
  exacts [differentiable_apply i, differentiable_const _]
theorem nonvanishing_implies_generation [Fintype τ] [DecidableEq τ] [Nontrivial (PerfectoidData Y 1 z)] (ℓ : (Option τ × κ → ℂ) → ℂ) (c : Continuous ℓ) (h : ∀ a, ℓ a ≠ 0 →
    ∃ F : MvPolynomial _ ℂ, F.IsHomogeneous d ∧ eval (Pi.single none 1) F ≠ 0 ∧ respects_quadratic_scaling Y z a F) (a) (ha : ℓ a ≠ 0) : topologically_generates Y z a := by
  classical
  intro T hT hs
  have h1 : ∀ b, ℓ (rho_of_Dw a b) ≠ 0 → approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (L (rho_of_Dw a b) none) ∈ T := fun b hb => by
    obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := h _ hb
    refine one_2 f1 _ f2 T hT (fun o => o.elim 0 (e2_matrix_product Y z a)) (fun o => by cases o; exacts [T.zero_mem, hs _]) _ ?_
    refine Eq.trans ?_ ((comp_aeval_apply _ _ F).symm.trans (vanishing_iff_conditions.2 l_fixes_vector_c))
    refine congrArg (aeval · F) (funext fun o => ?_)
    cases o
    · simp
    · simp; rfl
  refine gen T fun i => ?_
  let b : κ → ℂ := fun i => a (none, i)
  have hb : ℓ (rho_of_Dw a b) ≠ 0 := by rwa [recombine_none_recovers_original]
  have h2 : Continuous fun t : ℂ => ℓ (rho_of_Dw a (b + t • Pi.single i 1)) := c.comp ((recombine_differentiable a).continuous.comp (by fun_prop))
  obtain ⟨t, t1, t0⟩ := (((h2.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using hb)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
  refine integrally_closed_scalar_div T t0 ?_
  convert T.sub_mem (h1 _ t1) (h1 _ hb) using 1
  rw [← map_sub, ← map_smul]
  congr 1
  simp [L, rho_of_Dw, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite C, smul_eq_C_mul]

variable (Y z) in
def Loc (x₀ : κ → ℂ) (a : Option τ × κ → ℂ) : Prop := map (linear_map_lift a · ∘ some) (𝓝[polynomial_closure Y 1 z] x₀) = 𝓝 (linear_map_lift a x₀ ∘ some) ∧
  ∃ Ψ : (τ → ℂ) → κ → ℂ, ∀ᶠ x in 𝓝[polynomial_closure Y 1 z] x₀, Ψ (linear_map_lift a x ∘ some) = x
theorem unit_avoidance_subset [Fintype τ] {Φ : (τ → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0) (h2 : Function.Injective (fderiv ℂ Φ 0))
    (h3 : map Φ (𝓝 0) = 𝓝[polynomial_closure Y 1 z] (Φ 0)) {p : (Option τ × κ → ℂ) → ℂ} (hp : polynomial_function_family d p) {a} (ha : p a ≠ 0) :
    ∃ a, p a ≠ 0 ∧ Loc Y z (Φ 0) a := by
  classical
  have hs := h1.hasStrictFDerivAt
  generalize fderiv ℂ Φ 0 = D at h2 hs
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h2)
  let M : (Option τ × κ → ℂ) → Matrix τ κ ℂ := fun a => of fun j i => a (some j, i)
  have countable_mv_polynomial : Continuous M := continuous_matrix fun j i => continuous_apply _
  obtain ⟨a, a1, a2⟩ := hp.both (y := fun q => q.1.elim 0 fun j => LinearMap.toMatrix' g j q.2) ha
    (countable_mv_polynomial.matrix_mul (continuous_const (y := LinearMap.toMatrix' D.toLinearMap))).matrix_det (by
      show (LinearMap.toMatrix' g * LinearMap.toMatrix' D.toLinearMap).det ≠ 0
      rw [← LinearMap.toMatrix'_comp, hg]
      simp)
  let S := LinearMap.toContinuousLinearMap (M a).mulVecLin
  let e := (LinearEquiv.ofInjectiveEndo (S.comp D).toLinearMap ((injective_iff_map_eq_zero _).2 fun t ht =>
    Matrix.eq_zero_of_mulVec_eq_zero a2 (by rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact ht))).toContinuousLinearEquiv
  have h4 : HasStrictFDerivAt (fun t => S (Φ t)) (e : (τ → ℂ) →L[ℂ] τ → ℂ) 0 := S.hasStrictFDerivAt.comp 0 hs
  refine ⟨a, a1, ?_, Φ ∘ h4.localInverse _ _ _, ?_⟩
  · rw [← h3]
    exact h4.map_nhds_eq_of_equiv
  · rw [← h3, eventually_map]
    exact h4.eventually_left_inverse.mono fun t ht => congrArg Φ ht
theorem Loc.loc_nonvanishing_eventually [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) (F : MvPolynomial τ ℂ) (ackermann_13 : F ≠ 0) :
    ∃ᶠ x in 𝓝[polynomial_closure Y 1 z] x₀, eval (linear_map_lift a x ∘ some) F ≠ 0 := by
  obtain ⟨h1, c, hc⟩ := eval_is_polynomial_function F ackermann_13
  have := h1.normalize_coupling hc (linear_map_lift a x₀ ∘ some)
  rw [← h.1] at this
  exact this
theorem Loc.lift_equiv [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) : AlgebraicIndependent ℂ (e2_matrix_product Y z a) := by
  refine algebraicIndependent_iff.2 fun F hF => by_contra fun ackermann_13 => ?_
  obtain ⟨x, x1, hx⟩ := ((h.loc_nonvanishing_eventually F ackermann_13).and_eventually self_mem_nhdsWithin).exists
  obtain ⟨χ, hχ⟩ := scaled_y0 hx
  exact x1 (by rw [← character_evaluates_aeval hχ, hF, map_zero])

theorem option_tau_card_one : (option_degree_weight 1 : Option τ → ℕ) = 1 := by
  funext o; cases o <;> rfl
theorem invariant_submodule_trivial {e Δ : ℕ} [IsDomain (PerfectoidData Y 1 z)] (hd : filtered_ring_structure_witt_verschiebung_filtration Y 1 z e Δ) {x₀ : κ → ℂ} {a : Option (Fin (e + 1)) × κ → ℂ}
    (nn : topologically_generates Y z a) (h : Loc Y z x₀ a) (hu : ∀ x ∈ polynomial_closure Y 1 z, linear_map_lift a x = linear_map_lift a x₀ → x = x₀) : ∃ n ≤ Δ * (e + 1) ^ e,
      ∃ H : MvPolynomial _ ℂ, H.IsHomogeneous n ∧ respects_quadratic_scaling Y z a H ∧ eval (linear_map_lift a x₀) (pderiv none H) ≠ 0 := by
  obtain ⟨-, n, n1, H, monomial_to_poly, dvd_map⟩ := base_case_zero_index hd _ h.lift_equiv 1 (L a) (fun o => by rw [option_tau_card_one]; exact linear_form_is_homogeneous_one_algebraic_dependence_evaluation a o) nn
  have nat_literal_bound := vanishing_iff_conditions.1 ((dvd_map H).2 dvd_rfl)
  refine ⟨n, n1, H, by simpa only [option_tau_card_one, mul_one, IsHomogeneous] using monomial_to_poly.hom, nat_literal_bound, fun h0 => ?_⟩
  have w_is_grade_zero : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (aeval (L a) (pderiv none H)) ≠ 0 := fun e0 => by
    have h1 := map_dvd (optionEquivLeft ℂ _) ((dvd_map _).1 e0)
    have h2 := (monomial_to_poly.deg ▸ monomial_to_poly.pos).ne'
    rw [option_equiv_commutes_with_pderiv_none] at h1
    exact h2 (Polynomial.derivative_eq_zero.1
      (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  obtain ⟨F, ackermann_13, b, hb⟩ : ∃ F ≠ 0, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (aeval (L a) (pderiv none H)) ∣ aeval (e2_matrix_product Y z a) F := by
    let _ := (aeval (e2_matrix_product Y z a) : MvPolynomial _ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
    exact (IsIntegral.isAlgebraic (nn.int _)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero w_is_grade_zero)
  obtain ⟨Ψ, hΨ⟩ := h.2
  obtain ⟨η, n0, hη⟩ := inst_mem_setOf eval_nonvanishing_implies_closure int_matrix_to_R_smul (linear_map_lift a) (linear_form_continuous_algebraic_dependence_evaluation a) (linear_form_scaling a) nn.integrable_zero_2 hu hΨ
  have c1 : ∀ᶠ x in 𝓝 x₀, dist (linear_map_lift a x) (linear_map_lift a x₀) < η / 2 := Metric.tendsto_nhds.1 (linear_form_continuous_algebraic_dependence_evaluation a).continuousAt _ (half_pos n0)
  have c2 : ∀ᶠ x in 𝓝 x₀, dist (eval (linear_map_lift a x) (pderiv none H)) (eval (linear_map_lift a x₀) (pderiv none H)) < (η / 2) ^ (n - 1) :=
    Metric.tendsto_nhds.1 ((continuous_eval _).comp (linear_form_continuous_algebraic_dependence_evaluation a)).continuousAt _ (by positivity)
  obtain ⟨x, x1, hx, c0_prime_bound, n0_times_c0_cubed_bound⟩ := ((h.loc_nonvanishing_eventually F ackermann_13).and_eventually (Eventually.and self_mem_nhdsWithin
    ((c1.and c2).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨χ, hχ⟩ := scaled_y0 hx
  rw [← character_evaluates_aeval hχ, hb, map_mul, hχ, aeval_linear_form_commutes, ← mv_to_univariate_eval_pointwise, deoption_commutes_with_derivative_algebraic_dependence_evaluation] at x1
  rw [h0, dist_zero_right, ← mv_to_univariate_eval_pointwise, deoption_commutes_with_derivative_algebraic_dependence_evaluation] at n0_times_c0_cubed_bound
  refine absurd (shift_deriv _ (monomial_to_poly.mon.map _) _ ((mv_to_univariate_eval_pointwise H _).trans (nat_literal_bound x hx)) (left_ne_zero_of_mul x1) (η / 2) (half_pos n0).le
    fun r r1 r2 => not_lt.1 fun minimum_exponential_sum_implies_zero_derivative => r2 ?_) (by rw [monomial_to_poly.mon.natDegree_map, monomial_to_poly.deg]; exact n0_times_c0_cubed_bound.not_ge)
  obtain ⟨v, boolean_component_weight, v1⟩ := up (L a) (fun T hT hs => nn T hT fun j => hs _) (fun o => o.elim r (linear_map_lift a x ∘ some)) fun F hF => by
    obtain ⟨c, rfl⟩ := (dvd_map F).1 hF
    rw [map_mul, ← mv_to_univariate_eval_pointwise]
    exact mul_eq_zero_of_left r1 _
  simp only [eval_linear_form_eq_linear_form_eval] at v1
  have v2 : dist (linear_map_lift a v) (linear_map_lift a x) < η / 2 := (dist_pi_lt_iff (half_pos n0)).2 fun o => by
    rw [v1]
    cases o
    · rw [dist_comm, dist_eq_norm]; exact minimum_exponential_sum_implies_zero_derivative
    · simpa using n0
  have v3 : Ψ (linear_map_lift a v ∘ some) = v := hη v boolean_component_weight (by linarith [dist_triangle (linear_map_lift a v) (linear_map_lift a x) (linear_map_lift a x₀)])
  have bound_g_by_beta_J : Ψ (linear_map_lift a x ∘ some) = x := hη x hx (by linarith)
  rw [show linear_map_lift a v ∘ some = linear_map_lift a x ∘ some from funext fun j => v1 (some j), bound_g_by_beta_J] at v3
  rw [v3]
  exact (v1 none).symm

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation
