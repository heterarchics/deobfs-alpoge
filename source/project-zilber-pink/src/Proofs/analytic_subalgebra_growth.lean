import Proofs.scalar_extension_submodule
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

theorem hom_preserves_smul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

section
variable {X κ n : Type} (𝒜 : Subalgebra ℂ (X → ℂ))
theorem eval_polynomial_in_algebra (Φ : MvPolynomial κ ℂ) {f : X → κ → ℂ} (h : ∀ i, (fun x => f x i) ∈ 𝒜) :
    (fun x => eval (f x) Φ) ∈ 𝒜 := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact 𝒜.algebraMap_mem a
  | add p q hp hq => simp only [map_add]; exact 𝒜.add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact 𝒜.mul_mem hp (h i)
theorem det_and_adjugate_in_algebra [Fintype n] [DecidableEq n] {M N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => M x i j) ∈ 𝒜)
    (h' : ∀ i j, (fun x => N x i j) ∈ 𝒜) :
    (fun x => (N x).det) ∈ 𝒜 ∧ ∀ i j, (fun x => (M x * (N x).adjugate) i j) ∈ 𝒜 := by
  let M' : Matrix n n 𝒜 := of fun i j => ⟨_, h i j⟩
  let N' : Matrix n n 𝒜 := of fun i j => ⟨_, h' i j⟩
  let φ : X → 𝒜 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒜.val.toRingHom
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert ((M' * N'.adjugate) i j).2 using 1
    refine funext fun x => ?_
    have e := map_mul (φ x).mapMatrix M' N'.adjugate
    rw [(φ x).map_adjugate] at e
    exact (congrFun (congrFun e i) j).symm
end

def analytic_at_subalgebra_analytic_approximation_and_hat_transform {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def vanishing_fderiv_subalgebra {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x z : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | DifferentiableAt ℂ f x ∧ fderiv ℂ f x z = 0}
  mul_mem' h h' := ⟨h.1.mul h'.1, by rw [fderiv_mul h.1 h'.1]; simp [h.2, h'.2]⟩
  add_mem' h h' := ⟨h.1.add h'.1, by rw [fderiv_add h.1 h'.1]; simp [h.2, h'.2]⟩
  algebraMap_mem' a := ⟨differentiableAt_const a, by
    change fderiv ℂ (fun _ : E => a) x z = 0
    simp⟩
theorem exponential_growth_bound_symmetric_maps_and_von_mangoldt_structure {f : ℂ → ℂ} (h : has_exponential_bound f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖f u‖ ≤ C * Real.exp (C * u.im) :=
  let ⟨C, hC⟩ := h
  ⟨C, nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC I (by simp) (by simp))) (Real.exp_pos _), hC⟩
def exponential_type_subalgebra : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | has_exponential_bound f}
  mul_mem' h h' := by
    obtain ⟨C, c0, h⟩ := exponential_growth_bound_symmetric_maps_and_von_mangoldt_structure h
    obtain ⟨D, d0, h'⟩ := exponential_growth_bound_symmetric_maps_and_von_mangoldt_structure h'
    refine ⟨C * D + C + D, fun u h1 h2 => ?_⟩
    have h3 : 0 ≤ C * D := mul_nonneg c0 d0
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_mul (h u h1 h2) (h' u h1 h2) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
  add_mem' h h' := by
    obtain ⟨C, c0, h⟩ := exponential_growth_bound_symmetric_maps_and_von_mangoldt_structure h
    obtain ⟨D, d0, h'⟩ := exponential_growth_bound_symmetric_maps_and_von_mangoldt_structure h'
    refine ⟨C + D, fun u h1 h2 => (norm_add_le _ _).trans ?_⟩
    rw [add_mul C D (Real.exp _)]
    exact add_le_add ((h u h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) c0))
      ((h' u h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) d0))
  algebraMap_mem' a := ⟨‖a‖, fun u _ h2 => le_mul_of_one_le_right (norm_nonneg a)
    (Real.one_le_exp (mul_nonneg (norm_nonneg a) (by linarith)))⟩

theorem hypothesis_chain_d_implies_analytic_lift : multivariable_analytic_lift_hypothesis_chain := by
  intro u1 n0 main_implies_analytic analytic_function_constant_on_lifts G d _ h S Γ tower_fixed_subgroup s gl_int_to_matrix_R a block_to_move_alt conn hG hE hs hg ha differentiability_of_matrix_determinant hS matrix_eval_at_one k Φ hΦ hinv
  obtain ⟨F, hF⟩ : ∃ F : full_point G d (topologically_generates G × topologically_generates G) → ℂ, F = fun p =>
    eval (fun x : topologically_generates G × topologically_generates G => ((of fun i j => p.2.2 (i, j)) * (tower_fixed_subgroup p.2.1).adjugate : matrix_over G ℂ) x.1 x.2) Φ := ⟨_, rfl⟩
  have analytic : ∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ (fun p : full_point G d (topologically_generates G × topologically_generates G) => (tower_fixed_subgroup p.2.1).det) p := by
    intro p hp
    have h1 := det_and_adjugate_in_algebra (analytic_at_subalgebra_analytic_approximation_and_hat_transform p) (M := fun p => of fun i j => p.2.2 (i, j)) (N := fun p => tower_fixed_subgroup p.2.1)
      (fun i j => analyticAt_pi_iff.1 (analyticAt_snd.comp analyticAt_snd) (i, j))
      fun i j => ((hG p hp).1 i j _ rfl).comp (f := fun p : full_point G d (topologically_generates G × topologically_generates G) => p.2.1)
        (analyticAt_fst.comp analyticAt_snd)
    exact ⟨hF ▸ eval_polynomial_in_algebra (analytic_at_subalgebra_analytic_approximation_and_hat_transform p) Φ fun x => h1.2 x.1 x.2, h1.1⟩
  have ex : ∀ β, Lift h S β → has_exponential_bound (fun u => F (β u)) ∧ has_exponential_bound fun u => (tower_fixed_subgroup (β u).2.1).det ^ 2 := by
    intro β hβ
    have h1 := det_and_adjugate_in_algebra exponential_type_subalgebra (M := fun u => of fun i j => (β u).2.2 (i, j)) (N := fun u => tower_fixed_subgroup (β u).2.1)
      (fun i j => (hE β hβ i j).2) fun i j => (hE β hβ i j).1
    exact ⟨hF ▸ eval_polynomial_in_algebra exponential_type_subalgebra Φ fun x => h1.2 x.1 x.2, exponential_type_subalgebra.pow_mem h1.1 2⟩
  have inv_apply_2 : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, fiber_action_on_point γ p.2) = F p ∧ (tower_fixed_subgroup (fiber_action_on_point γ p.2).1).det ^ 2 = (tower_fixed_subgroup p.2.1).det ^ 2 := by
    intro γ hγ p hp
    obtain ⟨ε, e1, e2⟩ := (hG p hp).2 γ hγ
    have d1 : (coord_is_special ℂ γ).det ^ 2 = 1 := by
      have h1 := congrArg (Int.castRingHom ℂ) (Int.isUnit_sq (SymplecticGroup.symplectic_det γ.2))
      rwa [map_pow, map_one, RingHom.map_det] at h1
    have d2 : (coord_is_special ℂ γ).adjugate = (coord_is_special ℂ γ).det • coord_is_special ℂ γ⁻¹ := by
      rw [← Matrix.mul_one (adjugate _), ← norm_one_group_action_estimates, ← mul_inv_cancel γ, norm_mul_group_action_estimates, ← Matrix.mul_assoc, adjugate_mul,
        Matrix.smul_mul, Matrix.one_mul]
    refine ⟨?_, by
      rw [fiber_action_on_point, e2, det_smul, det_mul, mul_pow, mul_pow, pow_right_comm, e1, d1, one_pow, one_mul, one_mul]⟩
    rw [hF]
    simp only [fiber_action_on_point, e2, adjugate_smul, adjugate_mul_distrib, d2, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_assoc]
    rw [hom_preserves_smul hΦ, hom_preserves_smul hΦ, pow_right_comm, pow_mul, pow_mul, e1, d1, one_pow, one_pow, one_mul, one_mul]
    exact hinv _ ⟨p, hp, rfl⟩ _ (Γ.inv_mem hγ)
  obtain ⟨P, hP, hP'⟩ := analytic_function_constant_on_lifts G d _ h S Γ block_to_move_alt F (fun p hp => (analytic p hp).1) (fun γ hγ p hp => (inv_apply_2 γ hγ p hp).1)
    fun β hβ => (ex β hβ).1
  obtain ⟨Q, hQ, hQ'⟩ := analytic_function_constant_on_lifts G d _ h S Γ block_to_move_alt (fun p => (tower_fixed_subgroup p.2.1).det ^ 2) (fun p hp => (analytic p hp).2.pow 2)
    (fun γ hγ p hp => (inv_apply_2 γ hγ p hp).2) fun β hβ => (ex β hβ).2
  have g1 : matrix_analytic_on ℂ (fun w => tower_fixed_subgroup (s w)) {a} := by
    intro i j x hx
    rw [hx]
    exact AnalyticAt.comp (g := fun v => tower_fixed_subgroup v i j) (f := s) ((hG _ hS.self_of_nhds).1 i j (s a) rfl) hs
  obtain ⟨g2, -, eta2_over_eta3_cubed⟩ := (u1 ℂ _ {a}).2.2 _ _ g1
  have analytic_zeta_polynomial_dependence_result := ((u1 ℂ _ {a}).1 _ _ _ _ _ hg (eta2_over_eta3_cubed (by rintro _ rfl; rwa [← ha]))).1
  have hD := hS.and ((g2 a rfl).continuousAt.eventually_ne (by rwa [← ha]))
  have e : ∀ w, eval (fun x : topologically_generates G × topologically_generates G => (gl_int_to_matrix_R w * (tower_fixed_subgroup (s w))⁻¹ : matrix_over G ℂ) x.1 x.2) Φ =
      F (w, s w, fun x => gl_int_to_matrix_R w x.1 x.2) * ((tower_fixed_subgroup (s w)).det ^ 2)⁻¹ ^ k := fun w => by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [hom_preserves_smul hΦ, hF, mul_comm, pow_mul, inv_pow]
    rfl
  have key := matrix_eval_at_one (fun w => eval (fun x : topologically_generates G × topologically_generates G => (gl_int_to_matrix_R w * (tower_fixed_subgroup (s w))⁻¹ : matrix_over G ℂ) x.1 x.2) Φ)
    (eval_polynomial_in_algebra (analytic_at_subalgebra_analytic_approximation_and_hat_transform a) Φ fun x => analytic_zeta_polynomial_dependence_result x.1 x.2 a rfl) ⟨_, hD, by
      obtain ⟨matrix_right_inverse, -, -, matrix_left_inverse, -⟩ := n0 (d → ℂ) d
        {w | (w, s w, fun x : topologically_generates G × topologically_generates G => gl_int_to_matrix_R w x.1 x.2) ∈ S ∧ (tower_fixed_subgroup (s w)).det ≠ 0} id
      have a2 := matrix_left_inverse (fun w => (tower_fixed_subgroup (s w)).det ^ 2)
        ⟨Q, hQ, fun w hw => hQ' (w, s w, fun x => gl_int_to_matrix_R w x.1 x.2) hw.1⟩ fun w hw => pow_ne_zero 2 hw.2
      have h1 := matrix_right_inverse Bool (fun w b => cond b (F (w, s w, fun x => gl_int_to_matrix_R w x.1 x.2)) ((tower_fixed_subgroup (s w)).det ^ 2)⁻¹)
        (MvPolynomial.X true * MvPolynomial.X false ^ k) (by
          rintro (_ | _)
          · simp only [cond_false]; exact a2
          · simp only [cond_true]; exact ⟨P, hP, fun w hw => hP' (w, s w, fun x => gl_int_to_matrix_R w x.1 x.2) hw.1⟩)
      simp only [map_mul, map_pow, MvPolynomial.eval_X, cond_true, cond_false, ← e] at h1
      exact h1⟩
    ((eventually_all.2 fun x : topologically_generates G × topologically_generates G => (analytic_zeta_polynomial_dependence_result x.1 x.2 a rfl).eventually_analyticAt).mono fun w hw z hz =>
      (eval_polynomial_in_algebra (vanishing_fderiv_subalgebra w z) Φ fun x => ⟨(hw x).differentiableAt, congrFun (congrFun hz x.1) x.2⟩).2)
  rintro _ ⟨p, hp, rfl⟩
  refine sub_eq_zero.1 ((congrArg (· - _) (congrFun hF p).symm).trans (main_implies_analytic G d _ h S Γ block_to_move_alt conn
    (fun p => F p - (tower_fixed_subgroup p.2.1).det ^ (2 * k) * eval (fun x => (1 : matrix_over G ℂ) x.1 x.2) Φ)
    (fun p hp => ((analytic p hp).1.sub (((analytic p hp).2.pow _).mul analyticAt_const)).restrictScalars)
    ⟨a, fun w => (s w, fun x => gl_int_to_matrix_R w x.1 x.2),
      hs.continuousAt.prodMk (continuousAt_pi.2 fun x => (hg x.1 x.2 a rfl).continuousAt),
      (hD.and key).mono fun w hw => ⟨hw.1.1, ?_⟩⟩ p hp))
  have h1 := hw.2
  beta_reduce at h1 ⊢
  rw [e, ← ha, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 differentiability_of_matrix_determinant)] at h1
  rw [← h1, pow_mul, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hw.1.2), one_pow, mul_one, sub_self]

def module_restriction_map (g r : ℕ) : matrix_over (g + r) ℂ →ₗ[ℂ] matrix_over g ℂ where
  toFun := submatrix_top_left_sum_type
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem truncation_preserves_one : submatrix_top_left_sum_type (1 : matrix_over (g + r) ℂ) = 1 :=
  submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)

theorem hypothesis_chain_f_implies_span_range_lie : span_range_lie_membership_hypothesis_chain := by
  intro u1 double_submodule_via_product m1 g r d _ _ 𝔫 c a hc h1 hU A hA
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (matrix_over (g + r) ℂ), ∀ A, A ∈ W ↔ anti_commutes_with_J A ∧ (∀ j, A *ᵥ low ℂ g j = 0) ∧
      (∀ z : matrix_over g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → submatrix_top_left_sum_type A ∈ exists_commute (theta_series_lie_algebra.toC z)) ∧
      ∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, submatrix_top_left_sum_type A * b - b * submatrix_top_left_sum_type A ∈ theta_series_lie_algebra.cons_bit 𝔫 :=
    ⟨antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure _ ℂ ⊓ ((⨅ j, LinearMap.ker ((mulVecBilin ℂ ℂ).flip (low ℂ g j))) ⊓
      ((⨅ (z : matrix_over g ℚ) (_ : ∀ b ∈ 𝔫, z * b = b * z), exists_commute (theta_series_lie_algebra.toC z)) ⊓
        ⨅ b ∈ theta_series_lie_algebra.cons_bit 𝔫, (theta_series_lie_algebra.cons_bit 𝔫).comap (LinearMap.mulRight ℂ b - LinearMap.mulLeft ℂ b)).comap (module_restriction_map g r)),
      fun A => by simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]; rfl⟩
  have relation_monotone_zero_level : ∀ {m n : Type} {f : (d → ℂ) → Matrix m n ℂ}, matrix_analytic_on ℂ f {a} → ∀ i j, DifferentiableAt ℂ (fun y => f y i j) a :=
    fun h i j => (h i j a rfl).differentiableAt
  have ac : ∀ {m n : Type} (x : Matrix m n ℂ), matrix_analytic_on ℂ (fun _ : d → ℂ => x) {a} := fun _ _ _ => analyticOnNhd_const
  have col_dot_symm : ∀ {m n : Type} (x : Matrix m n ℂ) z, matrix_fderiv ℂ (fun _ : d → ℂ => x) a z = 0 := fun x z => by
    ext i j; simp [matrix_fderiv]
  have hD : ∀ z, matrix_fderiv ℂ c a z ∈ W := fun z => by
    refine (hW _).2 ⟨?_, fun j => ?_, fun y hy => ?_, fun b hb => ?_⟩
    · have t1 : matrix_analytic_on ℂ (fun y => (c y)ᵀ) {a} := fun i j => hc j i
      obtain ⟨t2, sum_bounded_by_next_growth⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t1 (ac (J (Fin (g + r)) ℂ))
      obtain ⟨opaque_implication_3, implies_four_properties⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t2 hc
      have implies_conjunction_of_properties := derivative_in_submodule_locally ⊥ (relation_monotone_zero_level opaque_implication_3) (J (Fin (g + r)) ℂ)
        (hU.mono fun w hw => sub_eq_zero.2 (SymplecticGroup.mem_iff'.1 hw.1)) z
      rw [implies_four_properties a rfl, sum_bounded_by_next_growth a rfl, col_dot_symm, h1, Matrix.mul_zero, add_zero, Matrix.mul_one, transpose_one, Matrix.one_mul] at implies_conjunction_of_properties
      exact implies_conjunction_of_properties
    · have t1 : ∀ᶠ w in 𝓝 a, c w (.inl (Fin.natAdd g j)) (.inl (Fin.natAdd g j)) ≠ -1 :=
        (hc _ _ a rfl).continuousAt.eventually_ne (by rw [h1, one_apply_eq]; norm_num)
      refine derivative_in_submodule_locally (LinearMap.ker ((mulVecBilin ℂ ℂ).flip (low ℂ g j))) (relation_monotone_zero_level hc) 1 ((hU.and t1).mono fun w hw => ?_) z
      change (c w - 1) *ᵥ low ℂ g j = 0
      rw [sub_mulVec, one_mulVec, sub_eq_zero]
      refine (hw.1.2.1 j).resolve_right fun h => hw.2 ?_
      simpa [low] using congrFun h (.inl (Fin.natAdd g j))
    · exact derivative_in_submodule_locally ((exists_commute (theta_series_lie_algebra.toC y)).comap (module_restriction_map g r)) (relation_monotone_zero_level hc) 0 (hU.mono fun w hw => by
        rw [sub_zero]; exact mem_iff_ad_zero.2 (hw.2.2.1 y hy).symm) z
    · have t0 : submatrix_top_left_sum_type (c a) = 1 := by rw [h1, truncation_preserves_one]
      have t1 : matrix_analytic_on ℂ (fun y => submatrix_top_left_sum_type (c y)) {a} := fun i j => hc _ _
      have roundtrip : (submatrix_top_left_sum_type (c a)).det ≠ 0 := by rw [t0, det_one]; exact one_ne_zero
      obtain ⟨t2, sum_bounded_by_next_growth⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t1 (ac b)
      obtain ⟨opaque_implication_3, implies_four_properties⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t2 (((u1 ℂ _ {a}).2.2 _ _ t1).2.2 (by rintro _ rfl; exact roundtrip))
      have implies_conjunction_of_properties := derivative_in_submodule_locally (theta_series_lie_algebra.cons_bit 𝔫) (relation_monotone_zero_level opaque_implication_3) 0 (hU.mono fun w hw => by rw [sub_zero]; exact hw.2.2.2 b hb) z
      rw [implies_four_properties a rfl, sum_bounded_by_next_growth a rfl, (double_submodule_via_product ℂ _ _ _ a z t1 roundtrip).1, col_dot_symm, t0, inv_one, Matrix.mul_zero, add_zero, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul,  Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg] at implies_conjunction_of_properties
      exact implies_conjunction_of_properties
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := (hW A).1 ((Submodule.span_le (p := W)).2 (by
    rintro _ ⟨i, rfl⟩
    simpa only [alternating_bilinear_form_siegel_parabolic_covering, h1, inv_one, Matrix.mul_one, SetLike.mem_coe] using hD (Pi.single i 1)) hA)
  obtain ⟨x, v, S, s1, s2, rfl⟩ := ((m1 g r).2.1 ℂ A 0).1 ⟨matrix_right_inverse, fun j => by rw [matrix_left_inverse, neg_zero, zero_smul]⟩
  rw [of_eq_b m1] at unit_shift_lemma pair_four_eq_neg_2
  exact ⟨x, v, S, s1, s2, rfl, fun z hz => (mem_iff_ad_zero.1 (unit_shift_lemma z hz)).symm, pair_four_eq_neg_2⟩

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
