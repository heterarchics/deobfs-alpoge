import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace theta_series_lie_algebra.analytic_matrix_operations

theorem local_covering_by_countable_family {κ Y : Type} [Fintype κ] [TopologicalSpace Y] {D : Set (κ → ℂ)} (hD : IsOpen D)
    {β : (κ → ℂ) → Y} (hβ : ContinuousOn β D) {M : Set Y} (hM : ∀ w ∈ D, β w ∈ M) {𝒳 : Set (Set Y)}
    (hc : 𝒳.Countable) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ X ∈ 𝒳, ∀ y ∈ M, y ∈ closure X → y ∈ X) {w : κ → ℂ} (hw : w ∈ D)
    (hg : ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) :
    ∃ X ∈ 𝒳, ∃ V : Set (κ → ℂ), IsOpen V ∧ V.Nonempty ∧ V ⊆ D ∧ ∀ v ∈ V, β v ∈ X := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and (hD.mem_nhds hw))
  set B := closedBall w (ε / 2) with hB
  have hBD : B ⊆ D := fun x hx => (hb x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).2
  have support_subset_3 : ∀ x ∈ B, β x ∈ ⋃₀ 𝒳 := fun x hx => (hb x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).1
  haveI : Countable 𝒳 := hc.to_subtype
  let f : Option 𝒳 → Set (κ → ℂ) := fun o => o.elim (ball w (ε / 2))ᶜ fun X => B ∩ β ⁻¹' closure (X : Set Y)
  have hfc : ∀ o, IsClosed (f o) := by
    rintro (_ | X)
    · exact isOpen_ball.isClosed_compl
    · exact (hβ.mono hBD).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closure
  have hfu : ⋃ o, f o = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ball w (ε / 2)
    · have hxB : x ∈ B := ball_subset_closedBall hx
      obtain ⟨X, hX, x_eq_phi_zero⟩ := support_subset_3 x hxB
      exact mem_iUnion.2 ⟨some ⟨X, hX⟩, hxB, subset_closure x_eq_phi_zero⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  have h_second_component_12 := dense_iUnion_interior_of_closed hfc hfu
  obtain ⟨p, hp1, hp2⟩ := h_second_component_12.inter_open_nonempty (ball w (ε / 2)) isOpen_ball
    ⟨w, mem_ball_self (by linarith)⟩
  obtain ⟨o, hpo⟩ := mem_iUnion.1 hp2
  cases o with
  | none =>
    exfalso
    have := interior_subset hpo
    exact this hp1
  | some X =>
    refine ⟨X, X.2, interior (f (some X)) ∩ ball w (ε / 2), isOpen_interior.inter isOpen_ball, ⟨p, hpo, hp1⟩,
      fun v boolean_component_weight => hBD (ball_subset_closedBall boolean_component_weight.2), fun v boolean_component_weight => ?_⟩
    have k := interior_subset boolean_component_weight.1
    exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation X X.2 (β v) (hM v (hBD k.1)) k.2

theorem preconnected_propagation_analytic_matrix_operations {κ Y : Type} [Fintype κ] [TopologicalSpace Y] {D : Set (κ → ℂ)} (hD : IsOpen D)
    (hdc_2 : IsPreconnected D) {β : (κ → ℂ) → Y} {X : Set Y} {V : Set (κ → ℂ)} (hV : IsOpen V) (hVn : V.Nonempty)
    (h_third_3 : V ⊆ D) (poly_inequality : ∀ v ∈ V, β v ∈ X)
    (hloc : ∀ w ∈ D, w ∈ closure {u | ∀ᶠ u' in 𝓝 u, β u' ∈ X} → ∀ᶠ u' in 𝓝 w, β u' ∈ X) :
    ∀ w ∈ D, β w ∈ X := by
  set E := {u | ∀ᶠ u' in 𝓝 u, β u' ∈ X} with hE
  have order_k_property : IsOpen E := isOpen_setOf_eventually_nhds
  have h_norm_bound_31 : V ⊆ E := fun v boolean_component_weight => Filter.mem_of_superset (hV.mem_nhds boolean_component_weight) fun u hu => poly_inequality u hu
  obtain ⟨v, boolean_component_weight⟩ := hVn
  have hsub : D ⊆ E := hdc_2.subset_of_closure_inter_subset order_k_property ⟨v, h_third_3 boolean_component_weight, h_norm_bound_31 boolean_component_weight⟩
    (fun w ⟨hw1, exists_lift_with_decomposition⟩ => hloc w exists_lift_with_decomposition hw1)
  intro w hw
  exact (hsub hw).self_of_nhds

theorem analytic_sum_finite {κ ι : Type} [Fintype κ] {s : Set (κ → ℂ)} (u : Finset ι) (f : ι → (κ → ℂ) → ℂ)
    (h : ∀ i ∈ u, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun t => ∑ i ∈ u, f i t) s := by
  have e : (fun t => ∑ i ∈ u, f i t) = ∑ i ∈ u, f i := by
    funext t
    simp [Finset.sum_apply]
  rw [e]
  exact Finset.analyticOnNhd_sum u h

theorem analytic_product_finite {κ ι : Type} [Fintype κ] {s : Set (κ → ℂ)} (u : Finset ι) (f : ι → (κ → ℂ) → ℂ)
    (h : ∀ i ∈ u, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun t => ∏ i ∈ u, f i t) s := by
  have e : (fun t => ∏ i ∈ u, f i t) = ∏ i ∈ u, f i := by
    funext t
    simp [Finset.prod_apply]
  rw [e]
  exact Finset.analyticOnNhd_prod u h

theorem det_analytic {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) : AnalyticOnNhd ℂ (fun t => (M t).det) s := by
  simp only [Matrix.det_apply]
  have : ∀ σ : Equiv.Perm (Fin n), AnalyticOnNhd ℂ (fun t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i) s := by
    intro σ
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticOnNhd_const.mul (analytic_product_finite _ (fun i t => M t (σ i) i) fun i _ => h (σ i) i)
  exact analytic_sum_finite _ (fun σ t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i) fun σ _ => this σ

theorem analytic_matrix_inverse_analytic_matrix_operations {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) (hd : ∀ t ∈ s, (M t).det ≠ 0) :
    ∀ i j, AnalyticOnNhd ℂ (fun t => (M t)⁻¹ i j) s := by
  intro i j
  have e : ∀ t, (M t)⁻¹ i j = ((M t).det)⁻¹ * (M t).adjugate i j := fun t => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp only [e]
  refine ((det_analytic M h).inv hd).mul ?_
  simp only [Matrix.adjugate_apply]
  apply det_analytic
  intro a b
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticOnNhd_const
  · exact h a b

theorem analytic_matrix_product_analytic_matrix_operations {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} {l m : Type} [Fintype m]
    (A : (κ → ℂ) → Matrix l m ℂ) (B : (κ → ℂ) → Matrix m (Fin n) ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun t => A t i j) s) (hB : ∀ i j, AnalyticOnNhd ℂ (fun t => B t i j) s) :
    ∀ i j, AnalyticOnNhd ℂ (fun t => (A t * B t) i j) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact analytic_sum_finite _ (fun k t => A t i k * B t k j) fun k _ => (hA i k).mul (hB k j)

theorem analytic_comp_linear_map_analytic_matrix_operations {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun t => φ (M t)) s := by
  have e : ∀ t, φ (M t) = ∑ i, ∑ j, M t i j * φ (Matrix.single i j 1) := by
    intro t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (M t)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [e]
  exact analytic_sum_finite _ (fun i t => ∑ j, M t i j * φ (Matrix.single i j 1)) fun i _ =>
    analytic_sum_finite _ (fun j t => M t i j * φ (Matrix.single i j 1)) fun j _ => (h i j).mul analyticOnNhd_const

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

theorem analytic_continuation_via_matrix_factorization {κ : Type} [Fintype κ] {G m : ℕ} {D : Set (κ → ℂ)} (hD : IsOpen D)
    {β : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ} (hβ : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D)
    (period_domain_seminorm_axiom_bundle : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_extra_hypothesis_5 : period_domain_seminorm_axiom_bundle.det ≠ 0)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (h_stabilizer_15 : LinearIndependent ℂ Ξ)
    (log_height_rational_bound : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = period_domain_seminorm_axiom_bundle ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    {w : κ → ℂ} (hw : w ∈ D) (phi_zero : Φ 0 = β w)
    (hacc : w ∈ closure {u | ∀ᶠ u' in 𝓝 u, β u' ∈ Φ '' D'}) :
    ∀ᶠ u in 𝓝 w, β u ∈ Φ '' D' := by
  classical
  set F : (κ → ℂ) → Matrix (Fin G ⊕ Fin G) (Fin G) ℂ := fun u => period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ Matrix.fromRows (β u) 1 with hF
  set P : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => (F u).toRows₁ with hP
  set Q : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => (F u).toRows₂ with hQ
  have aux_result_2 : IsUnit period_domain_seminorm_axiom_bundle.det := isUnit_iff_ne_zero.2 h_extra_hypothesis_5
  have matrix_from_rows : ∀ u, F u = Matrix.fromRows (P u) (Q u) := fun u => (Matrix.fromRows_toRows (F u)).symm
  have key : ∀ u (A k M : Matrix (Fin G) (Fin G) ℂ), β u = A →
      Matrix.fromRows A 1 ⬝ₘ k = period_domain_seminorm_axiom_bundle ⬝ₘ Matrix.fromRows 1 M → P u * k = 1 ∧ Q u * k = M := by
    intro u A k M hA e
    have e2 : F u ⬝ₘ k = Matrix.fromRows 1 M := by
      have eventually_property_c_at_top : F u ⬝ₘ k = period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ (Matrix.fromRows A 1 ⬝ₘ k) := by
        simp only [hF]
        rw [hA]
        exact Matrix.mul_assoc _ _ _
      rw [eventually_property_c_at_top, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ aux_result_2, Matrix.one_mul]
    rw [matrix_from_rows, Matrix.fromRows_mul] at e2
    exact ⟨by simpa using congrArg Matrix.toRows₁ e2, by simpa using congrArg Matrix.toRows₂ e2⟩
  obtain ⟨kappa_injective, -, transition_matrix_existence⟩ := log_height_rational_bound 0 h0
  have h_zero_ne_k : Matrix.fromRows (Φ 0) 1 ⬝ₘ kappa_injective = period_domain_seminorm_axiom_bundle ⬝ₘ Matrix.fromRows 1 0 := by simpa using transition_matrix_existence
  obtain ⟨sup_tangent_det_pos, h_lies_over_3⟩ := key w (Φ 0) kappa_injective 0 phi_zero.symm h_zero_ne_k
  have det_ne_zero_6 : (P w).det ≠ 0 := by
    have := congrArg Matrix.det sup_tangent_det_pos
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hFa : ∀ i j, AnalyticOnNhd ℂ (fun u => F u i j) D := by
    intro i j
    simp only [hF, Matrix.mul_apply]
    refine analytic_sum_finite _ (fun k u => period_domain_seminorm_axiom_bundle⁻¹ i k * Matrix.fromRows (β u) 1 k j) fun k _ => analyticOnNhd_const.mul ?_
    cases k with
    | inl k => simpa using hβ k j
    | inr k => simp only [Matrix.fromRows_apply_inr]; exact analyticOnNhd_const
  have hPa : ∀ i j, AnalyticOnNhd ℂ (fun u => P u i j) D := fun i j => hFa (Sum.inl i) j
  have hQa : ∀ i j, AnalyticOnNhd ℂ (fun u => Q u i j) D := fun i j => hFa (Sum.inr i) j
  have h_det_continuous : ContinuousAt (fun u => (P u).det) w := (det_analytic P hPa w hw).continuousAt
  obtain ⟨δ, hδ, hBD, c_pow_le_det⟩ : ∃ δ > 0, Metric.ball w δ ⊆ D ∧ ∀ u ∈ Metric.ball w δ, (P u).det ≠ 0 := by
    have h1 : ∀ᶠ u in 𝓝 w, (P u).det ≠ 0 := h_det_continuous.eventually_ne det_ne_zero_6
    have h2 : ∀ᶠ u in 𝓝 w, u ∈ D := hD.mem_nhds hw
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    exact ⟨δ, hδ, fun u hu => (hb u hu).2, fun u hu => (hb u hu).1⟩
  set B := Metric.ball w δ with hB
  have h_inv_eq_product : ∀ i j, AnalyticOnNhd ℂ (fun u => (P u)⁻¹ i j) B :=
    analytic_matrix_inverse_analytic_matrix_operations P (fun i j => (hPa i j).mono hBD) c_pow_le_det
  set isomorphism_data_affine_map_intertwining : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => Q u * (P u)⁻¹ with measurable_g
  have w_analytic_at : ∀ i j, AnalyticOnNhd ℂ (fun u => isomorphism_data_affine_map_intertwining u i j) B :=
    analytic_matrix_product_analytic_matrix_operations Q (fun u => (P u)⁻¹) (fun i j => (hQa i j).mono hBD) h_inv_eq_product
  set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with h_theta_5
  have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
  have l_injective_x : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hL] at hc
    funext i
    exact Fintype.linearIndependent_iff.1 h_stabilizer_15 c hc i
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L l_injective_x
  have proj_complement_in_span : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
  have mem : ∀ u ∈ B, β u ∈ Φ '' D' → L (π (isomorphism_data_affine_map_intertwining u)) = isomorphism_data_affine_map_intertwining u := by
    rintro u - ⟨c, hc, forall_degree_cond⟩
    obtain ⟨k, -, hk⟩ := log_height_rational_bound c hc
    obtain ⟨h1, h2⟩ := key u (Φ c) k (∑ i, c i • Ξ i) forall_degree_cond.symm hk
    have hk' : (P u)⁻¹ = k := Matrix.inv_eq_right_inv h1
    have e : isomorphism_data_affine_map_intertwining u = L c := by
      simp only [measurable_g]
      rw [hk', h2, hL]
    rw [e, proj_complement_in_span]
  obtain ⟨z0, h_b_nonempty, h_nonempty_intersect⟩ : (B ∩ {u | ∀ᶠ u' in 𝓝 u, β u' ∈ Φ '' D'}).Nonempty :=
    mem_closure_iff.1 hacc B Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hH : ∀ u ∈ B, L (π (isomorphism_data_affine_map_intertwining u)) = isomorphism_data_affine_map_intertwining u := by
    intro u hu
    ext i j
    let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => (M - L (π M)) i j
        map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
        map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
    have han : AnalyticOnNhd ℂ (fun u => φ (isomorphism_data_affine_map_intertwining u)) B := analytic_comp_linear_map_analytic_matrix_operations isomorphism_data_affine_map_intertwining w_analytic_at φ
    have house_zero_eq_zero_house_function_and_theta_polynomials : (fun u => φ (isomorphism_data_affine_map_intertwining u)) =ᶠ[𝓝 z0] 0 := by
      have h2 : ∀ᶠ u in 𝓝 z0, u ∈ B := Metric.isOpen_ball.mem_nhds h_b_nonempty
      filter_upwards [h_nonempty_intersect, h2] with u hu1 hu2
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mem u hu2 hu1, sub_self, Matrix.zero_apply]
    have k := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w δ).isPreconnected h_b_nonempty house_zero_eq_zero_house_function_and_theta_polynomials hu
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Matrix.sub_apply] at k
    exact (sub_eq_zero.1 k).symm
  set cf : (κ → ℂ) → (Fin m → ℂ) := fun u => π (isomorphism_data_affine_map_intertwining u) with hcf
  have h_poly_weight_bounded : isomorphism_data_affine_map_intertwining w = 0 := by
    simp only [measurable_g]
    rw [Matrix.inv_eq_right_inv sup_tangent_det_pos, h_lies_over_3]
  have h_aeval_eq_submodule : cf w = 0 := by simp only [hcf, h_poly_weight_bounded, map_zero]
  have h_continuous_on_3 : ContinuousAt isomorphism_data_affine_map_intertwining w :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (w_analytic_at i j w (Metric.mem_ball_self hδ)).continuousAt
  have hcc : ContinuousAt cf w := (LinearMap.continuous_of_finiteDimensional π).continuousAt.comp h_continuous_on_3
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ u in 𝓝 w, cf u ∈ D' := hcc.preimage_mem_nhds (by rw [h_aeval_eq_submodule]; exact hD'.mem_nhds h0)
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u hu1 hu2
  refine ⟨cf u, hu1, ?_⟩
  obtain ⟨k', -, hk'⟩ := log_height_rational_bound (cf u) hu1
  have e1 : ∑ i, cf u i • Ξ i = isomorphism_data_affine_map_intertwining u := by rw [← hL]; exact hH u hu2
  rw [e1] at hk'
  have surj_witness_2 : IsUnit (P u).det := isUnit_iff_ne_zero.2 (c_pow_le_det u hu2)
  have g_inverse_lipschitz : Matrix.fromRows 1 (isomorphism_data_affine_map_intertwining u) = F u ⬝ₘ (P u)⁻¹ := by
    rw [matrix_from_rows, Matrix.fromRows_mul, Matrix.mul_nonsing_inv _ surj_witness_2]
  have e2 : period_domain_seminorm_axiom_bundle ⬝ₘ Matrix.fromRows 1 (isomorphism_data_affine_map_intertwining u) = Matrix.fromRows (β u) 1 ⬝ₘ (P u)⁻¹ := by
    rw [g_inverse_lipschitz]
    have bounded_height_and_index_main_implication : F u ⬝ₘ (P u)⁻¹ = period_domain_seminorm_axiom_bundle⁻¹ ⬝ₘ (Matrix.fromRows (β u) 1 ⬝ₘ (P u)⁻¹) := by
      simp only [hF]
      exact Matrix.mul_assoc _ _ _
    rw [bounded_height_and_index_main_implication, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ aux_result_2, Matrix.one_mul]
  rw [e2] at hk'
  have k_leq_R_bound : k' = (P u)⁻¹ := by simpa using congrArg Matrix.toRows₂ hk'
  have bound_iterated : Φ (cf u) * k' = β u * (P u)⁻¹ := by simpa using congrArg Matrix.toRows₁ hk'
  rw [k_leq_R_bound] at bound_iterated
  have := congrArg (· * P u) bound_iterated
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ surj_witness_2] using this

end theta_series_lie_algebra.analytic_matrix_operations
