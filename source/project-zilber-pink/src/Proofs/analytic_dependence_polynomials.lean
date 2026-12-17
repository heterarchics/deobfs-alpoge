import Proofs.uniform_growth_lower_bound
import Proofs.projector_transform_id

set_option autoImplicit false
set_option pp.maxSteps 12
noncomputable section
namespace almost_complex_lattice_automorphic.Z.analytic_dependence_and_polynomial_lifts
open Matrix Complex MvPolynomial Filter Topology Metric
open matrix_quadratic_form_bounds (is_algebraically_dependent matrix_eq_entrywise)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (prod_X_sub_C block_diagonal_map_mul projector_transform_congruence shift_identity_analytic_inverse_branch E_relates_diag_y0_diag_y E)

theorem nonvanishing_some_coordinate {m : ℕ} (f : ℂ → Fin m → ℂ) {R : MvPolynomial (Fin m) ℂ} (pair_relation_def : R ≠ 0)
    (h : ∀ t ∈ ball (0 : ℂ) 1, eval (f t) R = 0) : ∃ a < m, is_algebraically_dependent a f := by
  cases m with
  | zero => exact (pair_relation_def (MvPolynomial.funext fun x => (congrArg (eval · R) (Subsingleton.elim _ _)).trans
      ((h 0 (mem_ball_self one_pos)).trans (map_zero _).symm))).elim
  | succ m =>
    refine ⟨m, m.lt_succ_self, fun j => ?_⟩
    by_cases c : Function.Injective j
    · let e := Equiv.ofBijective j (Finite.injective_iff_bijective.1 c)
      refine ⟨rename e.symm R, (map_ne_zero_iff _ (rename_injective _ e.symm.injective)).2 pair_relation_def, fun t ht => ?_⟩
      rw [eval_rename]
      exact (congrArg (eval · R) (_root_.funext fun i => congrArg (f t) (e.apply_symm_apply i))).trans (h t ht)
    · obtain ⟨a, a', v, u⟩ := Function.not_injective_iff.1 c
      exact ⟨X a - X a', sub_ne_zero.2 (X_injective.ne u), fun t _ => by simp [v]⟩
theorem pos_sqrt_matrix {n m : ℕ} (q : Option (Fin m) × Option (Fin m) → sq_matrix n ℂ) : ∃ Q : sq_matrix n (MvPolynomial (Fin m) ℂ),
    ∀ η i j, eval η (Q i j) = G.weighted_matrix_sum q η i j := by
  refine ⟨of fun i j => ∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (q a i j), fun η i j => ?_⟩
  have : ∀ o : Option (Fin m), eval η (o.elim 1 X) = o.elim 1 η := by rintro (_ | _) <;> simp
  simp only [of_apply, map_sum, map_mul, eval_C, G.weighted_matrix_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, this]
theorem divided_power_sequence {n m ρ : ℕ} (Q : sq_matrix n (MvPolynomial (Fin m) ℂ)) (P T : sq_matrix n ℂ) (g : Fin ρ → sq_matrix n ℂ) (b : Fin ρ → ℂ) :
    ∃ R : MvPolynomial (Fin m) ℂ, ∀ η, eval η R = ∑ a, b a * (prod_X_sub_C P (g a * Q.map (eval η) * T)).det := by
  refine ⟨∑ a, C (b a) * (P.map C * ((g a).map C * Q * T.map C) * P.map C + (1 - P.map C)).det, fun η => ?_⟩
  have : ∀ A : sq_matrix n ℂ, (eval η).mapMatrix (A.map C) = A := fun A => Matrix.ext fun i j => eval_C _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, eval_C, RingHom.map_det, map_add, map_sub, map_one, map_mul, map_mul, map_mul, map_mul, this, this, this]
  rfl
theorem rel {s : ℕ} {κ : Type} {η : κ → ℂ} {I : Fin s → κ} (h : analytic_set_structure η I) (j : κ) :
    ∃ P : Polynomial (MvPolynomial (Fin s) ℚ), P ≠ 0 ∧ ∀ y ∈ local_index_type η,
      (P.map (aeval (y ∘ I) : MvPolynomial (Fin s) ℚ →ₐ[ℚ] ℂ).toRingHom).eval (y j) = 0 := by
  obtain ⟨p, p0, hp⟩ := h.2 j
  have key : ∀ (P : Polynomial (MvPolynomial (Fin s) ℚ)) (y : κ → ℂ), aeval y (MvPolynomial.map (algebraMap ℚ ℂ)
      (P.eval₂ (rename I : MvPolynomial (Fin s) ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom (X j))) =
        (P.map (aeval (y ∘ I) : MvPolynomial (Fin s) ℚ →ₐ[ℚ] ℂ).toRingHom).eval (y j) := fun P y => by
    rw [aeval_map_algebraMap, Polynomial.eval_map]
    refine (Polynomial.hom_eval₂ P _ (aeval y : MvPolynomial κ ℚ →ₐ[ℚ] ℂ).toRingHom (X j)).trans ?_
    exact congrArg₂ (fun f a => P.eval₂ f a) (RingHom.ext fun a => aeval_rename _ _ _) (aeval_X _ _)
  refine ⟨p.map h.1.aevalEquiv.symm.toAlgHom.toRingHom, (Polynomial.map_ne_zero_iff h.1.aevalEquiv.symm.injective).2 p0,
    fun y hy => (key _ y).symm.trans (hy _ (Ideal.subset_span ⟨fun m => ?_, (key _ η).trans ?_⟩))⟩
  · rw [coeff_map]
    exact SubfieldClass.ratCast_mem algebraic_closure_Q_in_C _
  · rw [Polynomial.map_map, Polynomial.eval_map]
    exact (congrArg (fun f => p.eval₂ f (η j)) (RingHom.ext fun a => (h.1.algebraMap_aevalEquiv _).symm.trans
      (congrArg _ (h.1.aevalEquiv.apply_symm_apply a)))).trans hp
theorem bilinear_rank (tb : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) {s : ℕ} {κ : Type} {η : κ → ℂ} {I : Fin s → κ} (h : analytic_set_structure η I) (u : algebraic_element s) {β : ℂ → κ → ℂ}
    (analytic : matrix_quadratic_form_bounds.smooth_decay_condition β) (hβ : ∀ t ∈ ball (0 : ℂ) 1, β t ∈ local_index_type η ∧ β t ∘ I = η ∘ I + t • u) : is_algebraically_dependent 1 β := by
  refine (tb Unit κ 1 (fun t _ => t) β (fun _ => differentiableOn_id) analytic fun j =>
    ⟨X 0 - X 1, sub_ne_zero.2 (X_injective.ne zero_ne_one), fun t _ => by simp⟩).2 fun j => ?_
  obtain ⟨P, P0, hP⟩ := rel h j
  let φ : MvPolynomial (Fin s) ℚ →ₐ[ℚ] MvPolynomial Unit ℂ := aeval fun i => C (η (I i)) + X () * C (u i)
  have e : ∀ t : ℂ, (P.map φ.toRingHom).map (eval fun _ => t) =
      P.map (aeval (η ∘ I + t • u) : MvPolynomial (Fin s) ℚ →ₐ[ℚ] ℂ).toRingHom := fun t => by
    rw [Polynomial.map_map]
    exact congrArg P.map (ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [φ])
  refine ⟨P.map φ.toRingHom, ⟨0, mem_ball_self one_pos, ?_⟩, fun t ht => ?_⟩
  · rw [e, zero_smul, add_zero]
    exact (Polynomial.map_ne_zero_iff h.1).2 P0
  · rw [e, ← (hβ t ht).2]
    exact hP _ (hβ t ht).1
theorem index_type_constructor (tb : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) (ch : N.arc_relation_property) (property_N : N.structural_axioms) (existence_of_analytic_factorization : G.partition_of_unity_data) (order_comparison_on_ball_from_transform : G.order_comparison_on_ball) {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {U : nat_le_mul_class D.n} {p : vec_2 D.n ℝ}
    (hU : D.compatible_tau_lie U p) {v : ℂ → algebraic_element c.N} (analytic : AnalyticOnNhd ℂ v (ball 0 1))
    (boolean_component_weight : ∀ t ∈ ball (0 : ℂ) 1, v t ∈ c.Ω ∧ c.pt (v t) ∈ D.shifted_set U p) (perturbed_matrix : D.is_good_embedding_p_adic_galois_framework fun t => c.pt (v t))
    (rk : ∀ a, is_algebraically_dependent a (fun t => D.co D.y₀ (c.pt (v t))) → D.product_height U p ≤ a) {ρ : ℕ} (g : Fin ρ → sq_matrix D.n ℂ) (b : Fin ρ → ℂ)
    (h0 : ∀ᶠ t in 𝓝 (0 : ℂ), ∑ a, b a * D.twisted_determinant (g a) (c.pt (v t)) = 0) :
    ∀ x ∈ D.shifted_set U p, ∑ a, b a * D.twisted_determinant (g a) x = 0 := fun x hx => by_contra fun n => by
  obtain ⟨q, η, S, -, h⟩ := existence_of_analytic_factorization D c U p hU
  obtain ⟨Q, hQ⟩ := pos_sqrt_matrix q
  have hQ' : ∀ ξ, Q.map (eval ξ) = G.weighted_matrix_sum q ξ := fun ξ => Matrix.ext (hQ ξ)
  obtain ⟨x1, c0_prime_bound, -⟩ := c.bij.2 x hx.1
  obtain ⟨R, hR⟩ := divided_power_sequence Q (D.filter_add_step D.y₀) (S (c.cd x) * D.filter_add_step x * E D x) g b
  have hx2 := (h _ x1).2.2
  rw [c0_prime_bound] at hx2
  have pair_relation_def : R ≠ 0 := fun z => n (by
    have := hR (η (c.cd x))
    rw [z, map_zero, hQ'] at this
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) this.symm
    have e : G.weighted_matrix_sum q (η (c.cd x)) * (S (c.cd x) * (D.filter_add_step x * (E D x * D.filter_add_step D.y₀))) = E D x * D.filter_add_step D.y₀ := by
      rw [← mul_assoc, ← mul_assoc, (hx2 hx).2, (E_relates_diag_y0_diag_y ch property_N hx.1).a]
    rw [shift_identity_analytic_inverse_branch]
    exact congrArg (fun A : sq_matrix D.n ℂ => b a * A.det) (projector_transform_congruence (by simp only [mul_assoc, e])))
  have ae : ∀ i, AnalyticOnNhd ℂ (fun t => η (v t) i) (ball 0 1) := fun i t ht =>
    analyticAt_pi_iff.1 ((h _ (boolean_component_weight t ht).1).1.comp (analytic t ht)) i
  have z : ∀ t ∈ ball (0 : ℂ) 1, eval (η (v t)) R = 0 :=
    (AnalyticOnNhd.aeval_mvPolynomial (f := fun t => η (v t)) ae R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (by
      filter_upwards [h0, ball_mem_nhds (0 : ℂ) one_pos] with t a ht
      have m := E_relates_diag_y0_diag_y ch property_N (boolean_component_weight t ht).2.1
      have e1 := ((h _ (boolean_component_weight t ht).1).2.2 (boolean_component_weight t ht).2).1
      rw [sub_mul, one_mul, sub_eq_zero] at e1
      generalize c.pt (v t) = y at a m e1
      have e2 : G.weighted_matrix_sum q (η (v t)) = E D y * (D.filter_add_step D.y₀ * ((E D y)⁻¹ * D.filter_add_step y * G.weighted_matrix_sum q (η (v t)))) := by
        rw [← mul_assoc (D.filter_add_step D.y₀), m.b, mul_assoc, mul_nonsing_inv_cancel_left _ _ m.u, ← e1]
      refine (hR _).trans ?_
      rw [hQ', e2]
      generalize (E D y)⁻¹ * D.filter_add_step y * G.weighted_matrix_sum q (η (v t)) = W
      generalize S (c.cd x) * D.filter_add_step x * E D x = T
      have g_inverse_lipschitz : ∀ i, b i * (prod_X_sub_C (D.filter_add_step D.y₀) (g i * (E D y * (D.filter_add_step D.y₀ * W)) * T)).det =
          b i * D.twisted_determinant (g i) y * (prod_X_sub_C (D.filter_add_step D.y₀) (W * T)).det := fun i => by
        rw [shift_identity_analytic_inverse_branch, mul_assoc (b i), ← det_mul, ← block_diagonal_map_mul m.p]
        simp only [mul_assoc]
      rw [Finset.sum_congr rfl fun i _ => g_inverse_lipschitz i, ← Finset.sum_mul, a, zero_mul]
      rfl)
  obtain ⟨a, lt, ha⟩ := nonvanishing_some_coordinate (fun t => η (v t)) pair_relation_def z
  have jet_implies : matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise fun t => G.weighted_matrix_sum q (η (v t))) := fun i =>
    (AnalyticOnNhd.aeval_mvPolynomial (f := fun t => η (v t)) ae (Q i.1 i.2)).differentiableOn.congr fun t _ => (hQ _ _ _).symm
  refine lt.not_ge (rk a (order_comparison_on_ball_from_transform D _ _ a perturbed_matrix jet_implies (fun t ht => ?_) ((tb _ _ a _ _ (fun i => (ae i).differentiableOn) jet_implies ha).2
    fun j => ⟨Polynomial.X - Polynomial.C (Q j.1 j.2), ⟨0, mem_ball_self one_pos,
      ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t _ => by simp [matrix_eq_entrywise, hQ]⟩)))
  have := (h _ (boolean_component_weight t ht).1).2.2 (boolean_component_weight t ht).2
  exact ⟨this.1, _, (mul_assoc _ _ _).symm.trans this.2⟩

theorem main_result_placeholder_analytic_dependence_and_polynomial_lifts (tb : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) (ch : N.arc_relation_property) (property_N : N.structural_axioms) (existence_of_analytic_factorization : G.partition_of_unity_data) (order_comparison_on_ball_from_transform : G.order_comparison_on_ball) (embed_single_coord : good_uniformization_hypotheses) : analytic_dependence_on_tube := by
  intro D M κ _ θ 𝒯 M0 block_matrix_type bs c s η I z c₁ p hp hB hz z0 t0 hS
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  rw [← z0] at p1 p2
  generalize hw : η ∘ I = w₀ at hz p1 p2 hS ⊢
  have bound_iterated : ∀ᶠ w in 𝓝 w₀, proportional_entries_from θ c₁ (c.pt (z w)) c₁ ≠ 0 := (analyticAt_pi_iff.1 hS.1 c₁).continuousAt.eventually_ne (by
    show θ (c.pt (z w₀)) c₁ / θ (c.pt (z w₀)) c₁ ≠ 0
    rw [p2]
    exact div_ne_zero t0 t0)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (hz.eventually_analyticAt.and
    ((hz.continuousAt.eventually_mem (c.op.1.mem_nhds p1)).and (hS.1.eventually_analyticAt.and (hS.2.and bound_iterated))))
  have e2 := half_pos ε0
  have sub : ball w₀ (ε / 2) ⊆ ball w₀ ε := ball_subset_ball (half_le_self ε0.le)
  have q0 : int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 := _root_.funext fun _ => Rat.cast_zero
  obtain sl2_triple_structure_simultaneous_diagonalization_lie | sl2_triple_structure_simultaneous_diagonalization_lie := (ball w₀ (ε / 2) \ {w₀}).eq_empty_or_nonempty
  · refine ⟨⊥, ⟨hp, fun x _ x' h => ?_, fun x h => ?_⟩, ?_, fun ρ g b h x hx => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 h, mulVec_zero]; exact zero_mem _
    · rw [(Submodule.mem_bot ℚ).1 h, q0, mulVec_zero]; exact zero_mem _
    · filter_upwards [ball_mem_nhds w₀ e2] with w h
      rw [show w = w₀ from Set.diff_eq_empty.1 sl2_triple_structure_simultaneous_diagonalization_lie h, p2]
      exact ⟨hp, by rw [sub_self]; exact zero_mem _⟩
    · have le : real_span_lie (⊥ : nat_le_mul_class D.n) ≤ ⊥ := Submodule.span_le.2 (by
        rintro _ ⟨y, hy, rfl⟩
        rw [(Submodule.mem_bot ℚ).1 hy, q0]
        exact zero_mem _)
      rw [sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 (le hx.2)), ← p2]
      exact h.self_of_nhds
  let A : nat_le_mul_class D.n → Set (algebraic_element s) := fun U => {w | c.pt (z w) - p ∈ real_span_lie U ∧ D.compatible_tau_lie U p ∧ ∀ (ρ : ℕ) (g : Fin ρ → sq_matrix D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 w₀, ∑ a, b a * D.twisted_determinant (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.shifted_set U p, ∑ a, b a * D.twisted_determinant (g a) x = 0}
  have block_to_move_alt : ∀ w ∈ ball w₀ (ε / 2) \ {w₀}, ∃ U, w ∈ A U := fun w ⟨w_of_EE_identity, w_of_WEx_identity⟩ => by
    obtain ⟨l, hl⟩ : ∃ l : ℂ → algebraic_element s, l = fun t => w₀ + t • ((2 : ℂ) • (w - w₀)) := ⟨_, rfl⟩
    have p_adic_prime_nonzero : l 0 = w₀ := by simp [hl]
    have l1 : l 2⁻¹ = w := by simp [hl]
    have h2 : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_two]; norm_num
    have la : ∀ t, AnalyticAt ℂ l t := fun t => by rw [hl]; exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have lb : ∀ t ∈ ball (0 : ℂ) 1, l t ∈ ball w₀ ε := fun t ht => by
      rw [mem_ball_zero_iff] at ht
      rw [mem_ball_iff_norm] at w_of_EE_identity ⊢
      simp only [hl, add_sub_cancel_left, norm_smul, Complex.norm_two]
      nlinarith [norm_nonneg t, norm_nonneg (w - w₀)]
    have analytic : AnalyticOnNhd ℂ (fun t => z (l t)) (ball 0 1) := fun t ht => (hε _ (lb t ht)).1.comp (la t)
    have perturbed_matrix : D.is_good_embedding_p_adic_galois_framework fun t => c.pt (z (l t)) := ⟨fun i => ((LinearMap.toContinuousLinearMap
        (LinearMap.proj i ∘ₗ c.B.mulVecLin)).differentiable.comp_differentiableOn analytic.differentiableOn).congr fun t ht => by
        obtain ⟨a, b⟩ := c.bij.1 _ (hε _ (lb t ht)).2.1
        have := (c.bij.2 _ a).2.2
        rw [b] at this
        exact (congrFun this i).symm,
      fun t ht => (c.bij.1 _ (hε _ (lb t ht)).2.1).1, _, h2, fun e => w_of_WEx_identity (by
        simp only [p_adic_prime_nonzero, l1] at e
        exact (hε _ (sub w_of_EE_identity)).2.2.2.1.2.symm.trans ((congrArg (fun y => proportional_entries_from θ c₁ y ∘ I) e).trans
          (hε _ (mem_ball_self ε0)).2.2.2.1.2))⟩
    obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := embed_single_coord D M κ θ 𝒯 M0 block_matrix_type bs _ c₁ perturbed_matrix fun t ht e => (hε _ (lb t ht)).2.2.2.2 (by rw [proportional_entries_from, e, div_zero])
    simp only [p_adic_prime_nonzero, p2] at u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero
    have r1 : is_algebraically_dependent 1 fun t => proportional_entries_from θ c₁ (c.pt (z (l t))) := bilinear_rank tb hB ((2 : ℂ) • (w - w₀)) (fun i t ht =>
      (analyticAt_pi_iff.1 ((hε _ (lb t ht)).2.2.1.comp (la t)) i).differentiableAt.differentiableWithinAt) fun t ht =>
        ⟨(hε _ (lb t ht)).2.2.2.1.1, (hε _ (lb t ht)).2.2.2.1.2.trans (by rw [hl, hw])⟩
    refine ⟨U, l1 ▸ (double_submodule_via_product _ h2).2, u1, fun ρ g b h => index_type_constructor tb ch property_N existence_of_analytic_factorization order_comparison_on_ball_from_transform c u1 analytic
      (fun t ht => ⟨(hε _ (lb t ht)).2.1, double_submodule_via_product t ht⟩) perturbed_matrix (fun a ha => Nat.le_of_succ_le_succ (triple_product_of_t_minus_one_is_zero a 1 ha r1)) g b ?_⟩
    rw [← p_adic_prime_nonzero] at h
    exact (la 0).continuousAt.eventually h
  haveI : Countable (nat_le_mul_class D.n) := Function.Surjective.countable
    (f := fun s : Finset (vec_2 D.n ℚ) => Submodule.span ℚ (s : Set (vec_2 D.n ℚ))) fun U => IsNoetherian.noetherian U
  have op : IsOpen (ball w₀ (ε / 2) \ {w₀}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨w₁, m1, double_poly_map⟩ := (dense_iUnion_interior_of_closed (f := fun o : Option (nat_le_mul_class D.n) =>
    o.elim (ball w₀ (ε / 2) \ {w₀})ᶜ fun U => closure (A U)) (by
      rintro (_ | U)
      exacts [op.isClosed_compl, isClosed_closure]) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases h : w ∈ ball w₀ (ε / 2) \ {w₀}
      · obtain ⟨U, hU⟩ := block_to_move_alt w h
        exact ⟨some U, subset_closure hU⟩
      · exact ⟨none, h⟩))).inter_open_nonempty _ op sl2_triple_structure_simultaneous_diagonalization_lie
  obtain ⟨_ | U, ad_J_is_idempotent_cubed⟩ := Set.mem_iUnion.1 double_poly_map
  · exact (interior_subset ad_J_is_idempotent_cubed m1).elim
  replace ad_J_is_idempotent_cubed : closure (A U) ∈ 𝓝 w₁ := mem_interior_iff_mem_nhds.1 ad_J_is_idempotent_cubed
  obtain ⟨w₂, -, n1, shift_two⟩ := closure_nonempty_iff.1 ⟨_, mem_of_mem_nhds ad_J_is_idempotent_cubed⟩
  refine ⟨U, n1, ?_, shift_two⟩
  filter_upwards [ball_mem_nhds w₀ ε0] with w hw'
  refine ⟨(c.bij.1 _ (hε _ hw').2.1).1, by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have fa : AnalyticOnNhd ℝ (fun w => f (c.pt (z w) - p)) (ball w₀ ε) := fun w h =>
    ((LinearMap.toContinuousLinearMap f).analyticAt _).comp (f := fun w => c.pt (z w) - p)
      (((c.analytic.1 _ (hε _ h).2.1).comp (hε _ h).1.restrictScalars).sub analyticAt_const)
  refine f1 (fa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected (sub m1.1) ?_ hw')
  filter_upwards [ad_J_is_idempotent_cubed, isOpen_ball.mem_nhds (sub m1.1)] with u a b
  exact isClosed_singleton.mem_of_frequently_of_tendsto ((mem_closure_iff_frequently.1 a).mono fun y hy =>
    (Submodule.eq_bot_iff _).1 f2 _ ⟨_, hy.1, rfl⟩) (fa u b).continuousAt

end almost_complex_lattice_automorphic.Z.analytic_dependence_and_polynomial_lifts
