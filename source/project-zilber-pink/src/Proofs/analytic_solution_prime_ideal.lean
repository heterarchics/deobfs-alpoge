import Proofs.analytic_chart_polynomial_data
import Proofs.linear_map_frechet_deriv
import Proofs.symmetric_matrix_foundation_2
import Proofs.reindex_finset_card_bound
import Proofs.analytic_matrix_frechet_derivatives
import Proofs.exponential_growth_bounds
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open theta_series_lie_algebra.good_uniformization_hypotheses.P

theorem analytic_constant_implication_holds : analytic_constant_implication := by
  intro main_implies_analytic G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := main_implies_analytic G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

theorem factorization_exponent_stability_result : lift_decomposition_property := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.to_witness
  have g1 : fast_growing_structure fun u => ‖(β u).1‖ := exp_growth_bound_intro fun u hu => (hC u hu).1
  have g2 : fast_growing_structure fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := exp_growth_bound_intro fun u hu => (hC u hu).2
  have eta2_over_eta3_cubed : ∀ j, fast_growing_structure fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((exp_growth_bound_finset_sum (Finset.range (Q.P j).natDegree) _ fun i => exp_growth_bound_mv_poly_eval g1 ((Q.P j).coeff i)).mul
      ((exp_growth_bound_mv_poly_eval g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (exp_growth_bound_const 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := root_bound_via_coefficients (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.analytic u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := exp_growth_bound_finset_sum Finset.univ _ fun j : m => eta2_over_eta3_cubed (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := eta2_over_eta3_cubed (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem main_implication_chain_two_trivial : main_implication_chain_two_group_action_analytic_solution := by
  intro c1 connected_component main_hypotheses_a_2 main_hypotheses_chain_one_2 bound_iterated k_leq_R_bound hypothesis_for_derivative_vanishing_2 norm_slice_decomp_2 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, differentiability_of_matrix_determinant, house_one_le_one_house_function_and_theta_polynomials, det_bound_2, h_dual_result⟩ := main_hypotheses_chain_one_2 g m d1 d2 U v1 C α ρ a X
  have reduction_coordinate_height_dichotomy := main_hypotheses_a_2 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨double_submodule_via_product, hu2, hsum, homogeneous_submodule, hmem⟩ := bound_iterated (d1 ⊕ d2) (topologically_generates g) X.c a X.Δ X.D X.perturbed_matrix han differentiability_of_matrix_determinant house_one_le_one_house_function_and_theta_polynomials det_bound_2
  have hw0 : a double_submodule_via_product ∈ X.D := X.perturbed_matrix.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a double_submodule_via_product), w ∈ X.D := X.perturbed_matrix.h_domain_open.mem_nhds hw0
  have h_def_eq_2 := k_leq_R_bound (d1 ⊕ d2) (topologically_generates g) X.c X.D _ X.perturbed_matrix.h_domain_open X.perturbed_matrix.conv han differentiability_of_matrix_determinant hmem ⟨a double_submodule_via_product, hw0, house_one_le_one_house_function_and_theta_polynomials double_submodule_via_product hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → approximation_structure_probabilistic_independence_bounds g (topologically_generates g × topologically_generates g) := fun w => (X.s w, fun e => X.gl_int_to_matrix_R w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.integer_nullstellensatz_bound w hw).prod (analyticAt_pi_iff.2 fun e => X.triple_near_orthogonality_bound e.1 e.2 w hw)
  have h_solution_exists : ∀ w ∈ X.D, sub_equiv_inductive U X.Q w (σ w) := fun w hw =>
    ⟨(X.lt_def_2 w hw).1, C.sub (X.eventually_finite_set_in_reduction w hw).1, fun j => by
      have := (X.lt_def_2 w hw).2 j
      rw [← (reduction_coordinate_height_dichotomy w hw).1] at this
      exact this⟩
  have h_approx_cond_3 : ∀ w ∈ X.D, (w, σ w) ∈ analytic_solution_set U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.perturbed_matrix.h_domain_open.mem_nhds hw) h_solution_exists⟩
  obtain ⟨Γ, hΓ, hcov⟩ := connected_component g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a double_submodule_via_product, σ (a double_submodule_via_product)) (h_approx_cond_3 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (analytic_solution_set U X.Q) (a double_submodule_via_product, σ (a double_submodule_via_product)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.perturbed_matrix.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a double_submodule_via_product, σ (a double_submodule_via_product))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_approx_cond_3 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have sym_implies : ∀ p ∈ connectedComponentIn (analytic_solution_set U X.Q) (a double_submodule_via_product, σ (a double_submodule_via_product)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_approx_cond_3 _ hw0)
  have hg0 : matrix_analytic_on ℂ X.gl_int_to_matrix_R {a double_submodule_via_product} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.triple_near_orthogonality_bound i j _ hw0
  have boolean_component_weight : ∀ i : d2, ev (α double_submodule_via_product) (alternating_bilinear_form_siegel_parabolic_covering X.c (.inr i) (a double_submodule_via_product)) = 0 := fun i => by
    have hz := (reduction_coordinate_height_dichotomy _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_dual_result _ hw0 _ hz.2, ← (X.val double_submodule_via_product hu2).1]
    exact hypothesis_for_derivative_vanishing_2 g _ X.gl_int_to_matrix_R X.σ _ _ hg0 (X.analytic_on_domain_2 _ hw0) (hD.mono fun w hw => (reduction_coordinate_height_dichotomy w hw).2.1) (X.eventually_finite_set_in_reduction _ hw0).2.1 hz.1
  obtain ⟨E, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩ := norm_slice_decomp_2 g d1 d2 (α double_submodule_via_product) (fun i => alternating_bilinear_form_siegel_parabolic_covering X.c i (a double_submodule_via_product))
    (fun i => deriv (fun t => a t i) double_submodule_via_product) boolean_component_weight hsum (X.co_exp_ad_eq_xi double_submodule_via_product hu2)
  refine ⟨double_submodule_via_product, hu2, _, Γ, _, E, hΓ, hcov, hconn, sym_implies, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, homogeneous_submodule, ?_, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.gl_int_to_matrix_R (a double_submodule_via_product) hcov hconn.isPreconnected hΓ sym_implies (X.integer_nullstellensatz_bound _ hw0).continuousAt hg0
    (by rw [X.fiber_image_set_finite_branch_covering double_submodule_via_product hu2]; exact (X.val double_submodule_via_product hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.eventually_finite_set_in_reduction w hw).1, h_def_eq_2 w hw⟩)

theorem combined_geometric_implication_symmetric_matrix_foundation_2 : hypotheses_implies_prime_surjection := by
  intro fill f2 g m _ U n P i h S Γ hP hind halg hΓ hcov ⟨p0, hp0⟩ hS z hz h0
  obtain ⟨hnorm, not_indep_x⟩ := f2 m n P i hP hind halg
  have hloc : ∀ w_is_grade_zero, MvPolynomial.eval w_is_grade_zero h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((Fin n → ℂ) → m → ℂ), 𝓑.Finite ∧
      (∀ φ ∈ 𝓑, AnalyticOnNhd ℂ φ (ball w_is_grade_zero r) ∧
        ∀ w ∈ ball w_is_grade_zero r, φ w ∈ (fun p : full_point g (Fin n) Empty => U.x p.2.1) '' S ∧ φ w ∘ i = w) ∧
      ∀ y ∈ (fun p : full_point g (Fin n) Empty => U.x p.2.1) '' S, y ∘ i ∈ ball w_is_grade_zero r → ∃ φ ∈ 𝓑, φ (y ∘ i) = y := by
    intro w_is_grade_zero hw0
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hcov.loc w_is_grade_zero hw0
    refine ⟨r, hr, (fun σ w => U.x (σ w).1) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hB σ hσ
      exact ⟨fun w hw => AnalyticAt.comp (f := fun y => (σ y).1) (U.analytic _ (hS _ (h2 w hw)).1)
        (analyticAt_fst.comp (h1 w hw)), fun w hw => ⟨⟨_, h2 w hw, rfl⟩, (hS _ (h2 w hw)).2.2⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hy
      simp only [(hS p hp).2.2] at hy ⊢
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hy
      refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [h1]
      exact (U.u_range_countable γ (hΓ hγ) _ (hS _ ((hB σ hσ).2 _ hy)).1).2.symm
  set A := (fun p : full_point g (Fin n) Empty => U.x p.2.1) '' S with hA
  have h_free_eval : ∀ y ∈ A, y ∈ MvPolynomial.zeroLocus ℂ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hS p hp).2.1
  have hci : Continuous fun y : m → ℂ => y ∘ i := continuous_pi fun k => continuous_apply (i k)
  refine fill m P (MvPolynomial.rename i h) n A hP (le_antisymm (fun f hf => ?_) fun f hf y hy => h_free_eval y hy f hf)
    not_indep_x (fun x hx hh => ?_) (fun x hx hh => ?_) z hz (by rwa [MvPolynomial.eval_rename])
  · by_contra hf'
    obtain ⟨R, hR, r_nonneg⟩ := hnorm f hf'
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc p0.1 (hcov.mem p0 hp0).1
    obtain ⟨φ, hφ, -⟩ := hc _ ⟨p0, hp0, rfl⟩ (by simp only [(hS p0 hp0).2.2]; exact mem_ball_self hr)
    have := (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ p0.1) (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => by
        obtain ⟨h1, h2⟩ := (hB φ hφ).2 w hw
        have := r_nonneg _ (h_free_eval _ h1) (hf _ h1)
        rwa [h2] at this)
    exact hR (MvPolynomial.funext fun w => by simpa using this (Set.mem_univ w))
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hloc _ hh
    by_contra hxA
    have h1 : ∀ᶠ y in 𝓝 x, ∀ φ ∈ 𝓑, φ (y ∘ i) - y ≠ 0 := (eventually_all_finite hfin).2 fun φ hφ =>
      ((ContinuousAt.comp (f := fun y : m → ℂ => y ∘ i) ((hB φ hφ).1 _ (mem_ball_self hr)).continuousAt
        hci.continuousAt).sub continuousAt_id).eventually_ne fun h2 =>
          hxA (by
            have h3 : φ (x ∘ i) = x := sub_eq_zero.1 h2
            exact h3 ▸ ((hB φ hφ).2 _ (mem_ball_self hr)).1)
    obtain ⟨y, hy, h2, h3⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (h1.and (hci.continuousAt.eventually (ball_mem_nhds _ hr)))).exists
    obtain ⟨φ, hφ, h4⟩ := hc y hy h3
    exact h2 φ hφ (sub_eq_zero.2 h4)
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc _ hh
    obtain ⟨φ, hφ, h1⟩ := hc x hx (mem_ball_self hr)
    have hb : ∀ w ∈ ball (0 : Fin n → ℂ) r, x ∘ i + w ∈ ball (x ∘ i) r := fun w hw => by simpa using hw
    have hd : ∀ w ∈ ball (0 : Fin n → ℂ) r, DifferentiableAt ℂ (fun w => φ (x ∘ i + w)) w := fun w hw =>
      ((hB φ hφ).1 _ (hb w hw)).differentiableAt.comp w (by fun_prop)
    refine ⟨fun w => φ (x ∘ i + w), r, hr, by simpa using h1, fun w hw => (hd w hw).differentiableWithinAt, ?_,
      fun w hw => ((hB φ hφ).2 _ (hb w hw)).1⟩
    have h2 : ∀ a k, fderiv ℂ (fun w => φ (x ∘ i + w)) 0 a (i k) = a k := fun a k => by
      have h3 := hasFDerivAt_pi'.1 (hd 0 (mem_ball_self hr)).hasFDerivAt (i k)
      have h4 : HasFDerivAt (fun w : Fin n → ℂ => φ (x ∘ i + w) (i k))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).hasFDerivAt.const_add (x (i k))).congr_of_eventuallyEq
          (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => congrFun ((hB φ hφ).2 _ (hb w hw)).2 k)
      exact congrArg (fun L => L a) (h3.unique h4)
    intro a a' h_idempotent_11
    funext k
    rw [← h2 a k, h_idempotent_11, h2]

theorem main_theorem_implication_chain_group_action_analytic_solution : hypothesis_chain_for_ideal_covering := by
  intro finite_algebraic_independence_extraction_symmetric_matrix_founda common_multiple_exists c1 connected_component main_implies_analytic f1 l_fixes_vector_c bracket_mul_vec_commute_phi g m _ U P hP one_point_weighted_sum_probabilistic_independence_bounds
  set Z := MvPolynomial.zeroLocus ℂ P with z_def_3
  have h_homogeneous_in_set : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have kernel_nonzero : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_homogeneous_in_set
    exact hP.ne_top h_homogeneous_in_set.symm
  obtain ⟨s, hind, halg⟩ := (finite_algebraic_independence_extraction_symmetric_matrix_founda _ m Z id).1 kernel_nonzero
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have aeval_injective : algebraically_independent_symmetric_matrix_foundation Z fun z => z ∘ i := hind.zmod_linear_equiv_from_u e.injective
  have h_algebraic_independence : ∀ j, algebraic_dependence_symmetric_matrix_foundation Z (fun z => z ∘ i) fun z => z j := fun j =>
    algebraic_dependence_symmetric_matrix_foundation.reindex_pullback_property e.symm.injective (by simpa [i] using halg j)
  choose R hR r_nonneg using h_algebraic_independence
  obtain ⟨Q, hQ⟩ := common_multiple_exists (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, eval_mod_p (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => eval_mod_p A (z ∘ i) (z j)) hc
    have h2 := r_nonneg j z hz
    simp only [eval_mod_p, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ aeval_injective heq
  rw [h_homogeneous_in_set] at hdom
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [z_def_3, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨w_is_grade_zero, σ, hσ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := l_fixes_vector_c g m _ U Q Z i nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation one_point_weighted_sum_probabilistic_independence_bounds heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and homogeneous_form_eval_diophantine_approximation_main_2.eventually_nhds)
  have h_approx_cond_3 : ∀ w ∈ ball w_is_grade_zero r, (w, σ w) ∈ analytic_solution_set U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := w_is_grade_zero) hr
  obtain ⟨Γ, hΓ, hcov⟩ := connected_component g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (w_is_grade_zero, σ w_is_grade_zero) (h_approx_cond_3 _ h0)
  have hgr : ∀ᶠ w in 𝓝 w_is_grade_zero, (w, σ w) ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball w_is_grade_zero r) := (convex_ball w_is_grade_zero r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (w_is_grade_zero, σ w_is_grade_zero)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_approx_cond_3 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have sym_implies : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_approx_cond_3 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero), ∀ j,
      AnalyticAt ℂ (fun q : full_point g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : full_point g (Fin s.card) Empty => q.2.1) (U.analytic _ (sym_implies p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨sym_implies p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact main_implies_analytic g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨w_is_grade_zero, σ, hσ.continuousAt, (hgr.and homogeneous_form_eval_diophantine_approximation_main_2).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact main_implies_analytic g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨w_is_grade_zero, σ, hσ.continuousAt, (hgr.and homogeneous_form_eval_diophantine_approximation_main_2).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    bracket_mul_vec_commute_phi g m U _ P i Q.h _ Γ hP aeval_injective (fun j => ⟨R j, hR j, r_nonneg j⟩) hΓ hcov hconn.nonempty hS⟩


theorem derivative_vanishing_hypothesis_bundle : hypothesis_for_derivative_vanishing := by
  intro _ g d _ gl_int_to_matrix_R σ w z hg hσ hf hd h0
  have hT : ∀ i j, AnalyticAt ℂ (fun v : upper_triangle_function g => g.bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v) i j) (σ w) := fun i j =>
    AnalyticAt.aeval_mvPolynomial (fun q => analyticAt_pi_iff.1 analyticAt_id q) _
  have hT' : ∀ i j, AnalyticAt ℂ (fun y => g.bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval (σ y)) i j) w := fun i j =>
    AnalyticAt.comp (f := σ) (hT i j) hσ
  have hc : ∀ (A : matrix_over g ℂ) i j, AnalyticAt ℂ (fun _ : d → ℂ => A i j) w := fun _ _ _ => analyticAt_const
  have c0 : ∀ A : matrix_over g ℂ, matrix_fderiv ℂ (fun _ : d → ℂ => A) w z = 0 := fun A => by ext i j; simp [matrix_fderiv]
  have h1 := (fderiv_congr_eventuallyEq (𝕜 := ℂ) hf z).trans (c0 0)
  have h2 : matrix_fderiv ℂ (fun y => g.bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval (σ y))) w z = 0 := by
    rw [matrix_chain_rule (f := fun v : upper_triangle_function g => g.bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v)) (fun i j => (hT i j).differentiableAt)
      hσ.differentiableAt, h0]
    ext i j
    simp [matrix_fderiv]
  rw [frechet_derivative_matrix_product (analytic_at_matrix_product (analytic_at_matrix_product (hc _) hT') fun i j => hg i j w rfl) (hc _), frechet_derivative_matrix_product (analytic_at_matrix_product (hc _) hT')
    fun i j => hg i j w rfl, frechet_derivative_matrix_product (hc _) hT', c0, c0, h2] at h1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h1
  set a := g.bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval (σ w))
  set b := g.auxiliary_element_data.map (MvPolynomial.eval (σ w))
  have hab : a * b = 1 := by rw [← Matrix.map_mul, g.inv.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 : (1 - g.E) * (a * gl_int_to_matrix_R w) * g.E = 0 := by rw [← Matrix.mul_assoc]; exact hf.self_of_nhds
  have h4 : a * gl_int_to_matrix_R w * ((gl_int_to_matrix_R w)⁻¹ * b) = 1 := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hd.isUnit, hab]
  have hE := g.inv.2
  generalize a * gl_int_to_matrix_R w = m at h3 h4
  generalize hm' : (gl_int_to_matrix_R w)⁻¹ * b = m' at h4
  have h5 : m * g.E = g.E * m * g.E := by rwa [sub_mul, sub_mul, one_mul, sub_eq_zero] at h3
  have reduction_coordinate_height_dichotomy : (g.E * m' * g.E + (1 - g.E)) * (g.E * m * g.E + (1 - g.E)) = 1 := by
    have e1 : g.E * m' * g.E * (g.E * m * g.E) = g.E := by
      rw [Matrix.mul_assoc (g.E * m'), ← Matrix.mul_assoc g.E, ← Matrix.mul_assoc g.E, hE, ← h5, Matrix.mul_assoc,
        ← Matrix.mul_assoc m', mul_eq_one_comm.1 h4, Matrix.one_mul, hE]
    rw [add_mul, mul_add, e1]
    simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E]
    abel
  have h7 : m * (g.E * m' * g.E) = g.E := by
    have := congrArg (· * g.E) (mul_eq_one_comm.1 reduction_coordinate_height_dichotomy)
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E,
      sub_self, add_zero] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h5]
    simpa only [Matrix.mul_assoc] using this
  have z_sub_x_ne_zero : m' * g.E = g.E * (m' * g.E) := by
    conv_lhs => rw [← h7, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul, Matrix.mul_assoc]
  show (1 - g.E) * a * (matrix_fderiv ℂ gl_int_to_matrix_R w z * (gl_int_to_matrix_R w)⁻¹) * b * g.E = 0
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ b, hm', Matrix.mul_assoc, z_sub_x_ne_zero, ← Matrix.mul_assoc, h1, Matrix.zero_mul]

end almost_complex_lattice_automorphic.group_action_analytic_solution
