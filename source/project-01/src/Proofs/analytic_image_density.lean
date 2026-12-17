import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.valuation_approximation_trdeg
import Proofs.good_parametrization_lift
import Proofs.cone_analytic_polynomials
import Proofs.polynomial_growth_class

open MvPolynomial ring_automorphism_lifting.K Filter Topology
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι κ : Type}
  [Fintype ι] [Fintype κ] {U : Set E} {f : E → ι → ℂ}

theorem analytic_image_local_surjectivity_analytic_bounds_quadratic_forms (hκ : Fintype.card κ ≤ Module.finrank ℂ E) {u : E} (base_u_squared : ∀ᶠ w in 𝓝 u, w ∈ U) (bound_A_by_F : AnalyticAt ℂ f u)
    (injective_linear_preserves_rank : Function.Injective (fderiv ℂ f u))
    {Ψ : (ι → ℂ) → (κ → ℂ) × ℂ} (hΨ : AnalyticAt ℂ Ψ (f u)) {q : (κ → ℂ) × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (Ψ (f u))) (hq' : fderiv ℂ q (Ψ (f u)) (0, 1) ≠ 0)
    {Φ : (κ → ℂ) × ℂ → ι → ℂ} (hΦ : DifferentiableAt ℂ Φ (Ψ (f u)))
    (h₁ : ∀ z ∈ f '' U, q (Ψ z) = 0) (h₂ : ∀ᶠ z in 𝓝 (f u), z ∈ f '' U → Φ (Ψ z) = z) :
    ∀ᶠ p in 𝓝 (Ψ (f u)), q p = 0 → ∃ z ∈ f '' U, Ψ z = p := by
  have := FiniteDimensional.complete ℂ E
  have h_analytic_5 : AnalyticAt ℂ (fun w => Ψ (f w)) u := hΨ.comp bound_A_by_F
  have has_strict_deriv := h_analytic_5.hasStrictFDerivAt
  generalize fderiv ℂ (fun w => Ψ (f w)) u = Γ' at has_strict_deriv
  have sq := hq.hasStrictFDerivAt
  generalize fderiv ℂ q (Ψ (f u)) = q' at sq hq'
  have lin : ∀ η : ℂ, q' (0, η) = η * q' (0, 1) := fun η => by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e1 : q'.comp Γ' = 0 := (sq.hasFDerivAt.comp u has_strict_deriv.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) u).congr_of_eventuallyEq (base_u_squared.mono fun w hw => h₁ _ ⟨_, hw, rfl⟩))
  have e2 := (hΦ.hasFDerivAt.comp u has_strict_deriv.hasFDerivAt).unique (bound_A_by_F.differentiableAt.hasFDerivAt.congr_of_eventuallyEq (by
    filter_upwards [base_u_squared, bound_A_by_F.continuousAt.eventually h₂] with w a b
    exact b ⟨_, a, rfl⟩))
  have inj : Function.Injective ((ContinuousLinearMap.fst ℂ _ _).comp Γ').toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro t e
    have k : Γ' t = (0, (Γ' t).2) := Prod.ext e rfl
    have nat_index_eq := DFunLike.congr_fun e1 t
    rw [ContinuousLinearMap.comp_apply, k, lin] at nat_index_eq
    rw [(mul_eq_zero.1 nat_index_eq).resolve_right hq'] at k
    have pair_two_eq_add := DFunLike.congr_fun e2 t
    rw [ContinuousLinearMap.comp_apply, k, Prod.mk_zero_zero, map_zero] at pair_two_eq_add
    exact injective_linear_preserves_rank (pair_two_eq_add.symm.trans (map_zero _).symm)
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (by simpa using hκ))).1 inj
  have op := ((ContinuousLinearMap.fst ℂ _ _).hasStrictFDerivAt.comp u has_strict_deriv).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 sj)
  have lo := sq.isLittleO.def (half_pos (norm_pos_iff.2 hq'))
  rw [nhds_prod_eq, eventually_prod_iff] at lo
  obtain ⟨pa, a, pb, b, lo⟩ := lo
  have W := image_mem_map (m := fun w => (Ψ (f w)).1) (base_u_squared.and (h_analytic_5.continuousAt.eventually b))
  filter_upwards [a, continuousAt_fst.eventually (op.ge W)] with p p1 ⟨w, ⟨period_matrix_col0, period_matrix_col1⟩, e⟩ p0
  refine ⟨_, ⟨_, period_matrix_col0, rfl⟩, ?_⟩
  have k := lo p1 period_matrix_col1
  have z := h₁ _ ⟨_, period_matrix_col0, rfl⟩
  generalize Ψ (f w) = p' at k e z
  have nat_index_eq : p - p' = (0, p.2 - p'.2) := Prod.ext (sub_eq_zero.2 e.symm) rfl
  simp only [p0, z, nat_index_eq] at k
  rw [lin, sub_self, zero_sub, norm_neg, norm_mul, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at k
  refine Prod.ext e (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  nlinarith [norm_pos_iff.2 hq', norm_nonneg (p.2 - p'.2)]

theorem analytic_image_ideal_nonmembership (o : IsOpen U) (and_of_pred : AnalyticOnNhd ℂ f U)
    (injective_linear_preserves_rank : ∀ u ∈ U, Function.Injective (fderiv ℂ f u)) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ f '' U, eval z P = 0) {x : MvPolynomial ι ℂ} (x₀ : x ∉ I)
    (hc : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {s : ℕ}
    (hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E)
    {y : Fin s → MvPolynomial ι ℂ} (hy : transfer_cocycle_data I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ f '' U := by
  obtain ⟨d1, d2, ⟨g, d3⟩, two_le_W3_two_pow_2⟩ := hy
  have all_entries_in_trivial_subring : ∀ z ∈ f '' U, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, product_manifold_block_decomposition, matrix_auxiliary_linear_relation_existence, bounded_rational_combination, wirtinger_coefficients⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := separability_of_irreducible_monic_poly product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence
  obtain ⟨D₂, D2, int_matrix_to_real_approximation_roots_threshold⟩ := two_le_W3_two_pow_2 x x₀
  choose D₃ G ring_hom_valuation_descend hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have norm_quotient_bound : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => ring_hom_valuation_descend i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have psi_analytic : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => analyticAt_mvPolynomial_eval (y j) z).prod (analyticAt_mvPolynomial_eval g z)
  have matrix_from_vector_analytic_approximation_and_hat_transform : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (analyticAt_mvPolynomial_eval D _).comp analyticAt_fst
  have phi_is_analytic : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (analyticAt_polynomial_eval2 (G i) p).div (matrix_from_vector_analytic_approximation_and_hat_transform _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (variety_preconnected product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ f '' U} := by
    have bound_card_product_function_space : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (phi_is_analytic p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨isClosed_of_closure_subset ?_, isOpen_iff_mem_nhds.2 ?_⟩
    · rintro ⟨p, p1, p2⟩ hp
      refine hc _ (bound_card_product_function_space.closure_preimage_subset (f '' U) hp) fun e => ?_
      obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := wirtinger_coefficients _ _ p2
      obtain rfl : Ψ z = p := Prod.ext total_scale power_p_minus_one_in_closure
      exact (fac _ p1).2.1 (int_matrix_to_real_approximation_roots_threshold z term_one_x (inv z term_one_x p1 ▸ e))
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := wirtinger_coefficients _ _ p2
    obtain rfl : Ψ z = p := Prod.ext total_scale power_p_minus_one_in_closure
    obtain ⟨u, hu, rfl⟩ : z ∈ f '' U := inv z term_one_x p1 ▸ hp
    have := analytic_image_local_surjectivity_analytic_bounds_quadratic_forms hs (o.mem_nhds hu) (and_of_pred u hu) (injective_linear_preserves_rank u hu) (psi_analytic _) (analyticAt_polynomial_eval2 Q _) (by
      rw [fderiv_polynomial_eval2_second_var]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (phi_is_analytic _ p1).differentiableAt
      (fun z hz => bounded_rational_combination z (all_entries_in_trivial_subring z hz)) (by
        filter_upwards [((matrix_from_vector_analytic_approximation_and_hat_transform D _).comp (psi_analytic _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (all_entries_in_trivial_subring z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, term_one_x, total_scale⟩ := hp p.2.2
    show Φ p.1 ∈ f '' U
    rwa [← total_scale, inv z (all_entries_in_trivial_subring z term_one_x) (total_scale ▸ p.2.1)]
  refine ⟨D, norm_quotient_bound, fun z hz e => ?_⟩
  have ne : ∃ z ∈ f '' U, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact norm_quotient_bound (d1 D ((hI _).2 fun z hz => (eval_aeval_commute_complex_exponential_fundamentals y z D).trans (c z hz)))
  obtain ⟨z₀, term_one_x, total_scale⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, total_scale, bounded_rational_combination z₀ (all_entries_in_trivial_subring z₀ term_one_x)⟩, by
    show Φ (Ψ z₀) ∈ f '' U
    rwa [inv z₀ (all_entries_in_trivial_subring z₀ term_one_x) total_scale]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, bounded_rational_combination z hz⟩

theorem cone_zero_set_characterization (o : IsOpen U) (c : IsPreconnected U) (and_of_pred : AnalyticOnNhd ℂ f U)
    (injective_linear_preserves_rank : ∀ u ∈ U, Function.Injective (fderiv ℂ f u))
    (dim : ∀ y : Fin (Module.finrank ℂ E + 1) → ι, ∃ P, P ≠ 0 ∧ ∀ u ∈ U, eval (f u) (rename y P) = 0)
    {x : MvPolynomial ι ℂ} (x₀ : ∃ u ∈ U, eval (f u) x ≠ 0)
    (cl : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {v : ι → ℂ}
    (h : ∀ P, (∀ u ∈ U, eval (f u) P = 0) → eval v P = 0) : v ∈ closure (f '' U) := by
  classical
  obtain ⟨u₀, h_u0_le_u, x₁⟩ := x₀
  obtain ⟨I, morphism_lift_with_section, hI⟩ := transcendence_period_bounds.transcendence_valuation_approximation.kernel_is_prime_analytic_family o c ⟨u₀, h_u0_le_u⟩ and_of_pred
  have h_eval_zero_9 : ∀ P ∈ I, eval v P = 0 := fun P hP => h P ((hI P).1 hP)
  have all_entries_in_trivial_subring : ∀ z ∈ closure (f '' U), ∀ P ∈ I, eval z P = 0 := fun z hz P hP =>
    closure_minimal (t := {z | eval z P = 0}) (Set.forall_mem_image.2 ((hI P).1 hP))
      (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const) hz
  obtain ⟨s, y, hy⟩ := good_parametrization_of_prime_ideal I
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E := by
    obtain ⟨s', y', -, a, b⟩ := transcendence_period_bounds.transcendence_valuation_approximation.prime_ideal_dimension_existence morphism_lift_with_section
    rw [Fintype.card_fin]
    refine le_trans (b := s') (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
    · obtain ⟨Q, q₀, q⟩ := b fun j => y (Fin.castLE l j)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((hy.1 _ ?_).trans (map_zero _).symm))
      rwa [aeval_rename]
    · obtain ⟨Q, q₀, q⟩ := dim (y' ∘ Fin.castLE l)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((a _ ?_).trans (map_zero _).symm))
      rw [rename_rename]
      exact (hI _).2 q
  obtain ⟨D, norm_quotient_bound, hD⟩ := analytic_image_ideal_nonmembership o and_of_pred injective_linear_preserves_rank (fun P => (hI P).trans (by simp))
    (fun e => x₁ ((hI x).1 e u₀ h_u0_le_u)) cl hs hy
  clear c
  obtain ⟨h_complexity_nn, hη⟩ : ∃ h_complexity_nn, h_complexity_nn = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q product_manifold_block_decomposition _ bounded_rational_combination wirtinger_coefficients using hy.2.1
  have discriminant_coeff : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (closure (f '' U) ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall h_complexity_nn 1}) := by
    choose C hC using fun i => monic_poly_roots_bounded_complex_exponential_fundamentals (product_manifold_block_decomposition (X i)) h_complexity_nn
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      (isClosed_closure.inter (Metric.isClosed_closedBall.preimage discriminant_coeff)) fun z hz i _ => ?_
    have := bounded_rational_combination (X i) z (all_entries_in_trivial_subring z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ closure (f '' U), (fun j => eval z (y j)) = h_complexity_nn ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (discriminant_coeff.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (h_complexity_nn, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have bound_card_product_function_space : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) h_complexity_nn :=
          ((analyticAt_polynomial_eval2 (Q g) (h_complexity_nn, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((nonzero_mvPoly_frequently_nonzero norm_quotient_bound h_complexity_nn).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 h_complexity_nn, η ∈ Metric.ball h_complexity_nn (min ε 1) from Metric.ball_mem_nhds h_complexity_nn δ0) (bound_card_product_function_space.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, bounded_rational_combination g v h_eval_zero_9, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := approximate_root_near_exact ((product_manifold_block_decomposition g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (product_manifold_block_decomposition g).natDegree_map])
        obtain ⟨z, term_one_x, rfl, rfl⟩ := wirtinger_coefficients g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨subset_closure (hD z term_one_x a), (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm h_complexity_nn, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ closure (f '' U) | (fun j => eval z (y j)) = h_complexity_nn}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval h_complexity_nn)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := bounded_rational_combination (X i) z (all_entries_in_trivial_subring z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((product_manifold_block_decomposition _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ closure (f '' U))
  choose i hi using ne
  obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨term_one_x, total_scale⟩⟩)
    (by simp)] at power_p_minus_one_in_closure
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) power_p_minus_one_in_closure.symm

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent
