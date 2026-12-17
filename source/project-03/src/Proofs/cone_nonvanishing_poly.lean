import Proofs.good_parametrization_lift
import Proofs.cone_analytic_polynomials
import Proofs.polynomial_growth_class
import Proofs.cone_polynomial_analyticity

namespace ring_automorphism_lifting.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem cone_nonvanishing_polynomial_existence (h : Cone U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ cone_span_set U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : transfer_cocycle_data I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ cone_span_set U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, two_le_W3_two_pow_2⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.symm_implies (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [eval_aeval_commute_complex_exponential_fundamentals]
    exact hP u hu c
  have all_entries_in_trivial_subring : ∀ z ∈ cone_span_set U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, product_manifold_block_decomposition, matrix_auxiliary_linear_relation_existence, bounded_rational_combination, wirtinger_coefficients⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := separability_of_irreducible_monic_poly product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence
  obtain ⟨u₀, h_u0_le_u⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ h_u0_le_u)
  obtain ⟨D₂, D2, int_vec_to_real_vec_bounded_lattice_approximation⟩ := two_le_W3_two_pow_2 (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, h_u0_le_u, 1, (one_smul _ _).symm⟩)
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
      Φ p.1 ∈ cone_span_set U f} := by
    have norm_ratio_bound_special : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (phi_is_analytic p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(cone_span_is_closed h).preimage norm_ratio_bound_special, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := wirtinger_coefficients _ _ p2
    obtain rfl : Ψ z = p := Prod.ext total_scale power_p_minus_one_in_closure
    obtain ⟨u, hu, c, rfl⟩ : z ∈ cone_span_set U f := inv z derivation_pair_in_closure p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (int_vec_to_real_vec_bounded_lattice_approximation _ derivation_pair_in_closure (by simp))
    have := local_inverse_from_analytic_map h hs hu c0 (psi_analytic _) (analyticAt_polynomial_eval2 Q _) (by
      rw [fderiv_polynomial_eval2_second_var]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (phi_is_analytic _ p1).differentiableAt
      (fun z hz => bounded_rational_combination z (all_entries_in_trivial_subring z hz)) (by
        filter_upwards [((matrix_from_vector_analytic_approximation_and_hat_transform D _).comp (psi_analytic _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (all_entries_in_trivial_subring z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := hp p.2.2
    show Φ p.1 ∈ cone_span_set U f
    rwa [← total_scale, inv z (all_entries_in_trivial_subring z derivation_pair_in_closure) (total_scale ▸ p.2.1)]
  refine ⟨D, norm_quotient_bound, fun z hz e => ?_⟩
  have ne : ∃ z ∈ cone_span_set U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact norm_quotient_bound (d1 D ((hI _).2 fun z hz => (eval_aeval_commute_complex_exponential_fundamentals y z D).trans (c z hz)))
  obtain ⟨z₀, derivation_pair_in_closure, total_scale⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, total_scale, bounded_rational_combination z₀ (all_entries_in_trivial_subring z₀ derivation_pair_in_closure)⟩, by
    show Φ (Ψ z₀) ∈ cone_span_set U f
    rwa [inv z₀ (all_entries_in_trivial_subring z₀ derivation_pair_in_closure) total_scale]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, bounded_rational_combination z hz⟩

open Filter Topology in
theorem Cone.cone_zero_set_characterization (h : Cone U f) {v : ι → ℂ} (boolean_component_weight : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ cone_span_set U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ cone_span_set U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, cone_integral_domain_polynomials h⟩
  clear_value I
  have h_eval_zero_6 : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have all_entries_in_trivial_subring : ∀ z ∈ cone_span_set U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := good_parametrization_of_prime_ideal I
  obtain ⟨D, norm_quotient_bound, hD⟩ := cone_nonvanishing_polynomial_existence h hI hU hy
  obtain ⟨h_complexity_nn, hη⟩ : ∃ h_complexity_nn, h_complexity_nn = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q product_manifold_block_decomposition _ bounded_rational_combination wirtinger_coefficients using hy.2.1
  have discriminant_coeff : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (cone_span_set U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall h_complexity_nn 1}) := by
    choose C hC using fun i => monic_poly_roots_bounded_complex_exponential_fundamentals (product_manifold_block_decomposition (X i)) h_complexity_nn
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((cone_span_is_closed h).inter (Metric.isClosed_closedBall.preimage discriminant_coeff)) fun z hz i _ => ?_
    have := bounded_rational_combination (X i) z (all_entries_in_trivial_subring z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ cone_span_set U f, (fun j => eval z (y j)) = h_complexity_nn ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (discriminant_coeff.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (h_complexity_nn, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have norm_ratio_bound_special : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) h_complexity_nn :=
          ((analyticAt_polynomial_eval2 (Q g) (h_complexity_nn, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((nonzero_mvPoly_frequently_nonzero norm_quotient_bound h_complexity_nn).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 h_complexity_nn, η ∈ Metric.ball h_complexity_nn (min ε 1) from Metric.ball_mem_nhds h_complexity_nn δ0) (norm_ratio_bound_special.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, bounded_rational_combination g v h_eval_zero_6, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := approximate_root_near_exact ((product_manifold_block_decomposition g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (product_manifold_block_decomposition g).natDegree_map])
        obtain ⟨z, derivation_pair_in_closure, rfl, rfl⟩ := wirtinger_coefficients g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨hD z derivation_pair_in_closure a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm h_complexity_nn, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ cone_span_set U f | (fun j => eval z (y j)) = h_complexity_nn}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval h_complexity_nn)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := bounded_rational_combination (X i) z (all_entries_in_trivial_subring z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((product_manifold_block_decomposition _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ cone_span_set U f)
  choose i hi using ne
  obtain ⟨z, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨derivation_pair_in_closure, total_scale⟩⟩)
    (by simp)] at power_p_minus_one_in_closure
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) power_p_minus_one_in_closure.symm

end ring_automorphism_lifting.K
