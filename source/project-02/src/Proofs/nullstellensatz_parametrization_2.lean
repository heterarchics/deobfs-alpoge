import Proofs.polynomial_growth_nullstellensatz
import Proofs.constructible_parametrization
import Proofs.galois_fixing_subgroups

namespace multivariate_polynomial_homogeneous.bi_arithmetically_definable

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem nonzero_polynomial_nonvanishing_on_zero_set (h : single_function_nonvanishing_structure U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ scaled_value_set U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : good_parametrization_nullstellensatz_parametrization I y) :
      ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ scaled_value_set U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, two_le_W3_two_pow_2⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.algebraic_element_satisfies_polynomial (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [eval_aeval_commute_nullstellensatz_parametrization]
    exact hP u hu c
  have all_entries_in_trivial_subring : ∀ z ∈ scaled_value_set U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, product_manifold_block_decomposition, matrix_auxiliary_linear_relation_existence, bounded_rational_combination, wirtinger_coefficients⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := separability_of_irreducible_monic product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence
  obtain ⟨u₀, h_u0_le_u⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ h_u0_le_u)
  obtain ⟨D₂, D2, int_vec_to_real_vec_bounded_lattice_approximation⟩ := two_le_W3_two_pow_2 (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, h_u0_le_u, 1, (one_smul _ _).symm⟩)
  choose D₃ G ring_hom_valuation_descend hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have norm_quotient_bound : D ≠ 0 :=
    hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => ring_hom_valuation_descend i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have psi_analytic_2 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => multivariate_poly_eval_is_analytic (y j) z).prod
      (multivariate_poly_eval_is_analytic g z)
  have matrix_from_vector_analytic_approximation_and_hat_transform : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (multivariate_poly_eval_is_analytic D _).comp analyticAt_fst
  have phi_is_analytic : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (iterated_poly_eval_analytic (G i) p).div (matrix_from_vector_analytic_approximation_and_hat_transform _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (preconnected_root_locus product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ scaled_value_set U f} := by
    have norm_ratio_bound_special : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (phi_is_analytic p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(scaled_value_set_is_closed h).preimage norm_ratio_bound_special, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := wirtinger_coefficients _ _ p2
    obtain rfl : Ψ z = p := Prod.ext total_scale power_p_minus_one_in_closure
    obtain ⟨u, hu, c, rfl⟩ : z ∈ scaled_value_set U f := inv z derivation_pair_in_closure p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (int_vec_to_real_vec_bounded_lattice_approximation _ derivation_pair_in_closure (by simp))
    have := implicit_function_local_surjectivity h hs hu c0 (psi_analytic_2 _) (iterated_poly_eval_analytic Q _) (by
      rw [fderiv_eval2_second_variable]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (phi_is_analytic _ p1).differentiableAt
      (fun z hz => bounded_rational_combination z (all_entries_in_trivial_subring z hz)) (by
        filter_upwards [((matrix_from_vector_analytic_approximation_and_hat_transform D _).comp (psi_analytic_2 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (all_entries_in_trivial_subring z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := hp p.2.2
    show Φ p.1 ∈ scaled_value_set U f
    rwa [← total_scale, inv z (all_entries_in_trivial_subring z derivation_pair_in_closure) (total_scale ▸ p.2.1)]
  refine ⟨D, norm_quotient_bound, fun z hz e => ?_⟩
  have ne : ∃ z ∈ scaled_value_set U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact norm_quotient_bound (d1 D ((hI _).2 fun z hz => (eval_aeval_commute_nullstellensatz_parametrization y z D).trans (c z hz)))
  obtain ⟨z₀, derivation_pair_in_closure, total_scale⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, total_scale, bounded_rational_combination z₀ (all_entries_in_trivial_subring z₀ derivation_pair_in_closure)⟩, by
    show Φ (Ψ z₀) ∈ scaled_value_set U f
    rwa [inv z₀ (all_entries_in_trivial_subring z₀ derivation_pair_in_closure) total_scale]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, bounded_rational_combination z hz⟩

open Filter Topology in
theorem single_function_nonvanishing_structure.span_membership_from_annihilator (h : single_function_nonvanishing_structure U f) {v : ι → ℂ} (v_ne_zero_2 : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ scaled_value_set U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ scaled_value_set U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, poly_product_vanishing_implies_factor_vanishing h⟩
  clear_value I
  have h_eval_zero_6 : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have all_entries_in_trivial_subring : ∀ z ∈ scaled_value_set U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := prime_ideal_has_good_parametrization I
  obtain ⟨D, norm_quotient_bound, hD⟩ := nonzero_polynomial_nonvanishing_on_zero_set h hI hU hy
  obtain ⟨h_complexity_nn, hη⟩ : ∃ h_complexity_nn, h_complexity_nn = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q product_manifold_block_decomposition _ bounded_rational_combination wirtinger_coefficients using hy.2.1
  have discriminant_coeff : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (scaled_value_set U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall h_complexity_nn 1}) := by
    choose C hC using fun i => monic_poly_roots_uniformly_bounded (product_manifold_block_decomposition (X i)) h_complexity_nn
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((scaled_value_set_is_closed h).inter (Metric.isClosed_closedBall.preimage discriminant_coeff)) fun z hz i _ => ?_
    have := bounded_rational_combination (X i) z (all_entries_in_trivial_subring z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ scaled_value_set U f, (fun j => eval z (y j)) = h_complexity_nn ∧ eval z g = eval v g :=
    fun g => by
    obtain ⟨z, hz, e⟩ :=
      (cp.image (discriminant_coeff.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (h_complexity_nn, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have norm_ratio_bound_special : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) h_complexity_nn :=
          ((iterated_poly_eval_analytic (Q g) (h_complexity_nn, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((nonzero_mv_poly_nonvanishing_frequently norm_quotient_bound h_complexity_nn).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 h_complexity_nn, η ∈ Metric.ball h_complexity_nn (min ε 1) from Metric.ball_mem_nhds h_complexity_nn δ0)
            (norm_ratio_bound_special.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, bounded_rational_combination g v h_eval_zero_6, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ :=
          monic_poly_approximate_root ((product_manifold_block_decomposition g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (product_manifold_block_decomposition g).natDegree_map])
        obtain ⟨z, derivation_pair_in_closure, rfl, rfl⟩ := wirtinger_coefficients g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨hD z derivation_pair_in_closure a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm h_complexity_nn, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ scaled_value_set U f | (fun j => eval z (y j)) = h_complexity_nn}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval h_complexity_nn)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := bounded_rational_combination (X i) z (all_entries_in_trivial_subring z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((product_manifold_block_decomposition _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ scaled_value_set U f)
  choose i hi using ne
  obtain ⟨z, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨derivation_pair_in_closure, total_scale⟩⟩)
    (by simp)] at power_p_minus_one_in_closure
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) power_p_minus_one_in_closure.symm

end multivariate_polynomial_homogeneous.bi_arithmetically_definable

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.bi_arithmetically_definable

open MvPolynomial

abbrev integral_closure_Z_in_algebraic_closure_Q : Type := integralClosure ℤ alg_closure_Q

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {J : Type}
  [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {U : Set E} {f : ∀ j, E → ι j → ℂ}

theorem finite_annihilator_for_field_embedding {A : Type} [Field A] {σ : Type} [Finite σ] {α : Type} (e : A →+* ℂ)
    (p : α → σ → ℂ) (W : Set α) : ∃ S : Finset (MvPolynomial σ A), ∀ x : σ → ℂ,
      (∀ m ∈ S, eval₂ e x m = 0) ↔
        ∀ m : MvPolynomial σ A, (∀ a ∈ W, eval₂ e (p a) m = 0) → eval₂ e x m = 0 := by
  let I : Ideal (MvPolynomial σ A) :=
    { carrier := {m | ∀ a ∈ W, eval₂ e (p a) m = 0}
      add_mem' := fun {a b} ha hb u hu => by rw [eval₂_add, ha u hu, hb u hu, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c m hm u hu => by rw [smul_eq_mul, eval₂_mul, hm u hu, mul_zero] }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  refine ⟨S, fun x => ⟨fun h m hm => ?_, fun h m hm => h m ?_⟩⟩
  · have : I ≤ RingHom.ker (eval₂Hom e x) := by
      rw [← hS]
      exact Submodule.span_le.2 fun m hm => h m hm
    exact this hm
  · have : m ∈ I := hS ▸ Submodule.subset_span hm
    exact this

theorem basis_expansion_of_polynomial_eval_nullstellensatz_parametrization {F Ω σ β : Type} [Field F] [Field Ω] [Algebra F Ω]
    (B : Module.Basis β F Ω)
    (m : MvPolynomial σ Ω) : ∃ g : β →₀ MvPolynomial σ F, ∀ x : σ → Ω,
      eval x m = g.sum fun b p => eval₂ (algebraMap F Ω) x p * B b := by
  induction m using MvPolynomial.induction_on' with
  | monomial d a =>
    refine ⟨(B.repr a).mapRange (monomial d) (by simp), fun x => ?_⟩
    rw [Finsupp.sum_mapRange_index (by simp), eval_monomial]
    conv_lhs => rw [← B.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    beta_reduce
    rw [eval₂_monomial, Algebra.smul_def]
    ring
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨g', hg'⟩ := hq
    refine ⟨g + g', fun x => ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [eval₂_add, add_mul]), map_add, hg, hg']

theorem finite_witness_for_polynomial_vanishing {F Ω σ : Type} [Field F] [Field Ω] (e : F →+* Ω)
    (m : MvPolynomial σ Ω) :
    ∃ S : Finset (MvPolynomial σ F), (∀ x : σ → Ω, (∀ p ∈ S, eval₂ e x p = 0) → eval x m = 0) ∧
      ∀ w : σ → F, eval (fun i => e (w i)) m = 0 → ∀ p ∈ S, eval w p = 0 := by
  classical
  let _ := e.toAlgebra
  let B := Module.Basis.ofVectorSpace F Ω
  obtain ⟨g, hg⟩ := basis_expansion_of_polynomial_eval_nullstellensatz_parametrization B m
  refine ⟨g.support.image g, fun x hx => ?_, fun w hw p hp => ?_⟩
  · rw [hg]
    refine Finset.sum_eq_zero fun b hb => ?_
    have := hx _ (Finset.mem_image_of_mem g hb)
    exact mul_eq_zero_of_left this _
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
    refine linearIndependent_iff'.1 B.linearIndependent g.support (fun b => eval w (g b)) ?_ b hb
    rw [← hw, hg]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def]
    congr 1
    exact eval₂_comp e w (g b)

theorem clear_denominators_integral_closure_nullstellensatz_parametrization {σ : Type} (m : MvPolynomial σ alg_closure_Q) :
    ∃ (N : ℤ) (m' : MvPolynomial σ integral_closure_Z_in_algebraic_closure_Q),
    N ≠ 0 ∧ map (algebraMap integral_closure_Z_in_algebraic_closure_Q alg_closure_Q) m' = C (N : alg_closure_Q) * m := by
  induction m using MvPolynomial.induction_on' with
  | monomial d a =>
    have ha : IsAlgebraic ℤ a :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ alg_closure_Q).2
        ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a)
    obtain ⟨N, hN, hi⟩ := ha.exists_integral_multiple
    refine ⟨N, monomial d ⟨N • a, hi⟩, hN, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    exact zsmul_eq_mul a N
  | add p q hp hq =>
    obtain ⟨N, m, hN, hm⟩ := hp
    obtain ⟨N', m', hN', hm'⟩ := hq
    refine ⟨N * N', C (N' : integral_closure_Z_in_algebraic_closure_Q) * m + C (N : integral_closure_Z_in_algebraic_closure_Q) * m', mul_ne_zero hN hN', ?_⟩
    simp only [map_add, map_mul, hm, hm', map_intCast, Int.cast_mul]
    ring

theorem analytic_polynomial_composition {σ : Type} {A : Type} [CommRing A] (e : A →+* ℂ) {g : σ → E → ℂ}
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U) (m : MvPolynomial σ A) :
    AnalyticOnNhd ℂ (fun u => eval₂ e (fun i => g i u) m) U := by
  induction m using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hg i)

omit [∀ j, Fintype (ι j)] in
theorem product_update_factorization_nullstellensatz_parametrization [DecidableEq J] (P : ∀ j, ι j → ℂ) (x : ∀ j, ι j) (j : J) (i : ι j) :
    ∏ k, P k (Function.update x j i k) = P j i * ∏ k ∈ Finset.univ.erase j, P k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [FiniteDimensional ℂ E] [Fintype J] in
theorem component_analyticity {j : J} (h : AnalyticOnNhd ℂ (f j) U) (i : ι j) :
    AnalyticOnNhd ℂ (fun u => f j u i) U :=
  fun u hu => analyticAt_pi_iff.1 (h u hu) i

theorem product_map_open_set [DecidableEq J] (h : multi_function_nonvanishing_structure U f) :
    single_function_nonvanishing_structure U fun u (x : ∀ j, ι j) => ∏ j, f j u (x j) where
  isOpen := h.isOpen
  conn := h.conn
  and_of_pred := fun u hu => analyticAt_pi_iff.2 fun x =>
    Finset.analyticAt_fun_prod _ fun j _ => component_analyticity (h.and_of_pred j) _ u hu
  ne := fun u hu h0 => by
    choose x hx using fun j => Function.ne_iff.1 (h.ne u hu j)
    exact Finset.prod_ne_zero_iff.2 (fun j _ => hx j) (congrFun h0 x)
  q_bounded_closed_is_compact := by
    obtain ⟨K, hK, hU, hc⟩ := h.q_bounded_closed_is_compact
    refine ⟨K, hK, hU, fun u hu => ?_⟩
    obtain ⟨k, hk, hc⟩ := hc u hu
    choose c hc using hc
    refine ⟨k, hk, ∏ j, c j, funext fun x => ?_⟩
    simp [hc, Finset.prod_mul_distrib]
  derivative_injectivity := fun u hu t c hc => by
    refine h.derivative_injectivity u hu t fun j => ?_
    choose x hx using fun j => Function.ne_iff.1 (h.ne u hu j)
    set g : E → ℂ := fun u => ∏ k ∈ Finset.univ.erase j, f k u (x k) with hg
    have hg0 : g u ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have hgd : DifferentiableAt ℂ g u :=
      (Finset.analyticAt_fun_prod _ fun k _ =>
        component_analyticity (h.and_of_pred k) _ u hu).differentiableAt
    have hF : ∀ y : ∀ j, ι j, DifferentiableAt ℂ (fun u => ∏ j, f j u (y j)) u := fun y =>
      (Finset.analyticAt_fun_prod _ fun k _ =>
        component_analyticity (h.and_of_pred k) _ u hu).differentiableAt
    have hf : ∀ i, DifferentiableAt ℂ (fun u => f j u i) u := fun i =>
      (component_analyticity (h.and_of_pred j) i u hu).differentiableAt
    refine ⟨c - fderiv ℂ g u t / g u, funext fun i => ?_⟩
    have h1 := congrFun hc (Function.update x j i)
    rw [fderiv_pi hF] at h1
    simp only [ContinuousLinearMap.pi_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (fun u => ∏ k, f k u (Function.update x j i k)) = fun u => f j u i * g u :=
      funext fun u => product_update_factorization_nullstellensatz_parametrization (fun k => f k u) x j i
    have h3 := product_update_factorization_nullstellensatz_parametrization (fun k => f k u) x j i
    have h4 : fderiv ℂ (f j) u t i = fderiv ℂ (fun u => f j u i) u t := by
      have := fderiv_pi hf
      exact congrFun (congrArg (fun L : E →L[ℂ] ι j → ℂ => L t) this) i
    rw [h2, h3, fderiv_fun_mul (hf i) hgd] at h1
    simp only [add_apply, smul_apply, smul_eq_mul] at h1
    rw [h4, Pi.smul_apply, smul_eq_mul]
    change _ = c * (_ * g u) at h1
    field_simp
    linear_combination h1

theorem multi_function_nonvanishing_structure.spec_map_zero_factorization (h : multi_function_nonvanishing_structure U f) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) ℂ),
    ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (multivariate_poly_vanishing_on_parametrized_set (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  classical
  obtain ⟨S, hS⟩ := finite_annihilator_for_field_embedding (RingHom.id ℂ)
    (fun (a : E × (J → ℂ)) (x : Σ j, ι j) => a.2 x.1 * f x.1 a.1 x.2) {a | a.1 ∈ U}
  refine ⟨S, fun P hP => ⟨fun hM => ?_, ?_⟩⟩
  · choose x hx using fun j => Function.ne_iff.1 (hP j)
    have frame_derivative_formula : (fun y : ∀ j, ι j => ∏ j, P j (y j)) ≠ 0 := fun h0 =>
      Finset.prod_ne_zero_iff.2 (fun j _ => hx j) (congrFun h0 x)
    have key : ∀ (z : (Σ j, ι j) → ℂ) (Q : MvPolynomial (∀ j, ι j) ℂ),
        eval₂ (RingHom.id ℂ) z (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q) =
          eval (fun y => ∏ j, z ⟨j, y j⟩) Q := fun z Q => by
      have := eval₂Hom_bind₁ (RingHom.id ℂ) z (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q
      simp only [map_prod, eval₂Hom_X'] at this
      exact this
    obtain ⟨u, hu, c, hc⟩ := (product_map_open_set h).span_membership_from_annihilator frame_derivative_formula fun Q hQ => by
      have := (hS _).1 (hM fun _ => 1) (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q)
        fun a ha => by
          rw [key, ← hQ a.1 ha (∏ j, a.2 j)]
          congr 2
          funext y
          simp [Finset.prod_mul_distrib]
      rw [key] at this
      simpa using this
    refine ⟨u, hu, fun j => ⟨c * (∏ k ∈ Finset.univ.erase j, f k u (x k)) /
      ∏ k ∈ Finset.univ.erase j, P k (x k), funext fun i => ?_⟩⟩
    have h0 : ∏ k ∈ Finset.univ.erase j, P k (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have h1 := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [product_update_factorization_nullstellensatz_parametrization P, product_update_factorization_nullstellensatz_parametrization fun k => f k u] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h1
  · rintro ⟨u, hu, hc⟩ c'
    choose c hc using hc
    refine (hS _).2 fun m hm => ?_
    have := hm (u, fun j => c' j * c j) hu
    simpa [hc, mul_assoc] using this

theorem multi_function_nonvanishing_structure.compact_finite_polynomial_characterization {K : Type} [Fintype K] {κ : K → Type} [∀ k,
    Fintype (κ k)]
    {g : ∀ k, E → κ k → ℂ} (h : multi_function_nonvanishing_structure U g) (and_of_pred : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (ne : ∀ u ∈ U, ∀ j, f j u ≠ 0) (q_bounded_closed_is_compact : ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ u ∈ U, ∃ x ∈ C,
      (∀ j, ∃ c : ℂ, f j u = c • f j x) ∧ ∀ k, ∃ c : ℂ, g k u = c • g k x) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) ℂ), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (multivariate_poly_vanishing_on_parametrized_set (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  let _ : ∀ x : J ⊕ K, Fintype (Sum.elim ι κ x) := fun x =>
    Sum.rec (motive := fun x => Fintype (Sum.elim ι κ x)) (fun j => inferInstanceAs (Fintype (ι j)))
      (fun k => inferInstanceAs (Fintype (κ k))) x
  have H : multi_function_nonvanishing_structure U (Sum.rec (motive := fun x => E → Sum.elim ι κ x → ℂ) f g) :=
    { isOpen := h.isOpen
      conn := h.conn
      and_of_pred := fun x => by
        cases x with
        | inl j => exact and_of_pred j
        | inr k => exact h.and_of_pred k
      ne := fun u hu x => by
        cases x with
        | inl j => exact ne u hu j
        | inr k => exact h.ne u hu k
      q_bounded_closed_is_compact := by
        obtain ⟨C, hC, hU, hc⟩ := q_bounded_closed_is_compact
        refine ⟨C, hC, hU, fun u hu => ?_⟩
        obtain ⟨y, hy, h1, h2⟩ := hc u hu
        refine ⟨y, hy, fun x => ?_⟩
        cases x with
        | inl j => exact h1 j
        | inr k => exact h2 k
      derivative_injectivity := fun u hu t ht => h.derivative_injectivity u hu t fun k => ht (.inr k) }
  obtain ⟨S, hS⟩ := H.spec_map_zero_factorization
  obtain ⟨S', hS'⟩ := multivariate_poly_vanishing_on_parametrized_set.exists_elimination_set S
  refine ⟨S', fun P hP => ?_⟩
  rw [hS' ℂ (RingHom.id ℂ) P]
  constructor
  · rintro ⟨Q, hQ, hM⟩
    obtain ⟨u, hu, hc⟩ := (hS _ fun x => by
      cases x with
      | inl j => exact hP j
      | inr k => exact hQ k).1 hM
    exact ⟨u, hu, fun j => hc (.inl j)⟩
  · rintro ⟨u, hu, hc⟩
    refine ⟨fun k => g k u, h.ne u hu, (hS _ fun x => ?_).2 ⟨u, hu, fun x => ?_⟩⟩
    · cases x with
      | inl j => exact hP j
      | inr k => exact h.ne u hu k
    · cases x with
      | inl j => exact hc j
      | inr k => exact ⟨1, (one_smul ℂ (g k u)).symm⟩

theorem multivariate_poly_vanishing_on_parametrized_set.lift_polynomial_set_integral_closure (and_of_pred : ∀ j,
    AnalyticOnNhd ℂ (f j) U) (ne : ∀ u ∈ U, ∀ j, f j u ≠ 0)
    {S : Finset (MvPolynomial (Σ j, ι j) ℂ)} (h : ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (multivariate_poly_vanishing_on_parametrized_set (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u))
    (e : alg_closure_Q →+* ℂ) {T : Set E} (hT : T ⊆ U)
    (hd : ∀ g : E → ℂ, AnalyticOnNhd ℂ g U → (∀ u ∈ T, g u = 0) → ∀ u ∈ U, g u = 0)
    (ha : ∀ u ∈ T, ∀ j, ∃ (c : ℂ) (w : ι j → alg_closure_Q), f j u = c • fun i => e (w i)) :
    ∃ S' : Finset (MvPolynomial (Σ j, ι j) integral_closure_Z_in_algebraic_closure_Q), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (multivariate_poly_vanishing_on_parametrized_set (e.comp (algebraMap integral_closure_Z_in_algebraic_closure_Q alg_closure_Q)) S' P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ,
        P j = c • f j u) := by
  classical
  obtain ⟨S₀, hS⟩ := finite_annihilator_for_field_embedding e
    (fun (a : E × (J → ℂ)) (x : Σ j, ι j) => a.2 x.1 * f x.1 a.1 x.2) {a | a.1 ∈ U}
  choose N r hN hr using fun m : MvPolynomial (Σ j, ι j) alg_closure_Q => clear_denominators_integral_closure_nullstellensatz_parametrization m
  have morphism_evaluation_at_points : ∀ P : ∀ j, ι j → ℂ, multivariate_poly_vanishing_on_parametrized_set (e.comp (algebraMap integral_closure_Z_in_algebraic_closure_Q alg_closure_Q))
    (S₀.image r) P ↔ multivariate_poly_vanishing_on_parametrized_set e S₀ P := by
    intro P
    refine forall_congr' fun c => ?_
    rw [Finset.forall_mem_image]
    refine forall₂_congr fun m _ => ?_
    rw [← eval₂_map, hr, eval₂_mul, eval₂_C, map_intCast]
    simp [hN m]
  refine ⟨S₀.image r, fun P hP => ?_⟩
  rw [morphism_evaluation_at_points]
  constructor
  · intro hM
    refine (h P hP).1 fun c m hm => ?_
    obtain ⟨R, hR, hR'⟩ := finite_witness_for_polynomial_vanishing e m
    refine hR _ fun p hp => (hS _).1 (hM c) p fun a ha' => ?_
    refine hd _ (analytic_polynomial_composition e (g := fun (x : Σ j, ι j) u => a.2 x.1 * f x.1 u x.2)
      (fun x => analyticOnNhd_const.mul (component_analyticity (and_of_pred x.1) x.2)) p) (fun u hu =>
        ?_) a.1 ha'
    choose b w hw using ha u hu
    have hb : ∀ j, b j ≠ 0 := fun j h0 => ne u (hT hu) j (by rw [hw, h0, zero_smul])
    have h1 : multivariate_poly_vanishing_on_parametrized_set (RingHom.id ℂ) S fun j => f j u :=
      (h _ (ne u (hT hu))).2 ⟨u, hT hu, fun j => ⟨1, (one_smul _ _).symm⟩⟩
    have h2 : multivariate_poly_vanishing_on_parametrized_set (RingHom.id alg_closure_Q) R w := fun d q hq => by
      refine hR' (fun x => d x.1 * w x.1 x.2) ?_ q hq
      have := h1 (fun j => e (d j) / b j) m hm
      rw [← this]
      change eval₂ (RingHom.id ℂ) _ m = _
      congr 1
      funext x
      have := hb x.1
      simp only [hw, Pi.smul_apply, smul_eq_mul, map_mul]
      field_simp
    have h3 := (multivariate_poly_vanishing_on_parametrized_set.map e).2 h2 (fun j => a.2 j * b j) p hp
    simpa [hw, mul_assoc] using h3
  · rintro ⟨u, hu, hc⟩ c'
    choose c hc using hc
    refine (hS _).2 fun m hm => ?_
    have := hm (u, fun j => c' j * c j) hu
    simpa [hc, mul_assoc] using this

end multivariate_polynomial_homogeneous.bi_arithmetically_definable

end
