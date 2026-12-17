import Proofs.transcendence_main_hypotheses
import Proofs.analytic_set_sections

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Filter hiding curry
open Topology Polynomial Function
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bezout_coprime_data eval_mod_p)
open matrix_quadratic_form_bounds.number_theoretic_transfer.I (analytic_set_structure few_optimal_unfold)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function proper_analytic_action_data sub_equiv_inductive prove_group_action_analyticity extend_action_on_domain)
variable {g : main_structure_unitary_approximation_setup} {μ d e E : Type} [Fintype μ] [Fintype d] [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {h : MvPolynomial d ℂ} {S : Set (full_point g d e)} {Q : bezout_coprime_data d e} {𝒞 : Set ((d → ℂ) × (e → ℂ))} {a : ℕ}

def morphism_data_spectral_diophantine_framework (Ω : Set (upper_triangle_function g)) (x : upper_triangle_function g → E) (v₀ : upper_triangle_function g) : Prop := ∃ ψ : E → upper_triangle_function g, AnalyticAt ℂ ψ (x v₀) ∧
  (∀ᶠ v in 𝓝 v₀, ψ (x v) = v) ∧ ∀ᶠ y in 𝓝 (x v₀), (∃ v ∈ Ω, x v = y) → ψ y ∈ Ω ∧ x (ψ y) = y

theorem lift (action_preserves_C : group_action_analytic_solution.field_ring_hom_injective_nonsingular_lift) (U : proper_analytic_action_data g μ) (hs : group_action_analytic_solution.good_element_structure_valuation_integral_closure_convergence U) {v₀} (h : v₀ ∈ U.Ω) : morphism_data_spectral_diophantine_framework U.Ω U.x v₀ := by
  let Q : bezout_coprime_data μ (μ ⊕ Empty) := ⟨fun j => X - C (j.elim MvPolynomial.X Empty.elim), 1, one_ne_zero,
    fun j => by rw [leadingCoeff_X_sub_C], fun j => ⟨0, 1, by simp⟩⟩
  have hQ : ∀ v ∈ U.Ω, sub_equiv_inductive U Q (U.x v) (v, Empty.elim) := fun v boolean_component_weight =>
    ⟨by simp [Q], boolean_component_weight, by rintro (j | ⟨⟨⟩⟩); simp [eval_mod_p, Q]⟩
  obtain ⟨σ, s1, -, s2⟩ := action_preserves_C g μ μ Empty U Q _ _ (hQ v₀ h)
  have k : ∀ᶠ v in 𝓝 v₀, (σ (U.x v)).1 = v := by
    filter_upwards [((U.analytic v₀ h).continuousAt.prodMk (continuousAt_id.prodMk
      continuousAt_const)).eventually s2, U.isOpen.mem_nhds h] with v h1 h2
    exact (congrArg Prod.fst (h1 (hQ v h2))).symm
  refine ⟨fun y => (σ y).1, analyticAt_fst.comp s1, k, ?_⟩
  obtain ⟨K, K1, K2, base_case_prop⟩ := U.proper _ (isCompact_closedBall (U.x v₀) 1)
  have := K2.eventually_forall_of_forall_eventually (x₀ := U.x v₀)
    (P := fun y v => U.x v = y → (σ y).1 ∈ U.Ω ∧ U.x (σ y).1 = y) fun v boolean_component_weight => by
      by_cases h0 : U.x v = U.x v₀
      · obtain ⟨γ, hγ, rfl⟩ := hs v (K1 boolean_component_weight) v₀ h h0
        filter_upwards [continuousAt_snd.eventually ((((prove_group_action_analyticity g v).2 γ (U.unit_sum_preservation_hypothesis_r3 γ hγ v
          (K1 boolean_component_weight))).1.continuousAt.eventually k).and (U.isOpen.mem_nhds (K1 boolean_component_weight)))] with z hz e
        obtain ⟨a, b⟩ := U.u_range_countable γ hγ _ hz.2
        rw [← e, ← b, hz.1]
        exact ⟨a, rfl⟩
      · exact ((((U.analytic v (K1 boolean_component_weight)).continuousAt.comp_of_eq (continuousAt_snd (p := (U.x v₀, v)))
          rfl).ne_iff_eventually_ne continuousAt_fst).1 h0).mono fun z h1 h2 => (h1 h2).elim
  filter_upwards [Metric.closedBall_mem_nhds _ one_pos, this] with y one_le_y_x y2
  rintro ⟨v, boolean_component_weight, rfl⟩
  obtain ⟨γ, hγ, h⟩ := base_case_prop v boolean_component_weight one_le_y_x
  exact y2 _ h (U.u_range_countable γ hγ v boolean_component_weight).2

theorem diophantine_union (b : analytic_set_structure Q 𝒞) (c0 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set) {Ω : Set (upper_triangle_function g)} {x : upper_triangle_function g → E} (bounded_of_succ : Ω ⊆ g.X)
    (st : ∀ γ, ∀ v ∈ Ω, extend_action γ v ∈ Ω ∧ x (extend_action γ v) = x v) (hs : ∀ v ∈ Ω, ∀ v' ∈ Ω, x v = x v' → ∃ γ, v' = extend_action γ v)
    (p_lifts_to_ring : ∀ v ∈ Ω, morphism_data_spectral_diophantine_framework Ω x v) (hh : Q.h = h ^ (a + 1)) (xs : (e → ℂ) → E)
    (hx : ∀ p ∈ 𝒞, MvPolynomial.eval p.1 h ≠ 0 → AnalyticAt ℂ xs p.2 ∧ ∃ v ∈ Ω, x v = xs p.2) :
    good_set_conditions h {p : full_point g d e | MvPolynomial.eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ Ω ∧ x p.2.1 = xs p.2.2} ⊤ := by
  have h1 : ∀ {w}, MvPolynomial.eval w h ≠ 0 → MvPolynomial.eval w Q.h ≠ 0 := fun h0 => by
    rw [hh, map_pow]; exact pow_ne_zero _ h0
  refine ⟨fun h0 => Q.ne (by simp [hh, h0]), fun p hp => ⟨hp.1, fun γ _ => bounded_of_succ hp.2.2.1⟩,
    fun γ _ p hp => ⟨hp.1, hp.2.1, (st γ _ hp.2.2.1).imp_right (·.trans hp.2.2.2)⟩,
    fun w₀ h0 => ?_, fun p hp => ?_⟩
  · obtain ⟨F, -, hF⟩ := few_optimal_unfold Q (fun k => Finset.le_sup (f := fun k => (Q.P k).natDegree)
      (Finset.mem_univ k)) w₀
    have fin : {s | (w₀, s) ∈ 𝒞}.Finite := F.finite_toSet.subset fun s h => hF (h1 h0) s (b.root _ h)
    have : ∀ s, (w₀, s) ∈ 𝒞 → ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e, (∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ σ w ∧
        MvPolynomial.eval w h ≠ 0 ∧ (w, (σ w).2) ∈ 𝒞 ∧ (σ w).1 ∈ Ω ∧ x (σ w).1 = xs (σ w).2) ∧
        ∀ᶠ q in 𝓝 (w₀, s), q ∈ 𝒞 → q.2 = (σ q.1).2 := fun s hs => by
      obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := b.local_analytic_section_analytic_combinatorics c0 hs (h1 h0)
      obtain ⟨x1, v, boolean_component_weight, c0_prime_bound⟩ := hx _ hs h0
      obtain ⟨ψ, p1, -, p2⟩ := p_lifts_to_ring v boolean_component_weight
      obtain rfl : s = y w₀ := y2.self_of_nhds hs
      rw [c0_prime_bound] at p1 p2
      refine ⟨fun w => (ψ (xs (y w)), y w), ?_, y2⟩
      filter_upwards [((p1.comp_of_eq (x1.comp_of_eq one_le_y_x rfl) rfl).prod one_le_y_x).eventually_analyticAt,
        (MvPolynomial.continuous_eval h).continuousAt.eventually_ne h0, h_zero_set_cover,
        (x1.comp_of_eq one_le_y_x rfl).continuousAt.eventually p2] with w a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
      exact ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q (hx _ a3 a2).2⟩
    choose! σ s1 s2 using this
    obtain ⟨K, K1, K2⟩ := b.extract_witness_from_existential_bounded_field_degree_framework w₀
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 ((fin.eventually_all.2 s1).and (K2.and
      (K1.eventually_forall_of_forall_eventually (P := fun w t => (w, t) ∈ 𝒞 →
        ∃ s, (w₀, s) ∈ 𝒞 ∧ t = (σ s w).2) fun s _ => by
        by_cases hs : (w₀, s) ∈ 𝒞
        · exact (s2 s hs).mono fun q h1 h2 => ⟨s, hs, h1 h2⟩
        · exact mem_of_superset (b.cl.isOpen_compl.mem_nhds hs) fun q h1 h2 => (h1 h2).elim)))
    refine ⟨r, hr, _, fin.image σ, Set.forall_mem_image.2 fun s hs => ⟨fun w hw => ((H w hw).1 s hs).1,
      fun w hw => ((H w hw).1 s hs).2⟩, fun p hp hw => ?_⟩
    obtain ⟨a1, a2, a3⟩ := H _ hw
    obtain ⟨s, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := a3 _ (a2 _ hp.2.1) hp.2.1
    obtain ⟨-, -, -, iterate_ack_four_le_ack_six, a7⟩ := a1 s a_le_t_minus_invR_times_J_with_Q
    obtain ⟨γ, e⟩ := hs _ iterate_ack_four_le_ack_six _ hp.2.2.1 (by rw [a7, hp.2.2.2, ackermann_bound_by_A])
    exact ⟨γ, trivial, _, ⟨s, a_le_t_minus_invR_times_J_with_Q, rfl⟩, Prod.ext e ackermann_bound_by_A⟩
  · obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := b.inj c0 (p.1, p.2.2) (h1 hp.1)
    obtain ⟨ψ, -, p1, -⟩ := p_lifts_to_ring _ hp.2.2.1
    refine ⟨_, (((by fun_prop : Continuous fun q : full_point g d e => (q.1, q.2.2)).tendsto p).eventually w_of_EE_identity).and
      (((by fun_prop : Continuous fun q : full_point g d e => q.2.1).tendsto p).eventually p1),
      fun q hq q' hq' e => ?_⟩
    have : q.2.2 = q'.2.2 := (Prod.ext_iff.1 (w_of_WEx_identity ⟨hq.2.1, hq.1.2.1⟩ ⟨hq'.2.1, hq'.1.2.1⟩ e)).2
    exact Prod.ext e (Prod.ext (by rw [← hq.2.2, hq.1.2.2.2, this, ← hq'.1.2.2.2, hq'.2.2]) this)

theorem int_valuation (c2 : group_action_analytic_solution.connected_component_subgroup) {Γ} (c : good_set_conditions h S Γ) {p}
    (hp : p ∈ S) : ∃ Γ₁ ≤ Γ, good_set_conditions h (connectedComponentIn S p) Γ₁ ∧ ∀ γ ∈ Γ,
      ∀ q ∈ connectedComponentIn S p, (q.1, fiber_action_on_point γ q.2) ∈ connectedComponentIn S p → γ ∈ Γ₁ := by
  have sub := connectedComponentIn_subset S p
  have p0 := mem_connectedComponentIn hp
  have j := fun γ hγ q hq => (prove_group_action_analyticity g _).2 γ ((c.mem q (sub hq)).2 γ hγ)
  have key : ∀ γ ∈ Γ, ∀ q ∈ connectedComponentIn S p, (q.1, fiber_action_on_point γ q.2) ∈ connectedComponentIn S p →
      ∀ r ∈ connectedComponentIn S p, (r.1, fiber_action_on_point γ r.2) ∈ connectedComponentIn S p :=
    fun γ hγ q hq h r hr => (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image
      (fun r : full_point g d e => (r.1, fiber_action_on_point γ r.2)) fun r hr => (continuousAt_fst.prodMk
        (((j γ hγ r hr).1.continuousAt.comp_of_eq continuousAt_snd.fst rfl).prodMk
          continuousAt_snd.snd)).continuousWithinAt).subset_connectedComponentIn ⟨q, hq, rfl⟩
      (Set.forall_mem_image.2 fun r hr => c.u_range_countable γ hγ r (sub hr)) ⟨r, hr, rfl⟩)
  obtain ⟨Γ₀, h0, c0⟩ := c2 g d e h S Γ c p hp
  refine ⟨
    { carrier := {γ ∈ Γ | (p.1, fiber_action_on_point γ p.2) ∈ connectedComponentIn S p}
      one_mem' := ⟨Γ.one_mem, by rw [fiber_action_on_point, (prove_group_action_analyticity g _).1]; exact p0⟩
      mul_mem' := fun {a b} ha hb => ⟨Γ.mul_mem ha.1 hb.1, by
        rw [fiber_action_on_point, ((j b hb.1 p p0).2.2.2 a).2]; exact key a ha.1 p p0 ha.2 _ hb.2⟩
      inv_mem' := fun {a} ha => ⟨Γ.inv_mem ha.1, key _ (Γ.inv_mem ha.1) _ ha.2 (by
        simp only [fiber_action_on_point]
        rw [← ((j a ha.1 p p0).2.2.2 a⁻¹).2, inv_mul_cancel, (prove_group_action_analyticity g _).1]
        exact p0) p p0⟩ }, fun γ h => h.1, ⟨c.ne, fun q hq => ⟨(c0.mem q hq).1, fun γ hγ =>
      (c.mem q (sub hq)).2 γ hγ.1⟩, fun γ hγ => key γ hγ.1 p p0 hγ.2, fun w hw => ?_, c0.inj⟩,
    fun γ hγ q hq h => ⟨hγ, key γ hγ q hq h p p0⟩⟩
  obtain ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := c0.loc w hw
  exact ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, fun q hq h => (card_le_two_pow_T q hq h).imp fun γ h => ⟨⟨h0 h.1, c0.u_range_countable γ h.1 p p0⟩, h.2⟩⟩

theorem bounded_mul_F {v : upper_triangle_function g} (h : v ∈ g.X) (γ δ : multiplicative_submultiplicative g) : extend_action γ v = extend_action (γ * δ⁻¹) (extend_action δ v) := by
  rw [← (((prove_group_action_analyticity g v).2 δ h).2.2.2 _).2, inv_mul_cancel_right]

variable {H : Type} [Group H] [Fintype H]
theorem covering_by_kernel (φ : multiplicative_submultiplicative g →* H) (c : good_set_conditions h S ⊤) : good_set_conditions h S φ.ker := by
  refine ⟨c.ne, fun p a => ⟨(c.mem p a).1, fun γ _ => (c.mem p a).2 γ trivial⟩, fun γ _ => c.u_range_countable γ trivial,
    fun w a => ?_, c.inj⟩
  obtain ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := c.loc w a
  refine ⟨r, hr, _, Set.finite_univ.image2 (fun k σ w => fiber_action_on_point (invFun φ k) (σ w)) bound_iterated, ?_, fun p a k => ?_⟩
  · rintro _ ⟨k, -, σ, s, rfl⟩
    exact ⟨fun w l => (((prove_group_action_analyticity g _).2 _ ((c.mem _ ((k_leq_R_bound σ s).2 w l)).2 _ trivial)).1.comp_of_eq (analyticAt_fst.comp
      ((k_leq_R_bound σ s).1 w l)) rfl).prod (analyticAt_snd.comp ((k_leq_R_bound σ s).1 w l)), fun w l => c.u_range_countable _ trivial _ ((k_leq_R_bound σ s).2 w l)⟩
  obtain ⟨γ, -, σ, s, e⟩ := card_le_two_pow_T p a k
  exact ⟨γ * (invFun φ (φ γ))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, invFun_eq (f := φ) ⟨γ, rfl⟩, mul_inv_cancel], _,
    ⟨φ γ, trivial, σ, s, rfl⟩, e.trans (Prod.ext (bounded_mul_F ((c.mem _ ((k_leq_R_bound σ s).2 _ k)).2 1 trivial) _ _) rfl)⟩

theorem comp (c2 : group_action_analytic_solution.connected_component_subgroup) (φ : multiplicative_submultiplicative g →* H) (c : good_set_conditions h S ⊤) (hs : ∀ w s v v', (w, v, s) ∈ S → (w, v', s) ∈ S → ∃ γ, v' = extend_action γ v)
    {Y : ℕ} (f : ∀ w, ∃ F : Finset (e → ℂ), F.card ≤ Y ∧ ∀ q, (w, q) ∈ S → q.2 ∈ F) {p} (hp : p ∈ S) :
    ∃ Γ ≤ φ.ker, good_set_conditions h (connectedComponentIn S p) Γ ∧ finite_covering_number (Y * Fintype.card H : ℕ) (connectedComponentIn S p) Γ := by
  classical
  obtain ⟨Γ, g1, g2, eta2_over_eta3_cubed⟩ := int_valuation c2 (covering_by_kernel φ c) hp
  refine ⟨Γ, g1, g2, fun w => ?_⟩
  have sub := connectedComponentIn_subset S p
  generalize connectedComponentIn S p = 𝒟 at sub eta2_over_eta3_cubed
  obtain ⟨F, f1, f2⟩ := f w
  have term_soudpy := fun (q : approximation_structure_probabilistic_independence_bounds g e) (a : (w, q) ∈ 𝒟) => Classical.epsilon_spec (p := fun v => (w, v, q.2) ∈ S) ⟨q.1, sub a⟩
  choose! γ e using fun q a => hs w _ _ _ (term_soudpy q a) (sub a)
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun q => (q.2, φ (γ q))) {q | (w, q) ∈ 𝒟}
    ((F ×ˢ Finset.univ).filter (· ∈ _ '' _)) fun _ a => (Finset.mem_filter.1 a).2
  refine ⟨u, Nat.cast_le.2 ((Finset.card_image_of_injOn double_submodule_via_product).ge.trans (triple_product_of_t_minus_one_is_zero ▸ (Finset.card_filter_le _ _).trans
    ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ f1)))), u1, fun q a => ?_⟩
  obtain ⟨⟨v, s⟩, b, k⟩ := Finset.mem_image.1 (triple_product_of_t_minus_one_is_zero.ge (Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨f2 q (sub a), Finset.mem_univ _⟩, q, a, rfl⟩))
  obtain rfl : s = q.2 := congrArg Prod.fst k
  have : (v, q.2) = fiber_action_on_point (γ (v, q.2) * (γ q)⁻¹) q := Prod.ext ((e _ (u1 b)).trans ((bounded_mul_F ((c.mem _ (term_soudpy q a)).2 1 trivial)
    _ _).trans (congrArg _ (e q a).symm))) rfl
  exact ⟨_, eta2_over_eta3_cubed _ (by rw [MonoidHom.mem_ker, map_mul, map_inv, (Prod.mk.inj k).2, mul_inv_cancel]) _ a (this ▸ u1 b), this ▸ b⟩

theorem analyticAt_curry_bool {κ : Type} [Fintype κ] (j : Bool) (v : Bool × κ → ℂ) : AnalyticAt ℂ (curry · j) v :=
  analyticAt_pi_iff.2 fun k => analyticAt_pi_iff.1 analyticAt_id (j, k)
abbrev e_is_idempotent (g : main_structure_unitary_approximation_setup) : main_structure_unitary_approximation_setup where
  κ := Bool × g.κ
  n := Unit
  Γ := Bool → g.Γ
  X := {v | ∀ j, curry v j ∈ g.X}
  a γ v p := g.a (γ p.1) (curry v p.1) p.2
  ρ := 1
  auxiliary_element_data := 1
  bounded_degree_condition_witness_weighted_valuation := 1
  E := 1
  op := isOpen_iff_mem_nhds.2 fun v h => eventually_all.2 fun j => (analyticAt_curry_bool j v).continuousAt.eventually (g.op.mem_nhds (h j))
  law v h := ⟨funext fun p => congrFun (g.law _ (h p.1)).1 p.2, fun γ => ⟨fun j => ((g.law _ (h j)).2 (γ j)).1,
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (((g.law _ (h p.1)).2 (γ p.1)).2.1.comp_of_eq (analyticAt_curry_bool p.1 v) rfl) p.2,
    fun δ => funext fun p => congrFun (((g.law _ (h p.1)).2 (γ p.1)).2.2 (δ p.1)) p.2⟩⟩
  inv := ⟨mul_one _, mul_one _⟩
theorem product_action_curry (γ : multiplicative_submultiplicative (e_is_idempotent g)) {v : upper_triangle_function (e_is_idempotent g)} (h : v ∈ (e_is_idempotent g).X) (j : Bool) :
    curry (extend_action γ v) j = extend_action (γ j) (curry v j) := by rw [extend_action_on_domain γ h, extend_action_on_domain _ (h j)]; rfl

theorem main_covering_existence_automorphism_valuation_transfer (c0 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set) (action_preserves_C : group_action_analytic_solution.field_ring_hom_injective_nonsingular_lift) (c2 : group_action_analytic_solution.connected_component_subgroup) (b : analytic_set_structure Q 𝒞) (U : proper_analytic_action_data g μ) (t : U.Γ = ⊤) (hs : group_action_analytic_solution.good_element_structure_valuation_integral_closure_convergence U)
    (φ : multiplicative_submultiplicative (e_is_idempotent g) →* H) (hh : Q.h = h ^ (a + 1)) {Y : ℕ} (hY : ∀ k, (Q.P k).natDegree ≤ Y) (xs : (e → ℂ) → Bool → μ → ℂ)
    (hx : ∀ p ∈ 𝒞, MvPolynomial.eval p.1 h ≠ 0 → ∀ j, AnalyticAt ℂ (xs · j) p.2 ∧ ∃ v ∈ U.Ω, U.x v = xs p.2 j)
    {p : full_point (e_is_idempotent g) d e} (p1 : MvPolynomial.eval p.1 h ≠ 0) (p2 : (p.1, p.2.2) ∈ 𝒞)
    (two_pow_le_ack_three : ∀ j, curry p.2.1 j ∈ U.Ω ∧ U.x (curry p.2.1 j) = xs p.2.2 j) : ∃ S, ∃ Γ ≤ φ.ker, p ∈ S ∧ good_set_conditions h S Γ ∧ IsConnected S ∧
      finite_covering_number (Y ^ Fintype.card e * Fintype.card H : ℕ) S Γ ∧
      ∀ q ∈ S, (q.1, q.2.2) ∈ 𝒞 ∧ ∀ j, curry q.2.1 j ∈ U.Ω ∧ U.x (curry q.2.1 j) = xs q.2.2 j := by
  have bounded_of_succ : {v | ∀ j, curry v j ∈ U.Ω} ⊆ (e_is_idempotent g).X := fun v a j => U.unit_sum_preservation_hypothesis_r3 1 (one_mem _) _ (a j)
  have sp : ∀ v ∈ {v | ∀ j, curry v j ∈ U.Ω}, ∀ v' ∈ {v | ∀ j, curry v j ∈ U.Ω}, (fun j => U.x (curry v j)) =
      (fun j => U.x (curry v' j)) → ∃ γ : multiplicative_submultiplicative (e_is_idempotent g), v' = extend_action γ v := fun v a v' a' e => by
    choose γ _ k using fun j => hs _ (a j) _ (a' j) (congrFun e j)
    exact ⟨γ, funext fun p => congrFun ((k p.1).trans (product_action_curry γ (bounded_of_succ a) p.1).symm) p.2⟩
  have c := diophantine_union b c0 (x := fun v j => U.x (curry v j)) bounded_of_succ (fun γ v a =>
    have k := fun j => product_action_curry γ (bounded_of_succ a) j ▸ U.u_range_countable (γ j) (t.ge trivial) _ (a j)
    ⟨fun j => (k j).1, funext fun j => (k j).2⟩) sp (fun v a => by
      choose ψ matrix_right_inverse matrix_left_inverse unit_shift_lemma using fun j => lift action_preserves_C U hs (a j)
      exact ⟨fun y p => ψ p.1 (y p.1) p.2, analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 ((matrix_right_inverse p.1).comp_of_eq
        (f := fun y : Bool → μ → ℂ => y p.1) (x := fun j => U.x (curry v j)) (analyticAt_pi_iff.1 analyticAt_id p.1) rfl) p.2, (eventually_all.2 fun j => (analyticAt_curry_bool j v).continuousAt.eventually
          (matrix_left_inverse j)).mono fun _ k => funext fun p => congrFun (k p.1) p.2, (eventually_all.2 fun j =>
            ((continuous_apply j).tendsto fun j => U.x (curry v j)).eventually (unit_shift_lemma j)).mono fun _ k ⟨_, l, e⟩ =>
              ⟨fun j => (k j ⟨_, l j, congrFun e j⟩).1, funext fun j => (k j ⟨_, l j, congrFun e j⟩).2⟩⟩) hh xs fun p a l => by
    choose k v v1 v2 using hx p a l
    exact ⟨analyticAt_pi_iff.2 k, uncurry v, v1, funext v2⟩
  have p0 := And.intro p1 (And.intro p2 (And.intro (fun j => (two_pow_le_ack_three j).1) (funext fun j => (two_pow_le_ack_three j).2)))
  obtain ⟨Γ, g1, g2, eta2_over_eta3_cubed⟩ := comp c2 φ c (fun w s v v' k k' => sp v k.2.2.1 v' k'.2.2.1 (k.2.2.2.trans k'.2.2.2.symm))
    (fun w => (few_optimal_unfold Q hY w).imp fun F => And.imp_right fun k q l => k (by rw [hh, map_pow]; exact pow_ne_zero _ l.1) _
      (b.root _ l.2.1)) p0
  exact ⟨_, Γ, g1, mem_connectedComponentIn p0, g2, isConnected_connectedComponentIn_iff.2 p0, eta2_over_eta3_cubed, fun q k =>
    let ⟨_, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := connectedComponentIn_subset _ _ k; ⟨matrix_right_inverse, fun j => ⟨matrix_left_inverse j, congrFun unit_shift_lemma j⟩⟩⟩

end almost_complex_lattice_automorphic.H.E
