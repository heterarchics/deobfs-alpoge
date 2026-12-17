import Proofs.chart_compatibility_connection
import Proofs.smooth_lift_fderiv
import Proofs.cont_diff_composition

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Matrix
open scoped ContDiff
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem theorem_implication_chain_spectral_sl2_analytic_2 : full_hypotheses → g_property → transfer_property_spectral_sl2_analytic → arithmetic_property := by
  intro C op gamma_bound_to_self_bound n V _ _ _ G Z K X ψ F io r b fr l
  obtain ⟨it, li, -, gamma_bound_to_self_bound⟩ := gamma_bound_to_self_bound n V G Z X ψ F io
  obtain ⟨-, op⟩ := op n V G
  obtain ⟨-, -, -, -, -, -, -, -, open_ball⟩ := C.operator_lift_algebra n V G Z K
  obtain ⟨-, t2, bound_on_bind_one_pow_height_bound_parameters, -⟩ := C.ring_hom_valuation_descend n V G Z
  obtain ⟨-, C0prime_lower_bound, n0_cubed_le_n, -⟩ := C.ring_hom_valuation_descend n V G X
  obtain ⟨r1, r2, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, eta2_over_eta3_cubed, -, -, auxiliary_lie_divisor_coefficient_bound⟩ := C.G2 n V G
  obtain ⟨m1, -, rho_inv_mul_eq_one⟩ := (C.polynomial_structure_invariance K.S K.P ((C.ideal_witness_finite_set_property n V G Z).2 K).1 r b fr).2.2.2.2.2.2.2.2.2.1 K.P.d_minus (by simp)
  have sum_is_type_fn : ∀ {Y : compact_riemannian_manifold_data n} {c : refined_local_solution_data n Y.M}, complex_differentiable_chart c → smooth_chart_with_positive_determinant c := fun {Y _} h => ((C.D1 n Y).1 _ h).1
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (sum_is_type_fn hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (sum_is_type_fn hc) hx).1.symm))
  have valuation_scalar_bound_2 : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : E n → B) y, eventually_differentiable f y → ContDiffAt ℂ ∞ f y := fun B _ _ _ f y h => by
    obtain ⟨O, p, o, m⟩ := eventually_nhds_iff.1 h
    exact (C.e_two_arg_function _ B f O o fun z u => (p z u).differentiableWithinAt).contDiffAt (o.mem_nhds m)
  have binomial_gap_polynomial : ∀ {c c' z}, Pair ψ c c' z → implies_loc ψ c c' (c z) = c' (ψ z) := fun {c c' _} h => congrArg (fun x => c' (ψ x)) (c.left_inv h.2.2.1)
  have ev : ∀ {c c' z}, Pair ψ c c' z → ∀ᶠ y in 𝓝 (c z), implies_loc ψ c c' y ∈ c'.target ∧ ∀ (a : Z.M → V →L[ℂ] V) (A : X.M → V →L[ℂ] V), a (c.symm y) = A (ψ (c.symm y)) →
      G.rep (G.over ψ F a) c y = ((to_matrix (toP c' (implies_loc ψ c c' y))).det * F (c.symm y)) • G.Γ (fderiv ℝ (implies_loc ψ c c') y) (G.bundle_endomorphism_rep A c' (implies_loc ψ c c' y) G.top) := fun {c c' z} h => by
    filter_upwards [c.open_target.mem_nhds (c.map_source h.2.2.1), ((io.1.tendsto z).comp (c.tendsto_symm h.2.2.1)).eventually (c'.open_source.mem_nhds h.2.2.2)] with y p q
    have q : ψ (c.symm y) ∈ c'.source := q
    refine ⟨c'.map_source q, fun a A e => ?_⟩
    have := (gamma_bound_to_self_bound c c' (c.symm y) ⟨h.1, h.2.1, c.map_target p, q⟩).2.2.1 a
    rw [c.right_inv p, e.trans (congrArg A (c'.left_inv q).symm)] at this
    exact this
  have pt : ∀ {c c' z}, Pair ψ c c' z → ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, connection_exists_locally ν) → ContDiffAt ℝ ∞ (fun y => G.bundle_endomorphism_rep (G.prod_connection_maps k) c' y G.top) (implies_loc ψ c c' (c z)) ∧
      G.b_evaluation (fun y => G.bundle_endomorphism_rep (G.prod_connection_maps k) c' y G.top) (implies_loc ψ c c' (c z)) = 0 := fun {c c' z} h k p => by
    rw [binomial_gap_polynomial h]
    exact ((gamma_bound_to_self_bound c c' z h).2.2.2 k p).self_of_nhds
  have multi_index_sub_add_single : ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, connection_exists_locally ν) → ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.prod_connection_maps k (ψ z)) ∧ K.P.d_minus s = 0 := fun k p => by
    obtain ⟨s, e⟩ := (K.range _).2 (r2 (G.over ψ F fun z => G.prod_connection_maps k (ψ z)) fun z => by
      obtain ⟨c, c', h, h1, h2⟩ := io.2 z
      exact ⟨c, sum_is_type_fn h.1, h.2.2.1, (pade_approximation_main.sum_is_type_fn eta2_over_eta3_cubed ((valuation_scalar_bound_2 _ _ _ h1).restrict_scalars ℝ) ((valuation_scalar_bound_2 _ _ _ h2).restrict_scalars ℝ) (pt h k p).1).congr_of_eventuallyEq
        ((ev h).mono fun y q => q.2 _ (G.prod_connection_maps k) rfl)⟩)
    refine ⟨s, e, ext _ _ fun z => ?_⟩
    obtain ⟨c, c', h, h1, h2⟩ := io.2 z
    refine ⟨c, h.1, h.2.2.1, ?_⟩
    rw [(open_ball c s h.1 _ (c.map_source h.2.2.1)).1, e, map_zero]
    exact ((threshold_at_least_one_diophantine_approximation.well_defined_ae G ((ev h).mono fun y q => q.2 _ (G.prod_connection_maps k) rfl)).trans (op _ 0 0 0 _ _ _ h1 h2 (pt h k p).1 (pt h k p).2).1).trans (map_zero _).symm
  induction l with
  | nil =>
    refine fun _ => ⟨_, (C.complex_real_smoothness_bridge n V G Z K _ it).1.trans (funext fun z => ?_), (C.complex_real_smoothness_bridge n V G Z K _ it).2.2.1, (one_mulVec _).symm⟩
    show _ = F z • G.Γ (ring_hom_prod_det_eq ψ z) G.top
    rw [(auxiliary_lie_divisor_coefficient_bound _ (li z)).1, smul_smul]
  | cons q l ih =>
    intro h
    obtain ⟨μ, ν⟩ := q
    obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨s', main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain⟩ := multi_index_sub_add_single (((μ, ν) :: l).map Prod.snd) (List.forall_mem_map.2 fun q m => (h q m).1)
    have p : ∀ ν ∈ l.map Prod.snd, connection_exists_locally ν := List.forall_mem_map.2 fun q m => (h q (List.mem_cons_of_mem _ m)).1
    obtain ⟨-, w, hw⟩ : simultaneous_vanishing_simultaneous_vanishing_lift ψ μ ν := h (μ, ν) List.mem_cons_self
    obtain ⟨a1, -, a2, -⟩ := C.K1 n V G Z K μ fun z => by
      obtain ⟨c, -, W, -, u, -⟩ := hw z
      exact ⟨c, W, u⟩
    have key : ∀ z, ∃ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ∧ z ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep (G.over ψ F fun x => G.term_inv (w x) * G.prod_connection_maps (l.map Prod.snd) (ψ x)) c) (c z) ∧
        G.b_evaluation (G.rep (G.over ψ F fun x => G.term_inv (w x) * G.prod_connection_maps (l.map Prod.snd) (ψ x)) c) (c z) = G.rep (K.ι (K.a_component μ s)) c (c z) - G.rep (K.ι s') c (c z) := fun z => by
      obtain ⟨c, c', W, W', u, u', v⟩ := hw z
      have o : Pair ψ c c' z := ⟨u.1, u'.1, u.2.1, u'.2.1⟩
      have d := u'.2.2.self_of_nhds
      rw [← binomial_gap_polynomial o] at d
      obtain ⟨nat_index_eq, pair_two_eq_add⟩ := (op _ W (fun y => continuous_linear_map c' (implies_loc ψ c c' y) (w (c.symm y))) W' _ _ _ (gamma_bound_to_self_bound c c' z o).1 (gamma_bound_to_self_bound c c' z o).2.1 (pt o _ p).1 (pt o _ p).2).2 u.2.2.self_of_nhds.1 d.1 v
      have e : G.rep (G.over ψ F fun x => G.term_inv (w x) * G.prod_connection_maps (l.map Prod.snd) (ψ x)) c =ᶠ[𝓝 (c z)] fun y => ((to_matrix (toP c' (implies_loc ψ c c' y))).det * F (c.symm y)) •
          G.Γ (fderiv ℝ (implies_loc ψ c c') y) (G.term_inv (continuous_linear_map c' (implies_loc ψ c c' y) (w (c.symm y))) (G.bundle_endomorphism_rep (G.prod_connection_maps (l.map Prod.snd)) c' (implies_loc ψ c c' y) G.top)) := (ev o).mono fun y q => by
        rw [q.2 _ ((fun _ => G.term_inv (w (c.symm y))) * G.prod_connection_maps (l.map Prod.snd)) rfl, ((C0prime_lower_bound c' (sum_is_type_fn u'.1) _ q.1).1 _).2.2, (n0_cubed_le_n c' u'.1 _ q.1).2.2.2.2.2.2.2.1 fun _ => w (c.symm y)]
        rfl
      obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := (ev o).self_of_nhds
      have m := c.map_source u.2.1
      refine ⟨c, u.1, u.2.1, nat_index_eq.congr_of_eventuallyEq e, (threshold_at_least_one_diophantine_approximation.well_defined_ae G e).trans (pair_two_eq_add.trans ?_)⟩
      rw [show K.ι (K.a_component μ s) = fun x => G.a_component (μ x) (K.ι s x) from funext (a1 s), ((t2 c (sum_is_type_fn u.1) _ m).1 fun x => G.a_component (μ x)).2.1, ((bound_on_bind_one_pow_height_bound_parameters c u.1 _ m).2.2.2.2.2.2.1 μ).1,
        (threshold_at_least_one_diophantine_approximation.well_defined_smooth_coefficients_and_intertwining G u.2.2.self_of_nhds.2).1, s1, main_theorem_chain_3_main_implication_chains, existence_of_t_and_pi _ (G.prod_connection_maps (l.map Prod.snd)) rfl, existence_of_t_and_pi _ ((fun x => G.a_component (ν x)) * G.prod_connection_maps (l.map Prod.snd)) rfl,
        ((C0prime_lower_bound c' (sum_is_type_fn u'.1) _ field_extension_valuation_closure).1 _).2.2, ((n0_cubed_le_n c' u'.1 _ field_extension_valuation_closure).2.2.2.2.2.2.1 ν).1, (threshold_at_least_one_diophantine_approximation.well_defined_smooth_coefficients_and_intertwining G d.2).1]
      rfl
    obtain ⟨t, t1⟩ := (K.range _).2 (r2 _ fun z => (key z).imp fun c u => ⟨sum_is_type_fn u.1, u.2.1, u.2.2.1⟩)
    have e : K.P.d_minus t = K.a_component μ s - s' := ext _ _ fun z => (key z).imp fun c u => ⟨u.1, u.2.1, by
      rw [(open_ball c t u.1 _ (c.map_source u.2.1)).1, t1, u.2.2.2, map_sub]
      exact (map_sub _ _ _).symm⟩
    refine ⟨s', main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ← main_theorem_chain_2_main_implication_chains, ← rho_inv_mul_eq_one _ s a2 s2]
    refine funext fun i => ?_
    have := congrFun (m1 t) i
    rw [e, Completion.coe_sub, co, inner_sub_right] at this
    exact (sub_eq_zero.1 this).symm

end ideal_saturation_main_theorems.spectral_sl2_analytic
