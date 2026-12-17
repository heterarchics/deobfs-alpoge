import Proofs.manifold_chart_structure
import Proofs.complex_derivative_smoothness
set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

namespace zero_counting_strip
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def row (j : Fin n) : (E n →L[ℝ] E n) →L[ℂ] E n →L[ℝ] ℂ where
  toFun X := eval_composed_with_w_is_zero j ∘L X
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  cont := continuous_const.clm_comp continuous_id

theorem c_prime_is_valid (G : clifford_module_structure n V) {A : B → E n →L[ℝ] E n} {s : B} (h : DifferentiableAt ℂ A s) :
    DifferentiableAt ℂ (fun t => G.Γ (A t) G.top) s := by
  rw [clifford_module_structure.top, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp [G.gamma_det_eq]
  | cons j l ih =>
    have := ((G.e.comp (row j)).differentiableAt.comp s h).clm_apply ih
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [List.map_cons, List.prod_cons]
    exact DFunLike.congr_fun (G.h_gamma_equivariant (A t) (eval_composed_with_w_is_zero j)) _

theorem lift_concat [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] (d2 : rep_bundle_conditions) (h_d8 : isometry_and_asymptotics) {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n}
    (K : cone_data_transcendence_cone_existence G Z) (σ : B → K.S) (s : B) (loc : ∀ x : Z.M, ∃ (D : Set (E n × B)) (c : refined_local_solution_data n Z.M) (R : E n × B → V),
      IsOpen D ∧ smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ (c x, s) ∈ D ∧ ContDiffOn ℝ ∞ R D ∧
        (∀ q ∈ D, DifferentiableAt ℂ (fun t => R (q.1, t)) q.2) ∧ ∀ q ∈ D, G.rep (K.ι (σ q.2)) c q.1 = R q) :
    DifferentiableAt ℂ σ s := by
  choose D c R hD sum_is_type_fn xs scaled_witt_vector_evaluation good_pair_condition_algebraic_independence_heights_3 galois_root_adjoin hilbert_irreducibility_degree3 using loc
  have cd : ∀ x, ∀ q ∈ D x, ContDiffAt ℝ ∞ (R x) q := fun x q h => (good_pair_condition_algebraic_independence_heights_3 x).contDiffAt ((hD x).mem_nhds h)
  have of_target : ∀ x y, (y, s) ∈ D x → ∀ᶠ t in 𝓝 s, (y, t) ∈ D x := fun x y h =>
    ((by fun_prop : Continuous fun t : B => (y, t)).tendsto s).eventually ((hD x).eventually_mem h)
  have valuation_inequality_via_constant_substitution : ∀ x, ∀ᶠ y in 𝓝 (c x x), (y, s) ∈ D x := fun x =>
    ((by fun_prop : Continuous fun y : E n => (y, s)).tendsto _).eventually ((hD x).eventually_mem (scaled_witt_vector_evaluation x))
  have triple_span_set : ∀ x, DifferentiableAt ℂ (fun t => K.ι (σ t) x) s := fun x =>
    ((G.Γ (continuous_linear_map (c x) (c x x))).differentiableAt.comp s (galois_root_adjoin x _ (scaled_witt_vector_evaluation x))).congr_of_eventuallyEq
      ((of_target x _ (scaled_witt_vector_evaluation x)).mono fun t h =>
        (((d2 n V G Z).1 (K.ι (σ t)) x).2 _ (sum_is_type_fn x) (xs x)).1.trans (congrArg _ (hilbert_irreducibility_degree3 x _ h)))
  have uniform_exponent_for_power_equality_in_number_fields : ∀ x v y, (y, s) ∈ D x →
      G.rep (fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v) (c x) y = fderiv ℝ (R x) (y, s) (0, v) := fun x v y h => by
    have h2 : HasFDerivAt (fun t => R x (y, t)) _ s :=
      ((G.Γ (toP (c x) y)).hasFDerivAt.comp s (triple_span_set ((c x).symm y)).hasFDerivAt).congr_of_eventuallyEq
        ((of_target x y h).mono fun t m => (hilbert_irreducibility_degree3 x _ m).symm)
    rw [← index_var (cd x _ h) (galois_root_adjoin x _ h), h2.fderiv]
    rfl
  choose L hL using fun v => (K.range fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v).2 ((d2 n V G Z).2.1 _ fun x =>
    ⟨c x, sum_is_type_fn x, xs x, ((shift_deriv (cd x _ (scaled_witt_vector_evaluation x))).clm_apply contDiffAt_const).congr_of_eventuallyEq ((valuation_inequality_via_constant_substitution x).mono (uniform_exponent_for_power_equality_in_number_fields x v))⟩)
  let L' : B →ₗ[ℂ] K.S :=
    { toFun := L
      map_add' := fun a b => K.inj (by
        rw [map_add, hL, hL, hL]
        exact funext fun x => map_add _ _ _)
      map_smul' := fun a b => K.inj (by
        rw [map_smul, hL, hL]
        exact funext fun x => map_smul _ _ _) }
  have o := ((h_d8 n V G Z K).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) fun _ => norm_nonneg _).2 (fun t => σ t - σ s - L (t - s))
    fun x => ⟨c x, sum_is_type_fn x, xs x, fun ε e => by
      rw [← nhds_prod_eq]
      filter_upwards [monoid_inequality_bound (cd x _ (scaled_witt_vector_evaluation x)) e, (hD x).eventually_mem (scaled_witt_vector_evaluation x),
        (continuous_fst.tendsto (c x x, s)).eventually (valuation_inequality_via_constant_substitution x)] with q a b d
      rw [← hilbert_irreducibility_degree3 x _ b, ← hilbert_irreducibility_degree3 x _ d, ← uniform_exponent_for_power_equality_in_number_fields x _ _ d, ← hL] at a
      simpa only [clifford_module_structure.rep, map_sub, Pi.sub_apply] using a⟩
  exact (HasFDerivAt.of_isLittleO (f' := LinearMap.toContinuousLinearMap L') o.of_norm_right).differentiableAt

end zero_counting_strip

theorem full_hypotheses_implies_differentiability_on_top_section : full_hypotheses → differentiable_on_top_section := by
  intro H n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' equiv_fin_to_finsupp pl Ω sym_implies s hs
  refine (zero_counting_strip.lift_concat H.D2 H.quadratic_form_bounds_and_norm_estimates K₀ _ s fun x => ?_).differentiableWithinAt
  obtain ⟨D, c₀, c, φ, L, xs, scaled_witt_vector_evaluation⟩ := equiv_fin_to_finsupp.loc x s hs
  obtain ⟨F, weighted_summable_submodule, zmod_two, uniform_scaling_bound⟩ := L.top Ω sym_implies
  obtain ⟨A1, A2⟩ := H.kernel_vanishes_on_range_complement n B D φ L.isOpen L.smooth L.holo
  have sum_is_type_fn := ((H.D1 n Z₀).1 c₀ L.h_diff_chart).1
  refine ⟨D, c₀, fun q => F q • G.Γ (fderiv ℝ (fun y => φ (y, q.2)) q.1) G.top, L.isOpen, sum_is_type_fn, xs, scaled_witt_vector_evaluation,
    weighted_summable_submodule.smul ((((ContinuousLinearMap.apply ℂ V G.top).contDiff.restrict_scalars ℝ).comp (H.G2 n V G).2.2.1).comp_contDiffOn A1),
    fun q m => (zmod_two q m).smul (zero_counting_strip.c_prime_is_valid G (A2 q m).1), ?_⟩
  rintro ⟨y, t⟩ m
  obtain ⟨opaque_satisfies_relation_at_tau, h_flat_case_cond⟩ := L.sub m
  obtain ⟨t, rfl⟩ : ∃ t' : O, t'.1 = t := ⟨⟨t, h_flat_case_cond⟩, rfl⟩
  obtain ⟨e1, e2⟩ := L.eq t y m
  have cs := ((H.D1 n (Z t)).1 _ (L.c_prime_is_valid t)).1
  have bs := ((H.poly_q n Z₀ (Z t) (Φ t)).1 (H.eval_subst_valuation n Z₀ B O Z Φ μ 𝓢 equiv_fin_to_finsupp t).1).2 _ cs
  have tg : φ (y, t) ∈ (c t).target := e2 ▸ (c t).map_source e1
  have box_power : lift_2 (Φ t) (c t) (c₀.symm y) = φ (y, t) := e2
  have box_scalar_multiple : sqrt_eight_lambda_eta c₀ (lift_2 (Φ t) (c t)) y = fderiv ℝ (fun y => φ (y, t)) y := EventuallyEq.fderiv_eq
    ((((by fun_prop : Continuous fun y : E n => (y, t.1)).tendsto y).eventually (L.isOpen.eventually_mem m)).mono
      fun y' h => (L.eq t y' h).2)
  have r1 := (((H.D2 n V G Z₀).1 (K₀.ι (e t ((K t).top (Ω t)))) (c₀.symm y)).2 c₀ sum_is_type_fn (c₀.map_target opaque_satisfies_relation_at_tau)).2 _ bs (by
    rw [lift_2, OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, e1⟩)
  rw [c₀.right_inv (show y ∈ c₀.target from opaque_satisfies_relation_at_tau), box_power, box_scalar_multiple, (pl t).1 _ cs _ _ tg, (H.complex_real_smoothness_bridge n V G (Z t) (K t) (Ω t) (equiv_fin_to_finsupp.top Ω sym_implies t t.2)).1,
    ((H.ring_hom_valuation_descend n V G (Z t)).2.2.1 _ (L.c_prime_is_valid t) _ tg).2.2.2.2.2.2.2.2, uniform_scaling_bound t y m, map_smul] at r1
  exact r1

end ideal_saturation_main_theorems.spectral_sl2_analytic
