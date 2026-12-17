import Proofs.manifold_chart_structure
import Proofs.integral_open_cover

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace lie_adjoint_and_bilinear_forms
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Z₀ Z : compact_riemannian_manifold_data n}

theorem comap_chain_apply (Φ : Z₀.M ≃ₜ Z.M) (c : refined_local_solution_data n Z.M) (x : Z₀.M) : lift_2 Φ c x = c (Φ x) := rfl

theorem chart_pullback_source {Φ : Z₀.M ≃ₜ Z.M} {c : refined_local_solution_data n Z.M} {x : Z₀.M} : x ∈ (lift_2 Φ c).source ↔ Φ x ∈ c.source := by
  simp [lift_2]

theorem chart_pullback_target (Φ : Z₀.M ≃ₜ Z.M) (c : refined_local_solution_data n Z.M) : (lift_2 Φ c).target = c.target := by
  simp [lift_2]

theorem chart_pullback_transition_invariant (Φ : Z₀.M ≃ₜ Z.M) (c c' : refined_local_solution_data n Z.M) (y : E n) : sqrt_eight_lambda_eta (lift_2 Φ c) (lift_2 Φ c') y = sqrt_eight_lambda_eta c c' y := by
  have e : (lift_2 Φ c') ∘ (lift_2 Φ c).symm = c' ∘ c.symm := by
    funext z
    change c' (Φ (Φ.symm (c.symm z))) = c' (c.symm z)
    rw [Φ.apply_symm_apply]
  unfold sqrt_eight_lambda_eta
  rw [e]

theorem chart_pullback_image_preimage (Φ : Z₀.M ≃ₜ Z.M) (c : refined_local_solution_data n Z.M) (B : Set Z.M) : lift_2 Φ c '' (Φ ⁻¹' B) = c '' B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Φ.symm z, ?_, ?_⟩
    · rw [Set.mem_preimage, Φ.apply_symm_apply]
      exact hz
    · rw [comap_chain_apply, Φ.apply_symm_apply]

def prime_subgroup (G : clifford_module_structure n V) (Φ : Z₀.M ≃ₜ Z.M) (u : Z.M → V) (x : Z₀.M) : V :=
  G.Γ (continuous_linear_map (lift_2 Φ (chartAt (E n) (Φ x))) (lift_2 Φ (chartAt (E n) (Φ x)) x)) (u (Φ x))

theorem exp_linear_map (H : extended_hypotheses_spectral_sl2_analytic_3) (Z : compact_riemannian_manifold_data n) : ∃ (m : ℕ) (c : Fin m → refined_local_solution_data n Z.M) (A : Fin m → Set (E n)),
    (∀ l, smooth_chart_with_positive_determinant (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) ∧ ∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l := by
  obtain ⟨m, c, A, χ, hp⟩ : ∃ (m : ℕ) (c : Fin m → refined_local_solution_data n Z.M) (A : Fin m → Set (E n)) (χ : Fin m → E n → ℝ),
      partition_of_unity_structure Z c A χ := by
    obtain ⟨m, x, A, χ, hp, -⟩ := H.symmetric_maps_and_von_mangoldt_structure.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
      fun x => ⟨Z.c_prime_is_valid x, mem_chart_source _ _, univ_mem⟩
    exact ⟨m, _, A, χ, hp⟩
  refine ⟨m, c, A, fun l => ⟨((H.D1 n Z).1 _ (hp.c_prime_is_valid l)).1, (hp.test l).1, hp.sub l⟩, fun z => ?_⟩
  by_contra hn
  have e : ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) z = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hz : z ∈ (c l).source
    · have h0 : χ l (c l z) = 0 := (hp.test l).2.2 _ fun hA => hn ⟨l, hz, hA⟩
      rw [Set.indicator_of_mem hz, h0]
      norm_num
    · exact Set.indicator_of_notMem hz _
  exact zero_ne_one (e.symm.trans (hp.sum z))

variable [FiniteDimensional ℂ V]

theorem pullback_section_rep_eq (H : extended_hypotheses_spectral_sl2_analytic_3) (G : clifford_module_structure n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : all_charts_admissible Φ) (u : Z.M → V) {c : refined_local_solution_data n Z.M} (hc : smooth_chart_with_positive_determinant c)
    {y : E n} (hy : y ∈ c.target) : G.rep (prime_subgroup G Φ u) (lift_2 Φ c) y = G.rep u c y := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, Φ x ∈ c.source ∧ y = c (Φ x) :=
    ⟨Φ.symm (c.symm y), by rw [Φ.apply_symm_apply]; exact c.map_target hy, by rw [Φ.apply_symm_apply, c.right_inv hy]⟩
  have h1 : smooth_chart_with_positive_determinant (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.c_prime_is_valid (Φ x))).1
  have b := ((H.poly_q n Z₀ Z Φ).1 hΦ).2
  have m1 : x ∈ (lift_2 Φ (chartAt (E n) (Φ x))).source := chart_pullback_source.2 (mem_chart_source _ _)
  have e1 := (((H.D2 n V G Z₀).1 (prime_subgroup G Φ u) x).2 _ (b c hc) (chart_pullback_source.2 hx)).2 _ (hΦ (Φ x)) m1
  have e2 := (((H.D2 n V G Z).1 u (Φ x)).2 c hc hx).2 _ h1 (mem_chart_source _ _)
  have phi_preserves_sum_condition : G.rep (prime_subgroup G Φ u) (lift_2 Φ (chartAt (E n) (Φ x))) (lift_2 Φ (chartAt (E n) (Φ x)) x) = u (Φ x) := by
    have i := ((H.D1 n Z₀).2.2.1 _ (hΦ (Φ x)) _ ((lift_2 Φ (chartAt (E n) (Φ x))).map_source m1)).2.1
    have g := H.G2 n V G
    unfold clifford_module_structure.rep
    rw [(lift_2 Φ (chartAt (E n) (Φ x))).left_inv m1]
    unfold prime_subgroup
    change (G.Γ _ * G.Γ _) (u (Φ x)) = _
    rw [← g.2.1, i, g.1]
    rfl
  rw [phi_preserves_sum_condition, chart_pullback_transition_invariant, comap_chain_apply] at e1
  rw [e1, e2, ((H.D2 n V G Z).1 u (Φ x)).1]

theorem pullback_section_cocycle_preserved (H : extended_hypotheses_spectral_sl2_analytic_3) (G : clifford_module_structure n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : all_charts_admissible Φ) {u : Z.M → V} (hu : locally_smooth_on_charts (G.rep u)) :
    locally_smooth_on_charts (G.rep (prime_subgroup G Φ u)) := by
  refine (H.D2 n V G Z₀).2.1 _ fun x => ⟨lift_2 Φ (chartAt (E n) (Φ x)), hΦ _, chart_pullback_source.2 (mem_chart_source _ _), ?_⟩
  have h1 : smooth_chart_with_positive_determinant (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.c_prime_is_valid (Φ x))).1
  have hy : chartAt (E n) (Φ x) (Φ x) ∈ (chartAt (E n) (Φ x)).target := mem_chart_target _ _
  rw [comap_chain_apply]
  refine (((H.D2 n V G Z).2.2.1 u hu).2 _ h1 _ hy).1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) (Φ x)).open_target.mem_nhds hy] with y hy' using pullback_section_rep_eq H G hΦ u h1 hy'

theorem from_avg (H : extended_hypotheses_spectral_sl2_analytic_3) (G : clifford_module_structure n V) (K₀ : cone_data_transcendence_cone_existence G Z₀) (K : cone_data_transcendence_cone_existence G Z) (Φ : Z₀.M ≃ₜ Z.M) (hΦ : all_charts_admissible Φ) :
    ∃ e, representation_compatibility K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v := by
  have sum_is_type_fn : ∀ s, locally_smooth_on_charts (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have h_c_p : ∀ s, locally_smooth_on_charts (G.rep (K₀.ι s)) := fun s => (K₀.range _).1 ⟨s, rfl⟩
  have b := ((H.poly_q n Z₀ Z Φ).1 hΦ).2
  choose f hf using fun s => (K₀.range _).2 (pullback_section_cocycle_preserved H G hΦ (sum_is_type_fn s))
  have r : ∀ s (c : refined_local_solution_data n Z.M), smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, G.rep (K₀.ι (f s)) (lift_2 Φ c) y = G.rep (K.ι s) c y :=
    fun s c hc y hy => by rw [hf]; exact pullback_section_rep_eq H G hΦ _ hc hy
  have fa : ∀ s t, f (s + t) = f s + f t := fun s t => K₀.inj (by
    rw [map_add K₀.ι, hf, hf, hf, map_add K.ι]
    funext x
    simp only [prime_subgroup, Pi.add_apply, map_add])
  have fs : ∀ (a : ℂ) s, f (a • s) = a • f s := fun a s => K₀.inj (by
    rw [map_smul K₀.ι, hf, hf, map_smul K.ι]
    funext x
    simp only [prime_subgroup, Pi.smul_apply, map_smul])
  obtain ⟨m, c, A, hA, val_compatibility⟩ := exp_linear_map H Z
  obtain ⟨C, hC⟩ := (H.quadratic_form_bounds_and_norm_estimates n V G Z₀ K₀).2.2.2.1 m (fun l => lift_2 Φ (c l)) A
    (fun l => ⟨b _ (hA l).1, (hA l).2.1, (hA l).2.2.trans (chart_pullback_target Φ (c l)).ge⟩)
    fun x => (val_compatibility (Φ x)).imp fun l h => ⟨chart_pullback_source.2 h.1, h.2⟩
  choose D norm_quotient_bound hD using fun l => (H.quadratic_form_bounds_and_norm_estimates n V G Z K).2.2.1 (c l) (A l) (hA l).1 (hA l).2.1 (hA l).2.2
  have mollified_bound : ∀ s, ‖f s‖ ≤ Real.sqrt (|C| * ∑ l, D l) * ‖s‖ := fun s => by
    refine word_map_in_power (norm_nonneg s) (fun l => integral_nonneg fun y => sq_nonneg _) norm_quotient_bound (hC (f s)) fun l => ?_
    refine le_of_eq_of_le (integral_congr_on_open_set (c l).open_target (hA l).2.2 fun y hy => ?_) (hD l s).1
    exact congrArg (fun w => ‖w‖ ^ 2) (r s (c l) (hA l).1 y hy)
  refine ⟨LinearMap.mkContinuous ⟨⟨f, fa⟩, fs⟩ _ mollified_bound, fun c hc s y hy => r s c hc y hy, fun u v => ?_⟩
  change K₀.P.Q (f u) (f v) = K.P.Q u v
  have p₀ := (H.compact_form_uniform_bounds n V G Z₀).1 _ _ (h_c_p (f u)) (h_c_p (f v))
  have p := (H.compact_form_uniform_bounds n V G Z).1 _ _ (sum_is_type_fn u) (sum_is_type_fn v)
  have v₀ := K₀.atom_2.1
  have v₁ := K.atom_2.1
  refine ((H.operator_lift_algebra n V G Z₀ K₀).2.2.2.2.2.2.2.1 _ _).trans (Eq.trans ?_ ((H.operator_lift_algebra n V G Z K).2.2.2.2.2.2.2.1 _ _).symm)
  refine finsupp_from_box K₀.μ K.μ Φ Φ.continuous (fun l => (c l).source) (fun l => (c l).open_source)
    (fun z => (val_compatibility z).imp fun l h => h.1) p₀.1 p.1 fun l B hB power_bound_formula => ?_
  refine (p₀.2 _ K₀.atom_2 (lift_2 Φ (c l)) (b _ (hA l).1) (Φ ⁻¹' B) (fun x hx => chart_pullback_source.2 (hB hx)) (Φ.continuous.measurable power_bound_formula)).trans
    (Eq.trans ?_ (p.2 _ K.atom_2 (c l) (hA l).1 B hB power_bound_formula).symm)
  rw [chart_pullback_image_preimage]
  refine integral_congr_on_open_set (c l).open_target ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (c l).map_source (hB hz)
  · rw [r u _ (hA l).1 y hy, r v _ (hA l).1 y hy]

end lie_adjoint_and_bilinear_forms

theorem main_implication_spectral_sl2_analytic_6 : extended_hypotheses_spectral_sl2_analytic_3 → quadratic_form_preservation_under_homeomorphism := fun H _ _ _ _ _ G _ K _ K₀ Φ hΦ => lie_adjoint_and_bilinear_forms.from_avg H G K₀ K Φ hΦ

end ideal_saturation_main_theorems.spectral_sl2_analytic
