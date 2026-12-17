import Proofs.manifold_chart_structure
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace matrix_bound_from_data
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : clifford_module_structure n V} {Z₀ Z : compact_riemannian_manifold_data n}

theorem chart_inverse_left_inv (Φ : Z₀.M ≃ₜ Z.M) (c : refined_local_solution_data n Z.M) : lift_2 Φ.symm (lift_2 Φ c) = c :=
  OpenPartialHomeomorph.ext _ _ (fun x => congrArg c (Φ.apply_symm_apply x)) (fun y => Φ.apply_symm_apply (c.symm y))
    (Set.ext fun x => ⟨fun h => Φ.apply_symm_apply x ▸ h.2.2, fun h => ⟨trivial, trivial, by
      show Φ (Φ.symm x) ∈ c.source
      rwa [Φ.apply_symm_apply]⟩⟩)

theorem conditional_mid (Φ : Z₀.M ≃ₜ Z.M) {c : refined_local_solution_data n Z.M} {x : Z₀.M} (h : Φ x ∈ c.source) : x ∈ (lift_2 Φ c).source := ⟨trivial, h⟩
theorem special_degree (Φ : Z₀.M ≃ₜ Z.M) {c : refined_local_solution_data n Z.M} {y : E n} (h : y ∈ c.target) : y ∈ (lift_2 Φ c).target := ⟨h, trivial⟩

theorem section_extensionality_on_source (C : extended_hypotheses_spectral_sl2_analytic_3) (K : cone_data_transcendence_cone_existence G Z) {s s' : K.S}
    (h : ∀ x, ∃ c, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) : s = s' :=
  K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    rw [(((C.D2 n V G Z).1 (K.ι s) x).2 c hc hx).1, (((C.D2 n V G Z).1 (K.ι s') x).2 c hc hx).1, e])

theorem section_extensionality_on_target (C : extended_hypotheses_spectral_sl2_analytic_3) (K₀ : cone_data_transcendence_cone_existence G Z₀) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : all_charts_admissible Φ) {s s' : K₀.S}
    (h : ∀ c, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, G.rep (K₀.ι s) (lift_2 Φ c) y = G.rep (K₀.ι s') (lift_2 Φ c) y) : s = s' :=
  section_extensionality_on_source C K₀ fun x => ⟨_, hΦ (Φ x), conditional_mid Φ (mem_chart_source _ _),
    h _ ((C.D1 n Z).1 _ (Z.c_prime_is_valid (Φ x))).1 _ (mem_chart_target _ _)⟩

theorem left (C : extended_hypotheses_spectral_sl2_analytic_3) {K₀ : cone_data_transcendence_cone_existence G Z₀} {K : cone_data_transcendence_cone_existence G Z} {Φ : Z₀.M ≃ₜ Z.M} (hΦ : all_charts_admissible Φ) {e : K.S →L[ℂ] K₀.S}
    {e' : K₀.S →L[ℂ] K.S} (he : representation_compatibility K₀ K Φ e) (coroot_commutes_with_other_e : representation_compatibility K K₀ Φ.symm e') (u : K.S) : e' (e u) = u :=
  section_extensionality_on_source C K fun z => by
    have hc := ((C.D1 n Z).1 _ (Z.c_prime_is_valid z)).1
    have h := coroot_commutes_with_other_e _ (hΦ z) (e u) _ (special_degree Φ (mem_chart_target (E n) z))
    rw [chart_inverse_left_inv, he _ hc u _ (mem_chart_target (E n) z)] at h
    exact ⟨_, hc, mem_chart_source _ _, h⟩

theorem apply_endo_to_family (C : extended_hypotheses_spectral_sl2_analytic_3) {K : cone_data_transcendence_cone_existence G Z} {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V} (h : K.commutes_with_family X a) {c : refined_local_solution_data n Z.M}
    (hc : smooth_chart_with_positive_determinant c) {y : E n} (hy : y ∈ c.target) (s : K.S) : G.rep (K.ι (X s)) c y = G.bundle_endomorphism_rep a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
  exact (((C.ring_hom_valuation_descend n V G Z).2.1 c hc y hy).1 a).2.1 _

theorem degree_2 (C : extended_hypotheses_spectral_sl2_analytic_3) (K : cone_data_transcendence_cone_existence G Z) {c : refined_local_solution_data n Z.M} (hc : smooth_chart_with_positive_determinant c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by
  have h : K.commutes_with_family K.P.h fun _ => G.h := (C.operator_lift_algebra n V G Z K).1 _
    ((C.ring_hom_valuation_descend n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [apply_endo_to_family C h hc hy, ((C.ring_hom_valuation_descend n V G Z).2.1 c hc y hy).2.2.1]

theorem triple_span_set (C : extended_hypotheses_spectral_sl2_analytic_3) (K : cone_data_transcendence_cone_existence G Z) {c : refined_local_solution_data n Z.M} (hc : smooth_chart_with_positive_determinant c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.d s)) c y = G.vec_val_eq_is_prop (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact (((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hc y hy).2

omit [FiniteDimensional ℂ V] in
theorem respects_aeq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.vec_val_eq_is_prop f y = G.vec_val_eq_is_prop f' y := by
  have e : fderiv ℝ f y = fderiv ℝ f' y := h.fderiv_eq
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, primrec_list_int_get, power_basis_from_adjoin, e]
end matrix_bound_from_data

open matrix_bound_from_data in
theorem cocycle_condition_under_homeomorphism : extended_hypotheses_spectral_sl2_analytic_3 → quadratic_form_preservation_under_homeomorphism → representation_cocycle_condition_under_homeomorphism := by
  intro C perm_cond_apply n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he coroot_commutes_with_other_e
  obtain ⟨diagonalize_cover_result, hb⟩ := (C.poly_q n Z₀ Z Φ).1 hΦ
  have root_of_mapped_polynomial : ∀ u, e (e' u) = u := left C diagonalize_cover_result coroot_commutes_with_other_e he
  refine ⟨⟨rfl, left C hΦ he coroot_commutes_with_other_e, root_of_mapped_polynomial, fun u => ?_, fun u => ?_, fun u v => ?_⟩, fun X a hX c c₀ hc hc₀ x hx hx' s => ?_⟩
  · refine section_extensionality_on_target C K₀ hΦ fun c hc y hy => (he c hc _ y hy).trans ((triple_span_set C K hc hy u).trans
      (Eq.trans ?_ (triple_span_set C K₀ (hb c hc) (special_degree Φ hy) (e u)).symm))
    exact respects_aeq (eventually_of_mem (c.open_target.mem_nhds hy) fun z hz => (he c hc u z hz).symm)
  · refine section_extensionality_on_target C K₀ hΦ fun c hc y hy => ?_
    rw [he c hc _ y hy, degree_2 C K hc hy, degree_2 C K₀ (hb c hc) (special_degree Φ hy), he c hc u y hy]
  · obtain ⟨e₁, h1, h2⟩ := perm_cond_apply n V G Z K Z₀ K₀ Φ hΦ
    have h3 : ∀ u, e u = e₁ u := fun u => section_extensionality_on_target C K₀ hΦ fun c hc y hy => (he c hc u y hy).trans (h1 c hc u y hy).symm
    rw [h3, h3, h2]
  · have hy := c.map_source hx'
    have h1 : G.rep (K₀.ι (e (X (e' s)))) c₀ (c₀ x) =
        G.Γ (sqrt_eight_lambda_eta c₀ (lift_2 Φ c) (c₀ x)) (G.rep (K₀.ι (e (X (e' s)))) (lift_2 Φ c) (c (Φ x))) :=
      (((C.D2 n V G Z₀).1 _ x).2 c₀ hc₀ hx).2 _ (hb c hc) (conditional_mid Φ hx')
    have h2 : G.rep (K₀.ι s) (lift_2 Φ c) (c (Φ x)) = G.Γ (sqrt_eight_lambda_eta (lift_2 Φ c) c₀ (c (Φ x))) (G.rep (K₀.ι s) c₀ (c₀ x)) :=
      (((C.D2 n V G Z₀).1 _ x).2 _ (hb c hc) (conditional_mid Φ hx')).2 c₀ hc₀ hx
    rw [he c hc _ _ hy, apply_endo_to_family C hX hc hy, ← he c hc (e' s) _ hy, root_of_mapped_polynomial, h2] at h1
    exact h1

end ideal_saturation_main_theorems.spectral_sl2_analytic
