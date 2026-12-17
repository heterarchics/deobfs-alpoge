import Proofs.local_analytic_factorization
import Proofs.chart_ideal_variety

open MvPolynomial MeasureTheory Filter Topology Matrix

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open height_spectrum_bounds

theorem extended_hypothesis_implies_function_equality : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.sup_2 J D.ϑ D.ν := fun o σ J J' _ _ D ok p U G G' P embed_real_vector y hy s hs => by
  obtain ⟨pj, -, prod_type_decidable⟩ := ok (G' y) (o.zeta_theta_valuation_subring _ _ _ _ _ _ J' U G' embed_real_vector.top y hy)
  have pa := embed_real_vector.patch y hy
  obtain ⟨prod_type_decidable, mp, pf⟩ := prod_type_decidable (G y) (P y) pa
  obtain ⟨e, γ, -, cn⟩ := embed_real_vector.base.canonical
  rw [(o.primitive_element σ J J' D ok p U G G' P embed_real_vector y hy).2]
  refine int o.germ_at_zero (D.K (G' y)).atom_2 (g := fun x => (∑ i, D.γ (G' y) (P y) i x).det.re) (Real.sqrt_nonneg _) (by positivity) (fun _ => sq_nonneg _) ?_ fun x => ?_
  · have := (o.pullback_linearity _ _ (fun x => ∑ i, D.γ (G' y) (P y) i x) fun x => ⟨_, (D.Z (G' y)).c_prime_is_valid x, mem_chart_source _ x,
      matrix_content o.tofull_hypothesis_bundle_spectral_sl2_analytic.tobase_hypotheses_spectral_sl2_analytic_2.toconclusion_hypotheses.tofull_hypotheses.toextended_hypotheses_spectral_sl2_analytic_3.tobase_hypotheses_spectral_sl2_analytic_3 fun i =>
        let ⟨q, hq⟩ := ((pf i).1 x).2 _ ((D.Z (G' y)).c_prime_is_valid x) (mem_chart_source _ x); ⟨_, ((pf i).2 _ q x hq).2⟩⟩).comp (Continuous.prodMk_right 0)
    simpa [Function.comp_def] using this
  have hc := (D.Z (G' y)).c_prime_is_valid x
  obtain ⟨r1, r2⟩ := pair_chartAt o.D1 _ x
  obtain ⟨q, project_to_tail⟩ := (pj.c_prime_is_valid _).1 hc x (mem_chart_source _ x)
  generalize chartAt (E (σ.r * σ.n)) x = c at hc r1 r2 project_to_tail
  have on : ∀ᶠ z in 𝓝 (c x), is_pull_family (gen (G' y)) (RingHom.id ℂ) (q z) := project_to_tail.2.mono fun z hz => (o.trace_product_vanishing_contraction _ _ (G' y) _).1.2 hz.2.1
  have and_of_pred := project_to_tail.2.self_of_nhds.1.1
  obtain ⟨β, hβ⟩ := (pa.matrix_factorization_consequence ℂ _ _ on.self_of_nhds).1
  obtain ⟨a1, a2⟩ := (o.bounded_height_and_index σ J J' (G y) (G' y) (P y) _ _ pa pj).2.2 q (c x) β and_of_pred hβ
  have ev : ∀ i, ∀ᶠ z in 𝓝 (c x), is_pull_family (gen (G y)) (RingHom.id ℂ) ((P y).scaled_y0 (RingHom.id ℂ) β (q z) i) ∧ (P y).scaled_y0 (RingHom.id ℂ) β (q z) i (σ.l β i) = 1 := fun i => by
    obtain ⟨A, b, -⟩ := shift_deriv and_of_pred.differentiableAt ((P y).h β)
    filter_upwards [on, b.continuousAt.eventually_ne hβ] with z a b
    refine ⟨((pa.matrix_factorization_consequence ℂ _ _ a).2 β b).1 i, ?_⟩
    rw [algebraic_patch_data.scaled_y0, ((pa.hom β).2.2 i).1]
    exact div_self b
  choose T T1 iterated_tower_bounds using fun i => ideal_variety_spans_dim_n_plus_one (cn y hy) (ev i).self_of_nhds.1
  have eg : ∀ i, D.γ (G' y) (P y) i x = to_finsupp_monomial_lemmas (fun z => (P y).scaled_y0 (RingHom.id ℂ) β (q z) i) (c x) := fun i => by
    have := ((pf i).2 _ _ _ (((o.flattening_exists σ J J' (G y) (G' y) (P y) _ _ pa pj 1 (by simp)).2 _ mp).2 c q x β i hc project_to_tail hβ)).1.self_of_nhds
    simpa only [r2, one_mulVec] using this
  rw [← r1 (D.Ω (G' y) (P y)), prod_type_decidable.2 c q x β hc project_to_tail hβ, a2, Finset.sum_congr rfl fun i _ => eg i]
  refine o.schur_complement_determinant_factorization _ _ _ (fun i => (P y).scaled_y0 (RingHom.id ℂ) β (q (c x)) i) T (fun i => primrec_encode_pair_iff (fun z => (P y).scaled_y0 (RingHom.id ℂ) β (q z) i) (c x)) (σ.l β) (σ.S β) _ s
    (fun i => ⟨T1 i, (iterated_tower_bounds i _).2 ?_, (ev i).self_of_nhds.2, fun a => (theta_eq_zero_on_span (a1 i).differentiableAt (ev i) a).imp_left (iterated_tower_bounds i _).2⟩)
    fun w hw => hs _ project_to_tail.2.self_of_nhds.2.1 β hβ w fun i => ⟨fun a => (iterated_tower_bounds i _).1 ((hw i).1 a), (hw i).2⟩
  have l := o.trace_product_vanishing_contraction _ _ (G y) ((P y).scaled_y0 (RingHom.id ℂ) β (q (c x)) i)
  have m := l.1.1 (ev i).self_of_nhds.1
  exact (l.2.1 m _).2 (l.2.2.2.2 _ (embed_real_vector.base.form y hy) m).1

end ideal_saturation_main_theorems.spectral_sl2_analytic
