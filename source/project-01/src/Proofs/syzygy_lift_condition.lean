import Proofs.covering_structure_spectral
import Proofs.analytic_bilinear_derivs

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem extended_hypotheses_implies_syzygy_condition : extended_hypotheses_spectral_sl2_analytic_2 → condition_spectral_sl2_analytic := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y', ε, Γ, π, Ω, K, hθ⟩ k U G F y hy v h0
  have family_restrict_to_inl := o.Box_g6_eval
  have fl := o.zero_not_in_domain_I
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.zeta_theta_valuation_subring n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := o.eigenvalue_condition_pullback n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pr : ∀ t ∈ U, projection_structure_step_filtration_projection d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨b, ι, fr, hθ⟩ := (h y hy).2.2 _ rfl
  obtain ⟨μ, hμ⟩ := (family_restrict_to_inl.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  have embed_real_vector := (h y hy).2.1
  have z : self_matrix_representation b ((K (G y)).a_component (μ ∘ π (G y))) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  have hm : tangent_bundle_smooth_section (Z (G y)) μ := fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((family_restrict_to_inl.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
    obtain ⟨p, hp⟩ := ((pr y hy).c_prime_is_valid c).1 hc x hx
    obtain ⟨Y, hY⟩ := hμ.2.1 c p x hc hp
    have membership_predicate_from_set_family := (pr y hy).metric c p x hc hp
    refine ⟨c, -correction_direction p Y, energy_functional p, fun z => -(inner_product_def (p z) (Y z) / inner_product_def (p z) (p z)), hμ.2.2 c p Y x hY, ?_, ?_⟩
    · filter_upwards [(fl n N p Y _ hp.2.self_of_nhds.1).2.2.1, membership_predicate_from_set_family] with z h1 h2
      rwa [h2]
    · filter_upwards [hp.2, membership_predicate_from_set_family, hY.2.2.1.eventually_analyticAt] with z h1 h2 h3
      refine ⟨ContDiffAt.neg ?_, fun l => ?_⟩
      · simp only [div_eq_mul_inv]
        exact (matrix_group_action_vanishing.analytic_bilinear_contdiff h1.1.1 h3).mul ((matrix_group_action_vanishing.analytic_bilinear_contdiff h1.1.1 h1.1.1).inv fun e => h1.2.1.1 (dotProduct_star_self_eq_zero.1 e))
      · rw [matrix_group_action_vanishing.partial_derivative_neg, ((fl n N p Y z h1.1).2.2.2.2.2.2.1 h3).1 l, h2]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have nz : ∀ x, Ω (G y) x ≠ 0 := fun x e => (embed_real_vector.matrix_determinant_polynomial_ideal_saturation_main_theorems.2 (π (G y) x)).1 (by rw [← embed_real_vector.pow, e, zero_pow ha.ne'])
  obtain ⟨w, f, hw⟩ := o.ideal_theory_prime n a _ _ _ _ _ embed_real_vector μ (o.smooth_coefficients_and_intertwining n _ 𝒢 _ (K (G y)) _ b fr (μ ∘ π (G y)) (Ω (G y)) embed_real_vector.top nz z
    (((o.matrix_determinant_diophantine_approximation n a _ _ _ _ _ embed_real_vector).2.2.2.2.1 μ).2.2 hm))
  exact o.valuation_integrality_bounds n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ideal_saturation_main_theorems.spectral_sl2_analytic
