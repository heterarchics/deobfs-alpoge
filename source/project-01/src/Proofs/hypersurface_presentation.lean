import Proofs.weighted_sum_ratio_bound
import Proofs.presentation_norm_preservation
set_option autoImplicit false

open MvPolynomial derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem equiv_centers (o : full_hypothesis_bundle_spectral_sl2_analytic) : induction_on_construction fun _ J _ _ _ D => norm_preservation_under_presentation_change J D.ϑ := by
  intro σ J J' _ _ D hD p U G G' P hc G₂ P₂ hc₂ sum_is_type_fn y hy j v
  have h := fun t ht => hD (G' t) (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J' U G' hc.top t ht)
  obtain ⟨pj, h1, h2⟩ := h y hy
  obtain ⟨b, -, ι, -, -, e⟩ := h1 _ rfl
  choose μ hμ using fun i => (o.Box_g6_eval.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top
    (fun t ht => (h t ht).1) y hy (v i)).1
  have q : D.Ω (G' y) (P₂ y) = D.Ω (G' y) (P y) := _root_.funext fun x => by
    obtain ⟨a, ha⟩ := (pj.c_prime_is_valid _).1 ((D.Z (G' y)).c_prime_is_valid x) x (mem_chart_source _ x)
    have u := ha.2.self_of_nhds
    have on := (o.trace_product_vanishing_contraction _ _ (G' y) _).1.2 u.2.1
    obtain ⟨β, hβ⟩ := ((hc.patch y hy).matrix_factorization_consequence ℂ (RingHom.id ℂ) _ on).1
    obtain ⟨β', hβ'⟩ := ((hc₂.patch y hy).matrix_factorization_consequence ℂ (RingHom.id ℂ) _ on).1
    have t := (((h2 (G₂ y) (P₂ y) (hc₂.patch y hy)).1.2 _ a x β' ((D.Z (G' y)).c_prime_is_valid x) ha hβ').trans
      (sum_is_type_fn y hy ℂ (RingHom.id ℂ) _ on β β' hβ hβ' _ fun i => ((o.trace_product_vanishing_contraction _ _ (G' y) _).2.1 u.2.1 _).2
        ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv i) 1, by rw [zero_smul, zero_add]; rfl⟩))).trans
      ((h2 (G y) (P y) (hc.patch y hy)).1.2 _ a x β ((D.Z (G' y)).c_prime_is_valid x) ha hβ).symm
    rwa [pullback_scalar_scaled, pullback_scalar_scaled, ((o.D1 _ _).2.1 x).1, polynomial_growth_bound.identity_det_one, Matrix.det_one, one_mul, one_mul,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source _ x)] at t
  rw [iterate_system, iterate_system, e (P y) j _ μ hμ, e (P₂ y) j _ μ hμ, q]

end ideal_saturation_main_theorems.spectral_sl2_analytic

namespace ideal_saturation_main_theorems
open spectral_sl2_analytic

theorem global_presentation_existence_conjecture_trivial : global_presentation_existence_conjecture := by
  have R := full_hypothesis_structure_instance
  have o := full_hypothesis_bundle_assertion
  have term_one_x := R.bounded_height_and_index o
  have total_scale := R.flattening_exists o term_one_x
  have four_vector_interleave := R.linear_dependence_coefficient_bound o (R.local_smooth_trivialization_2 o R.edge_valuation_dichotomy) (R.local_trivialization_transition o R.edge_valuation_dichotomy)
  have h_adjoin_ext_2 := R.quaternionic_adjoin_extension o R.edge_valuation_dichotomy
  have q : extended_hypothesis_bundle := ⟨o, R.edge_valuation_dichotomy, term_one_x, total_scale, four_vector_interleave, R.cardinality_degree_inequality o four_vector_interleave, R.primitive_element o, R.iterate_growth_properties o R.edge_valuation_dichotomy, R.state_sequence_bound o term_one_x total_scale, R.second_order_fderiv_expansion o h_adjoin_ext_2 (R.homogeneous_scaling_chart_compat o h_adjoin_ext_2)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.induction_construction q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.factorization_of_derivative o term_one_x total_scale σ J J'
  obtain ⟨κ, hκ⟩ := closure_under_operation_property_instance (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1,
    fun k hk => let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.matrix_product_vector q σ J J' D hD
  have b := R.homogeneous_generation_property q σ J J' D hD
  have e := R.induction_compat_and_involution q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, ⟨a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.height_spectrum_bounds q σ J J' D hD,
    R.reindex_chart_construction q σ J J' D hD⟩, equiv_centers o σ J J' D hD⟩

end ideal_saturation_main_theorems
