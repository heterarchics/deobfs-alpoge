import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem prop_implication_chain_main_field_extension_valuation : number_field_smooth_covering_implies_finite_place_correspondence := open CategoryTheory AlgebraicGeometry in by
  intro h_nonvanishing_frame bounded_lie_approx atlas_chart approx_eigen_valuation h_det_eq_d h_hahn_valuation h_intro_57 all_evals_vanish h_option_equiv_eq galois_equivariance h_extra_22 F _ _ C w O hO
  have : IsDiscreteValuationRing O := (h_nonvanishing_frame F C.field w O ∅ C.complexity_degree hO).1.1
  have hgen : transcendental_growth_condition F C.field C.complexity_degree := (h_extra_22 F C).2.2.1
  constructor
  · rintro ⟨𝒳, t, i, hs, hp, hpb⟩
    obtain ⟨-, hint, e, he⟩ := approx_eigen_valuation F C O 𝒳 t i hs hpb
    have := hint
    have := hp
    have : SmoothOfRelativeDimension 1 t := h_det_eq_d F C O 𝒳 t i hs hpb
    obtain ⟨𝒜, h𝒜⟩ := atlas_chart O C.field 𝒳 t e (fun a => by rw [he a]; rfl)
    exact (h_nonvanishing_frame F C.field w O 𝒜 C.complexity_degree hO).2 h𝒜 hgen
  · intro hw
    obtain ⟨φ, hφ, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := bounded_lie_approx F C.field w O C.complexity_degree hO hgen hw
    have phi_bound : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
    obtain ⟨G⟩ := h_intro_57 O C.field φ phi_bound
    obtain ⟨log_height_div, hsmooth⟩ := all_evals_vanish O C.field φ G phi_bound
    obtain ⟨G', i', h_factorization_10⟩ := h_option_equiv_eq F C.field O φ G phi_bound
    obtain ⟨C', e, he, ⟨f⟩, -⟩ := galois_equivariance F C.field φ G' (h_extra_22 F C).1 hφ
    obtain ⟨e2, e2_intertwining⟩ := (h_hahn_valuation F C C').2 ⟨f.symm⟩
    refine ⟨G.X, G.t, CategoryStruct.comp e2.hom (CategoryStruct.comp e.hom i'),
      hsmooth (fun ψ hψ => (aeval_homogeneous_scaling_span_integrality_transcendence ψ hψ).1), log_height_div (fun ψ hψ => (aeval_homogeneous_scaling_span_integrality_transcendence ψ hψ).2), ?_⟩
    have sq : IsPullback (CategoryStruct.comp e2.hom e.hom) C.hom G'.t (CategoryStruct.id _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, e2_intertwining]⟩
    simpa using sq.paste_horiz h_factorization_10

end bounded_height_framework.smooth_proper_integral_curve
