import Proofs.abelian_torsion_points

set_option autoImplicit false

open abelian_variety_computability NumberField ComplexEmbedding

theorem complex_torus_lattice.P.P_holds : complex_torus_lattice.evaluation_continuity_factorization := by
  unfold complex_torus_lattice.evaluation_continuity_factorization complex_torus_lattice.is_algebraic_conjugate
  refine ⟨fun ζ hζ => ⟨ζ⁻¹, fun e => ?_⟩, fun F _ hF x hx => ?_⟩
  · obtain ⟨n, hn, house_pow_le_pow_house⟩ := hζ.exists_pow_eq_one
    have h1 : ‖e ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, house_pow_le_pow_house, map_one]) hn.ne'
    rw [map_inv₀]
    exact Complex.inv_eq_conj h1
  · rcases hF with hF | hF
    · refine ⟨x, fun e => ?_⟩
      have hr := IsTotallyReal.complexEmbedding_isReal (e.comp (algebraMap F algebraic_closure_Q_abelian_variety_classification))
      have h' : e x = ((hr.embedding ⟨x, hx⟩ : ℝ) : ℂ) := (hr.coe_embedding_apply ⟨x, hx⟩).symm
      first
        | rw [h', Complex.conj_ofReal]
        | (rw [h']; simp)
    · refine ⟨(IsCMField.complexConj F ⟨x, hx⟩ : algebraic_closure_Q_abelian_variety_classification), fun e => ?_⟩
      have h := IsCMField.complexEmbedding_complexConj F (e.comp (algebraMap F algebraic_closure_Q_abelian_variety_classification)) ⟨x, hx⟩
      first
        | exact h
        | simpa only [RingHom.comp_apply, IntermediateField.algebraMap_apply] using h
