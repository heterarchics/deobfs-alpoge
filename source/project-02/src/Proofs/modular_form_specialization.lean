import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry derivation_interpolation_data geometric_setup_field_extension_valuation IntermediateField

theorem modular_form_axioms_imply_specialization : implies_specialization_factorization := by
  intro b Φ P K L _ _ _ t q e m
  have m' : derivative_region t ∈ P.V := by
    have h : derivative_region (q ≫ Φ.π) ∈ P.V := P.le m
    rw [e] at h
    exact (congrArg t (Subsingleton.elim (α := PrimeSpectrum K) _ _)).subst h
  obtain ⟨⟨t', ht⟩, k⟩ := ((b.quasi_theta_properties_2 Φ.T P.V K).1 t).imp (· m') (·.1 L (algebraMap K L))
  obtain ⟨⟨ρ, hρ⟩, k'⟩ := ((b.quasi_theta_properties_2 Φ.X P.U L).1 q).imp (· m) (·.2 _ Φ.π P.V P.le)
  obtain ⟨⟨φ, h1, h2⟩, v, -⟩ := b.stalk_specialization Φ.X L q
  have V : ∀ a, stalk_eval_at_point q (P.ι a) (ρ a) := fun a => (v P.U P.mem a _ m).2 (((hρ a).1 _).2 rfl)
  refine ⟨t', ρ, fun g => ((ht g).1 _).2 rfl, V, RingHom.ext fun g => ((hρ _).1 _).1 ((k' g _ m).2 ?_),
    le_antisymm (adjoin.mono _ _ _ ?_) (adjoin_le_iff.2 ?_)⟩
  · rw [e]
    exact k g _ (((ht g).1 _).2 rfl)
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, V a⟩
  · rintro w ⟨f, hf⟩
    obtain ⟨r, rfl⟩ := (h1 _ _).1 hf
    obtain ⟨_, ⟨_, s, rfl⟩, s0, s1, _, a, e'⟩ := ((b.sections' ℚ Φ.X (Φ.π ≫ Φ.b) P.U P.mem).2.2 P.affine).1 _ m f r
    obtain ⟨int_to_zmod_reduction, e_image_finset⟩ := (h1 _ _).1 (V s)
    obtain ⟨valuation_subalgebra_aeval, idempotent_commutes_with_a⟩ := (h1 _ _).1 (V a)
    have n : ρ s ≠ 0 := e_image_finset ▸ (h2 _).2 ⟨s0, int_to_zmod_reduction, s1⟩
    have : ρ a = ρ s * φ ⟨f, r⟩ := by
      rw [← e_image_finset, ← idempotent_commutes_with_a, ← map_mul]
      exact congrArg φ (Subtype.ext e')
    rw [← mul_div_cancel_left₀ (φ ⟨f, r⟩) n, ← this]
    exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨s, rfl⟩)

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
