import Proofs.valuation_spectral_radius

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field

theorem field_additive_surjective_map : is_additive_surjective_map_prop := by
  intro hC hR hD F K _ _ _ _ g D y
  refine ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => e ▸ D.rho_preserves_integrality_over_adjoin f hf⟩
  obtain ⟨_, -, -, hI⟩ := hR F K g D
  obtain ⟨t, n⟩ := D.phi_transcendental_and_finite_dim
  obtain ⟨t', n'⟩ := D.rho_phi_transcendental_and_finite_dim
  obtain ⟨-, -, -, hP, -⟩ := hC F K _ t n
  obtain ⟨-, -, -, hP', hE⟩ := hC D.κ D.L _ t' n'
  obtain ⟨m, ⟨⟨hm, e'⟩, e⟩, hg⟩ := ((((hE y hy).and (D.genus_2.2.2 _ D.regular.1).2.2).and
    (D.genus_2.1.2 _ fun h => D.regular.1 (D.rho_maps_algebra_map_to_range _ h)).2.2).and (eventually_gt_atTop g)).exists
  have hpos : 0 < finrank F (integral_submodule_height_bound_conjectures_3 F D.φ.1 m) := by
    have := finrank_pos (R := F⟮D.φ.1⟯) (M := K)
    nlinarith
  obtain ⟨W, hW, hd⟩ := hD F K g D _ (Module.finite_of_finrank_pos hpos)
  rw [D.regular.2] at e'
  have := Module.finite_of_finrank_pos (R := D.κ) (M := integral_submodule_height_bound_conjectures_3 D.κ (D.ρ D.φ) m) (by omega)
  have key : W = integral_submodule_height_bound_conjectures_3 D.κ (D.ρ D.φ) m := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h1, h2⟩ := (hP m f).1 hf
    refine (hP' m _).2 ⟨D.rho_preserves_integrality_over_adjoin f (((hI _ (.inl rfl)).2 _).2 ⟨f.2, h1⟩), ?_⟩
    have h : IsIntegral (Algebra.adjoin D.κ {D.ρ D.one_inv_x}) (D.ρ (f * D.one_inv_x ^ m)) :=
      D.swap.rho_preserves_integrality_over_adjoin (f * D.one_inv_x ^ m) (((hI _ (.inr rfl)).2 _).2
        ⟨(f * D.one_inv_x ^ m).2, by simpa [extension_data_valuation_ring_integral_closure.one_inv_x, div_eq_mul_inv] using h2⟩)
    rwa [map_mul, map_pow, D.range_closed_under_inverse_quadratic_adjoin_valuation, inv_pow, ← div_eq_mul_inv] at h
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hm)
  exact ⟨f, ((hI _ (.inl rfl)).2 _).2 ⟨f.2, ((hP m f).1 hf).1⟩, rfl⟩

end bounded_height_framework.height_bound_conjectures_2.Field
