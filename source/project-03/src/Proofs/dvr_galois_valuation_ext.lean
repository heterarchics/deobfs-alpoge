import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_ring_dvr_galois

theorem ring (hP : valuation_subring_membership_iff_finite_place_le_one_field_extension_valuation_2) (F : Type) [Field F] [NumberField F]
    (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have e : O = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F w.maximalIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    ext a
    rw [hO, hP F w.maximalIdeal a, NumberField.FinitePlace.mk_apply,
      NumberField.FinitePlace.norm_embedding_eq]
  subst e
  generalize w.maximalIdeal = l
  have kernel_nonzero := l.ne_bot
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ kernel_nonzero
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F l)
  refine ⟨hd, ?_⟩
  have : Finite (NumberField.RingOfIntegers F ⧸ l.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient kernel_nonzero
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal l.asIdeal _).toEquiv

theorem lead_from_matrix (h_fiber_count : structure_nonempty_property) (symplectic_faithful : good_hypothesis) (h_orthogonal_levels : is_orthogonal_all_levels) (M : auxiliary_polynomial_system_height_bound_transcendence) (g : ℕ)
    (w : AbsoluteValue M.F ℝ) (hw : ∀ a, a ∈ (algebraMap M.O M.F).range ↔ w a ≤ 1)
    (hg : transcendental_growth_condition M.F M.K g) : local_growth_realization M.K g w := by
  obtain ⟨Γ⟩ := h_fiber_count M
  obtain ⟨-, -, -, hconst, -⟩ := symplectic_faithful M Γ
  obtain ⟨hgen, φ, hφ, total_coeff_degree⟩ := h_orthogonal_levels M Γ g hg
  refine ⟨Γ.V, M.residue_field_field_extension_valuation, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, φ,
    fun a => (hconst a).trans (hw a), Γ.surjective_cover, ?_, hgen, ?_, total_coeff_degree⟩
  · ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hm : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨b, rfl⟩ := (hconst a).1 hm
      have hf : f = ⟨_, Γ.base b⟩ := Subtype.ext (ha.symm.trans
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm)
      exact ⟨IsLocalRing.residue M.O b, by rw [hf, Γ.const b]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
      exact ⟨⟨_, Γ.base b⟩, ⟨algebraMap M.O M.F b,
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm⟩, Γ.const b⟩
  · rintro ⟨c, hc⟩
    exact hφ (hc ▸ isAlgebraic_algebraMap c)

end valuation_ring_dvr_galois

theorem valuation_ring_dvr_galois : number_field_genus_place_bound_implication := by
  intro height_with_unity_prepended h_fiber_count symplectic_faithful h_orthogonal_levels h_field_embedding F K _ _ _ _ w O 𝒜 g hO
  obtain ⟨h_discrete_val_ring, hfin⟩ := valuation_ring_dvr_galois.ring h_field_embedding F w O hO
  refine ⟨⟨h_discrete_val_ring, hfin⟩, fun hA hg => ?_⟩
  have h_sum_elim_eq : purely_transcendental F K := (((height_with_unity_prepended F K).1 g).1 hg).1
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have hw : ∀ a, a ∈ (algebraMap O F).range ↔ w.1 a ≤ 1 := fun a =>
    (⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩ : a ∈ (algebraMap O F).range ↔ a ∈ O).trans
      (hO a)
  exact valuation_ring_dvr_galois.lead_from_matrix h_fiber_count symplectic_faithful h_orthogonal_levels
    { O := O, F := F, K := K, function := h_sum_elim_eq, mk_coordinate_ring_data := 𝒜, atlas := hA } g w.1 hw hg

end bounded_height_framework.smooth_proper_integral_curve
