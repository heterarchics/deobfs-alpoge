import Proofs.adjoin_valuation_transfer

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field

namespace extension_data_valuation_ring_integral_closure
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : extension_data_valuation_ring_integral_closure F K g)

theorem field_linear_independent_basis : ∃ (n : ℕ) (e : Fin n → D.V), (LinearIndependent D.κ⟮D.ρ D.φ⟯ fun i => D.ρ (e i)) ∧
    Submodule.span F⟮D.φ.1⟯ (Set.range fun i => (e i).1) = ⊤ := by
  have := D.phi_transcendental_and_finite_dim.2
  have := D.rho_phi_transcendental_and_finite_dim.2
  let b := Module.finBasis D.κ⟮D.ρ D.φ⟯ D.L
  choose e he using fun i => D.surjective_cover (b i)
  have hl : LinearIndependent D.κ⟮D.ρ D.φ⟯ fun i => D.ρ (e i) := by simpa only [he] using b.linearIndependent
  refine ⟨_, e, hl, (linear_independence_of_u D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension D.residue_of_adjoin_element_in_residue_adjoin
    hl).span_eq_top_of_card_eq_finrank' ?_⟩
  rw [Fintype.card_fin, D.regular.2]

theorem main_bound_with_constant_c (f : K) : ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  obtain ⟨n, e, hl, hs⟩ := D.field_linear_independent_basis
  obtain ⟨c, hc⟩ := valuation_attained_in_span D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension D.residue_of_adjoin_element_in_residue_adjoin hl (f := f) (hs ▸ Submodule.mem_top)
  obtain ⟨q, -, hq, hqc⟩ := D.exists_common_denominator_finset c.2
  obtain ⟨a, ha⟩ := D.valuation_matches_image_from_subring hqc
  exact ⟨a, by rw [hc, ← ha, map_mul, hq, one_mul]; rfl⟩

theorem minpoly_coefficients_in_valuation_ring_adjoin_valuation_ring_extension {f : K} (hf : f ∈ D.V) (i : ℕ) : ((minpoly F⟮D.φ.1⟯ f).coeff i).1 ∈ D.V := by
  obtain ⟨n, e, hl, hs⟩ := D.field_linear_independent_basis
  have := D.phi_transcendental_and_finite_dim.2
  let G := (D.V.comap (algebraMap F⟮D.φ.1⟯ K)).toSubring
  have : IsFractionRing G F⟮D.φ.1⟯ := inferInstanceAs (IsFractionRing (D.V.comap (algebraMap F⟮D.φ.1⟯ K)) _)
  have : IsIntegrallyClosed G := inferInstanceAs (IsIntegrallyClosed (D.V.comap (algebraMap F⟮D.φ.1⟯ K)))
  have hN : ∀ x, x ∈ Submodule.span G (Set.range fun i => (e i).1) ↔ x ∈ D.V := fun x =>
    ⟨fun hx => Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact (e i).2) D.V.zero_mem
      (fun _ _ _ _ => D.V.add_mem _ _) (fun a _ _ h => by
        rw [Subring.smul_def, Algebra.smul_def]; exact D.V.mul_mem _ _ a.2 h) hx,
      span_over_subring_membership D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension D.residue_of_adjoin_element_in_residue_adjoin hl (fun _ h => h) (hs ▸ Submodule.mem_top)⟩
  have hi : IsIntegral G f := isIntegral_of_smul_mem_submodule _
    ((Submodule.ne_bot_iff _).2 ⟨1, (hN 1).2 D.V.one_mem, one_ne_zero⟩) (Submodule.fg_span (Set.finite_range _)) f
    fun x hx => (hN _).2 (D.V.mul_mem _ _ hf ((hN x).1 hx))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮D.φ.1⟯ hi, Polynomial.coeff_map]
  exact ((minpoly G f).coeff i).2

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.height_bound_conjectures_2.Field
