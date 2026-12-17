import Proofs.valuation_submodule_rank_2
import Proofs.compatible_extension_valuation

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem extension_data_valuation_ring_integral_closure.compatible_extension.exists_element_with_property_j {D : extension_data_valuation_ring_integral_closure F K g} {j : K →ₐ[F] F⸨X⸩} {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩}
    {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩} (hE : D.compatible_extension j Φ τ j') (c : pair_with_step_bound) (pl : main_hypotheses_bundle_main_approximation_theorem) (gp : is_integrally_closed_with_division)
    (m_theorem : analytic_extension_into_cone) (half_rank : quotient_trdeg_lemmas) (hΦ : graded_automorphism μ Φ) (hτ : Function.Surjective τ) (hj : ∃ t, (j t).order = 1)
    (hj' : ∃ t, (j' t).order = 1) {d : ℕ} (hd : 2 * g ≤ d) : ∃ y ∈ (valuation_adjoin_subalgebra j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩),
      leading_term_at_k d y ∧ bounded_support_step (algebraMap D.O F).range y := by
  have := (m_theorem F K g D).1
  have hP := (pl F K g j D.genus_2.1 hj).1
  obtain ⟨hf, e, -⟩ := valuation_submodule_finite_rank c j hP (gp F K g j D.genus_2.1 hj).1 hd
  obtain ⟨_, e', z, hz, hm⟩ :=
    valuation_submodule_finite_rank c j' (pl _ _ g j' D.genus_2.2 hj').1 (gp _ _ g j' D.genus_2.2 hj').1 hd
  obtain ⟨W, hW, hdim⟩ := half_rank F K g D _ hf
  have low : ∀ {f : D.V} {y : D.O⸨X⸩}, f.1 ∈ valuation_submodule_valuation_ring_integral_closure j d → y.map D.O.subtype = Φ (j f.1) →
      ∀ n < -(d : ℤ), y.coeff n = 0 := fun hf hy n hn =>
    Subtype.ext ((congrArg (HahnSeries.coeff · n) hy).trans ((hΦ _ _ hf.2).1 n hn))
  have key : W = valuation_submodule_valuation_ring_integral_closure j' d := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h, y, hy, hy'⟩ := hE f hf.1
    exact ⟨h, fun n hn => by rw [← hy', HahnSeries.map_coeff, low hf hy n hn, map_zero]⟩
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hz)
  obtain ⟨-, y, hy, hy'⟩ := hE f hf.1
  obtain ⟨b, hb⟩ := ((surj_ring_map_unit_iff hτ (y.coeff (-(d : ℤ)))).1 (by
    rw [← HahnSeries.map_coeff, hy', hm.1]; exact one_ne_zero)).exists_left_inv
  have co : ∀ n, (algebraMap F F⸨X⸩ b * Φ (j f.1)).coeff n = (b * y.coeff n : D.O) := fun n => by
    simp [← hy, LaurentSeries.algebraMap_apply]
  exact ⟨algebraMap F F⸨X⸩ b * Φ (j f.1), mul_mem (Subalgebra.algebraMap_mem _ _)
    ⟨_, (hP _).2 ⟨f, hf.1, rfl⟩, rfl⟩, ⟨by rw [co, hb]; rfl,
    fun n hn => by rw [co, low hf hy n hn, mul_zero]; rfl⟩, fun n => ⟨b * y.coeff n, (co n).symm⟩⟩

end bounded_height_framework.height_bound_conjectures_2.Field
