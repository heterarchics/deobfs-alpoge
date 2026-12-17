import Proofs.discrete_valuation_ring
import Proofs.valuation_ring_integral_order

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace extension_data_valuation_ring_integral_closure
variable (D : extension_data_valuation_ring_integral_closure F K g)

def compatible_extension (j : K →ₐ[F] F⸨X⸩) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩) : Prop :=
  ∀ f : D.V, field_membership_via_valuation_subring j f.1 → field_membership_via_valuation_subring j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

variable {D} {j : K →ₐ[F] F⸨X⸩} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩}

variable (D) in
private theorem exists_unit_scaling_in_valuation (m_theorem : analytic_extension_into_cone) {f : K} (hf : field_membership_via_valuation_subring j f) (h0 : f ≠ 0) :
    ∃ a ≠ (0 : F), ∃ h : D.V, h.1 = a • f ∧ D.V.valuation h.1 = 1 ∧ field_membership_via_valuation_subring j h.1 := by
  obtain ⟨a, ha⟩ := (m_theorem F K g D).2.2.1 f
  have frame_derivative_formula : D.V.valuation f ≠ 0 := (map_ne_zero _).2 h0
  have h1 : D.V.valuation (a⁻¹ • f) = 1 := by
    rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ frame_derivative_formula]
  refine ⟨a⁻¹, inv_ne_zero (by rintro rfl; simp [ha] at frame_derivative_formula), ⟨_, (D.V.valuation_le_one_iff _).1 h1.le⟩, rfl, h1,
    fun P hP h => ?_⟩
  change a⁻¹ • f ∈ P
  rw [Algebra.smul_def]
  exact P.mul_mem _ _ (hP _) (hf P hP h)

theorem compatible_extension.kernel_eq_image_pi_smul (hE : D.compatible_extension j Φ τ j') (m_theorem : analytic_extension_into_cone) {f : K} (hf : field_membership_via_valuation_subring j f) :
    ∃ a ≠ (0 : F), bounded_support_step (algebraMap D.O F).range (a • Φ (j f)) := by
  obtain rfl | h0 := eq_or_ne f 0
  · exact ⟨1, one_ne_zero, fun n => ⟨0, by simp⟩⟩
  obtain ⟨a, ha, h, e, -, hh⟩ := exists_unit_scaling_in_valuation D m_theorem hf h0
  obtain ⟨-, y, hy, -⟩ := hE h hh
  refine ⟨a, ha, fun n => ⟨y.coeff n, ?_⟩⟩
  rw [← alg_equiv_smul, ← j_smul_compat, ← e, ← hy]
  rfl

theorem compatible_extension.alg_hom_maps_into_submodule (hE : D.compatible_extension j Φ τ j') (m_theorem : analytic_extension_into_cone) (hτ : Function.Surjective τ) {f : K} (hf : field_membership_via_valuation_subring j f)
    {y : D.O⸨X⸩} (hy : y.map D.O.subtype = Φ (j f)) : y.map τ ∈ valuation_adjoin_subalgebra j' := by
  by_cases hV : f ∈ D.V
  · obtain ⟨h1, z, hz, e⟩ := hE ⟨f, hV⟩ hf
    obtain rfl : y = z := HahnSeries.ext (funext fun n =>
      Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) (hy.trans hz.symm)))
    exact e ▸ Algebra.subset_adjoin ⟨_, h1, rfl⟩
  obtain ⟨a, ha, h, e, h1, hh⟩ := exists_unit_scaling_in_valuation D m_theorem hf (by rintro rfl; exact hV D.V.zero_mem)
  have hn : a⁻¹ ∉ D.O := fun H => hV <| by
    have := D.V.mul_mem _ _ ((D.constant_function_in_set _).2 H) h.2
    rwa [e, ← Algebra.smul_def, inv_smul_smul₀ ha] at this
  have h_aeval_integral : a ∈ D.O := (D.constant_function_in_set a).1 <| (D.V.mem_or_inv_mem _).resolve_right fun H =>
    hn ((D.constant_function_in_set _).1 (by rwa [map_inv₀]))
  have comm_cond : τ ⟨a, h_aeval_integral⟩ = 0 := by_contra fun H => by
    obtain ⟨b, hb⟩ := ((surj_ring_map_unit_iff hτ _).1 H).exists_right_inv
    exact hn (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hb) ▸ b.2)
  obtain ⟨-, z, hz, e'⟩ := hE h hh
  rw [e, j_smul_compat, alg_equiv_smul, ← hy] at hz
  refine absurd ((D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension h).1 ((map_eq_zero j').1 (e' ▸ HahnSeries.ext (funext fun n => ?_)))) h1.not_lt
  have : z.coeff n = ⟨a, h_aeval_integral⟩ * y.coeff n := Subtype.ext (congrArg (fun x : F⸨X⸩ => x.coeff n) hz)
  change τ (z.coeff n) = 0
  rw [this, map_mul, comm_cond, zero_mul]

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.height_bound_conjectures_2.Field
