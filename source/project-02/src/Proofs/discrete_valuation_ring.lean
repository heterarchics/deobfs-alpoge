import Proofs.discrete_valuation_ring_props
import Proofs.valuation_spectral_radius

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

theorem surj_ring_map_unit_iff {O κ : Type} [CommRing O] [IsLocalRing O] [Field κ] {τ : O →+* κ}
    (hτ : Function.Surjective τ) (a : O) : τ a ≠ 0 ↔ IsUnit a := by
  rw [Ne, ← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal τ hτ, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace extension_data_valuation_ring_integral_closure
variable (D : extension_data_valuation_ring_integral_closure F K g)

instance is_discrete_valuation_ring_instance : IsDiscreteValuationRing D.O := is_discrete_valuation_ring_O fun a => (D.mem a).1

instance ring_is_fraction_ring : IsFractionRing D.O F := O_is_fraction_ring_of_F fun a => (D.mem a).1

theorem is_unit_subring_iff (a : D.O) : IsUnit a ↔ D.w a = 1 := by
  have ha := (D.mem a).1.1 a.2
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have h1 : D.w a * D.w b = 1 := by rw [← map_mul, ← Subring.coe_mul, hb, Subring.coe_one, map_one]
    have hb1 := (D.mem b).1.1 b.2
    nlinarith [apply_nonneg D.w (a : F), apply_nonneg D.w (b : F)]
  · intro h
    have h0 : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    exact IsUnit.of_mul_eq_one ⟨(a : F)⁻¹, (D.mem _).1.2 (by rw [map_inv₀, h, inv_one])⟩
      (Subtype.ext (mul_inv_cancel₀ h0))

def const : D.O →+* D.V :=
  ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.constant_function_in_set a).2 a.2

@[simp] theorem gen_algebra_map_compat (a : D.O) : (D.const a : K) = algebraMap F K a := rfl

def τ : D.O →+* D.κ := D.lattice_cover_modulo_scaling.choose

theorem tau_surjective : Function.Surjective D.τ := D.lattice_cover_modulo_scaling.choose_spec.1

theorem tau_commutes_with_rho (a : D.O) : algebraMap D.κ D.L (D.τ a) = D.ρ (D.const a) :=
  (D.lattice_cover_modulo_scaling.choose_spec.2 a _ rfl).symm

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.height_bound_conjectures_2.Field
