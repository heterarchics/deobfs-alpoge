import Proofs.valuation_ring_integral_closure

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field

namespace extension_data_valuation_ring_integral_closure
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : extension_data_valuation_ring_integral_closure F K g)

theorem rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension (f : D.V) : D.ρ f = 0 ↔ D.V.valuation f.1 < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.ρ D.surjective_cover), RingHom.mem_ker]

theorem constant_function_in_set (a : F) : algebraMap F K a ∈ D.V ↔ a ∈ D.O := (D.mem a).2.trans (D.mem a).1.symm

theorem rho_maps_algebra_map_to_range (f : D.V) (hf : f.1 ∈ (algebraMap F K).range) : D.ρ f ∈ (algebraMap D.κ D.L).range := by
  have h : D.ρ f ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨f, hf, rfl⟩
  rwa [D.constants] at h

theorem lattice_cover_modulo_scaling : ∃ τ : D.O →+* D.κ, Function.Surjective τ ∧
    ∀ (a : D.O) (f : D.V), f.1 = algebraMap F K a → D.ρ f = algebraMap D.κ D.L (τ a) := by
  let c : D.O →+* D.V := ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (D.constant_function_in_set a).2 a.2
  have inj := (algebraMap D.κ D.L).injective
  choose t ht using fun a : D.O => D.rho_maps_algebra_map_to_range (c a) ⟨a, rfl⟩
  refine ⟨⟨⟨⟨t, inj ?_⟩, fun a b => inj ?_⟩, inj ?_, fun a b => inj ?_⟩, fun x => ?_, fun a f hf => ?_⟩
  · simp only [ht, map_one]
  · simp only [ht, map_mul]
  · simp only [ht, map_zero]
  · simp only [ht, map_add]
  · obtain ⟨f, ⟨a, ha⟩, hf⟩ : algebraMap D.κ D.L x ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [D.constants]; exact ⟨x, rfl⟩
    refine ⟨⟨a, (D.constant_function_in_set a).1 (ha ▸ f.2)⟩, inj ((ht _).trans ?_)⟩
    rw [← hf]
    exact congrArg D.ρ (Subtype.ext ha)
  · exact (congrArg D.ρ (Subtype.ext hf)).trans (ht a).symm

theorem rho_phi_nonzero : D.ρ D.φ ≠ 0 := fun h => D.regular.1 (h ▸ zero_mem _)

theorem valuation_phi_equals_one : D.V.valuation D.φ.1 = 1 :=
  (D.V.valuation_le_one D.φ).antisymm (not_lt.1 fun h => D.rho_phi_nonzero ((D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension _).2 h))

theorem phi_transcendental_and_finite_dim : Transcendental F D.φ.1 ∧ FiniteDimensional F⟮D.φ.1⟯ K :=
  (D.genus_2.1.2 _ fun h => D.regular.1 (D.rho_maps_algebra_map_to_range _ h)).imp_right And.left

theorem rho_phi_transcendental_and_finite_dim : Transcendental D.κ (D.ρ D.φ) ∧ FiniteDimensional D.κ⟮D.ρ D.φ⟯ D.L :=
  (D.genus_2.2.2 _ D.regular.1).imp_right And.left

theorem adjoin_eq_span_2 {f : K} (hf : f ∈ Algebra.adjoin D.O {D.φ.1}) : f ∈ D.V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ D.φ.2
  | algebraMap a => exact (D.constant_function_in_set a).2 a.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem rho_maps_adjoin_to_adjoin (f : D.V) (hf : f.1 ∈ Algebra.adjoin D.O {D.φ.1}) :
    D.ρ f ∈ Algebra.adjoin D.κ {D.ρ D.φ} := by
  obtain ⟨f, hV⟩ := f
  change f ∈ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (congrArg D.ρ (Subtype.ext hx))
  | algebraMap a =>
    obtain ⟨b, hb⟩ := D.rho_maps_algebra_map_to_range ⟨_, hV⟩ ⟨a, rfl⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y hx' hy' hx hy =>
    exact (map_add D.ρ ⟨x, D.adjoin_eq_span_2 hx'⟩ ⟨y, D.adjoin_eq_span_2 hy'⟩).symm ▸ add_mem (hx _) (hy _)
  | mul x y hx' hy' hx hy =>
    exact (map_mul D.ρ ⟨x, D.adjoin_eq_span_2 hx'⟩ ⟨y, D.adjoin_eq_span_2 hy'⟩).symm ▸ mul_mem (hx _) (hy _)

def adjoin_to_V_ring_hom : Algebra.adjoin D.O {D.φ.1} →+* D.V :=
  (Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict D.V fun f => D.adjoin_eq_span_2 f.2

theorem integral_element_in_valuation_subring_lift_preservation_main_theorems {f : K} (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f) : f ∈ D.V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hf.map_of_comp_eq D.adjoin_to_V_ring_hom (RingHom.id K) (RingHom.ext fun _ => rfl) : IsIntegral D.V f)
  exact (show y.1 = f from hy) ▸ y.2

theorem rho_preserves_integrality_over_adjoin (f : D.V) (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1) :
    IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) (D.ρ f) := by
  let := D.adjoin_to_V_ring_hom.toAlgebra
  have : IsScalarTower (Algebra.adjoin D.O {D.φ.1}) D.V K := .of_algebraMap_eq fun _ => rfl
  have h : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f :=
    (isIntegral_algebraMap_iff (B := K)).1 hf
  exact h.map_of_comp_eq ((D.ρ.comp D.adjoin_to_V_ring_hom).codRestrict (Algebra.adjoin D.κ {D.ρ D.φ})
    fun x => D.rho_maps_adjoin_to_adjoin _ x.2) D.ρ (RingHom.ext fun _ => rfl)

def one_inv_x : D.V := ⟨D.φ.1⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, D.valuation_phi_equals_one, inv_one])⟩

theorem range_closed_under_inverse_quadratic_adjoin_valuation : D.ρ D.one_inv_x = (D.ρ D.φ)⁻¹ := by
  have h : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.valuation_phi_equals_one
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one D.ρ]
  exact congrArg D.ρ (Subtype.ext (inv_mul_cancel₀ h))

theorem _root_.bounded_height_framework.height_bound_conjectures_2.Field.adjunction_of_inverse_eq_adjunction {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) :
    k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))

def swap : extension_data_valuation_ring_integral_closure F K g := { D with
  φ := D.one_inv_x
  regular := by
    rw [D.range_closed_under_inverse_quadratic_adjoin_valuation, adjunction_of_inverse_eq_adjunction, show D.one_inv_x.1 = D.φ.1⁻¹ from rfl, adjunction_of_inverse_eq_adjunction]
    exact ⟨fun ⟨a, ha⟩ => D.regular.1 ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩, D.regular.2⟩ }

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.height_bound_conjectures_2.Field
