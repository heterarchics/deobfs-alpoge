module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
namespace bounded_automorphism_subgroups
open Polynomial IntermediateField
open scoped NNReal

variable (w : Valuation ℂ ℝ≥0)

theorem triangle_inequality_lt_one {a b c : ℂ} (hab : w (a - b) < 1) (hbc : w (b - c) < 1) : w (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact w.map_add_lt hab hbc

theorem triangle_inequality_bound_bounded_automorphism_subgroups {b c : ℂ} (hbc : w (b - c) < 1) (hc : w c ≤ 1) : w b ≤ 1 := by
  rw [show b = (b - c) + c by ring]
  exact w.map_add_le hbc.le hc

theorem valuation_comap_transfer {E : Subfield ℂ} (N : IntermediateField E ℂ) (y : N)
    (h : valuation_approximation_property_valuation_extension_main_theorems (w.comap (algebraMap N ℂ)) (algebraMap E N).fieldRange y) : valuation_approximation_property_valuation_extension_main_theorems w E (y : ℂ) := by
  obtain ⟨⟨c, hc, h_smul_eq_2⟩, h2⟩ := h
  obtain ⟨e, rfl⟩ := RingHom.mem_fieldRange.1 hc
  refine ⟨⟨(e : ℂ), e.2, by simpa [Subfield.algebraMap_ofSubfield] using h_smul_eq_2⟩, fun hy => ?_⟩
  obtain ⟨q, hq, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := h2 (by simpa using hy)
  refine ⟨q.map (algebraMap N ℂ), fun i => ?_, ?_, ?_⟩
  · obtain ⟨e', coroot_commutes_with_other_e⟩ := RingHom.mem_fieldRange.1 (hq i).1
    refine ⟨?_, by simpa using (hq i).2⟩
    rw [coeff_map, ← coroot_commutes_with_other_e]
    exact e'.2
  · have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) y q
    simp only [IntermediateField.algebraMap_apply] at this
    simpa [this] using integral_valued_implies_bounded_denominator
  · have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) y (derivative q)
    simp only [IntermediateField.algebraMap_apply] at this
    simpa [derivative_map, this] using norm_inv_two_rat_le_one

def bounded_automorphism_subgroup {E : Subfield ℂ} (N : IntermediateField E ℂ) [FiniteDimensional E N] : Subgroup (N ≃ₐ[E] N) :=
  let J : Submonoid (N ≃ₐ[E] N) :=
    { carrier := {τ | ∀ z : N, w z ≤ 1 → w ((τ z : ℂ) - z) < 1}
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ z hz =>
        triangle_inequality_lt_one w (h₁ (τ₂ z) (triangle_inequality_bound_bounded_automorphism_subgroups w (h₂ z hz) hz)) (h₂ z hz)
      one_mem' := fun z _ => by simp }
  { J with
    inv_mem' := fun {τ} hτ => by
      have : τ⁻¹ = τ ^ (orderOf τ - 1) :=
        inv_eq_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos τ).ne', pow_orderOf_eq_one])
      rw [this]
      exact J.pow_mem hτ _ }

def lift {E : Subfield ℂ} (N : IntermediateField E ℂ) [FiniteDimensional E N] : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | ∃ τ ∈ bounded_automorphism_subgroup w N, ∀ z : N, σ z = τ z}
  one_mem' := ⟨1, (bounded_automorphism_subgroup w N).one_mem, fun z => rfl⟩
  mul_mem' := fun {σ₁ σ₂} ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩ =>
    ⟨τ₁ * τ₂, (bounded_automorphism_subgroup w N).mul_mem h₁ h₂, fun z => by simp [e₁, e₂]⟩
  inv_mem' := fun {σ} ⟨τ, h, e⟩ => ⟨τ⁻¹, (bounded_automorphism_subgroup w N).inv_mem h, fun z => by
    apply σ.injective
    rw [e]
    simp⟩

def greedy_fix (I : Subgroup (ℂ ≃+* ℂ)) : Subfield ℂ where
  carrier := {y | ∀ τ ∈ I, τ y = y}
  mul_mem' := fun ha hb τ hτ => by simp [ha τ hτ, hb τ hτ]
  one_mem' := fun τ _ => by simp
  add_mem' := fun ha hb τ hτ => by simp [ha τ hτ, hb τ hτ]
  zero_mem' := fun τ _ => by simp
  neg_mem' := fun ha τ hτ => by simp [ha τ hτ]
  inv_mem' := fun _ ha τ hτ => by simp [ha τ hτ]

end bounded_automorphism_subgroups

open Polynomial IntermediateField bounded_automorphism_subgroups in
theorem galois_valuation_subfield_implication : subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2 → galois_valuation_integral_condition → valuation_subfield_extension_existence := by
  intro hA hI w E Y hE hY
  classical
  set p : E[X] := ∏ y ∈ Y, minpoly E y
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun y hy => minpoly.ne_zero (hY y hy).isIntegral
  set N : IntermediateField E ℂ := adjoin E (p.rootSet ℂ)
  have : p.IsSplittingField E N := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional E N := IsSplittingField.finiteDimensional N p
  have : Normal E N := Normal.of_isSplittingField p
  have : IsGalois E N := ⟨⟩
  have trace_zero_2 : ∀ y ∈ Y, y ∈ N := fun y hy => subset_adjoin _ _ <|
    mem_rootSet.2 ⟨hp0, by simp only [p, map_prod]; exact Finset.prod_eq_zero hy (minpoly.aeval E y)⟩
  have hN : Countable N := (Module.finBasis E N).equivFun.injective.countable
  have hN' : Countable N.toSubfield := hN
  refine ⟨N.toSubfield, greedy_fix (lift w N), lift w N, fun x hx => N.algebraMap_mem ⟨x, hx⟩, trace_zero_2,
    ?_, ?_, fun y => Iff.rfl, ?_⟩
  · rintro σ ⟨τ, hτ, e⟩ z hz hwz
    rw [e ⟨z, hz⟩]
    exact hτ ⟨z, hz⟩ hwz
  · rintro x hx σ ⟨τ, -, e⟩
    simpa [Subfield.algebraMap_ofSubfield] using e (algebraMap E N ⟨x, hx⟩)
  · intro y hy
    have h_16 : y ∈ N := (hA N.toSubfield hN').2 y fun σ hσ =>
      hy σ ⟨1, (bounded_automorphism_subgroup w N).one_mem, fun z => hσ z z.2⟩
    refine ⟨isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨y, h_16⟩ : N)),
      valuation_comap_transfer w N ⟨y, h_16⟩ (hI E N _ _ fun τ hτ => ?_)⟩
    obtain ⟨σ, hσ⟩ := (hA N.toSubfield hN').1 ((algebraMap N ℂ).comp (τ : N →+* N))
    have e : ∀ z : N, σ z = τ z := fun z => hσ z
    have hτ' : τ ∈ bounded_automorphism_subgroup w N := fun z hz => by simpa using hτ z (by simpa using hz)
    exact Subtype.ext ((e _).symm.trans (hy σ ⟨τ, hτ', e⟩))

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
