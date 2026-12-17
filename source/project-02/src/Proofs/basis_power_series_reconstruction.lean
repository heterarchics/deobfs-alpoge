import Proofs.flat_derivation_extension

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.exponential_series_and_frame_derivations

open PowerSeries

section integrality_condition_height_bound_main_theorems

variable {Ω F B : Type} [Field Ω] [Field F] [Algebra Ω F] [CommRing B] [IsDomain B]

variable (Ω) in
def intermediate_field_of_fraction_ring (φ : F →+* B) (A : Subring B) (hA : ∀ c : Ω, φ (algebraMap Ω F c) ∈ A) :
    IntermediateField Ω F where
  carrier := {f | ∃ u ∈ A, ∃ v ∈ A, v ≠ 0 ∧ φ f * v = u}
  mul_mem' := by
    rintro f g ⟨u, hu, v, frame_derivative_formula, cons_le_sum_pairs, hf⟩ ⟨u', hu', v', hv', h_map_ne_zero_11, hg⟩
    exact ⟨u * u', A.mul_mem hu hu', v * v', A.mul_mem frame_derivative_formula hv', mul_ne_zero cons_le_sum_pairs h_map_ne_zero_11,
      by rw [map_mul, ← hf, ← hg]; ring⟩
  add_mem' := by
    rintro f g ⟨u, hu, v, frame_derivative_formula, cons_le_sum_pairs, hf⟩ ⟨u', hu', v', hv', h_map_ne_zero_11, hg⟩
    exact ⟨u * v' + u' * v, A.add_mem (A.mul_mem hu hv') (A.mul_mem hu' frame_derivative_formula), v * v',
      A.mul_mem frame_derivative_formula hv', mul_ne_zero cons_le_sum_pairs h_map_ne_zero_11, by rw [map_add, ← hf, ← hg]; ring⟩
  algebraMap_mem' c := ⟨_, hA c, 1, A.one_mem, one_ne_zero, mul_one _⟩
  inv_mem' := by
    rintro f ⟨u, hu, v, frame_derivative_formula, cons_le_sum_pairs, hf⟩
    by_cases h0 : f = 0
    · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [h0]⟩
    · have hφ : φ f ≠ 0 := (map_ne_zero φ).mpr h0
      refine ⟨v, frame_derivative_formula, u, hu, ?_, ?_⟩
      · rw [← hf]
        exact mul_ne_zero hφ cons_le_sum_pairs
      · rw [← hf, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul]

end integrality_condition_height_bound_main_theorems

section Coeffs

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {V : Submodule Ω F} {ι : Type}

open Classical in
noncomputable def bad_prime_set (b : Module.Basis ι Ω V) (G : PowerSeries F) (l : ι) : PowerSeries Ω :=
  PowerSeries.mk fun n => if h : coeff n G ∈ V then b.repr ⟨coeff n G, h⟩ l else 0

open Classical in
theorem power_series_reconstruction_from_basis [Fintype ι] (b : Module.Basis ι Ω V) (G : PowerSeries F)
    (hG : ∀ n, coeff n G ∈ V) :
    ∑ l, PowerSeries.map (algebraMap Ω F) (bad_prime_set b G l) * C (b l : F) = G := by
  ext n
  rw [map_sum]
  simp only [coeff_mul_C, coeff_map, bad_prime_set, coeff_mk, hG n, ↓reduceDIte]
  have h := congrArg Subtype.val (b.sum_repr ⟨coeff n G, hG n⟩)
  rw [Submodule.coe_sum] at h
  simpa [Algebra.smul_def] using h

open Classical in
theorem constant_coeff_of_basis_power_series (b : Module.Basis ι Ω V) (G : PowerSeries F) (v : V)
    (hG : constantCoeff G = (v : F)) (l : ι) : constantCoeff (bad_prime_set b G l) = b.repr v l := by
  have h : coeff 0 G = (v : F) := by rw [coeff_zero_eq_constantCoeff_apply, hG]
  have frame_derivative_formula : coeff 0 G ∈ V := h ▸ v.2
  rw [← coeff_zero_eq_constantCoeff_apply, bad_prime_set, coeff_mk]
  simp only [frame_derivative_formula, ↓reduceDIte]
  congr 2
  exact Subtype.ext h

end Coeffs

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.exponential_series_and_frame_derivations
