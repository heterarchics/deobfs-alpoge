module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

open diophantine_approximation_height_bounds Matrix
open scoped Classical

namespace algebraic_gamma_existence

theorem stabilizer_eigenvector_property {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p}
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hν : ν ≠ 0) (hg : g ∈ eigenspace_of_vector ν) (hu : IsUnit g) :
    ∃ c : ZMod p, c ≠ 0 ∧ ν ᵥ* g = c • ν := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_, hc⟩
  rintro rfl
  obtain ⟨w, rfl⟩ := hu
  apply hν
  have h0 : ν ᵥ* (w * w⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ).val = 0 := by
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, hc, zero_smul, Matrix.zero_vecMul]
  simpa using h0

theorem sum_invariance_under_nonzero_scalar {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M] (ν : Fin 2 → ZMod p)
    (c : ZMod p) (hc : c ≠ 0) (f : (Fin 2 → ZMod p) → M) :
    ∑ t : ZMod p, f (t • c • ν) = ∑ t : ZMod p, f (t • ν) := by
  refine Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun t => ?_
  simp [smul_smul]

end algebraic_gamma_existence

open algebraic_gamma_existence in
theorem sum_invariance_under_nonzero_scalar_named : algebraic_gamma_existence := by
  intro p _ L j Λ ν h hν hG
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hG
  set s : hypothesis_bundle_discriminant_height_main := ∑ t : ZMod p, (6 * x h (t • ν) ^ 2 - (u : hypothesis_bundle_discriminant_height_main) / 2) with h_s_def
  have hs : s ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro σ h_sigma_f_alg_map
    obtain ⟨g, hgA, hgu, hg⟩ := hσ σ h_sigma_f_alg_map
    obtain ⟨c, hc, h_stabilizer_eigenvalue⟩ := stabilizer_eigenvector_property hν hgA hgu
    have h_sigma_property_2 : σ (u : hypothesis_bundle_discriminant_height_main) = u := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h_sigma_f_alg_map _ u.2
    have h_val_ge_one : ∀ t : ZMod p, σ (x h (t • ν)) = x h (t • c • ν) := fun t => by
      rw [(hg h _).1, Matrix.smul_vecMul, h_stabilizer_eigenvalue]
    simp only [h_s_def, map_sum, map_sub, map_mul, map_pow, map_div₀, map_ofNat, h_sigma_property_2, h_val_ge_one]
    exact sum_invariance_under_nonzero_scalar ν c hc fun a => 6 * x h a ^ 2 - (u : hypothesis_bundle_discriminant_height_main) / 2
  refine ⟨⟨s, hs⟩, ?_⟩
  simp only [h_s_def]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(hxy h _).1, hu]
  rfl

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
