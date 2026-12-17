module

public import Mathlib

@[expose] public section

namespace valuation_height_bounds_3

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem eigenvector_implies_trace_zero_anticommutation {G : Subgroup (GL (Fin 2) (ZMod p))}
    (boolean_component_weight : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧
      ∀ h ∈ G, ∃ c : ZMod p, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) :
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  obtain ⟨v, cons_le_sum_pairs, h_v_maps_to_a⟩ := boolean_component_weight
  refine ⟨!![-(v 0 * v 1), v 0 * v 0; -(v 1 * v 1), v 1 * v 0], ?_, ?_, ?_⟩
  · intro h
    apply cons_le_sum_pairs
    have h0 : v 0 * v 0 = 0 := by simpa using congrFun (congrFun h 0) 1
    have h1 : v 1 * v 1 = 0 := by simpa using congrFun (congrFun h 1) 0
    ext i
    fin_cases i <;> simp_all
  · simp [Matrix.trace_fin_two, mul_comm]
  · intro g hg
    obtain ⟨c, hc⟩ := h_v_maps_to_a g hg
    have hd := Matrix.GeneralLinearGroup.det_ne_zero g
    set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    set ψ : Matrix (Fin 2) (Fin 2) (ZMod p) :=
      !![-(v 0 * v 1), v 0 * v 0; -(v 1 * v 1), v 1 * v 0] with hψ
    have weighted_finsupp_sum_def : M 0 0 * v 0 + M 0 1 * v 1 = c * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have E2 : M 1 0 * v 0 + M 1 1 * v 1 = c * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    rw [Matrix.det_fin_two] at hd
    have h_linear_map_2 : M * ψ = c • ψ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hψ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]
      · linear_combination (-v 1) * weighted_finsupp_sum_def
      · linear_combination v 0 * weighted_finsupp_sum_def
      · linear_combination (-v 1) * E2
      · linear_combination v 0 * E2
    have h_weighted_norm_bound : c • (ψ * M) = (M 0 0 * M 1 1 - M 0 1 * M 1 0) • ψ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hψ, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · linear_combination v 0 * (-M 1 0 * weighted_finsupp_sum_def + M 0 0 * E2)
      · linear_combination v 0 * (-M 1 1 * weighted_finsupp_sum_def + M 0 1 * E2)
      · linear_combination v 1 * (-M 1 0 * weighted_finsupp_sum_def + M 0 0 * E2)
      · linear_combination v 1 * (-M 1 1 * weighted_finsupp_sum_def + M 0 1 * E2)
    refine ⟨c ^ 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹, ?_⟩
    rw [h_linear_map_2, mul_comm, ← smul_smul, pow_two, ← smul_smul, h_weighted_norm_bound, smul_smul, smul_smul,
      mul_right_comm, inv_mul_cancel₀ hd, one_mul]

end valuation_height_bounds_3
