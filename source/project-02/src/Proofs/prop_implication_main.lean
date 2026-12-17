import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem prop_implication_f_main_theorem : prop_implication_f_lattice_reduction_main := by
  intro hA hPa hLP log_ratio_nonneg hC L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b w hw hwu q hq
  obtain ⟨lift, θ, hθ, -⟩ := hPa Ω F C.X
  obtain ⟨d0, -, dft_sum⟩ := hC L Ω t hb C.N b d₀ hs.edge_point.1 hs.edge_point.2 w hw hwu
  have hu := ((hA.mean L Ω t hb).pair_AD_satisfies C.N b).1
  have kronecker_delta_index : w ≠ 0 := by
    rintro rfl
    rw [map_zero, valuation_zero_eq_zero_reduced_basis_valuation] at hwu
    exact hu.ne hwu
  have period_matrix_col0 : b.1 w < 1 := (valuation_pos_iff_lt_one_reduced_basis_valuation ((Valuation.ne_zero_iff _).2 kronecker_delta_index)).1 (hwu ▸ hu)
  have key : ∀ δ : Derivation ℤ Ω Ω, ((∀ c, b.1 (δ c) ≤ b.1 c) ∨ (C.good_function_structure_probabilistic_independence_bounds b ∧ (∀ c, δ (algebraMap L Ω c) = 0) ∧
      ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (δ c) ≤ 1)) → b.1 (θ δ ⟨q, hq⟩) ≤ C.ν 2 b q := fun δ h => by
    obtain ⟨α, ⟨hα, -⟩, -⟩ := lift δ 0
    rw [← hθ δ α hα]
    exact hLP L Ω F t hb hg C b δ α hα h q hq
  have e0 : frame_deriv_sum C.X a₀ q = θ d₀ ⟨q, hq⟩ := hθ d₀ a₀ hs.lift.1 ⟨q, hq⟩
  rw [e0]
  refine ⟨?_, fun i => ?_⟩
  · split_ifs with hG
    · simpa using key ((1 / d₀ w) • d₀) (.inr ⟨hG, fun c => by simp [hs.edge_point.2], fun c hc h => by
        rw [Derivation.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, map_div₀]
        exact div_le_one_of_le₀ (dft_sum c hc h) zero_le⟩)
    · simpa using key ((w / d₀ w) • d₀) (.inl (log_ratio_nonneg L Ω t hb b _ w (fun c => ⟨0, by simp [hs.edge_point.2]⟩) kronecker_delta_index period_matrix_col0
        (by rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ d0])).1)
  · rw [show frame_deriv_sum C.X (a i) q = θ (d i) ⟨q, hq⟩ from hθ _ _ (hs.lift.2 i) ⟨q, hq⟩]
    simpa using key (d i - (d i w / d₀ w) • d₀) (.inl (log_ratio_nonneg L Ω t hb b _ w (fun c => by
      simpa [hs.edge_point.2] using (hs.smooth_number_large_range_existence i).2 c) kronecker_delta_index period_matrix_col0 (by simp [d0])).1)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
