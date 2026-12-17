import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem conjunction_from_opaque_hypothesis : prop_k_lattice_reduction_core := by
  intro G hG
  constructor
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    have hV := hM.tocompatible_valuation_axioms
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨hz, le⟩ := h1 _ _ (h2 S _ hV i).1
    choose up bound_monotone_exponent h_main_bound_4 using hV.reduced_surjective i
    have key : ∀ f, M.v i f ≤ 1 → M.red i (X.D (up (M.red i f)) / X.D (M.z i)) = M.red i (X.D f / X.D (M.z i)) :=
      fun f hf => by
        rw [hV.cast_zmod_eq_iff_dvd ((le _).trans (bound_monotone_exponent _)) ((le _).trans hf), ← sub_div, ← map_sub]
        exact (le _).trans_lt ((hV.cast_zmod_eq_iff_dvd (bound_monotone_exponent _) hf).1 (h_main_bound_4 _))
    have int : ∀ y, M.v i (X.D (up y) / X.D (M.z i)) ≤ 1 := fun y => (le _).trans (bound_monotone_exponent y)
    let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
      { toFun := fun y => M.red i (X.D (up y) / X.D (M.z i))
        map_add' := fun y y' => by
          have := key _ (hV.v_add_le_one (bound_monotone_exponent y) (bound_monotone_exponent y'))
          rwa [hV.cast_zmod_add _ _ _ (bound_monotone_exponent y) (bound_monotone_exponent y'), h_main_bound_4, h_main_bound_4, map_add, add_div,
            hV.cast_zmod_add _ _ _ (int y) (int y')] at this
        map_smul' := fun c y => by
          have := key (algebraMap L Ω c • up y) (by rw [hV.val_smul_valuation_order_reduction]; exact mul_le_one' (b.b_algebraMap_le_one c) (bound_monotone_exponent y))
          rwa [hV.red_algebraMap_smul (b.b_algebraMap_le_one c) (bound_monotone_exponent y), h_main_bound_4, Derivation.map_smul, smul_div_assoc,
            hV.red_algebraMap_smul (b.b_algebraMap_le_one c) (int y), ← Algebra.smul_def, ← Algebra.smul_def] at this }
      fun y y' => by
        have := key _ (hV.val_mul_le_one (bound_monotone_exponent y) (bound_monotone_exponent y'))
        rwa [hV.cast_zmod_mul _ _ _ (bound_monotone_exponent y) (bound_monotone_exponent y'), h_main_bound_4, h_main_bound_4, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
          mul_div_assoc, mul_div_assoc, hV.cast_zmod_add _ _ _ (hV.val_mul_le_one (bound_monotone_exponent y) (int y')) (hV.val_mul_le_one (bound_monotone_exponent y') (int y)),
          hV.cast_zmod_mul _ _ _ (bound_monotone_exponent y) (int y'), hV.cast_zmod_mul _ _ _ (bound_monotone_exponent y') (int y), h_main_bound_4, h_main_bound_4] at this
    have hx : δ (S.X i).x = 1 := by
      have := key _ (hV.frame i).1
      rwa [(hV.frame i).2, div_self hz, hV.red_one_eq_one] at this
    have e := G.def_X.derivation_scaling_value L _ (S.X i).D δ _ (S.X i).hD
    rw [hx, one_smul] at e
    intro f hf
    rw [← e, reduction_problem_data.scaled_reduction, zpow_one]
    exact (key f hf).symm
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨g, -, existence_of_common_nonzero_element⟩ := h2 S _ hM.tocompatible_valuation_axioms i
    refine ⟨fun f hf hn => ⟨existence_of_common_nonzero_element f hf hn, ?_⟩, g, (h1 _ _ g).1⟩
    have le : ∀ z f, valuation_subring_condition_Frame b.1 (M.v i) z → M.v i f ≤ 1 → M.v i (X.D f) ≤ M.v i (X.D z) := fun z f hz hf => by
      have := ((h1 _ _ hz).2 f).trans hf
      rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using (h1 _ _ hz).1)] at this
    exact le_antisymm (le _ _ g hf) (le _ _ (existence_of_common_nonzero_element f hf hn) g.unit_determinant.le)

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
