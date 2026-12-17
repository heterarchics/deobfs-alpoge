import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

theorem opaque_result_2 : auxiliary_prop_2_main_implication := by
  intro wedge_well_defined wedge decompose L K _ _ _ _ p m ω f hX hind nonvanishing_log_representation
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨kernel_nonzero, g, hg, hgi⟩ := hind
  have hT : (PiTensorProduct.tprod K fun _ : Fin m => ω : V.extended_scheme_height_properties.tensor_exterior_power L K p m) ≠ 0 ∧
      f 0 ≠ 0 := by
    have h0 := kernel_nonzero
    simp only [line_chart] at h0
    exact ⟨right_ne_zero_of_smul h0, left_ne_zero_of_smul h0⟩
  have hgf : ∀ i, f i.succ = g i * f 0 := by
    intro i
    have h := hgi i
    simp only [line_chart] at h
    rw [smul_smul] at h
    exact smul_left_injective K hT.1 h
  have hs : (fun i => f i.succ / f 0) = g := funext fun i => by
    rw [hgf, mul_div_cancel_right₀ (g i) hT.2]
  obtain ⟨t, c, y, rfl⟩ := (wedge_well_defined L K p).1 ω
  have hw : ∀ i, submodule_2 L c (fun a => (Fin.cons (g i) (y a) : Fin (p + 1) → K)) = 0 := fun i =>
    wedge L K p m t c y (f 0) (g i) hX hT.2 fun O hO =>
      ⟨nonvanishing_log_representation 0 O hO, by rw [← hgf]; exact nonvanishing_log_representation i.succ O hO⟩
  obtain ⟨a, ha⟩ := (decompose L K p t c y hX).1 g hg hw
  exact ⟨a, by rw [hs]; exact ha⟩

end bounded_height_framework.schanuel_main
