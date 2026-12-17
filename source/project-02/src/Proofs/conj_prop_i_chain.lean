import Proofs.finrank_zero_module

namespace bounded_height_framework.reduced_basis_valuation

theorem conj_prop_i_holds : conj_prop_h := by
  intro hR1 intro_var h_intro_121 hN hI hL hC k F _ _ _ _ Φ E
  obtain ⟨γ, hγ⟩ := hR1 k F
  have h0 := (hγ 0).2
  rw [intro_var k F Φ 0, sub_zero, frame_zero_finrank_one hN hI hC] at h0
  have hd : (0 : divisor_data k F).degree_2 = 0 := by unfold divisor_data.degree_2; simp
  rw [hd] at h0
  have hg : (genus_2 k F : ℤ) = γ := by
    unfold genus_2
    rw [h_intro_121 k F Φ]
    push_cast at h0
    linarith
  have hE := (hγ E).2
  rw [intro_var k F Φ E] at hE
  rw [hg]
  exact hE

end bounded_height_framework.reduced_basis_valuation
