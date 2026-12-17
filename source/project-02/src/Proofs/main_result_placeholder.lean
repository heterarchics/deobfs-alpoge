import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem main_result_one : prop_g_valuation_axioms_to_ring_characterization := by
  intro hM hA hC hR hP k F E _ _ _ _ _ _ _ _ _ _ Q f hf
  have hz := (Q.restrict_2 F).valuation_uniformizer_val hP
  have norm_nonneg_z : (Q.restrict_2 F).frame_K_of_other_place ≠ 0 := (Q.restrict_2 F).valuation_uniformizer_is_nonzero hP
  obtain ⟨z, z_def⟩ : ∃ z, z = (Q.restrict_2 F).frame_K_of_other_place := ⟨_, rfl⟩
  rw [← z_def] at hz norm_nonneg_z
  have h_t2_in_e : ∀ a : F, a ∈ (Q.restrict_2 F).R → algebraMap F E a ∈ Q.R := fun a ha =>
    ValuationSubring.mem_comap.mp ha
  have order_ne_top : ∀ a : F, a ≠ 0 → (Q.restrict_2 F).to_fin_conversion a = 0 → Q.to_fin_conversion (algebraMap F E a) = 0 := by
    intro a ha h0
    have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).mpr ha
    have h1 : a ∈ (Q.restrict_2 F).R := (hR k F _ a).mpr (Or.inr (by omega))
    have h2 : a⁻¹ ∈ (Q.restrict_2 F).R :=
      (hR k F _ a⁻¹).mpr (Or.inr (by rw [(Q.restrict_2 F).valuation_inv_negates hM ha]; omega))
    have g1 := ((hR k E Q _).mp (h_t2_in_e a h1)).resolve_left ha'
    have g2 := ((hR k E Q _).mp (h_t2_in_e _ h2)).resolve_left (by simpa using ha')
    rw [map_inv₀, Q.valuation_inv_negates hM ha'] at g2
    omega
  have h_z_bounded : 0 ≤ Q.to_fin_conversion (algebraMap F E z) := by
    have h1 : z ∈ (Q.restrict_2 F).R := (hR k F _ z).mpr (Or.inr (by omega))
    exact ((hR k E Q _).mp (h_t2_in_e z h1)).resolve_left ((map_ne_zero _).mpr norm_nonneg_z)
  have hfu : f = z ^ ((Q.restrict_2 F).to_fin_conversion f) * (f * z ^ (-(Q.restrict_2 F).to_fin_conversion f)) := by
    rw [← mul_assoc, mul_comm (z ^ _) f, mul_assoc, ← zpow_add₀ norm_nonneg_z, add_neg_cancel, zpow_zero, mul_one]
  have hu0 : f * z ^ (-(Q.restrict_2 F).to_fin_conversion f) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ norm_nonneg_z)
  have height_bounded_of_strict : (Q.restrict_2 F).to_fin_conversion (f * z ^ (-(Q.restrict_2 F).to_fin_conversion f)) = 0 := by
    rw [hM k F _ _ _ hf (zpow_ne_zero _ norm_nonneg_z), (Q.restrict_2 F).valuation_int_pow_scales hM norm_nonneg_z, hz]
    ring
  have h_e_eq_zero := order_ne_top _ hu0 height_bounded_of_strict
  unfold valuation_subring_data_reduced_basis_valuation.restricted_degree
  rw [← z_def, Int.toNat_of_nonneg h_z_bounded]
  conv_lhs => rw [hfu]
  rw [map_mul, map_zpow₀, hM k E Q _ _ (zpow_ne_zero _ ((map_ne_zero _).mpr norm_nonneg_z)) ((map_ne_zero _).mpr hu0),
    Q.valuation_int_pow_scales hM ((map_ne_zero _).mpr norm_nonneg_z), h_e_eq_zero]
  ring

end bounded_height_framework.reduced_basis_valuation
