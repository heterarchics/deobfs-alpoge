module
public import Proofs.ideal_flat_base_transfer
public import Proofs.homogeneous_laurent_eval

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework_2.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
  {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι)

private theorem aeval_map_homogeneous_tensor {m : ℕ} {G : MvPolynomial ι B} (hG : G.IsHomogeneous m) :
    aeval (fun a => (tensor_right_unit B T hy o a : T ⊗[B] normalized_weyl_element B y)) (map (algebraMap B T) G) =
      1 ⊗ₜ graded_component_map_valuation_ring_division_transfer B y o m ⟨aeval y G, graded_piece_iff_homogeneous_aeval.2 ⟨G, hG, rfl⟩⟩ := by
  rw [aeval_map_algebraMap, ← Algebra.TensorProduct.includeRight_apply (R := B) (A := T)]
  refine ((comp_aeval_apply (f := fun a => (ratio_is_unit B hy o a : normalized_weyl_element B y)) _ G).symm.trans ?_)
  congr 1
  refine Subtype.ext ?_
  rw [← Subalgebra.coe_val, comp_aeval_apply]
  change aeval (fun a => y a / y o) G = aeval y G / y o ^ m
  simp_rw [div_eq_inv_mul, aeval_homogeneous_scaling_weighted_dehomogenization_cone hG, inv_pow]

private theorem range_base_change_characterization (m : ℕ) (z : T ⊗[B] normalized_weyl_element B y) :
    z ∈ LinearMap.range ((graded_component_map_valuation_ring_division_transfer B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (tensor_right_unit B T hy o a : T ⊗[B] normalized_weyl_element B y)) G = z := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul t s =>
      obtain ⟨_, hs⟩ := s
      obtain ⟨G, hG, rfl⟩ := graded_piece_iff_homogeneous_aeval.1 hs
      refine ⟨C t * map (algebraMap B T) G, (hG.map _).C_mul t, ?_⟩
      rw [map_mul, aeval_C, aeval_map_homogeneous_tensor hy o hG, LinearMap.baseChange_tmul,
        ← Algebra.smul_def, smul_tmul', smul_eq_mul, mul_one]
    | add w w' hw hw' =>
      obtain ⟨G, hG, h_poly_weight_bounded⟩ := hw
      obtain ⟨G', hG', hg'_prop⟩ := hw'
      exact ⟨G + G', hG.add hG', by rw [map_add, h_poly_weight_bounded, hg'_prop, map_add]⟩
  · rintro ⟨G, hG, rfl⟩
    rw [G.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hm : (monomial d (1 : B)).IsHomogeneous m := isHomogeneous_monomial 1 <| by
      rw [Finsupp.degree_eq_weight_one]
      exact hG (mem_support_iff.1 hd)
    rw [← mul_one (G.coeff d), ← C_mul_monomial, map_mul, aeval_C, ← map_one (algebraMap B T),
      ← map_monomial, aeval_map_homogeneous_tensor hy o hm, ← Algebra.smul_def, smul_tmul', smul_eq_mul,
      mul_one, ← LinearMap.baseChange_tmul]
    exact LinearMap.mem_range_self _ _

theorem range_characterization_unit_scaling : range_characterization_and_unit_scaling := by
  intro B K ι T _ _ _ _ _ y hy o m z
  refine ⟨range_base_change_characterization hy o m z, fun hz c => ?_⟩
  obtain ⟨G, hG, rfl⟩ := (range_base_change_characterization hy o m z).1 hz
  rw [← aeval_homogeneous_scaling_weighted_dehomogenization_cone hG, ratio_subalgebra_descent_data_frobenius_lifting, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, by simp [mul_comm]⟩

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
