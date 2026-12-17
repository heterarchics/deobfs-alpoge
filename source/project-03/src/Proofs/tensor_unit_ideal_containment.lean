module
public import Proofs.ideal_flat_base_transfer
public import Proofs.homogeneous_laurent_eval

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]

private theorem tensor_map_unit_tensor_eq_inverse_times_unit {y : ι → K} (hy : ∀ a, y a ≠ 0) (o c a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (gen_algebra_inclusion_hom B y c)
        ((1 : T) ⊗ₜ[B] (⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ : adjoin_subalgebra B y c)) =
      ((tensor_right_unit B T hy o c)⁻¹ * tensor_right_unit B T hy o a : (T ⊗[B] normalized_weyl_element B y)ˣ) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensor_right_unit, tensor_right_unit, ← map_inv,
    ← map_mul, Units.coe_map]
  change _ = (1 : T) ⊗ₜ[B] _
  congr 1
  ext
  simp [gen_algebra_inclusion_hom, ratio_is_unit, mul_comm (y o / y c), div_mul_div_cancel₀ (hy o)]

private theorem tensor_map_unit_tensor_eq_unit {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (gen_algebra_inclusion_hom B y o)
        ((1 : T) ⊗ₜ[B] (⟨_, ratio_in_valuation_ring_graded_localization_algebra y a o⟩ : adjoin_subalgebra B y o)) = tensor_right_unit B T hy o a := by
  rfl

theorem implication_chain_to_containment_instance : implication_chain_to_containment := by
  intro hk hh hm B K ι T _ _ _ _ _ y hy o hg hc
  refine ⟨fun G hG => ?_, fun d G hG h0 c => ?_⟩
  · have h := congrArg (Algebra.TensorProduct.map (AlgHom.id T T) (gen_algebra_inclusion_hom B y o))
      (RingHom.mem_ker.1 ((hk B K ι T y o hy hg).ge (Ideal.mem_sup_left hG)))
    rw [comp_aeval_apply, map_zero] at h
    simpa only [tensor_map_unit_tensor_eq_unit hy] using h
  · have h : aeval (fun a => (1 : T) ⊗ₜ[B] (⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ : adjoin_subalgebra B y c)) G = 0 := by
      refine hc c ?_
      rw [comp_aeval_apply, map_zero]
      simp only [tensor_map_unit_tensor_eq_inverse_times_unit hy o c, Units.val_mul]
      rw [aeval_homogeneous_scaling_weighted_dehomogenization_cone hG, h0, mul_zero]
    have hG' := (hk B K ι T y c hy hg).le (RingHom.mem_ker.2 h)
    refine hh T ι _ c d G (hm B T ι (algebraMap B T) (kernel_eval_hom B y) fun H hH m => ?_) hG hG'
    exact RingHom.mem_ker.2 (hg H (RingHom.mem_ker.1 hH) m)

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
