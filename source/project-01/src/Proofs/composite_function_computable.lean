import Proofs.matrix_euclidean_norm
import Proofs.torsion_embedding_isometry
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms_2

open Matrix lattice_embedding_norm_bounds number_field_discriminant_height_bounds

private theorem composite_auxiliary_function_is_computable : Computable composite_auxiliary_function := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := prime_ideal_containment_set.pow (prime_ideal_containment_set.add .id (.const 2)) .id
  have hd : Computable factorial_t_times_t2_pow_t :=
    prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (prime_ideal_containment_set.mul (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 .id) (prime_ideal_containment_set.pow (prime_ideal_containment_set.add (prime_ideal_containment_set.mul .id .id) (.const 1)) .id))
  have hi : Computable two_t_t2_pow_t := prime_ideal_containment_set.pow (prime_ideal_containment_set.add (prime_ideal_containment_set.mul (prime_ideal_containment_set.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable two_m_times_m_factorial := prime_ideal_containment_set.mul (prime_ideal_containment_set.mul (.const 2) hi) (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 hi)
  exact prime_ideal_containment_set.mul (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 .id)
    (prime_ideal_containment_set.pow (prime_ideal_containment_set.add (prime_ideal_containment_set.mul hc (prime_ideal_containment_set.mul .id (prime_ideal_containment_set.mul (prime_ideal_containment_set.mul hd (prime_ideal_containment_set.mul hc hρ)) hρ))) (.const 1)) .id)

theorem cross_file_main_result : bounded_lu_decomposition := by
  refine ⟨fun t => composite_auxiliary_function (t * t), composite_auxiliary_function_is_computable.comp (prime_ideal_containment_set.mul .id .id),
    fun κ _ _ j E t hκ hE hS e he e_anticommutation => ?_⟩
  obtain ⟨F, adjoint, norm⟩ := hE.adjoint_embedding_existence
  have existence_from_bound : F.existence_property_with_lattice_matrix (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (integer_centralizer_subring j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := existence_from_bound.idempotent_factorization_with_adjoint
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext e_anticommutation)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (composite_auxiliary_function (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy => ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

end matrix_quadratic_forms_2
