module
public import Proofs.kahler_differential_basis

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework_2.graded_localization_algebra

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem minor_cofactor_expansion_identity (P : structure_data_graded_localization_algebra B ν g y) (E E' : Fin g → ν) (j : Fin g)
    (v : Fin g → K) :
    algebraMap B K (P.minor E) * ∑ k, P.coefficient_def E' j k * v k =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) *
        ∑ k, P.coefficient_def E i k * v k := by
  calc algebraMap B K (P.minor E) * ∑ k, P.coefficient_def E' j k * v k
      = ∑ k, P.coefficient_def E' j k * (algebraMap B K (P.minor E) • v) k := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (∑ k, P.coefficient_def E i k * v k) * ∑ k, P.coefficient_def E' j k * P.grading_map (E i) k := by
        rw [P.minor_scalar_vector_decomposition]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [P.cofactor_minor_expansion, mul_comm]

private theorem cofactor_as_adjugate_times_volume (P : structure_data_graded_localization_algebra B ν g y) (E : Fin g → ν) (i k : Fin g) :
    P.coefficient_def E i k = P.volume * (Matrix.of fun i j => P.grading_map (E i) j).adjugate k i := by
  rw [Matrix.adjugate_apply]
  rfl

theorem main_result_117 : minor_determinant_identities := by
  intro B K ι ν _ _ _ g y P hinj
  refine ⟨fun E E' j f => ?_, fun E E' j e => hinj ?_, fun E i j => hinj ?_, fun E E' => hinj ?_⟩
  · have hf : ∀ E i, P.field E i f = ∑ k, P.coefficient_def E i k * P.deriv k f := fun E i => by
      rw [P.field_as_updated_determinant, P.cofactor_expansion_row_update]
    simpa only [hf] using minor_cofactor_expansion_identity P E E' j fun k => P.deriv k f
  · simpa only [map_mul, map_sum, P.cofactor_minor_expansion] using
      minor_cofactor_expansion_identity P E E' j (P.grading_map e)
  · split_ifs with h
    · rw [h, Function.update_eq_self]
    · rw [map_zero, P.minor_determinant_eq]
      refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
      ext k
      simp [Function.update_of_ne h, Function.update_self]
  · rcases g with _ | n
    · simp [Subsingleton.elim E E']
    set A := Matrix.of fun i j => P.grading_map (E i) j
    set A' := Matrix.of fun i j => P.grading_map (E' i) j
    have hM : (algebraMap B K).mapMatrix (Matrix.of fun b i => P.minor (Function.update E' b (E i)))
        = (P.volume • A'.adjugate.transpose) * A.transpose := by
      ext b i
      simp [Matrix.mul_apply, ← P.cofactor_minor_expansion, cofactor_as_adjugate_times_volume, A, A',
        mul_assoc]
    simp only [map_mul, map_pow, RingHom.map_det, hM, Matrix.det_mul, Matrix.det_smul,
      Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, P.minor_determinant_eq]
    simp only [A, A', Nat.add_sub_cancel]
    ring

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
