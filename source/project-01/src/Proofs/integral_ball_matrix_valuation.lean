import Proofs.valuation_ball_index

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix
open scoped Classical

namespace index_mul_integral_eq
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def valuation_ring_integral_ball_matrix_valuation (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def matrix_to_integral_ball (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (valuation_ring_integral_ball_matrix_valuation w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma integral_ball_map_matrix_roundtrip (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (valuation_ring_integral_ball_matrix_valuation w).subtype.mapMatrix (matrix_to_integral_ball w M hM) = M := by
  ext i k; rfl

lemma adjugate_entries_bounded (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← integral_ball_map_matrix_roundtrip w M hM, ← RingHom.map_adjugate]
  exact ((matrix_to_integral_ball w M hM).adjugate i k).2

lemma complement_det_nonzero {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : is_integral_matrix w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma unit_matrix_inverse_bounded {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : is_integral_matrix w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact adjugate_entries_bounded w U hU.1 i k

lemma matrix_vec_mul_in_submodule {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ valuation_unit_ball_addsubgroup n w) :
    M *ᵥ y ∈ valuation_unit_ball_addsubgroup n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (valuation_ring_integral_ball_matrix_valuation w).sum_mem fun j _ => (valuation_ring_integral_ball_matrix_valuation w).mul_mem (hM i j) (hy j)

lemma unit_matrix_lattice_iff {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : is_integral_matrix w U) {y : Fin n → F} : U *ᵥ y ∈ valuation_unit_ball_addsubgroup n w ↔ y ∈ valuation_unit_ball_addsubgroup n w := by
  refine ⟨fun h => ?_, matrix_vec_mul_in_submodule hU.1⟩
  have := matrix_vec_mul_in_submodule (unit_matrix_inverse_bounded hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (complement_det_nonzero hU)),
    one_mulVec] at this

end index_mul_integral_eq

open index_mul_integral_eq in
theorem main_theorem_59 : index_mul_integral_eq := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (complement_det_nonzero hU)
  constructor
  · have hpre : valuation_ball_comap_matrix w (U * B) = valuation_ball_comap_matrix w B := by
      ext a
      simp only [valuation_ball_comap_matrix, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact unit_matrix_lattice_iff hU
    show (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w (U * B)) = (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : valuation_ball_comap_matrix w (B * U) = (valuation_ball_comap_matrix w B).comap f := by
      ext a
      simp [valuation_ball_comap_matrix, f, mulVec_mulVec]
    have hint : valuation_unit_ball_addsubgroup n w = (valuation_unit_ball_addsubgroup n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (unit_matrix_lattice_iff hU).symm
    show (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w (B * U)) = (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end bounded_height_framework_2.witt_vector_valuation_filtration
