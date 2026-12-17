module
public import Proofs.rational_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Matrix
open Fintype (card)

namespace cramer_rule_determinant

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem det_aeval_commute (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem update_col_preserves_degree_bound {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, bounded_height_number_field_conditions g (M i k)) (hb : ∀ i, bounded_height_number_field_conditions g (b i)) (i k : ι) :
    bounded_height_number_field_conditions g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem height_matrix_det_bound (hL : polynomial_l1_norm_height) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (hM : ∀ i k, bounded_height_number_field_conditions g (M i k)) :
    bounded_height_number_field_conditions ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem complement_det_nonzero (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, ratio_le_sum_cross, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact ratio_le_sum_cross (hA v hAv)

theorem cramer_rule_determinant_2 (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end cramer_rule_determinant

open cramer_rule_determinant in
theorem is_proved : cramer_rule_determinant := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, height_matrix_det_bound hL _ (update_col_preserves_degree_bound M b j hM hb), height_matrix_det_bound hL M hM, ?_, ?_⟩
  · rw [det_aeval_commute]
    exact complement_det_nonzero A hA
  · rw [det_aeval_commute, det_aeval_commute, Matrix.map_updateCol]
    exact cramer_rule_determinant_2 A _ y hA (by rw [hmul]; ext i; exact hy i) j

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
