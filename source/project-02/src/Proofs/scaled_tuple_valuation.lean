import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace scaled_tuple_construction

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def evaluate_point (Y : auxiliary_polynomial_system_height_bound_transcendence L K) (z : K) (hz : z ≠ 0) : auxiliary_polynomial_system_height_bound_transcendence L K where
  M := Y.M + 1 + Y.M
  x := Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x fun i => Y.x i * z
  x_zero := by
    have h : (0 : Fin (Y.M + 1 + (Y.M + 1))) = Fin.castAdd (Y.M + 1) (0 : Fin (Y.M + 1)) := rfl
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) 0 = 1
    rw [h, Fin.append_left, Y.x_zero]
  x_ne := by
    intro j
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) j ≠ 0
    refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
      (motive := fun j => Fin.append Y.x (fun i => Y.x i * z) j ≠ 0) (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact Y.x_ne i
    · rw [Fin.append_right]; exact mul_ne_zero (Y.x_ne i) hz
  adjoin_eq_top_4 := by
    rw [eq_top_iff, ← Y.adjoin_eq_top_4]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
    exact Fin.append_left _ _ i

theorem scaled_tuple_first_half (Y : auxiliary_polynomial_system_height_bound_transcendence L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (evaluate_point Y z hz).x (Fin.castAdd (Y.M + 1) i) = Y.x i :=
  Fin.append_left (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem scaled_tuple_second_half (Y : auxiliary_polynomial_system_height_bound_transcendence L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (evaluate_point Y z hz).x (Fin.natAdd (Y.M + 1) i) = Y.x i * z :=
  Fin.append_right (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem scaled_tuple_valuation_bound (Y : auxiliary_polynomial_system_height_bound_transcendence L K) (z : K) (hz : z ≠ 0) (j : Fin ((evaluate_point Y z hz).M + 1)) :
    ∃ b, Y.local_deriv_bound b ≤ (evaluate_point Y z hz).local_deriv_bound j ∧
      (z ∈ (evaluate_point Y z hz).local_deriv_bound j ∨ z⁻¹ ∈ (evaluate_point Y z hz).local_deriv_bound j) := by
  refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
    (motive := fun j => ∃ b, Y.local_deriv_bound b ≤ (evaluate_point Y z hz).local_deriv_bound j ∧
      (z ∈ (evaluate_point Y z hz).local_deriv_bound j ∨ z⁻¹ ∈ (evaluate_point Y z hz).local_deriv_bound j))
    (fun b => ?_) (fun b => ?_) j
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inl ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
      simp only [scaled_tuple_first_half]
    · refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) b, ?_⟩
      simp only [scaled_tuple_first_half, scaled_tuple_second_half]
      field_simp
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inr ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) i, ?_⟩
      simp only [scaled_tuple_second_half]
      exact mul_div_mul_right _ _ hz
    · refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) b, ?_⟩
      simp only [scaled_tuple_first_half, scaled_tuple_second_half]
      field_simp

end scaled_tuple_construction

theorem scaled_tuple_construction : submodule_filtration_floor_decomposition := by
  intro L K _ _ _ Y T
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Y, fun b => ⟨b, le_rfl⟩, fun b z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a T _ ih =>
    obtain ⟨Y', over_field, hT⟩ := ih
    by_cases h0 : a = 0
    · refine ⟨Y', over_field, fun b z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inl (h0 ▸ zero_mem _)
      · exact hT b z hz
    · refine ⟨scaled_tuple_construction.evaluate_point Y' a h0, fun j => ?_, fun j z hz => ?_⟩
      · obtain ⟨b', hb', -⟩ := scaled_tuple_construction.scaled_tuple_valuation_bound Y' a h0 j
        obtain ⟨b, hb⟩ := over_field b'
        exact ⟨b, hb.trans hb'⟩
      · obtain ⟨b', hb', ha'⟩ := scaled_tuple_construction.scaled_tuple_valuation_bound Y' a h0 j
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ha'
        · exact (hT b' z hz).imp (fun h => hb' h) (fun h => hb' h)

end bounded_height_framework.height_valuation_transfer
