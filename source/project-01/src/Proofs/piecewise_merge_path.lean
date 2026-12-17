module

public import Proofs.circuit_complexity_encoding_2

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)

def parametrized_family_existence (A B : 𝓛.symmetric_positive_definite_imaginary) (t : Fin (𝓛.H + 2)) : 𝓛.symmetric_positive_definite_imaginary := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma second_component_agreement (c : Fin (𝓛.H + 1)) (s s' : 𝓛.symmetric_positive_definite_imaginary) :
    (𝓛.succ_above_equiv c s).2 = (𝓛.succ_above_equiv c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma piecewise_merge_uniqueness (A B : 𝓛.symmetric_positive_definite_imaginary) (sg : Fin (𝓛.H + 2) → 𝓛.symmetric_positive_definite_imaginary) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.succ_above_equiv c (sg c.castSucc)).2 = (𝓛.succ_above_equiv c (sg c.succ)).2) ↔ sg = 𝓛.parametrized_family_existence A B := by
  simp only [second_component_agreement]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold parametrized_family_existence
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [parametrized_family_existence]
    · funext g p; simp [parametrized_family_existence, p.1.1.2]
    · have kernel_nonzero := Fin.val_ne_of_ne hp
      simp only [parametrized_family_existence, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma piecewise_merge_first_component_castSucc (A B : 𝓛.symmetric_positive_definite_imaginary) (c : Fin (𝓛.H + 1)) :
    (𝓛.succ_above_equiv c (𝓛.parametrized_family_existence A B c.castSucc)).1 = (𝓛.succ_above_equiv c A).1 := by
  funext g p; simp [succ_above_equiv, parametrized_family_existence]

lemma piecewise_merge_first_component_succ (A B : 𝓛.symmetric_positive_definite_imaginary) (c : Fin (𝓛.H + 1)) :
    (𝓛.succ_above_equiv c (𝓛.parametrized_family_existence A B c.succ)).1 = (𝓛.succ_above_equiv c B).1 := by
  funext g p; simp [succ_above_equiv, parametrized_family_existence]

lemma path_sum_collapse (A B : 𝓛.symmetric_positive_definite_imaginary) (G : Fin (𝓛.H + 1) → 𝓛.type_f → 𝓛.type_f → weight_data) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.symmetric_positive_definite_imaginary, is_unit_of_is_unit_submodule (sg 0 = A) * is_unit_of_is_unit_submodule (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.succ_above_equiv c (sg c.castSucc)).1 (𝓛.succ_above_equiv c (sg c.succ)).1 *
        is_unit_of_is_unit_submodule ((𝓛.succ_above_equiv c (sg c.castSucc)).2 = (𝓛.succ_above_equiv c (sg c.succ)).2) =
      ∏ c, G c (𝓛.succ_above_equiv c A).1 (𝓛.succ_above_equiv c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.symmetric_positive_definite_imaginary, is_unit_of_is_unit_submodule (sg 0 = A) * is_unit_of_is_unit_submodule (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.succ_above_equiv c (sg c.castSucc)).1 (𝓛.succ_above_equiv c (sg c.succ)).1 *
        is_unit_of_is_unit_submodule ((𝓛.succ_above_equiv c (sg c.castSucc)).2 = (𝓛.succ_above_equiv c (sg c.succ)).2) =
      is_unit_of_is_unit_submodule (sg = 𝓛.parametrized_family_existence A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.succ_above_equiv c (sg c.castSucc)).1 (𝓛.succ_above_equiv c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prod_ite_eq_ite_all, prop_to_field_indicator_mul, mul_comm (∏ c, _), ← mul_assoc, prop_to_field_indicator_mul,
      prop_to_field_indicator_iff (𝓛.piecewise_merge_uniqueness A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum_ite_eq_right]
  simp only [piecewise_merge_first_component_castSucc, piecewise_merge_first_component_succ]
end complex_structure_circuit_complexity_encoding

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
