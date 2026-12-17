import Proofs.transcendence_degree_bounds_2

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace specialization_ring_hom_algebraic_independence

variable {K F ι : Type} [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F)

theorem aeval_nonvanishing {x : ι → K} {y : ι → F} (hxy : zero_preserving_map x y) {q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : aeval x q ≠ 0 := fun h => hq (hxy q h)

def rational_function_subring_specialization_ring_hom_algebraic_independence (hxy : zero_preserving_map x y) : Subring K where
  carrier := {f | ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    refine ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [div_add_div _ _ (aeval_nonvanishing hxy hq) (aeval_nonvanishing hxy hq')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
def gen_element_of_index_schanuel_main_existence (f : K) : F :=
  if h : ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q then
    aeval y h.choose / aeval y h.choose_spec.choose else 0

theorem specialization_respects_quotients {x : ι → K} {y : ι → F} (hxy : zero_preserving_map x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : gen_element_of_index_schanuel_main_existence x y (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have h : ∃ p' q' : MvPolynomial ι ℤ, aeval y q' ≠ 0 ∧ aeval x p / aeval x q = aeval x p' / aeval x q' :=
    ⟨p, q, hq, rfl⟩
  unfold gen_element_of_index_schanuel_main_existence
  rw [dif_pos h]
  obtain ⟨hq', he⟩ := h.choose_spec.choose_spec
  set p' := h.choose
  set q' := h.choose_spec.choose
  rw [div_eq_div_iff (aeval_nonvanishing hxy hq) (aeval_nonvanishing hxy hq')] at he
  have h0 : aeval y (p * q' - p' * q) = 0 := hxy _ (by rw [map_sub, map_mul, map_mul, he, sub_self])
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  rw [div_eq_div_iff hq' hq]
  exact h0.symm

def eval_int_polynomial_into_ring (hxy : zero_preserving_map x y) : rational_function_subring_specialization_ring_hom_algebraic_independence x y hxy →+* F where
  toFun f := gen_element_of_index_schanuel_main_existence x y f
  map_one' := by
    have h := specialization_respects_quotients (p := 1) (q := 1) hxy (by simp)
    simpa using h
  map_zero' := by
    have h := specialization_respects_quotients (p := 0) (q := 1) hxy (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have h_eq_q : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change gen_element_of_index_schanuel_main_existence x y (aeval x p / aeval x q * (aeval x p' / aeval x q')) =
      gen_element_of_index_schanuel_main_existence x y (aeval x p / aeval x q) * gen_element_of_index_schanuel_main_existence x y (aeval x p' / aeval x q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, specialization_respects_quotients hxy h_eq_q, specialization_respects_quotients hxy hq, specialization_respects_quotients hxy hq',
      map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have h_eq_q : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change gen_element_of_index_schanuel_main_existence x y (aeval x p / aeval x q + aeval x p' / aeval x q') =
      gen_element_of_index_schanuel_main_existence x y (aeval x p / aeval x q) + gen_element_of_index_schanuel_main_existence x y (aeval x p' / aeval x q')
    rw [div_add_div _ _ (aeval_nonvanishing hxy hq) (aeval_nonvanishing hxy hq'), ← map_mul, ← map_mul, ← map_mul,
      ← map_add, specialization_respects_quotients hxy h_eq_q, specialization_respects_quotients hxy hq, specialization_respects_quotients hxy hq', div_add_div _ _ hq hq', map_add,
      map_mul, map_mul, map_mul]

def evaluation_2 (hxy : zero_preserving_map x y) : pointed_stalk_hom K F := ⟨rational_function_subring_specialization_ring_hom_algebraic_independence x y hxy, eval_int_polynomial_into_ring x y hxy⟩

theorem eval_ring_hom_preserves_mv_polynomial_ratio {x : ι → K} {y : ι → F} (hxy : zero_preserving_map x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : (evaluation_2 x y hxy).val (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have hmem : aeval x p / aeval x q ∈ (evaluation_2 x y hxy).A := ⟨p, q, hq, rfl⟩
  rw [pointed_stalk_hom.val, dif_pos hmem]
  exact specialization_respects_quotients hxy hq

theorem pred_comp_dense_in_continuous_functions {x : ι → K} {y : ι → F} (hx : gen x = ⊤) (hxy : zero_preserving_map x y) :
    Subfield.closure ((evaluation_2 x y hxy).A : Set K) = ⊤ := by
  set S := Subfield.closure ((evaluation_2 x y hxy).A : Set K)
  let L : IntermediateField ℚ K := S.toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S q
  have hL : gen x ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    refine Subfield.subset_closure ⟨X b, 1, by simp, by simp⟩
  rw [hx] at hL
  exact eq_top_iff.2 fun f _ => hL (IntermediateField.mem_top (x := f))

end specialization_ring_hom_algebraic_independence

open specialization_ring_hom_algebraic_independence in
theorem field_embedding_extension_holds : specialization_ring_hom_algebraic_independence := by
  intro K F ι _ _ _ _ x y hx hxy
  refine ⟨evaluation_2 x y hxy, fun b => ⟨X b, 1, by simp, by simp⟩, ?_, ?_, pred_comp_dense_in_continuous_functions hx hxy⟩
  · funext b
    have h := eval_ring_hom_preserves_mv_polynomial_ratio (p := X b) (q := 1) hxy (by simp)
    simpa using h
  · rintro _ ⟨p, q, hq, rfl⟩ frame_derivative_formula
    rw [eval_ring_hom_preserves_mv_polynomial_ratio hxy hq] at frame_derivative_formula
    have hp : aeval y p ≠ 0 := fun h => frame_derivative_formula (by rw [h, zero_div])
    exact ⟨q, p, hp, by rw [inv_div]⟩

end bounded_height_framework.transcendence_degree_height_bounds
