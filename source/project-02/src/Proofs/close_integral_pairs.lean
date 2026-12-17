module
public import Proofs.valuation_ring_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace close_integral_pairs

theorem valuation_aeval_close {E k σ : Type} [Field E] [CommRing k] [Algebra k E] (O : ValuationSubring E)
    (q : MvPolynomial σ k) (hq : ∀ α, algebraMap k E (q.coeff α) ∈ O) {x y : σ → E} (hx : ∀ i, x i ∈ O)
    (hy : ∀ i, y i ∈ O) (hxy : ∀ i, O.valuation (x i - y i) < 1) :
    O.valuation (aeval x q - aeval y q) < 1 := by
  classical
  have key : ∀ (z : σ → E) (hz : ∀ i, z i ∈ O), aeval z q = O.subtype
      (∑ m ∈ q.support, (⟨algebraMap k E (q.coeff m), hq m⟩ : O) * ∏ i ∈ m.support, (⟨z i, hz i⟩ : O) ^ m i) := by
    intro z hz
    simp only [map_sum, map_mul, map_prod, map_pow, ValuationSubring.coe_subtype]
    rw [aeval_def, eval₂_eq]
  have hres : ∀ i, IsLocalRing.residue O ⟨x i, hx i⟩ = IsLocalRing.residue O ⟨y i, hy i⟩ := fun i => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    exact hxy i
  rw [key x hx, key y hy, ← map_sub, ValuationSubring.coe_subtype]
  refine (O.valuation_lt_one_iff _).1 ?_
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  simp only [map_sum, map_mul, map_prod, map_pow, hres]

variable {S : number_field_setup} {O : ValuationSubring S.E}

theorem integral_transfer_under_close {x y : Fin (S.r + 1) → S.E} (hx : S.integral_unital_tuple O x)
    (hxy : ∀ l, O.valuation (x l - y l) < 1) : S.integral_unital_tuple O y := by
  obtain ⟨h_x_ne_zero, o, ho, hxo⟩ := hx
  have hy : ∀ l, y l = x l - (x l - y l) := fun l => by ring
  refine ⟨fun l => ?_, o, ho, ?_⟩
  · rw [hy l, ← O.valuation_le_one_iff]
    exact Valuation.map_sub_le _ ((O.valuation_le_one_iff _).2 (h_x_ne_zero l)) (hxy l).le
  · rw [hy o, Valuation.map_sub_eq_of_lt_left _ (by rw [hxo]; exact hxy o), hxo]

theorem nonzero_coordinate_exists_close_integral_pairs {x : Fin (S.r + 1) → S.E} (hx : S.integral_unital_tuple O x) : ∃ l, x l ≠ 0 := by
  obtain ⟨-, o, -, hxo⟩ := hx
  exact ⟨o, fun h => by simp [h] at hxo⟩

theorem difference_vanishes_on_law {p q : S.G.pointed_stalk_hom S.E} {x y} (hp : p.compatibility_condition_extension_data_boundedness x) (hq : q.compatibility_condition_extension_data_boundedness y) {j : Fin S.G.n}
    (h : S.integral_unital_tuple O fun l => aeval (Sum.elim x y) (S.G.law j l)) :
    (p - q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  obtain ⟨l, hl⟩ := nonzero_coordinate_exists_close_integral_pairs h
  exact S.G.sound _ p q x y hp hq j l hl

theorem integral_implies_relation_close_integral_pairs {p : S.G.pointed_stalk_hom S.E} (hp : S.Integral O p) : S.congruent_mod_lattice_matrix_quadratic_forms_3 O p p := by
  obtain ⟨x, hx, hxp⟩ := hp
  exact ⟨x, x, hx, hx, hxp, fun l => by simp⟩

theorem relation_symmetric_close_integral_pairs {p q : S.G.pointed_stalk_hom S.E} (h : S.congruent_mod_lattice_matrix_quadratic_forms_3 O p q) : S.congruent_mod_lattice_matrix_quadratic_forms_3 O q p := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := h
  exact ⟨y, x, hy, hx, integral_transfer_under_close hxp hxy, fun l => by rw [Valuation.map_sub_swap]; exact hxy l⟩

theorem relation_implies_integral {p q : S.G.pointed_stalk_hom S.E} (h : S.congruent_mod_lattice_matrix_quadratic_forms_3 O p q) : S.Integral O p := by
  obtain ⟨x, -, hx, -, hxp, -⟩ := h
  exact ⟨x, hx, hxp⟩

theorem relation_respects_subtraction (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) {p p' q q' : S.G.pointed_stalk_hom S.E} (hp : S.congruent_mod_lattice_matrix_quadratic_forms_3 O p p')
    (hq : S.congruent_mod_lattice_matrix_quadratic_forms_3 O q q') : S.congruent_mod_lattice_matrix_quadratic_forms_3 O (p - q) (p' - q') := by
  obtain ⟨x, x', hx, hx', hxp, hxx⟩ := hp
  obtain ⟨y, y', hy, hy', hyp, h_eval_pair⟩ := hq
  obtain ⟨j, hj⟩ := hO.2.2 p q x y hx hy hxp hyp
  have integral_transfer := integral_transfer_under_close hxp hxx
  have h_integral_transfer := integral_transfer_under_close hyp h_eval_pair
  have h_approx_bound_7 : ∀ l, O.valuation (aeval (Sum.elim x y) (S.G.law j l) - aeval (Sum.elim x' y') (S.G.law j l)) < 1 :=
    fun l => valuation_aeval_close O _ (fun α => hO.1 j l α) (fun s => by cases s <;> simp [hxp.1, hyp.1])
      (fun s => by cases s <;> simp [integral_transfer.1, h_integral_transfer.1]) (fun s => by cases s <;> simp [hxx, h_eval_pair])
  exact ⟨_, _, difference_vanishes_on_law hx hy hj, difference_vanishes_on_law hx' hy' (integral_transfer_under_close hj h_approx_bound_7), hj, h_approx_bound_7⟩

theorem integral_sub_close_integral_pairs (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) {p q : S.G.pointed_stalk_hom S.E} (hp : S.Integral O p) (hq : S.Integral O q) :
    S.Integral O (p - q) :=
  relation_implies_integral (relation_respects_subtraction hO (integral_implies_relation_close_integral_pairs hp) (integral_implies_relation_close_integral_pairs hq))

end close_integral_pairs

open close_integral_pairs in
theorem integral_sub_instance : close_integral_pairs := by
  intro S O hO
  have h0 : S.congruent_mod_lattice_matrix_quadratic_forms_3 O 0 0 := integral_implies_relation_close_integral_pairs hO.2.1
  refine ⟨AddSubgroup.ofSub {p | S.Integral O p} ⟨0, hO.2.1⟩ fun p hp q hq => ?_,
    AddSubgroup.ofSub {p | S.congruent_mod_lattice_matrix_quadratic_forms_3 O p 0} ⟨0, h0⟩ fun p hp q hq => ?_,
    fun p => Iff.rfl, fun p => Iff.rfl, fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [sub_eq_add_neg] using integral_sub_close_integral_pairs hO hp hq
  · simpa [sub_eq_add_neg] using relation_respects_subtraction hO hp hq
  · have h' := relation_respects_subtraction hO (integral_implies_relation_close_integral_pairs (S := S) hp) h
    simp only [sub_sub_cancel, sub_zero] at h'
    exact relation_symmetric_close_integral_pairs h'
  · have h' := relation_respects_subtraction hO h (integral_implies_relation_close_integral_pairs (S := S) hq)
    rw [sub_self] at h'
    exact h'

end valuation_height_bounds_3.derivation_height_main
