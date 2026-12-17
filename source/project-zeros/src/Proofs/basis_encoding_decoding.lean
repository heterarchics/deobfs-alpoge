module
public import Proofs.coordinate_box_fiber

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace additive_combinatorics_sieve.Field
namespace encoding_decoding_and_field_inequality

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

def encoding_pair (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : vec_mod_q D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (lift_vec_to_O b x), quotient_by_omega Ω x)

def division_by_element (π u : 𝓞 L) : 𝓞 L := if h : ∃ w, u = π * w then h.choose else 0

def basis_reconstruct_scaled (b : Module.Basis D ℤ (𝓞 L)) (Ω : ℕ) (u : D → ℕ) : 𝓞 L :=
  b.equivFun.symm fun j => ((Ω * u j : ℕ) : ℤ)

def corner_pair (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ)
    (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : 𝓞 L :=
  basis_reconstruct_scaled b Ω r.2 + rep (r.1 - Ideal.Quotient.mk 𝔫 (basis_reconstruct_scaled b Ω r.2))

def int_vec_to_nat_vec_swap {𝔫 : Ideal (𝓞 L)} (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (l.2, fun j => (l.1 j).toNat)

def nat_vec_to_int_vec_swap {𝔫 : Ideal (𝓞 L)} (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => (r.2 j : ℤ), r.1)

def decode_element (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ) (π : 𝓞 L) {q : ℕ}
    (x : vec_mod_q D q) : 𝓞 L :=
  division_by_element π (lift_vec_to_O b x - corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω x))

namespace encode_decode_roundtrip_correctness

theorem div_mul_cancel_2 {π : 𝓞 L} (hπ : π ≠ 0) (w : 𝓞 L) : division_by_element π (π * w) = w := by
  have h : ∃ w', π * w = π * w' := ⟨w, rfl⟩
  unfold division_by_element
  rw [dif_pos h]
  exact (mul_left_cancel₀ hπ h.choose_spec).symm

theorem repr_equivFun_symm (b : Module.Basis D ℤ (𝓞 L)) (f : D → ℤ) (j : D) :
    b.repr (b.equivFun.symm f) j = f j := by
  have h := congrFun (b.equivFun.apply_symm_apply f) j
  rwa [Module.Basis.equivFun_apply] at h

theorem repr_roundtrip_mod_q {is_clearable_by_scaling : ℕ} [NeZero is_clearable_by_scaling] (b : Module.Basis D ℤ (𝓞 L)) (v : 𝓞 L)
    (boolean_component_weight : ∀ j, 0 ≤ b.repr v j ∧ b.repr v j < is_clearable_by_scaling) : lift_vec_to_O b (basis_repr_to_zmod b is_clearable_by_scaling v) = v := by
  apply b.ext_elem
  intro j
  rw [basis_repr_rounding]
  show (((b.repr v j : ℤ) : ZMod is_clearable_by_scaling).val : ℤ) = b.repr v j
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (boolean_component_weight j).1 (boolean_component_weight j).2

theorem lift_coefficient_bound_encode_decode_roundtrip_correctness (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} {t : ℕ}
    (h_basis_repr_bound : ∀ r, basis_repr_max_nat_abs b (rep r) ≤ t) (Ω : ℕ) (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) (j : D) :
    (Ω : ℤ) * r.2 j - t ≤ b.repr (corner_pair b 𝔫 rep Ω r) j ∧
      b.repr (corner_pair b 𝔫 rep Ω r) j ≤ (Ω : ℤ) * r.2 j + t := by
  have hc : b.repr (corner_pair b 𝔫 rep Ω r) j = (Ω : ℤ) * r.2 j +
      b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (basis_reconstruct_scaled b Ω r.2))) j := by
    unfold corner_pair
    simp only [map_add, Finsupp.add_apply]
    congr 1
    unfold basis_reconstruct_scaled
    rw [repr_equivFun_symm]
    exact Nat.cast_mul _ _
  have hn : (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (basis_reconstruct_scaled b Ω r.2))) j).natAbs ≤ t :=
    (Finset.le_sup (f := fun i => (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (basis_reconstruct_scaled b Ω r.2))) i).natAbs)
      (Finset.mem_univ j)).trans (h_basis_repr_bound _)
  have ha := abs_le.mp (show |b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (basis_reconstruct_scaled b Ω r.2))) j| ≤ (t : ℤ) by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
  rw [hc]
  constructor <;> linarith [ha.1, ha.2]

end encode_decode_roundtrip_correctness

theorem main_correctness (b : Module.Basis D ℤ (𝓞 L)) {π : 𝓞 L} (hπ : π ≠ 0) {𝔫 : Ideal (𝓞 L)}
    (h_ideal_le_span : 𝔫 ≤ Ideal.span {π}) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} (hrep : ∀ r, Ideal.Quotient.mk 𝔫 (rep r) = r) {t : ℕ}
    (h_basis_repr_bound : ∀ r, basis_repr_max_nat_abs b (rep r) ≤ t) {Ω : ℕ} (sym_implies : 1 ≤ Ω) {q is_clearable_by_scaling : ℕ} [NeZero q] [NeZero is_clearable_by_scaling]
    (x : vec_mod_q D q) (y : vec_mod_q D is_clearable_by_scaling) (hw : lift_vec_to_O b (x - basis_repr_to_zmod b q (π * lift_vec_to_O b y)) = basis_linear_combination_diff b π x y) :
    nat_vec_to_int_vec_swap (encoding_pair b 𝔫 Ω (x - basis_repr_to_zmod b q (π * lift_vec_to_O b y))) = x_implies_M b π 𝔫 Ω x y ∧
      int_vec_to_nat_vec_swap (x_implies_M b π 𝔫 Ω x y) = encoding_pair b 𝔫 Ω (x - basis_repr_to_zmod b q (π * lift_vec_to_O b y)) ∧
      y + basis_repr_to_zmod b is_clearable_by_scaling (decode_element b 𝔫 rep Ω π (x - basis_repr_to_zmod b q (π * lift_vec_to_O b y))) =
        basis_repr_to_zmod b is_clearable_by_scaling (division_by_element π (lift_vec_to_O b x - corner_pair b 𝔫 rep Ω (int_vec_to_nat_vec_swap (x_implies_M b π 𝔫 Ω x y)))) ∧
      (approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x (x_implies_M b π 𝔫 Ω x y) →
        basis_repr_to_zmod b q (corner_pair b 𝔫 rep Ω (int_vec_to_nat_vec_swap (x_implies_M b π 𝔫 Ω x y)) +
          π * lift_vec_to_O b (basis_repr_to_zmod b is_clearable_by_scaling (division_by_element π (lift_vec_to_O b x - corner_pair b 𝔫 rep Ω (int_vec_to_nat_vec_swap (x_implies_M b π 𝔫 Ω x y)))))) = x) := by
  set X := x - basis_repr_to_zmod b q (π * lift_vec_to_O b y)
  have h_xc_apply : lift_vec_to_O b X = basis_linear_combination_diff b π x y := hw
  have h_repr_eq_val : ∀ j, b.repr (basis_linear_combination_diff b π x y) j = ((X j).val : ℤ) := fun j => by rw [← h_xc_apply, basis_repr_rounding]
  have h1 : nat_vec_to_int_vec_swap (encoding_pair b 𝔫 Ω X) = x_implies_M b π 𝔫 Ω x y := by
    refine Prod.ext ?_ ?_
    · funext j
      show (((X j).val / Ω : ℕ) : ℤ) = b.repr (basis_linear_combination_diff b π x y) j / Ω
      rw [h_repr_eq_val j]
      norm_cast
    · show Ideal.Quotient.mk 𝔫 (lift_vec_to_O b X) = Ideal.Quotient.mk 𝔫 (basis_linear_combination_diff b π x y)
      rw [h_xc_apply]
  have h2 : int_vec_to_nat_vec_swap (x_implies_M b π 𝔫 Ω x y) = encoding_pair b 𝔫 Ω X := by
    rw [← h1]
    exact Prod.ext rfl (funext fun j => Int.toNat_natCast _)
  have h_basis_ext : Ideal.Quotient.mk 𝔫 (corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω X)) = Ideal.Quotient.mk 𝔫 (lift_vec_to_O b X) := by
    simp only [corner_pair, encoding_pair, map_add, hrep]
    abel
  have hdvd : lift_vec_to_O b X - corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω X) ∈ Ideal.span {π} :=
    h_ideal_le_span (Ideal.Quotient.eq.mp h_basis_ext.symm)
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton.mp hdvd
  have hT : decode_element b 𝔫 rep Ω π X = w := by
    show division_by_element π (lift_vec_to_O b X - corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω X)) = w
    rw [hw', encode_decode_roundtrip_correctness.div_mul_cancel_2 hπ]
  have hx : lift_vec_to_O b x - corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω X) = π * (w + lift_vec_to_O b y) := by
    rw [mul_add, ← hw', h_xc_apply]
    simp only [basis_linear_combination_diff]
    ring
  have hx' : corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω X) + π * (w + lift_vec_to_O b y) = lift_vec_to_O b x := by
    rw [← hx]
    ring
  have hD : division_by_element π (lift_vec_to_O b x - corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω X)) = w + lift_vec_to_O b y := by
    rw [hx, encode_decode_roundtrip_correctness.div_mul_cancel_2 hπ]
  have hcell : ∀ j, (Ω : ℤ) * (x_implies_M b π 𝔫 Ω x y).1 j - t ≤ b.repr (corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω X)) j ∧
      b.repr (corner_pair b 𝔫 rep Ω (encoding_pair b 𝔫 Ω X)) j < (Ω : ℤ) * (x_implies_M b π 𝔫 Ω x y).1 j + Ω + t := by
    intro j
    have hl : (x_implies_M b π 𝔫 Ω x y).1 j = (((encoding_pair b 𝔫 Ω X).2 j : ℕ) : ℤ) := by
      show b.repr (basis_linear_combination_diff b π x y) j / Ω = (((X j).val / Ω : ℕ) : ℤ)
      rw [h_repr_eq_val j]
      norm_cast
    have hn := encode_decode_roundtrip_correctness.lift_coefficient_bound_encode_decode_roundtrip_correctness b 𝔫 h_basis_repr_bound Ω (encoding_pair b 𝔫 Ω X) j
    have h_is_symm : (1 : ℤ) ≤ Ω := by exact_mod_cast sym_implies
    rw [hl]
    constructor <;> linarith [hn.1, hn.2]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, hT, hD, encode_additive, coeff_reduction_divisor, add_comm]
  · intro hg
    have hmem := hg.2 _ _ hcell hx
    rw [h2, hD, encode_decode_roundtrip_correctness.repr_roundtrip_mod_q b _ hmem, hx', coeff_reduction_divisor]

end encoding_decoding_and_field_inequality
end additive_combinatorics_sieve.Field
