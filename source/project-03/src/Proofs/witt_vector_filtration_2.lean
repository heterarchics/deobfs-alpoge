module
public import Proofs.witt_poly_pushforward
public import Proofs.filtered_poly_division

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial witt_vector_length_two
open scoped Polynomial.Bivariate
namespace filtered_ring_structure_linear_recurrence_and_polynomial_bounds
variable {T : Type} [CommRing T] (Φ : filtered_ring_structure_linear_recurrence_and_polynomial_bounds T)

private theorem product_in_filtered_level {p : ℕ} {a : ℤ} {s t : T} (hs : s ∈ Φ.F a 0) (ht : t ∈ Φ.F a 0) :
    fermat_quotient_sum p s t ∈ Φ.F (p * a) 0 := by
  refine neg_mem (AddSubgroup.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ioo] at hi
  have h := Φ.mul_mem (Φ.mul_mem (Φ.graded_algebra_pow hs i) (Φ.graded_algebra_pow ht (p - i))) (Φ.nat_log_bounded (p.choose i / p))
  convert h using 2
  rw [Nat.cast_sub hi.2.le]; ring

def lifted_filtration_polynomial_filtration (p : ℕ) [Fact p.Prime] [CharP T p] : filtered_ring_structure_linear_recurrence_and_polynomial_bounds (witt_vector_length_two p T) where
  F a _ :=
    { carrier := {u | witt_coeff_zero_ring_hom u ∈ Φ.F a 0 ∧ witt_coeff_one u ∈ Φ.F (p * a) 1}
      add_mem' := fun {u v} hu boolean_component_weight => by
        refine ⟨by simpa using add_mem hu.1 boolean_component_weight.1, ?_⟩
        rw [ghost_map_add]
        exact add_mem (add_mem hu.2 boolean_component_weight.2) (Φ.mono le_rfl zero_le_one (Φ.product_in_filtered_level hu.1 boolean_component_weight.1))
      zero_mem' := ⟨by simp, by simp⟩
      neg_mem' := fun {u} hu => by
        refine ⟨by simpa using neg_mem hu.1, ?_⟩
        rw [teichmuller_rep_neg]
        exact sub_mem (neg_mem hu.2) (Φ.mono le_rfl zero_le_one (Φ.product_in_filtered_level hu.1 (neg_mem hu.1))) }
  mono := fun {a a' b b'} ha _ u hu =>
    ⟨Φ.mono ha le_rfl hu.1, Φ.mono (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)) le_rfl hu.2⟩
  eq_zero_of_neg := fun {a b u} ha hu => by
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine trunc_inj ?_ ?_
    · simpa using Φ.eq_zero_of_neg ha hu.1
    · simpa using Φ.eq_zero_of_neg (mul_neg_of_pos_of_neg hp ha) hu.2
  one_mem := ⟨by simpa using Φ.one_mem, by simp⟩
  mul_mem := fun {a a' b b' u v} hu boolean_component_weight => by
    refine ⟨by simpa using Φ.mul_mem hu.1 boolean_component_weight.1, ?_⟩
    rw [ghost_map_mul_char_p]
    have h1 := Φ.mul_mem (Φ.graded_algebra_pow hu.1 p) boolean_component_weight.2
    have h2 := Φ.mul_mem (Φ.graded_algebra_pow boolean_component_weight.1 p) hu.2
    refine add_mem ?_ ?_
    · convert h1 using 2; ring
    · convert h2 using 2; ring

private theorem eval_poly_in_ring {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.polynomial_filtration w).F a b) {x : T}
    (hx : x ∈ Φ.F w 0) :
    f.eval x ∈ Φ.F a b := by
  rw [eval_eq_sum_range]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have h1 := Φ.mul_mem (hf i) (Φ.graded_algebra_pow hx i)
  convert h1 using 2
  ring

def half_module (d : ℕ) : filtered_ring_structure_linear_recurrence_and_polynomial_bounds T[X][Y] := (Φ.polynomial_filtration d).polynomial_filtration (d * (d + 1))

def data_structure_linear_recurrence_and_polynomial_bounds_2 (d : ℕ) (Q : T[X][Y]) : Prop :=
  Q.natDegree ≤ d ∧ ∀ j, (Q.coeff j).natDegree ≤ d ∧ ∀ i, (Q.coeff j).coeff i ∈ Φ.F d 0

variable {Φ} {d : ℕ}

theorem data_structure_linear_recurrence_and_polynomial_bounds_2.mono {d' : ℕ} {Q : T[X][Y]} (h : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d Q) (hd : d ≤ d') : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d' Q :=
  ⟨h.1.trans hd, fun j => ⟨(h.2 j).1.trans hd, fun i => Φ.mono (by exact_mod_cast hd) le_rfl ((h.2 j).2 i)⟩⟩

theorem const_poly_coeffs_in_finite_set {q : T[X]} (hq : q.natDegree ≤ d) (h : ∀ i, q.coeff i ∈ Φ.F d 0) : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d (C q) := by
  refine ⟨by simp, fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ⟨hq, h⟩
  · simp [coeff_C, hj]

private theorem data_structure_linear_recurrence_and_polynomial_bounds_2.coeff_in_finite_set {Q : T[X][Y]} (h : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d Q) (j : ℕ) :
    Q.coeff j ∈ (Φ.polynomial_filtration d).F (d * (d + 1)) 0 := by
  have h1 := Φ.bounded_degree_filtration_lift d (h.2 j).1 (h.2 j).2
  convert h1 using 2
  ring

theorem data_structure_linear_recurrence_and_polynomial_bounds_2.poly_in_finite_set {Q : T[X][Y]} (h : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d Q) : Q ∈ (Φ.half_module d).F (d * (d + 1) ^ 2) 0 := by
  have h1 := (Φ.polynomial_filtration d).bounded_degree_filtration_lift (d * (d + 1)) h.1 h.coeff_in_finite_set
  refine (Φ.half_module d).mem_filtration_monotone h1 (le_of_eq ?_) le_rfl
  push_cast
  ring

theorem derivative_preserves_finite_set {a : ℤ} {b : ℕ} {Q : T[X][Y]} (h : Q ∈ (Φ.half_module d).F a b) :
    derivative Q ∈ (Φ.half_module d).F a b := by
  have h1 := (Φ.polynomial_filtration d).derivative_shifts_filtration h
  have h0 : (0 : ℤ) ≤ ((d * (d + 1) : ℕ) : ℤ) := by positivity
  exact (Φ.half_module d).mem_filtration_monotone h1 (by omega) le_rfl

theorem data_structure_linear_recurrence_and_polynomial_bounds_2.mod_by_monic_preserves_finite_set {G : T[X][Y]} (hG : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d G) (hm : G.Monic) {a : ℤ} {b : ℕ}
    {Q : T[X][Y]} (h : Q ∈ (Φ.half_module d).F a b) : Q %ₘ G ∈ (Φ.half_module d).F a b :=
  (Φ.polynomial_filtration d).mod_by_monic_stays_in_filtered_set hm
    ((Φ.polynomial_filtration d).monic_filtration_membership (d * (d + 1)) hm fun i _ => hG.coeff_in_finite_set i) h

variable {p : ℕ} [Fact p.Prime] [CharP T p]

theorem mem_finite_set_iff_components {a : ℤ} {b : ℕ} {u : witt_vector_length_two p T} :
    u ∈ (Φ.lifted_filtration_polynomial_filtration p).F a b ↔ witt_coeff_zero_ring_hom u ∈ Φ.F a 0 ∧ witt_coeff_one u ∈ Φ.F (p * a) 1 := Iff.rfl

theorem teichmuller_in_finite_set {a : ℤ} {b : ℕ} {c : T} (hc : c ∈ Φ.F a 0) : trunc_mk_coeff1 c ∈ (Φ.lifted_filtration_polynomial_filtration p).F a b :=
  ⟨by simpa using hc, by simp⟩

theorem data_structure_linear_recurrence_and_polynomial_bounds_2.restrict_witt_vector_polynomial {Q : (witt_vector_length_two p T)[X][Y]} (h : (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d Q) : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d (restrict_witt_vector_polynomial Q) := by
  refine ⟨(natDegree_map_le).trans h.1, fun j => ?_⟩
  rw [bounded_height_framework.linear_recurrence_and_polynomial_bounds.restrict_witt_vector_polynomial, coeff_map, coe_mapRingHom]
  exact ⟨(natDegree_map_le).trans (h.2 j).1, fun i => by rw [coeff_map]; exact ((h.2 j).2 i).1⟩

theorem restriction_to_finite_set {a : ℤ} {Q : (witt_vector_length_two p T)[X][Y]} (h : Q ∈ ((Φ.lifted_filtration_polynomial_filtration p).half_module d).F a 0) :
    flatten_bivariate_poly Q ∈ (Φ.half_module d).F (p * a) 1 := by
  set Ψ := (Φ.half_module d).lifted_filtration_polynomial_filtration p
  have is_unit_preserved_under_ring_map : ∀ {a' : ℤ} {u : witt_vector_length_two p T}, u ∈ (Φ.lifted_filtration_polynomial_filtration p).F a' 0 →
      map_data ((C : T[X] →+* T[X][Y]).comp C) u ∈ Ψ.F a' 0 := fun hu =>
    ⟨by rw [witt_map_coeff0]; exact (Φ.polynomial_filtration d).constant_map_in_polynomial_filtration _ (Φ.constant_map_in_polynomial_filtration d hu.1),
      by rw [witt_map_coeff1]; exact (Φ.polynomial_filtration d).constant_map_in_polynomial_filtration _ (Φ.constant_map_in_polynomial_filtration d hu.2)⟩
  have hQ : map_poly_along_ring_hom ((C : T[X] →+* T[X][Y]).comp C) Q ∈ ((Ψ.polynomial_filtration d).polynomial_filtration (d * (d + 1))).F a 0 := by
    intro j i
    rw [map_poly_along_ring_hom, coeff_map, coe_mapRingHom, coeff_map]
    exact is_unit_preserved_under_ring_map (h j i)
  have hx : (trunc_mk_coeff1 (C X) : witt_vector_length_two p T[X][Y]) ∈ Ψ.F d 0 :=
    (Φ.half_module d).teichmuller_in_finite_set ((Φ.polynomial_filtration d).constant_map_in_polynomial_filtration _ (Φ.X_in_polynomial_filtration d))
  have hy : (trunc_mk_coeff1 Y : witt_vector_length_two p T[X][Y]) ∈ Ψ.F (d * (d + 1) : ℕ) 0 :=
    (Φ.half_module d).teichmuller_in_finite_set ((Φ.polynomial_filtration d).X_in_polynomial_filtration _)
  exact (Ψ.eval_poly_in_ring ((Ψ.polynomial_filtration d).eval_poly_in_ring hQ (Ψ.constant_map_in_polynomial_filtration d hy)) hx).2

end filtered_ring_structure_linear_recurrence_and_polynomial_bounds
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
