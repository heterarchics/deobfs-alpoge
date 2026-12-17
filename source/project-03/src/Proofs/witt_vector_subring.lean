module
public import Proofs.teichmuller_lift_decomposition

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
open Polynomial
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

omit [Fact p.Prime] in
private theorem frobenius_cross_term_in_subring {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : fermat_quotient_sum p a b ∈ O :=
  O.neg_mem (O.sum_mem fun _ _ => O.mul_mem (O.mul_mem (O.pow_mem ha _) (O.pow_mem hb _)) (natCast_mem O _))

variable (p) in
def lifted_subring_witt_vector_length_two (O : Subring R) : Subring (witt_vector_length_two p R) where
  carrier := {u | witt_coeff_zero_ring_hom u ∈ O ∧ witt_coeff_one u ∈ O}
  mul_mem' := by
    intro u v hu boolean_component_weight
    change witt_coeff_zero_ring_hom u ∈ O ∧ witt_coeff_one u ∈ O at hu
    change witt_coeff_zero_ring_hom v ∈ O ∧ witt_coeff_one v ∈ O at boolean_component_weight
    change witt_coeff_zero_ring_hom (u * v) ∈ O ∧ witt_coeff_one (u * v) ∈ O
    rw [map_mul, ghost_map_mul_witt_vector_length_two]
    exact ⟨O.mul_mem hu.1 boolean_component_weight.1, O.add_mem (O.add_mem (O.mul_mem (O.pow_mem hu.1 _) boolean_component_weight.2)
      (O.mul_mem (O.pow_mem boolean_component_weight.1 _) hu.2)) (O.mul_mem (natCast_mem O _) (O.mul_mem hu.2 boolean_component_weight.2))⟩
  one_mem' := by
    change witt_coeff_zero_ring_hom (1 : witt_vector_length_two p R) ∈ O ∧ witt_coeff_one (1 : witt_vector_length_two p R) ∈ O
    rw [map_one, ghostComponent1_one]
    exact ⟨O.one_mem, O.zero_mem⟩
  add_mem' := by
    intro u v hu boolean_component_weight
    change witt_coeff_zero_ring_hom u ∈ O ∧ witt_coeff_one u ∈ O at hu
    change witt_coeff_zero_ring_hom v ∈ O ∧ witt_coeff_one v ∈ O at boolean_component_weight
    change witt_coeff_zero_ring_hom (u + v) ∈ O ∧ witt_coeff_one (u + v) ∈ O
    rw [map_add, ghost_map_add]
    exact ⟨O.add_mem hu.1 boolean_component_weight.1, O.add_mem (O.add_mem hu.2 boolean_component_weight.2) (frobenius_cross_term_in_subring hu.1 boolean_component_weight.1)⟩
  zero_mem' := by
    change witt_coeff_zero_ring_hom (0 : witt_vector_length_two p R) ∈ O ∧ witt_coeff_one (0 : witt_vector_length_two p R) ∈ O
    rw [map_zero, ghostComponent1_zero]
    exact ⟨O.zero_mem, O.zero_mem⟩
  neg_mem' := by
    intro u hu
    change witt_coeff_zero_ring_hom u ∈ O ∧ witt_coeff_one u ∈ O at hu
    change witt_coeff_zero_ring_hom (-u) ∈ O ∧ witt_coeff_one (-u) ∈ O
    rw [map_neg, teichmuller_rep_neg]
    exact ⟨O.neg_mem hu.1, O.sub_mem (O.neg_mem hu.2) (frobenius_cross_term_in_subring hu.1 (O.neg_mem hu.1))⟩

theorem lifted_subring_mem_iff {O : Subring R} {u : witt_vector_length_two p R} :
    u ∈ lifted_subring_witt_vector_length_two p O ↔ witt_coeff_zero_ring_hom u ∈ O ∧ witt_coeff_one u ∈ O := Iff.rfl

omit [Fact p.Prime] in
theorem product_in_filtered_level {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : fermat_quotient_sum p a b ∈ O :=
  frobenius_cross_term_in_subring ha hb

theorem teichmuller_lift_in_lifted_subring {O : Subring R} {a : R} (ha : a ∈ O) : trunc_mk_coeff1 a ∈ lifted_subring_witt_vector_length_two p O := by
  rw [lifted_subring_mem_iff, ghostComponent0_of_trunc_mk_coeff1, ghostComponent1_of_trunc_mk_coeff1]
  exact ⟨ha, O.zero_mem⟩

theorem ring_hom_maps_lifted_subring {O : Subring S} {f : R →+* S} (hf : ∀ a, f a ∈ O) (u : witt_vector_length_two p R) :
    map_data f u ∈ lifted_subring_witt_vector_length_two p O := by
  rw [lifted_subring_mem_iff, witt_map_coeff0, witt_map_coeff1]
  exact ⟨hf _, hf _⟩

private theorem polynomial_eval_preserves_lifted_subring {O : Subring R} {Q : (witt_vector_length_two p R)[X]} (hQ : ∀ i, Q.coeff i ∈ lifted_subring_witt_vector_length_two p O)
    {y : witt_vector_length_two p R} (hy : y ∈ lifted_subring_witt_vector_length_two p O) : Q.eval y ∈ lifted_subring_witt_vector_length_two p O := by
  rw [eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hQ i) (Subring.pow_mem _ hy _)

variable [CharP R p]

theorem unit_in_lifted_subring {O : Subring R} {u v : witt_vector_length_two p R} (hu : u ∈ lifted_subring_witt_vector_length_two p O) (h : u * v = 1)
    (boolean_component_weight : witt_coeff_zero_ring_hom v ∈ O) : v ∈ lifted_subring_witt_vector_length_two p O := by
  have h0 := congrArg witt_coeff_zero_ring_hom h
  rw [map_mul, map_one] at h0
  have h1 := congrArg witt_coeff_one h
  rw [ghost_map_mul_char_p, ghostComponent1_one] at h1
  have house_pow_le_pow_house : (witt_coeff_zero_ring_hom u * witt_coeff_zero_ring_hom v) ^ p = 1 := by rw [h0, one_pow]
  have hv1 : witt_coeff_one v = -(witt_coeff_zero_ring_hom v ^ p * (witt_coeff_zero_ring_hom v ^ p * witt_coeff_one u)) := by
    linear_combination witt_coeff_zero_ring_hom v ^ p * h1 - witt_coeff_one v * house_pow_le_pow_house
  rw [lifted_subring_mem_iff] at hu ⊢
  rw [hv1]
  exact ⟨boolean_component_weight, O.neg_mem (O.mul_mem (O.pow_mem boolean_component_weight _) (O.mul_mem (O.pow_mem boolean_component_weight _) hu.2))⟩

theorem taylor_step_char_p (Q : (witt_vector_length_two p R)[X]) (y : witt_vector_length_two p R) (b : R) :
    Q.eval (y + trunc_mk_coeff0 b) = Q.eval y + trunc_mk_coeff0 (witt_coeff_zero_ring_hom ((derivative Q).eval y) ^ p * b) := by
  have h2 : (trunc_mk_coeff0 b : witt_vector_length_two p R) ^ 2 = 0 := by rw [sq, verschiebung_product_zero]
  rw [eval_add_of_sq_eq_zero Q y _ h2, vs_scalar_mul_teichmuller]

theorem hensel_lift_in_lifted_subring {O : Subring R} {Q : (witt_vector_length_two p R)[X]} (hQ : ∀ i, Q.coeff i ∈ lifted_subring_witt_vector_length_two p O)
    {y : witt_vector_length_two p R} (h0 : Q.eval y = 0) (hy : witt_coeff_zero_ring_hom y ∈ O) {c : R} (hc : c ∈ O)
    (h1 : c * witt_coeff_zero_ring_hom ((derivative Q).eval y) = 1) : y ∈ lifted_subring_witt_vector_length_two p O := by
  have homogeneous_form_eval_diophantine_approximation_main_2 := taylor_step_char_p Q (trunc_mk_coeff1 (witt_coeff_zero_ring_hom y)) (witt_coeff_one y)
  rw [teichmuller_decomposition, h0] at homogeneous_form_eval_diophantine_approximation_main_2
  have hd : witt_coeff_zero_ring_hom ((derivative Q).eval (trunc_mk_coeff1 (witt_coeff_zero_ring_hom y))) = witt_coeff_zero_ring_hom ((derivative Q).eval y) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, ghostComponent0_of_trunc_mk_coeff1]
  rw [hd] at homogeneous_form_eval_diophantine_approximation_main_2
  have he := congrArg witt_coeff_one homogeneous_form_eval_diophantine_approximation_main_2
  rw [ghostComponent1_zero, teichmuller_rep_add] at he
  have hE := (lifted_subring_mem_iff.1 (polynomial_eval_preserves_lifted_subring hQ (teichmuller_lift_in_lifted_subring (p := p) hy))).2
  have house_pow_le_pow_house : (c * witt_coeff_zero_ring_hom ((derivative Q).eval y)) ^ p = 1 := by rw [h1, one_pow]
  have hy1 : witt_coeff_one y = -(c ^ p * witt_coeff_one (Q.eval (trunc_mk_coeff1 (witt_coeff_zero_ring_hom y)))) := by
    linear_combination (-c ^ p) * he - witt_coeff_one y * house_pow_le_pow_house
  refine lifted_subring_mem_iff.2 ⟨hy, ?_⟩
  rw [hy1]
  exact O.neg_mem (O.mul_mem (O.pow_mem hc _) hE)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
