module
public import Proofs.fermat_quotient_witt_vector

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem teichmuller_zero_2 : (trunc_mk_coeff0 0 : witt_vector_length_two p R) = 0 :=
  trunc_inj (by simp) (by simp)

theorem teichmuller_add (a b : R) : (trunc_mk_coeff0 (a + b) : witt_vector_length_two p R) = trunc_mk_coeff0 a + trunc_mk_coeff0 b :=
  trunc_inj (by simp) (by rw [ghost_map_add]; simp)

theorem teichmuller_neg_witt_vector_length_two (a : R) : (trunc_mk_coeff0 (-a) : witt_vector_length_two p R) = -trunc_mk_coeff0 a := by
  rw [eq_neg_iff_add_eq_zero, ← teichmuller_add, neg_add_cancel, teichmuller_zero_2]

theorem teichmuller_eq_zero_iff {a : R} : (trunc_mk_coeff0 a : witt_vector_length_two p R) = 0 ↔ a = 0 :=
  ⟨fun h => by simpa using congrArg witt_coeff_one h, fun h => h ▸ teichmuller_zero_2⟩

theorem teichmuller_rep_add (u : witt_vector_length_two p R) (a : R) : witt_coeff_one (u + trunc_mk_coeff0 a) = witt_coeff_one u + a := by
  rw [ghost_map_add]; simp

theorem teichmuller_rep_neg (u : witt_vector_length_two p R) :
    witt_coeff_one (-u) = -witt_coeff_one u - fermat_quotient_sum p (witt_coeff_zero_ring_hom u) (-witt_coeff_zero_ring_hom u) := by
  have h := ghost_map_add u (-u)
  rw [add_neg_cancel, ghostComponent1_zero, map_neg] at h
  linear_combination -h

theorem teichmuller_frac_zero_implies_lift {u : witt_vector_length_two p R} (h : witt_coeff_zero_ring_hom u = 0) : u = trunc_mk_coeff0 (witt_coeff_one u) :=
  trunc_inj (by simp [h]) (by simp)

theorem teichmuller_decomposition (u : witt_vector_length_two p R) : trunc_mk_coeff1 (witt_coeff_zero_ring_hom u) + trunc_mk_coeff0 (witt_coeff_one u) = u :=
  trunc_inj (by simp) (by rw [teichmuller_rep_add]; simp)

@[simp] theorem teichmuller_section_one : (trunc_mk_coeff1 1 : witt_vector_length_two p R) = 1 :=
  trunc_inj (by simp) (by simp)

theorem teichmuller_section_mul (a b : R) : (trunc_mk_coeff1 (a * b) : witt_vector_length_two p R) = trunc_mk_coeff1 a * trunc_mk_coeff1 b :=
  trunc_inj (by simp) (by rw [ghost_map_mul_witt_vector_length_two]; simp)

theorem teichmuller_section_pow (a : R) (n : ℕ) : (trunc_mk_coeff1 (a ^ n) : witt_vector_length_two p R) = trunc_mk_coeff1 a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, teichmuller_section_mul, ih, pow_succ]

theorem teichmuller_rep_of_vanishing {u : witt_vector_length_two p R} (h : witt_coeff_one u = 0) : u = trunc_mk_coeff1 (witt_coeff_zero_ring_hom u) :=
  trunc_inj (by simp) (by simp [h])

theorem trunc_surjective : Function.Surjective (trunc : WittVector p R → witt_vector_length_two p R) :=
  WittVector.truncate_surjective p 2 R

section CharP
variable [CharP R p]

theorem vs_scalar_mul_teichmuller (u : witt_vector_length_two p R) (a : R) : u * trunc_mk_coeff0 a = trunc_mk_coeff0 (witt_coeff_zero_ring_hom u ^ p * a) :=
  trunc_inj (by simp) (by simp [ghost_map_mul_char_p, zero_pow (Fact.out : p.Prime).ne_zero])

theorem verschiebung_product_zero (a b : R) : (trunc_mk_coeff0 a * trunc_mk_coeff0 b : witt_vector_length_two p R) = 0 := by
  rw [vs_scalar_mul_teichmuller]; simp [zero_pow (Fact.out : p.Prime).ne_zero]

private theorem one_plus_v_inv (c : R) :
    (1 + trunc_mk_coeff0 c : witt_vector_length_two p R) * (1 - trunc_mk_coeff0 c) = 1 := by
  calc (1 + trunc_mk_coeff0 c : witt_vector_length_two p R) * (1 - trunc_mk_coeff0 c) = 1 - trunc_mk_coeff0 c * trunc_mk_coeff0 c := by ring
    _ = 1 := by rw [verschiebung_product_zero, sub_zero]

theorem isUnit_iff_isUnit_coeff0 {u : witt_vector_length_two p R} : IsUnit u ↔ IsUnit (witt_coeff_zero_ring_hom u) := by
  refine ⟨fun h => h.map witt_coeff_zero_ring_hom, fun h => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, witt_coeff_zero_ring_hom u * b = 1 := ⟨_, h.mul_val_inv⟩
  have h0 : witt_coeff_zero_ring_hom (u * trunc_mk_coeff1 b) = 1 := by simp [hb]
  have key : IsUnit (u * trunc_mk_coeff1 b) := by
    rw [← teichmuller_decomposition (u * trunc_mk_coeff1 b), h0, teichmuller_section_one]
    exact IsUnit.of_mul_eq_one _ (one_plus_v_inv _)
  exact isUnit_of_mul_isUnit_left key

end CharP

def map_data (f : R →+* S) : witt_vector_length_two p R →+* witt_vector_length_two p S where
  toFun u := truncated_witt_vector_mk (f (witt_coeff_zero_ring_hom u)) (f (witt_coeff_one u))
  map_one' := by exact trunc_inj (by simp) (by simp)
  map_mul' := by exact fun x y => trunc_inj (by simp) (by simp [ghost_map_mul_witt_vector_length_two])
  map_zero' := by exact trunc_inj (by simp) (by simp)
  map_add' := by exact fun x y => trunc_inj (by simp) (by simp [ghost_map_add, poly_map_commutes])

@[simp] theorem witt_map_coeff0 (f : R →+* S) (u : witt_vector_length_two p R) : witt_coeff_zero_ring_hom (map_data f u) = f (witt_coeff_zero_ring_hom u) :=
  ghostComponent0_of_mk _ _

@[simp] theorem witt_map_coeff1 (f : R →+* S) (u : witt_vector_length_two p R) : witt_coeff_one (map_data f u) = f (witt_coeff_one u) :=
  ghostComponent1_of_mk _ _

@[simp] theorem witt_map_teichmuller_witt_vector_length_two (f : R →+* S) (a : R) : map_data f (trunc_mk_coeff1 a : witt_vector_length_two p R) = trunc_mk_coeff1 (f a) :=
  trunc_inj (by simp) (by simp)

@[simp] theorem witt_map_verschiebung (f : R →+* S) (a : R) : map_data f (trunc_mk_coeff0 a : witt_vector_length_two p R) = trunc_mk_coeff0 (f a) :=
  trunc_inj (by simp) (by simp)

theorem witt_map_commutes_trunc (f : R →+* S) (w : WittVector p R) : map_data f (trunc w) = trunc (WittVector.map f w) :=
  trunc_inj (by simp) (by simp)

theorem witt_map_comp_witt_vector_length_two (g : S →+* T) (f : R →+* S) :
    (map_data g : witt_vector_length_two p S →+* witt_vector_length_two p T).comp (map_data f) = map_data (g.comp f) :=
  RingHom.ext fun u => trunc_inj (by simp) (by simp)

theorem coeff0_natural (f : R →+* S) :
    (witt_coeff_zero_ring_hom : witt_vector_length_two p S →+* S).comp (map_data f) = f.comp witt_coeff_zero_ring_hom :=
  RingHom.ext fun u => by simp

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
