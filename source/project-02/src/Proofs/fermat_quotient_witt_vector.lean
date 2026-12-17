module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

abbrev witt_vector_length_two (p : ℕ) (R : Type*) : Type _ := TruncatedWittVector p 2 R

def fermat_quotient_sum (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  -∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : R)

section Carry
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem p_times_fermat_quotient_eq_frobenius_defect [Fact p.Prime] (a b : R) : (p : R) * fermat_quotient_sum p a b = a ^ p + b ^ p - (a + b) ^ p := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime) a b, fermat_quotient_sum]
  ring

theorem poly_map_commutes (f : R →+* S) (a b : R) : f (fermat_quotient_sum p a b) = fermat_quotient_sum p (f a) (f b) := by
  simp [fermat_quotient_sum, map_sum]

theorem fermat_quotient_symmetric (a b : R) : fermat_quotient_sum p a b = fermat_quotient_sum p b a := by
  unfold fermat_quotient_sum
  congr 1
  refine Finset.sum_nbij' (fun i => p - i) (fun i => p - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioo] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_sub_self hi.2.le, Nat.choose_symm hi.2.le]
    ring

@[simp] theorem fermat_quotient_zero_left (a : R) : fermat_quotient_sum p 0 a = 0 := by
  rw [fermat_quotient_sum, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow hi.1.ne', zero_mul, zero_mul]

@[simp] theorem fermat_quotient_zero_right (a : R) : fermat_quotient_sum p a 0 = 0 := by
  rw [fermat_quotient_sum, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow (Nat.sub_pos_of_lt hi.2).ne', mul_zero, zero_mul]

end Carry

namespace witt_vector_length_two
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def truncated_witt_vector_mk (a b : R) : witt_vector_length_two p R := TruncatedWittVector.mk p ![a, b]

def trunc : WittVector p R →+* witt_vector_length_two p R := WittVector.truncate 2

def witt_coeff_zero_ring_hom : witt_vector_length_two p R →+* R where
  toFun u := u.coeff 0
  map_one' := by
    show (1 : witt_vector_length_two p R).coeff 0 = 1
    rw [← map_one (WittVector.truncate (p := p) (R := R) 2), WittVector.coeff_truncate]
    simp
  map_mul' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x * WittVector.truncate 2 y).coeff 0 = _
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.mul_coeff_zero x y
  map_zero' := TruncatedWittVector.coeff_zero p 2 R 0
  map_add' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x + WittVector.truncate 2 y).coeff 0 = _
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.add_coeff_zero x y

def witt_coeff_one (u : witt_vector_length_two p R) : R := u.coeff 1

def trunc_mk_coeff0 (a : R) : witt_vector_length_two p R := truncated_witt_vector_mk 0 a

def trunc_mk_coeff1 (a : R) : witt_vector_length_two p R := truncated_witt_vector_mk a 0

private theorem ghostComponent0_eq_coeff0 (u : witt_vector_length_two p R) : witt_coeff_zero_ring_hom u = u.coeff 0 := rfl

@[simp] theorem ghostComponent0_of_mk (a b : R) : witt_coeff_zero_ring_hom (truncated_witt_vector_mk a b : witt_vector_length_two p R) = a := by
  rw [ghostComponent0_eq_coeff0, truncated_witt_vector_mk, TruncatedWittVector.coeff_mk]
  rfl

omit [Fact p.Prime] [CommRing R] in
@[simp] theorem ghostComponent1_of_mk (a b : R) : witt_coeff_one (truncated_witt_vector_mk a b : witt_vector_length_two p R) = b := by
  rw [witt_coeff_one, truncated_witt_vector_mk, TruncatedWittVector.coeff_mk]
  rfl

@[simp] theorem ghostComponent0_of_trunc_mk_coeff0 (a : R) : witt_coeff_zero_ring_hom (trunc_mk_coeff0 a : witt_vector_length_two p R) = 0 := ghostComponent0_of_mk _ _

omit [Fact p.Prime] in
@[simp] theorem ghostComponent1_of_trunc_mk_coeff0 (a : R) : witt_coeff_one (trunc_mk_coeff0 a : witt_vector_length_two p R) = a := ghostComponent1_of_mk _ _

@[simp] theorem ghostComponent0_of_trunc_mk_coeff1 (a : R) : witt_coeff_zero_ring_hom (trunc_mk_coeff1 a : witt_vector_length_two p R) = a := ghostComponent0_of_mk _ _

omit [Fact p.Prime] in
@[simp] theorem ghostComponent1_of_trunc_mk_coeff1 (a : R) : witt_coeff_one (trunc_mk_coeff1 a : witt_vector_length_two p R) = 0 := ghostComponent1_of_mk _ _

@[simp] theorem ghostComponent0_trunc (w : WittVector p R) : witt_coeff_zero_ring_hom (trunc w) = w.coeff 0 := by
  rw [ghostComponent0_eq_coeff0, trunc, WittVector.coeff_truncate]
  rfl

@[simp] theorem ghostComponent1_trunc (w : WittVector p R) : witt_coeff_one (trunc w) = w.coeff 1 := by
  rw [witt_coeff_one, trunc, WittVector.coeff_truncate]
  rfl

theorem trunc_inj {u v : witt_vector_length_two p R} (h₀ : witt_coeff_zero_ring_hom u = witt_coeff_zero_ring_hom v) (h₁ : witt_coeff_one u = witt_coeff_one v) : u = v := by
  rw [ghostComponent0_eq_coeff0, ghostComponent0_eq_coeff0] at h₀
  ext i
  fin_cases i
  exacts [h₀, h₁]

@[simp] theorem ghostComponent1_zero : witt_coeff_one (0 : witt_vector_length_two p R) = 0 :=
  TruncatedWittVector.coeff_zero p 2 R 1

@[simp] theorem ghostComponent1_one : witt_coeff_one (1 : witt_vector_length_two p R) = 0 := by
  rw [← map_one (trunc (p := p) (R := R)), ghostComponent1_trunc]
  exact WittVector.one_coeff_eq_of_pos (p := p) (R := R) 1 one_pos

private theorem ghostComponent1_formula {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = p * w.coeff 1 + w.coeff 0 ^ p := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_one]

private theorem coeff1_add {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + fermat_quotient_sum p (x.coeff 0) (y.coeff 0) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_add (WittVector.ghostComponent 1) x y
  rw [ghostComponent1_formula, ghostComponent1_formula, ghostComponent1_formula, WittVector.add_coeff_zero] at h
  rw [mul_add, p_times_fermat_quotient_eq_frobenius_defect]
  linear_combination h

private theorem witt_vector_mul_coeff_one_charzero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_mul (WittVector.ghostComponent 1) x y
  rw [ghostComponent1_formula, ghostComponent1_formula, ghostComponent1_formula, WittVector.mul_coeff_zero] at h
  linear_combination h

private theorem continuous_energy_extension (x y : WittVector p R) :
    ∃ (f : MvPolynomial (Fin 2 × ℕ) ℤ →+* R) (x' y' : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)),
      WittVector.map f x' = x ∧ WittVector.map f y' = y := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) fun q => (![x, y] q.1).coeff q.2,
    WittVector.mk p fun n => MvPolynomial.X (0, n), WittVector.mk p fun n => MvPolynomial.X (1, n), ?_, ?_⟩ <;>
  · ext n
    simp [WittVector.map_coeff]

private theorem witt_vector_add_coeff_one_witt_vector_length_two (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + fermat_quotient_sum p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := continuous_energy_extension x y
  rw [← map_add (WittVector.map f) x y, WittVector.map_coeff, coeff1_add]
  simp only [WittVector.map_coeff, map_add, poly_map_commutes]

private theorem witt_vector_mul_coeff_one_witt_vector_length_two (x y : WittVector p R) : (x * y).coeff 1 =
    x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := continuous_energy_extension x y
  rw [← map_mul (WittVector.map f) x y, WittVector.map_coeff, witt_vector_mul_coeff_one_charzero]
  simp only [WittVector.map_coeff, map_add, map_mul, map_pow, map_natCast]

theorem ghost_map_add (u v : witt_vector_length_two p R) :
    witt_coeff_one (u + v) = witt_coeff_one u + witt_coeff_one v + fermat_quotient_sum p (witt_coeff_zero_ring_hom u) (witt_coeff_zero_ring_hom v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_add]
  simp only [ghostComponent1_trunc, ghostComponent0_trunc, witt_vector_add_coeff_one_witt_vector_length_two]

theorem ghost_map_mul_witt_vector_length_two (u v : witt_vector_length_two p R) : witt_coeff_one (u * v) =
    witt_coeff_zero_ring_hom u ^ p * witt_coeff_one v + witt_coeff_zero_ring_hom v ^ p * witt_coeff_one u + p * (witt_coeff_one u * witt_coeff_one v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_mul]
  simp only [ghostComponent1_trunc, ghostComponent0_trunc, witt_vector_mul_coeff_one_witt_vector_length_two]

theorem ghost_map_mul_char_p [CharP R p] (u v : witt_vector_length_two p R) :
    witt_coeff_one (u * v) = witt_coeff_zero_ring_hom u ^ p * witt_coeff_one v + witt_coeff_zero_ring_hom v ^ p * witt_coeff_one u := by
  simp [ghost_map_mul_witt_vector_length_two]

end witt_vector_length_two
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
