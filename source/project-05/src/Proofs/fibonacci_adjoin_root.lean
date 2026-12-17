module
public import Proofs.fibonacci_prime_divisibility
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

namespace fibonacci_adjoin_root

open Polynomial

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev fibonacci_poly : (ZMod p)[X] := X ^ 2 - X - 1

abbrev fibonacci_adjoin_root_2 : Type := AdjoinRoot (fibonacci_poly p)

lemma fibonacci_poly_nat_degree_eq_two : (fibonacci_poly p).natDegree = 2 := by
  unfold fibonacci_poly
  compute_degree!

lemma fibonacci_poly_degree_eq_two : (fibonacci_poly p).degree = 2 := by
  unfold fibonacci_poly
  compute_degree!

lemma root_sq_eq_root_plus_one : (AdjoinRoot.root (fibonacci_poly p)) ^ 2 = AdjoinRoot.root (fibonacci_poly p) + 1 := by
  have h := AdjoinRoot.eval₂_root (fibonacci_poly p)
  simp only [fibonacci_poly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma root_pow_fibonacci (n : ℕ) : (AdjoinRoot.root (fibonacci_poly p)) ^ (n + 1) =
    (Nat.fib (n + 1) : fibonacci_adjoin_root_2 p) * AdjoinRoot.root (fibonacci_poly p) + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n + 1) : fibonacci_adjoin_root_2 p) * root_sq_eq_root_plus_one p

lemma root_linear_independence (a b : ZMod p)
    (h : AdjoinRoot.of (fibonacci_poly p) a * AdjoinRoot.root (fibonacci_poly p) +
      AdjoinRoot.of (fibonacci_poly p) b = 0) : a = 0 ∧ b = 0 := by
  have main_conjunction_third_group_holds : AdjoinRoot.mk (fibonacci_poly p) (C a * X + C b) = 0 := by
    simpa [AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  rw [AdjoinRoot.mk_eq_zero] at main_conjunction_third_group_holds
  have hq : C a * X + C b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt main_conjunction_third_group_holds ?_
    rw [fibonacci_poly_degree_eq_two]
    exact lt_of_le_of_lt degree_linear_le (by decide)
  have h0 := congrArg (coeff · 0) hq
  have h1 := congrArg (coeff · 1) hq
  simp at h0 h1
  exact ⟨h1, h0⟩

instance : Nontrivial (fibonacci_adjoin_root_2 p) :=
  AdjoinRoot.nontrivial _ (by rw [fibonacci_poly_degree_eq_two]; decide)

instance : CharP (fibonacci_adjoin_root_2 p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (fibonacci_adjoin_root_2 p)).injective p

lemma root_pow_p_identity (hp2 : p ≠ 2) :
    2 * (AdjoinRoot.root (fibonacci_poly p)) ^ p =
      1 + 5 ^ (p / 2) * (2 * AdjoinRoot.root (fibonacci_poly p) - 1) := by
  have hp : p.Prime := Fact.out
  have hpk : p = 2 * (p / 2) + 1 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hs : (2 * AdjoinRoot.root (fibonacci_poly p) - 1) ^ 2 = 5 := by
    linear_combination 4 * root_sq_eq_root_plus_one p
  have homogeneous_submodule_as_span : (2 * AdjoinRoot.root (fibonacci_poly p) - 1) ^ p =
      5 ^ (p / 2) * (2 * AdjoinRoot.root (fibonacci_poly p) - 1) := by
    rw [(congrArg _ hpk : _ ^ p = _ ^ (2 * (p / 2) + 1)), pow_succ, pow_mul, hs]
  have h2 : (2 : fibonacci_adjoin_root_2 p) ^ p = 2 := by
    have h := congrArg (AdjoinRoot.of (fibonacci_poly p)) (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h
  have h_coeff_product := add_pow_char (1 : fibonacci_adjoin_root_2 p) (2 * AdjoinRoot.root (fibonacci_poly p) - 1) p
  rw [one_pow, homogeneous_submodule_as_span, show (1 : fibonacci_adjoin_root_2 p) + (2 * AdjoinRoot.root (fibonacci_poly p) - 1) =
    2 * AdjoinRoot.root (fibonacci_poly p) by ring, mul_pow, h2] at h_coeff_product
  exact h_coeff_product

end fibonacci_adjoin_root

open fibonacci_adjoin_root in
theorem fib_mod_p_formula_squarefree_gap_density_2 : fibonacci_adjoin_root := by
  intro p hp hp2
  have := Fact.mk hp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have h_phi_p := root_pow_fibonacci p q
  rw [← hq] at h_phi_p
  have h_linear_map_2 := root_linear_independence p (2 * Nat.fib p - 2 * 5 ^ (p / 2))
    (2 * Nat.fib q - 1 + 5 ^ (p / 2)) (by
      simp only [map_sub, map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one]
      linear_combination root_pow_p_identity p hp2 - 2 * h_phi_p)
  have left_factor_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hA : (Nat.fib p : ZMod p) = 5 ^ (p / 2) :=
    mul_left_cancel₀ left_factor_ne_zero (by linear_combination h_linear_map_2.1)
  refine ⟨hA, ?_⟩
  have last_component_2 : Nat.fib (p + 1) = Nat.fib q + Nat.fib p := by
    rw [hq, Nat.fib_add_two]
  rw [last_component_2, Nat.cast_add]
  linear_combination 2 * hA + h_linear_map_2.2

end bounded_height_framework.squarefree_gap_density
