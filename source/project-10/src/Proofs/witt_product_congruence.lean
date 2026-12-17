module
public import Proofs.artin_hasse_recursive_seq

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def witt_product_def {S : Type*} [CommRing S] (b : ℕ → S) (n : ℕ) (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), b i * (ξ.coeff k * ν ^ p ^ k) ^ i

theorem witt_product_ring_hom_commutes {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (b : ℕ → S) (n : ℕ)
    (ξ : WittVector p S) (ν : S) :
    f (witt_product_def b n ξ ν) = witt_product_def (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [witt_product_def, WittVector.map_coeff]

variable {T : Type*} [CommRing T]

theorem witt_product_polynomial_composition (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    witt_product_def (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (step_indicator_diff_orthogonal_pair_lattice_steps b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [witt_product_def, step_indicator_diff_orthogonal_pair_lattice_steps, WittVector.map_coeff, sum_comp]

theorem ghost_polynomial_divisibility (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (artin_hasse_polynomial p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (artin_hasse_polynomial p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [artin_hasse_polynomial, sum_comp, map_one, one_mul, pow_comp, X_comp, Finset.mul_sum, mul_pow, ← pow_mul, ← pow_add,
      map_mul, map_pow, map_natCast, Nat.cast_pow, mul_assoc]
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X ?_) _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)

theorem ghost_component_sum_formula (n : ℕ) (ξ : WittVector p T) :
    artin_hasse_polynomial p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  rw [← Finset.sum_range_diag_flip n (fun k j => C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

theorem witt_product_congruence {b : ℕ → T} {n : ℕ} (hb : divisibility_condition_artin_hasse_witt_product (p ^ n) (step_indicator_diff_orthogonal_pair_lattice_steps b (p ^ n)) (artin_hasse_polynomial p (fun _ => 1) n))
    (ξ : WittVector p T) : divisibility_condition_artin_hasse_witt_product (p ^ n) (witt_product_def (fun i => C (b i)) n (WittVector.map C ξ) X)
      (artin_hasse_polynomial p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [witt_product_polynomial_composition, ghost_component_sum_formula]
  exact divisibility_condition_artin_hasse_witt_product.finset_prod_x _ fun k _ =>
    (hb.comp (ξ.coeff k) (pow_ne_zero k hp.out.ne_zero)).congr (ghost_polynomial_divisibility n k _)

theorem witt_product_constant_coeff_one {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (witt_product_def (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [witt_product_polynomial_composition, coeff_zero_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_pow, eval_X, zero_pow (pow_ne_zero k hp.out.ne_zero),
    mul_zero, ← coeff_zero_eq_eval_zero, trunc_poly_coeff b (pow_pos hp.out.pos n), hb]

theorem witt_product_additive_mod_pn [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (corollary_Q : b 0 = 1)
    (hb : divisibility_condition_artin_hasse_witt_product (p ^ n) (step_indicator_diff_orthogonal_pair_lattice_steps b (p ^ n)) (artin_hasse_polynomial p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ witt_product_def (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      witt_product_def (fun i => C (b i)) n (WittVector.map C ξ) X * witt_product_def (fun i => C (b i)) n (WittVector.map C η) X := by
  have h := (witt_product_congruence hb ξ).mul (witt_product_congruence hb η)
  have e : artin_hasse_polynomial p (fun j => WittVector.ghostComponent j ξ) n + artin_hasse_polynomial p (fun j => WittVector.ghostComponent j η) n =
      artin_hasse_polynomial p (fun j => WittVector.ghostComponent j (ξ + η)) n := by
    simp only [artin_hasse_polynomial, map_add, add_mul, Finset.sum_add_distrib]
  rw [e] at h
  refine (witt_product_congruence hb (ξ + η)).unique_2 h ?_ (trunc_coeff_zero_eq_zero hp.out.ne_zero _ _)
  simp only [mul_coeff_zero, witt_product_constant_coeff_one corollary_Q, mul_one]

theorem witt_product_additive_nilpotent {b : ℕ → ℤ_[p]} {n : ℕ} (corollary_Q : b 0 = 1)
    (hb : divisibility_condition_artin_hasse_witt_product (p ^ n) (step_indicator_diff_orthogonal_pair_lattice_steps b (p ^ n)) (artin_hasse_polynomial p (fun _ => 1) n)) {S : Type*} [CommRing S] (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    witt_product_def (fun i => f (b i)) n (ξ + η) ν = witt_product_def (fun i => f (b i)) n ξ ν * witt_product_def (fun i => f (b i)) n η ν := by
  let x : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inl k)
  let y : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inr k)
  let g : MvPolynomial (ℕ ⊕ ℕ) ℤ_[p] →+* S := MvPolynomial.eval₂Hom f (Sum.elim ξ.coeff η.coeff)
  let G : (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])[X] →+* S := eval₂RingHom g ν
  have hC (z : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])) :
      WittVector.map G (WittVector.map C z) = WittVector.map g z := by
    ext k
    simp [G, WittVector.map_coeff]
  have hx : WittVector.map g x = ξ := by
    ext k
    simp [g, x, WittVector.map_coeff]
  have hy : WittVector.map g y = η := by
    ext k
    simp [g, y, WittVector.map_coeff]
  have hb' := hb.map (MvPolynomial.C (σ := ℕ ⊕ ℕ))
  simp only [trunc_poly_map, artin_hasse_map, map_one] at hb'
  have h := map_dvd G (witt_product_additive_mod_pn (by simp [corollary_Q]) hb' x y)
  have hX : G X = ν := by simp [G]
  have hf (i : ℕ) : G (C (MvPolynomial.C (b i))) = f (b i) := by simp [G, g]
  simpa only [map_pow, map_sub, map_mul, witt_product_ring_hom_commutes, hC, map_add, hx, hy, hX, hf, hν, zero_dvd_iff,
    sub_eq_zero] using h

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
