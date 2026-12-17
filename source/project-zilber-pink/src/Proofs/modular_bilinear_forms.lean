import Mathlib
import Proofs.spectral_valuation_conditions

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open scoped Matrix

theorem matrix_mul_entry_dot_product {n : ℕ} (κ A A' : sq_matrix n ℤ) (j l : Fin n) :
    (Aᵀ * κ * A') j l = (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem symmetric_bilinear_form_symmetry {n : ℕ} (κ : sq_matrix n ℤ) (hκ : κᵀ = κ) (v w : vec_2 n ℤ) :
    v ⬝ᵥ (κ *ᵥ w) = w ⬝ᵥ (κ *ᵥ v) := by
  have h : ∀ i j, κ i j = κ j i := fun i j => by rw [← Matrix.transpose_apply κ j i, hκ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem bilinear_expansion_symmetric_matrix {n : ℕ} (κ : sq_matrix n ℤ) (hκ : κᵀ = κ) (X c c' : vec_2 n ℤ) (s s' P : ℤ) :
    (s • X + P • c) ⬝ᵥ (κ *ᵥ (s' • X + P • c')) =
      s * s' * (X ⬝ᵥ (κ *ᵥ X)) + P * (s * (X ⬝ᵥ (κ *ᵥ c')) + s' * (X ⬝ᵥ (κ *ᵥ c))) +
        P ^ 2 * (c ⬝ᵥ (κ *ᵥ c')) := by
  have h := symmetric_bilinear_form_symmetry κ hκ c X
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  linear_combination P * s' * h

theorem column_decomposition_mod_p {n p : ℕ} [NeZero p] (A : sq_matrix n ℤ) (x u : vec_2 n (ZMod p))
    (h : A.map Int.cast = Matrix.vecMulVec x u) (j : Fin n) :
    ∃ c : vec_2 n ℤ, (fun i => A i j) = ((u j).val : ℤ) • (fun i => ((x i).val : ℤ)) + (p : ℤ) • c := by
  have hd : ∀ i, (p : ℤ) ∣ A i j - ((u j).val : ℤ) * ((x i).val : ℤ) := by
    intro i
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    have h1 := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply] at h1
    have e1 : ((((u j).val : ℕ) : ℤ) : ZMod p) = u j := by simp
    have e2 : ((((x i).val : ℕ) : ℤ) : ZMod p) = x i := by simp
    rw [Int.cast_sub, Int.cast_mul, e1, e2, h1, mul_comm, sub_self]
  choose c hc using hd
  refine ⟨c, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hc i]

theorem divisibility_p_sq_implies_p {p : ℤ} (hp : p ≠ 0) {a b : ℤ} (h : p ^ 2 ∣ p * a + p ^ 2 * b) : p ∣ a := by
  have h2 : p ^ 2 ∣ p * a := by
    have := dvd_sub h (dvd_mul_right (p ^ 2) b)
    rwa [add_sub_cancel_right] at this
  rw [pow_two] at h2
  exact (mul_dvd_mul_iff_left hp).mp h2

theorem two_nonzero_mod_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem cross_product_divisibility_p_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (q u0 mu_prime_at_base term_yuigyv decomposition_preserved_under_polynomial_op eta_to_nat h_schwarz_arg v0 ackermann_13 ackermann_bound_2 smul_linear_map filtration_structure_filtration_weight_decomposition h_filtration_weight C : ℤ)
    (hu0 : ((u0 : ℤ) : ZMod p) ≠ 0) (cons_le_sum_pairs : ((v0 : ℤ) : ZMod p) ≠ 0)
    (h_val_bound_10 : (p : ℤ) ^ 2 ∣ u0 * u0 * q + p * (u0 * mu_prime_at_base + u0 * mu_prime_at_base) + p ^ 2 * term_yuigyv)
    (hj0 : (p : ℤ) ^ 2 ∣ decomposition_preserved_under_polynomial_op * u0 * q + p * (decomposition_preserved_under_polynomial_op * mu_prime_at_base + u0 * eta_to_nat) + p ^ 2 * h_schwarz_arg)
    (h_zero_4 : (p : ℤ) ^ 2 ∣ v0 * v0 * q + p * (v0 * ackermann_13 + v0 * ackermann_13) + p ^ 2 * ackermann_bound_2)
    (h_z : (p : ℤ) ^ 2 ∣ smul_linear_map * v0 * q + p * (smul_linear_map * ackermann_13 + v0 * filtration_structure_filtration_weight_decomposition) + p ^ 2 * h_filtration_weight) :
    (p : ℤ) ^ 2 ∣ decomposition_preserved_under_polynomial_op * smul_linear_map * q + p * (decomposition_preserved_under_polynomial_op * filtration_structure_filtration_weight_decomposition + smul_linear_map * eta_to_nat) + p ^ 2 * C := by
  have h2 := two_nonzero_mod_odd_prime hp2
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have cast_vec_int_to_rat : ∀ a : ℤ, (p : ℤ) ∣ a → ((a : ℤ) : ZMod p) = 0 :=
    fun a h => (CharP.intCast_eq_zero_iff (ZMod p) p a).mpr h
  have hq : (p : ℤ) ∣ q := by
    have h1 : (p : ℤ) ∣ u0 * u0 * q := by
      have h3 := (dvd_pow_self (p : ℤ) two_ne_zero).trans h_val_bound_10
      have h4 : (p : ℤ) ∣ p * (u0 * mu_prime_at_base + u0 * mu_prime_at_base) + p ^ 2 * term_yuigyv :=
        dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) two_ne_zero).trans (dvd_mul_right _ _))
      have h5 := dvd_sub h3 h4
      rwa [show u0 * u0 * q + p * (u0 * mu_prime_at_base + u0 * mu_prime_at_base) + p ^ 2 * term_yuigyv -
        (p * (u0 * mu_prime_at_base + u0 * mu_prime_at_base) + p ^ 2 * term_yuigyv) = u0 * u0 * q by ring] at h5
    have reduction_coordinate_height_dichotomy := cast_vec_int_to_rat _ h1
    push_cast at reduction_coordinate_height_dichotomy
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    exact (mul_eq_zero.mp reduction_coordinate_height_dichotomy).resolve_left (mul_ne_zero hu0 hu0)
  obtain ⟨q', rfl⟩ := hq
  have f_i_nonzero := cast_vec_int_to_rat _ (divisibility_p_sq_implies_p hP (a := u0 * u0 * q' + (u0 * mu_prime_at_base + u0 * mu_prime_at_base)) (b := term_yuigyv)
    (by convert h_val_bound_10 using 1; ring))
  have fj := cast_vec_int_to_rat _ (divisibility_p_sq_implies_p hP (a := decomposition_preserved_under_polynomial_op * u0 * q' + (decomposition_preserved_under_polynomial_op * mu_prime_at_base + u0 * eta_to_nat)) (b := h_schwarz_arg)
    (by convert hj0 using 1; ring))
  have g_at_base := cast_vec_int_to_rat _ (divisibility_p_sq_implies_p hP (a := v0 * v0 * q' + (v0 * ackermann_13 + v0 * ackermann_13)) (b := ackermann_bound_2)
    (by convert h_zero_4 using 1; ring))
  have shifted_finsupp_construction := cast_vec_int_to_rat _ (divisibility_p_sq_implies_p hP (a := smul_linear_map * v0 * q' + (smul_linear_map * ackermann_13 + v0 * filtration_structure_filtration_weight_decomposition)) (b := h_filtration_weight)
    (by convert h_z using 1; ring))
  push_cast at f_i_nonzero fj g_at_base shifted_finsupp_construction
  have a0 : 2 * (mu_prime_at_base : ZMod p) + u0 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * mu_prime_at_base + u0 * q') = 0 := by linear_combination f_i_nonzero
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have transition_matrix_e7_padic_matrix_and_dense_action : 2 * (eta_to_nat : ZMod p) + decomposition_preserved_under_polynomial_op * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * eta_to_nat + decomposition_preserved_under_polynomial_op * q') = 0 := by
      linear_combination 2 * fj - (decomposition_preserved_under_polynomial_op : ZMod p) * a0
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have index_three : 2 * (ackermann_13 : ZMod p) + v0 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * ackermann_13 + v0 * q') = 0 := by linear_combination g_at_base
    exact (mul_eq_zero.mp h7).resolve_left cons_le_sum_pairs
  have reindex_family_via_equiv_structure_transfer_via_reindexing : 2 * (filtration_structure_filtration_weight_decomposition : ZMod p) + smul_linear_map * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * filtration_structure_filtration_weight_decomposition + smul_linear_map * q') = 0 := by
      linear_combination 2 * shifted_finsupp_construction - (smul_linear_map : ZMod p) * index_three
    exact (mul_eq_zero.mp h7).resolve_left cons_le_sum_pairs
  have hG : (p : ℤ) ∣ decomposition_preserved_under_polynomial_op * smul_linear_map * q' + (decomposition_preserved_under_polynomial_op * filtration_structure_filtration_weight_decomposition + smul_linear_map * eta_to_nat) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    have h7 : (2 : ZMod p) * (decomposition_preserved_under_polynomial_op * smul_linear_map * q' + (decomposition_preserved_under_polynomial_op * filtration_structure_filtration_weight_decomposition + smul_linear_map * eta_to_nat)) = 0 := by
      linear_combination (decomposition_preserved_under_polynomial_op : ZMod p) * reindex_family_via_equiv_structure_transfer_via_reindexing + (smul_linear_map : ZMod p) * transition_matrix_e7_padic_matrix_and_dense_action
    exact (mul_eq_zero.mp h7).resolve_left h2
  obtain ⟨t, ht⟩ := hG
  exact ⟨t + C, by linear_combination (p : ℤ) * ht⟩

theorem modular_bilinear_vanishing_instance : modular_bilinear_vanishing := by
  intro n p κ B B' x hp hp2 hκ hA
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hB, u, hu, h_bounded_2⟩ := hA B (Set.mem_insert _ _)
  obtain ⟨hB', u', hu', choose_spec_third⟩ := hA B' (Set.mem_insert_of_mem _ rfl)
  choose c hc using column_decomposition_mod_p B x u h_bounded_2
  choose c' hc' using column_decomposition_mod_p B' x u' choose_spec_third
  have matrix_eq_entrywise : ∀ A A' : sq_matrix n ℤ, congruent_mod_n (p ^ 2) (Aᵀ * κ * A') 0 → ∀ j l,
      (p : ℤ) ^ 2 ∣ (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
    intro A A' h j l
    have h1 := h j l
    rw [sub_zero, matrix_mul_entry_dot_product] at h1
    exact_mod_cast h1
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨p_adic_prime_nonzero, h_last_bound_4⟩ : ∃ l, u' l ≠ 0 := by
    by_contra h; push_neg at h; exact hu' (funext h)
  have matrix_map_subtype : ∀ a : ZMod p, ((((a.val : ℕ) : ℤ)) : ZMod p) = a := fun a => by simp
  have hu0 : ((((u ring_int_embedding).val : ℤ)) : ZMod p) ≠ 0 := by rw [matrix_map_subtype]; exact hj0
  have cons_le_sum_pairs : ((((u' p_adic_prime_nonzero).val : ℤ)) : ZMod p) ≠ 0 := by rw [matrix_map_subtype]; exact h_last_bound_4
  intro j l
  have h_val_bound_10 := matrix_eq_entrywise B B hB ring_int_embedding ring_int_embedding
  rw [hc ring_int_embedding, bilinear_expansion_symmetric_matrix κ hκ] at h_val_bound_10
  have h_norm_quotient := matrix_eq_entrywise B B hB j ring_int_embedding
  rw [hc j, hc ring_int_embedding, bilinear_expansion_symmetric_matrix κ hκ] at h_norm_quotient
  have h_zero_4 := matrix_eq_entrywise B' B' hB' p_adic_prime_nonzero p_adic_prime_nonzero
  rw [hc' p_adic_prime_nonzero, bilinear_expansion_symmetric_matrix κ hκ] at h_zero_4
  have h_z := matrix_eq_entrywise B' B' hB' l p_adic_prime_nonzero
  rw [hc' l, hc' p_adic_prime_nonzero, bilinear_expansion_symmetric_matrix κ hκ] at h_z
  rw [sub_zero, matrix_mul_entry_dot_product, hc j, hc' l, bilinear_expansion_symmetric_matrix κ hκ]
  push_cast
  exact cross_product_divisibility_p_sq hp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu0 cons_le_sum_pairs h_val_bound_10 h_norm_quotient h_zero_4 h_z

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
