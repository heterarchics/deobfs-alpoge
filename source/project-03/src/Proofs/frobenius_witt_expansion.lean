module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

local instance (priority := 2000) int_algebra_inst (R : Type*) [CommRing R] : Algebra ℤ R :=
  (Int.castRingHom R).toAlgebra

theorem aeval_commutes_with_ring_homomorphism {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin 2 → A)
    (g : MvPolynomial (Fin 2) ℤ) : φ (aeval s g) = aeval (fun i => φ (s i)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]

theorem taylor_expansion_mod_q_squared {A : Type*} [CommRing A] (a u : Fin 2 → A) (q : A)
    (g : MvPolynomial (Fin 2) ℤ) :
    q ^ 2 ∣ aeval (a + q • u) g - aeval a g -
      q * (u 0 * aeval a (pderiv 0 g) + u 1 * aeval a (pderiv 1 g)) := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp
  · rename_i f g hf hg
    convert dvd_add hf hg using 1
    simp only [map_add]
    ring
  · rename_i f i hf
    obtain ⟨r, hr⟩ := hf
    have he : u 0 * aeval a (pderiv 0 (X i : MvPolynomial (Fin 2) ℤ)) +
        u 1 * aeval a (pderiv 1 (X i : MvPolynomial (Fin 2) ℤ)) = u i := by
      fin_cases i <;> simp [pderiv_X, Pi.single_apply]
    refine ⟨r * (a i + q * u i) + (u 0 * aeval a (pderiv 0 f) + u 1 * aeval a (pderiv 1 f)) * u i, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Pi.add_apply, Pi.smul_apply]
    linear_combination (a i + q * u i) * hr - q * aeval a f * he

theorem aeval_expand_p {S : Type*} [CommRing S] (p : ℕ) (s : Fin 2 → S) (g : MvPolynomial (Fin 2) ℤ) :
    aeval s (expand p g) = aeval (fun i => s i ^ p) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [expand_C, aeval_C, aeval_C]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, expand_X, map_pow, aeval_X, aeval_X]

theorem frobenius_aeval_char_p_weighted_homogeneity_frobenius_approximation {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime] [CharP S p] (s : Fin 2 → S)
    (g : MvPolynomial (Fin 2) ℤ) : aeval s g ^ p = aeval (fun i => s i ^ p) g := by
  haveI : ExpChar S p := ExpChar.prime hp.out
  induction g using MvPolynomial.induction_on
  · rename_i c
    rw [aeval_C, aeval_C]
    change (Int.castRingHom S c) ^ p = Int.castRingHom S c
    rw [eq_intCast, ← frobenius_def, map_intCast]
  · rename_i f g hf hg
    rw [map_add, map_add, add_pow_char, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

theorem expand_minus_frobenius_divisible_by_p (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ)
    (m : Fin 2 →₀ ℕ) : (p : ℤ) ∣ (expand p Φ - Φ ^ p).coeff m := by
  have h : map (Int.castRingHom (ZMod p)) (expand p Φ - Φ ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, MvPolynomial.expand_zmod, sub_self]
  have hm : (Int.castRingHom (ZMod p)) ((expand p Φ - Φ ^ p).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h]
    rfl
  exact (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hm

theorem expand_minus_frobenius_eq_c_p_times_artin_schreier (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    C (p : ℤ) * frobenius_defect_divided p Φ = expand p Φ - Φ ^ p := by
  conv_rhs => rw [as_sum (expand p Φ - Φ ^ p)]
  rw [frobenius_defect_divided, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial, Int.mul_ediv_cancel' (expand_minus_frobenius_divisible_by_p p Φ m)]

theorem lo_map_eq_aeval_witt_variables (p : ℕ) [Fact p.Prime] (g : MvPolynomial (Fin 2) ℤ) :
    lo p (map (Int.castRingHom (base_ring_p p)) g) = aeval (fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound (base_ring_p p) uniform_degree_two)) g := by
  induction g using MvPolynomial.induction_on
  · rename_i c
    simp [lo]
  · rename_i f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · rename_i f i hf
    rw [map_mul, map_mul, map_mul, hf, map_X, aeval_X]
    simp [lo]

theorem ghost_component_zero_eq_coeff_zero (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 0 w = w.coeff 0 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial]

theorem ghost_component_one_formula_witt_vector_frobenius_jacobian (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : A) * w.coeff 1 := by
  simp [WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ] <;> ring

theorem witt_polynomial_coefficients (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (i : Fin 2) :
    (teichm_ller_lift p uniform_degree_two K i).coeff 0 = X (pair_to_fin2 i 0) ∧ (teichm_ller_lift p uniform_degree_two K i).coeff 1 = X (pair_to_fin2 i 1) := by
  constructor <;> simp [teichm_ller_lift, pair_to_fin2, uniform_degree_two]

theorem map_ev_ghostComponent (p : ℕ) [Fact p.Prime] {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Fin 2) :
    WittVector.map (map φ : computable_with_exp_bound K uniform_degree_two →+* computable_with_exp_bound L uniform_degree_two) (teichm_ller_lift p uniform_degree_two K i) = teichm_ller_lift p uniform_degree_two L i := by
  ext j : 1
  rw [WittVector.map_coeff]
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · exact map_X φ _
  · exact map_zero (map φ)

theorem witt_vector_coeff_one_formula_weighted_homogeneity_frobenius_approximation (p : ℕ) [hp : Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) :
    (eval_poly_as_witt_vector p Φ).coeff 1 = lo p (pderiv 0 (reduce_phi_mod_p p Φ)) ^ p * X (pair_to_fin2 0 1) +
      lo p (pderiv 1 (reduce_phi_mod_p p Φ)) ^ p * X (pair_to_fin2 1 1) + lo p (reduce_frobenius_defect p Φ) := by
  have huni : (fun i => WittVector.map (map (Int.castRingHom (base_ring_p p)) : computable_with_exp_bound ℤ uniform_degree_two →+* computable_with_exp_bound (base_ring_p p) uniform_degree_two)
      (teichm_ller_lift p uniform_degree_two ℤ i)) = teichm_ller_lift p uniform_degree_two (base_ring_p p) := by
    funext i
    exact map_ev_ghostComponent p _ i
  rw [show eval_poly_as_witt_vector p Φ = aeval (teichm_ller_lift p uniform_degree_two (base_ring_p p)) Φ from rfl, ← huni, ← aeval_commutes_with_ring_homomorphism (WittVector.map (map (Int.castRingHom (base_ring_p p)) : computable_with_exp_bound ℤ uniform_degree_two →+* computable_with_exp_bound (base_ring_p p) uniform_degree_two))
    (teichm_ller_lift p uniform_degree_two ℤ) Φ, WittVector.map_coeff]
  have hg0 : (aeval (teichm_ller_lift p uniform_degree_two ℤ) Φ).coeff 0 = aeval (fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound ℤ uniform_degree_two)) Φ := by
    rw [← ghost_component_zero_eq_coeff_zero p, aeval_commutes_with_ring_homomorphism]
    simp only [ghost_component_zero_eq_coeff_zero, (witt_polynomial_coefficients p _).1]
  have hg1 : (aeval (teichm_ller_lift p uniform_degree_two ℤ) Φ).coeff 0 ^ p + (p : computable_with_exp_bound ℤ uniform_degree_two) * (aeval (teichm_ller_lift p uniform_degree_two ℤ) Φ).coeff 1 =
      aeval ((fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound ℤ uniform_degree_two) ^ p) + (p : computable_with_exp_bound ℤ uniform_degree_two) • fun i => X (pair_to_fin2 i 1)) Φ := by
    rw [← ghost_component_one_formula_witt_vector_frobenius_jacobian p, aeval_commutes_with_ring_homomorphism]
    refine congrArg (fun F => aeval F Φ) ?_
    funext i
    simp only [ghost_component_one_formula_witt_vector_frobenius_jacobian, (witt_polynomial_coefficients p _).1, (witt_polynomial_coefficients p _).2, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hg0] at hg1
  obtain ⟨r, hr⟩ := taylor_expansion_mod_q_squared (fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound ℤ uniform_degree_two) ^ p) (fun i => X (pair_to_fin2 i 1))
    (p : computable_with_exp_bound ℤ uniform_degree_two) Φ
  have exp_nilpotent_intertiner := aeval_expand_p p (fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound ℤ uniform_degree_two)) Φ
  have hc := congrArg (aeval (fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound ℤ uniform_degree_two))) (expand_minus_frobenius_eq_c_p_times_artin_schreier p Φ)
  rw [map_mul, aeval_C, map_sub, map_pow] at hc
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hc
  have hq : (p : computable_with_exp_bound ℤ uniform_degree_two) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : (aeval (teichm_ller_lift p uniform_degree_two ℤ) Φ).coeff 1 = aeval (fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound ℤ uniform_degree_two)) (frobenius_defect_divided p Φ) +
      (X (pair_to_fin2 0 1) * aeval (fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound ℤ uniform_degree_two) ^ p) (pderiv 0 Φ) +
        X (pair_to_fin2 1 1) * aeval (fun i => (X (pair_to_fin2 i 0) : computable_with_exp_bound ℤ uniform_degree_two) ^ p) (pderiv 1 Φ)) + (p : computable_with_exp_bound ℤ uniform_degree_two) * r := by
    refine mul_left_cancel₀ hq ?_
    linear_combination hg1 + hr - exp_nilpotent_intertiner - hc
  rw [key]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, aeval_commutes_with_ring_homomorphism,
    map_X, map_pow]
  rw [reduce_frobenius_defect, lo_map_eq_aeval_witt_variables, reduce_phi_mod_p, pderiv_map, pderiv_map, lo_map_eq_aeval_witt_variables, lo_map_eq_aeval_witt_variables, frobenius_aeval_char_p_weighted_homogeneity_frobenius_approximation p,
    frobenius_aeval_char_p_weighted_homogeneity_frobenius_approximation p]
  ring

theorem constant_coeff_implies_linear_coeff_congruence (const_coeff_cong : constant_coeff_congruence_weighted_homogeneity_frobenius_approximation) : linear_coeff_congruence := by
  intro p _ Φ
  exact witt_vector_coeff_one_formula_weighted_homogeneity_frobenius_approximation p Φ

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
