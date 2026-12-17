import Mathlib
import Proofs.fin_prefix_degree_bounds
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.algebraic_independence_eval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.E

namespace transcendence_and_valuation_bounds

open MvPolynomial elliptic_torsion_conjecture.G

theorem gheight_support_bound (p : MvPolynomial (Fin 10) ℤ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 10 := by
  classical
  have h := Finset.card_le_card_of_injOn
    (fun d : Fin 10 →₀ ℕ => fun i : Fin 10 => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
    (s := p.support) (t := Finset.univ) (fun _ _ => by simp) ?_
  · simpa [Finset.card_univ, Fintype.card_fun] using h
  · intro d hd d' hd' iterated_deriv_eq
    ext i
    have := congrFun iterated_deriv_eq i
    simp only [Fin.mk.injEq] at this
    have h1 : d i ≤ D :=
      le_trans (elliptic_curve_lattice_period.fx_le_total_degree_of_finsupp d i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd)) hp)
    have h2 : d' i ≤ D :=
      le_trans (elliptic_curve_lattice_period.fx_le_total_degree_of_finsupp d' i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd')) hp)
    omega

theorem poly_norm_coeff_bound (p : MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : ∀ mon, |p.coeff mon| ≤ (B : ℤ)) :
    mv_polynomial_l1_norm_height_bounds_and_derivations p ≤ p.support.card * B := by
  unfold mv_polynomial_l1_norm_height_bounds_and_derivations
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun d _ => ?_
  have := hB d
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem mul_pow_le_pow_succ (δ n c : ℕ) (hc : c ≤ δ) : c * δ ^ n ≤ δ ^ (n + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ hc

theorem pow_le_pow_of_le_transcendence_and_valuation_bounds (δ : ℕ) (hδ : 1 ≤ δ) {a b : ℕ} (h : a ≤ b) : δ ^ a ≤ δ ^ b :=
  Nat.pow_le_pow_right hδ h

theorem explicit_numeric_bound (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    (δ ^ 14 * 3 + 1) * 10 + auxiliary_nat_expression_field_extension_existence_3 z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ 3) ≤
      δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have p1 : ∀ n, 1 ≤ δ ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  have hk : height_bound_definition δ ≤ δ ^ 14 := by
    unfold height_bound_definition t_pow_r_eq
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have h_pow_le_4 : 4 * δ ^ 14 ≤ δ ^ 15 := mul_pow_le_pow_succ δ 14 4 (by omega)
  have hA2 : height_bound_definition δ * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have coeff_map_3 : (height_bound_definition δ * 3 + 1) ^ z ≤ δ ^ 150 :=
    calc (height_bound_definition δ * 3 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left hA2 z
      _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (p1 15) hz
      _ = δ ^ 150 := by rw [← pow_mul]
  have homogeneous_ideal_mem : height_bound_definition δ + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have ideal_to_etale : (height_bound_definition δ * 3 + 1) ^ z * (height_bound_definition δ + 1) ≤ δ ^ 165 :=
    calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul coeff_map_3 homogeneous_ideal_mem
      _ = δ ^ 165 := by rw [← pow_add]
  have h_a_pow_bound : δ ^ 14 * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have h_indep_7 : 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ δ ^ 151 :=
    calc 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ 10 * (δ ^ 15) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_a_pow_bound 10)
      _ = 10 * δ ^ 150 := by rw [← pow_mul]
      _ ≤ δ ^ 151 := mul_pow_le_pow_succ δ 150 10 (by omega)
  have h_nu_in_lattice : auxiliary_nat_expression_field_extension_existence_3 z δ 3 ≤ δ ^ 166 := by
    unfold auxiliary_nat_expression_field_extension_existence_3
    have a := pow_le_pow_of_le_transcendence_and_valuation_bounds δ h1 (show 151 ≤ 165 by norm_num)
    have b : 2 * δ ^ 165 ≤ δ ^ 166 := mul_pow_le_pow_succ δ 165 2 (by omega)
    omega
  have h_c_le_beta : δ ^ 2 * 3 + 3 ≤ δ ^ 3 := by
    have := p1 2
    have : 6 * δ ^ 2 ≤ δ ^ 3 := mul_pow_le_pow_succ δ 2 6 (by omega)
    omega
  have h_height_ineq_2 : (δ ^ 2 * 3 + 3) * height_bound_definition δ ≤ δ ^ 17 :=
    calc _ ≤ δ ^ 3 * δ ^ 14 := Nat.mul_le_mul h_c_le_beta hk
      _ = δ ^ 17 := by rw [← pow_add]
  have hS : 2 * ((δ ^ 2 * 3 + 3) * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ 3 ≤ δ ^ 167 := by
    have a := pow_le_pow_of_le_transcendence_and_valuation_bounds δ h1 (show 17 ≤ 166 by norm_num)
    have b : 3 * δ ^ 166 ≤ δ ^ 167 := mul_pow_le_pow_succ δ 166 3 (by omega)
    omega
  have hE : auxiliary_nat_expression_field_extension_existence_3 z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ 3) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul h_nu_in_lattice hS
      _ = δ ^ 333 := by rw [← pow_add]
  have hD : (δ ^ 14 * 3 + 1) * 10 ≤ δ ^ 16 := by
    have : 10 * δ ^ 15 ≤ δ ^ 16 := mul_pow_le_pow_succ δ 15 10 (by omega)
    have := h_a_pow_bound
    nlinarith
  have a := pow_le_pow_of_le_transcendence_and_valuation_bounds δ h1 (show 16 ≤ 333 by norm_num)
  have b : 2 * δ ^ 333 ≤ δ ^ 334 := mul_pow_le_pow_succ δ 333 2 (by omega)
  have c := pow_le_pow_of_le_transcendence_and_valuation_bounds δ h1 (show 334 ≤ 20000 by norm_num)
  omega

theorem specific_poly_identity : height_zero_real ℤ = C 2 * (X 0 * X 0 * X 1) + (C (-2) * (X 0 * X 1) + C (-1)) := by
  unfold height_zero_real x0_2 x1_2
  simp only [map_neg, map_ofNat, map_one]
  ring

theorem X_eq_one {σ : Type} (i : σ) : mv_polynomial_l1_norm_height_bounds_and_derivations (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]; rfl

theorem specific_poly_norm_le_five : mv_polynomial_l1_norm_height_bounds_and_derivations (height_zero_real ℤ) ≤ 5 := by
  rw [specific_poly_identity]
  have hX : ∀ i : Fin 5, mv_polynomial_l1_norm_height_bounds_and_derivations (X i : MvPolynomial (Fin 5) ℤ) ≤ 1 := fun i => (X_eq_one i).le
  have m1 : mv_polynomial_l1_norm_height_bounds_and_derivations (X 0 * X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 := by
    refine le_trans (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _) ?_
    refine le_trans (Nat.mul_le_mul (le_trans (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _)
      (Nat.mul_le_mul (hX 0) (hX 0))) (hX 1)) (by norm_num)
  have double_poly_map : mv_polynomial_l1_norm_height_bounds_and_derivations (X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 :=
    le_trans (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _) (le_trans (Nat.mul_le_mul (hX 0) (hX 1)) (by norm_num))
  refine le_trans (elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 _ _) ?_
  refine le_trans (Nat.add_le_add (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _) (elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 _ _)) ?_
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul (le_of_eq (elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum _)) m1)
    (Nat.add_le_add (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _) (le_of_eq (elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum _)))) ?_
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul (le_of_eq (elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum _)) double_poly_map) _) _) ?_
  norm_num

theorem specific_poly_total_degree_le_three : (height_zero_real ℤ).totalDegree ≤ 3 := by
  rw [specific_poly_identity]
  refine le_trans (totalDegree_add _ _) (max_le ?_ (le_trans (totalDegree_add _ _) (max_le ?_ ?_)))
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
    simp [totalDegree_X]
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    simp [totalDegree_X]
  · simp

end transcendence_and_valuation_bounds

open MvPolynomial elliptic_torsion_conjecture.G transcendence_and_valuation_bounds in
theorem main_result_from_hypothesis_field_extension_existence_3 (h5 : algebraic_dependence_existence) : nonvanishing_construction := by
  classical
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hst h_cyclotomic_3 cyclotomic_field_class _ _ η hgen
  obtain ⟨hz, ring_equiv_mul_div_identity, hx, distance_triangle_ineq, hm⟩ := hst
  have hdesc : ∀ G : MvPolynomial (Fin 10) ℤ, aeval η G = 0 → aeval ξ G = 0 := fun G h => by
    have := hgen.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G) (by rwa [aeval_map_algebraMap])
    rwa [aeval_map_algebraMap] at this
  have h_aeval_eq_7 : (fun i : Fin 5 => aeval ξ (lam (Fin.castAdd 5 i))) = y := by
    funext i; rw [hx]; exact Fin.append_left y q i
  have h_aeval_eq_q : (fun i : Fin 5 => aeval ξ (lam (Fin.natAdd 5 i))) = q := by
    funext i; rw [hx]; exact Fin.append_right y q i
  have key : ∀ V : MvPolynomial (Fin 10) ℤ, V.totalDegree ≤ 3 → mv_polynomial_l1_norm_height_bounds_and_derivations V ≤ 2 ^ (δ ^ 2 * 3 + 3) →
      aeval ξ V = 0 → aeval η V = 0 := by
    intro V h_derivative h_support_subset_5 h_intro_var_28
    by_contra h_eta_in_v
    obtain ⟨b, corollary_Q, hb, hsum⟩ := h5 F cyclotomic_field_class z δ 3 (δ ^ 2 * 3 + 3) ξ m η V hz hδ (by norm_num)
      (by omega) distance_triangle_ineq hgen h_derivative h_support_subset_5 h_eta_in_v
    have h1 : aeval η (∑ i : Fin (height_bound_definition δ + 1), b i * V ^ (i : ℕ)) = 0 := by
      rw [map_sum]; simpa only [map_mul, map_pow] using hsum
    have h2 := hdesc _ h1
    rw [map_sum, Fin.sum_univ_succ] at h2
    simp only [map_mul, map_pow, h_intro_var_28, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero] at h2
    refine h_cyclotomic_3 (b 0) corollary_Q (hb 0).1 ⟨?_, ?_⟩ h2
    · unfold mf_from_embedding_finsupp
      exact le_trans (hb 0).2.1 (le_trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (show 14 ≤ 19999 by norm_num)))
        (by rw [mul_comm]; exact mul_pow_le_pow_succ δ 19999 3 (by omega)))
    · have hc := gheight_support_bound (b 0) (δ ^ 14 * 3) (hb 0).2.1
      have hn := poly_norm_coeff_bound (b 0) _ (hb 0).2.2
      have he := explicit_numeric_bound z δ hz hδ
      unfold coefficient_bound_power at hn
      unfold mf_from_embedding_finsupp
      have house_pow_le_pow_house : (δ ^ 14 * 3 + 1) ^ 10 ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 10
      calc mv_polynomial_l1_norm_height_bounds_and_derivations (b 0) ≤ (δ ^ 14 * 3 + 1) ^ 10 * 2 ^ (auxiliary_nat_expression_field_extension_existence_3 z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ 3)) :=
            le_trans hn (Nat.mul_le_mul_right _ hc)
        _ ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) * 2 ^ (auxiliary_nat_expression_field_extension_existence_3 z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ 3)) := Nat.mul_le_mul_right _ house_pow_le_pow_house
        _ ≤ 2 ^ (δ ^ 20000) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) he
  have hbound : ∀ P : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, ∃ j, P i = lam j) →
      (bind₁ P (height_zero_real ℤ)).totalDegree ≤ 3 ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ P (height_zero_real ℤ)) ≤ 2 ^ (δ ^ 2 * 3 + 3) := by
    intro P hP
    have total_coeff_degree : ∀ i, (P i).totalDegree ≤ 1 := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (ring_equiv_mul_div_identity.1 j).1.totalDegree_le
    have h_red : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (P i) ≤ 2 ^ (δ ^ 2) := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (ring_equiv_mul_div_identity.1 j).2
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 5) (Fin 10) (height_zero_real ℤ) P
    refine ⟨le_trans (pfaffian_as_determinant_of_submatrix total_coeff_degree) specific_poly_total_degree_le_three, le_trans (hs1 _ Nat.one_le_two_pow h_red) ?_⟩
    calc mv_polynomial_l1_norm_height_bounds_and_derivations (height_zero_real ℤ) * (2 ^ (δ ^ 2)) ^ (height_zero_real ℤ).totalDegree ≤ 8 * (2 ^ (δ ^ 2)) ^ 3 :=
          Nat.mul_le_mul (le_trans specific_poly_norm_le_five (by norm_num))
            (Nat.pow_le_pow_right Nat.one_le_two_pow specific_poly_total_degree_le_three)
      _ = 2 ^ (δ ^ 2 * 3 + 3) := by rw [← pow_mul]; ring
  have hyr : aeval (evaluate_lam_first_half lam η) (height_zero_real ℤ) = 0 := by
    obtain ⟨moller_column_decomposition, hn1⟩ := hbound (fun i => lam (Fin.castAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ moller_column_decomposition hn1 (by rw [aeval_bind₁, h_aeval_eq_7]; exact hy.1)
    rwa [aeval_bind₁] at this
  have hqr : aeval (evaluate_lam_second_half lam η) (height_zero_real ℤ) = 0 := by
    obtain ⟨moller_column_decomposition, hn1⟩ := hbound (fun i => lam (Fin.natAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ moller_column_decomposition hn1 (by rw [aeval_bind₁, h_aeval_eq_q]; exact hq.1)
    rwa [aeval_bind₁] at this
  refine ⟨hyr, hqr, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : aeval η (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) = 0 := by
      rw [map_sub]; exact h0
    have h2 := hdesc _ h1
    rw [map_sub, hx, hx] at h2
    apply ht
    have e1 : append_five y q (Fin.natAdd 5 (0 : Fin 5)) = q 0 := Fin.append_right y q 0
    have e2 : append_five y q (Fin.castAdd 5 (0 : Fin 5)) = y 0 := Fin.append_left y q 0
    rw [← e1, ← e2]; exact h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.castAdd 5 i)) (poly_g ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, h_aeval_eq_7] at h2
    exact hy.2 h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.natAdd 5 i)) (poly_g ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, h_aeval_eq_q] at h2
    exact hq.2 h2
  · intro h0
    have h2 := hdesc _ h0
    unfold distance_approximation_bounds at h2
    rw [map_prod] at h2
    exact (Finset.prod_ne_zero_iff.mpr fun j hj => (hm j (Finset.mem_filter.mp hj).2).2) h2

end elliptic_torsion_conjecture.E
