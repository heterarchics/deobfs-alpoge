import Proofs.flat_height_bound_proposal
import Proofs.coefficient_bound_arithmetic
import Proofs.algebraic_norm_height

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module

namespace flat_condition_b_defined

theorem log_q_degree_bound (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * bound_k k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (h_extra_75 : (q : ℝ) ≤ 2 * ((bound_k k : ℝ) * θ) ^ 10) :
    (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) ≤ bound_k k * θ := by
  set K : ℝ := ((bound_k k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, bound_k]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have abs_norm_pos_4 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hθs : s ^ 2 * L ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have pfaffian_as_determinant_of_submatrix : 0 ≤ s ^ 2 := sq_nonneg _
  have h_theta_2 : s ^ 2 ≤ θ := le_trans (le_mul_of_one_le_right pfaffian_as_determinant_of_submatrix hL) hθs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have h_siegel_exists : 0 ≤ θ := le_trans (sq_nonneg _) h_theta_2
  have norm_inv_two_real_le_one : r ^ 2 = θ := Real.sq_sqrt h_siegel_exists
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le h_theta_2
  have hr0 : 0 < r := by linarith
  have h_theta_nonneg : K * θ ≤ r ^ 3 := by rw [← norm_inv_two_real_le_one]; nlinarith
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have nonvanishing_log_representation : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log zero_character_bounded_denominator h_extra_75
    have k_theta_pos : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left h_theta_2 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log k_theta_pos h_theta_nonneg
    rw [Real.log_pow] at e2
    have eval_one_neg_three_sum_twelve := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  have h_one_le_gr : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
  have h_k_pow4_bound : (620 : ℝ) * (k : ℝ) ^ 4 ≤ K := by rw [← hK1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ k by linarith) 4]
  have A : (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ θ / 100 := by
    calc (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ Q * (20 * k ^ 4 * (31 * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)) hQ
      _ = (620 * (k : ℝ) ^ 4) * (Q * r) := by ring
      _ ≤ K * (Q * r) := mul_le_mul_of_nonneg_right h_k_pow4_bound (by positivity)
      _ = (Q * (100 * K)) * r / 100 := by ring
      _ ≤ r * r / 100 := by gcongr
      _ = θ / 100 := by rw [← norm_inv_two_real_le_one]; ring
  have hQs : (Q : ℝ) ≤ s ^ 2 := by nlinarith
  have B : (Q : ℝ) * L ≤ θ := le_trans (mul_le_mul_of_nonneg_right hQs (by linarith)) hθs
  have : (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) = Q * (20 * k ^ 4 * Real.log q) + 2 * (Q * L) := by ring
  rw [this]
  nlinarith

theorem aeval_weighted_homogeneous {σ' R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ' → ℕ}
    {P : MvPolynomial σ' ℤ} {D : ℕ} (hP : P.IsWeightedHomogeneous w D) (u : S) (s : σ' → R) :
    aeval (fun l => u ^ w l * φ (s l)) P = u ^ D * φ (aeval s P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = D := hP (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, eq_intCast, map_intCast, ← hw, smul_eq_mul]
  simp only [mul_comm (m _) (w _)]
  ring

theorem monomial_times_variable_weight_bound {σ' : Type} (j : ℕ) (s : σ') :
    flat_condition_e.witt_vector_poly_bound ((j : MvPolynomial σ' ℤ) * X s) j := fun m => by
  classical
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ' ℤ), coeff_C_mul, coeff_X']
  split_ifs <;> simp

theorem constructed_polynomial_weight_bound {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι)
    (hρ : ∀ i, flat_condition_e.witt_vector_poly_bound (ρ i) (2 ^ k)) (hΛ : ∀ f, flat_condition_e.witt_vector_poly_bound (Λ f) (2 ^ k))
    (hμ : ∀ f, ∀ ψ ∈ use f, flat_condition_e.witt_vector_poly_bound (μ f ψ) (2 ^ k)) (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) :
    flat_condition_e.witt_vector_poly_bound (flat_polynomial_construction ρ Λ μ use x j r) ((2 * Fintype.card Φ + 3) * 2 ^ k * (j + 3)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases r with i | b | ⟨f, ψ⟩
  · exact ((flat_condition_e.coeff_bounded_by_builder k ρ Λ μ use hρ hΛ hμ i).rename Sum.inl_injective).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · cases b
    · exact (((flat_condition_e.coeff_bounded_by_X _).sub_2 (flat_condition_e.coeff_bounded_by_X _)).sub_2
        (monomial_times_variable_weight_bound j _)).mono (by nlinarith)
    · exact (((flat_condition_e.coeff_bounded_by_X _).sub_2 ((flat_condition_e.coeff_bounded_by_X _).coeff_bounded_by_mul_X _)).sub_2
        ((flat_condition_e.coeff_bounded_by_X _).coeff_bounded_by_mul_X _)).mono (by nlinarith)
  · simp only [flat_polynomial_construction]
    split_ifs with hψ
    · exact (((flat_condition_e.coeff_bounded_by_X _).coeff_bounded_by_mul_X _).sub_2
        (((hμ f ψ hψ).rename (Sum.inl_injective.comp Sum.inl_injective)).coeff_bounded_by_mul_X _)).mono (by nlinarith)
    · exact fun m => by simp; positivity

theorem constructed_polynomial_degree_bound {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) : (flat_polynomial_construction ρ Λ μ use x j r).totalDegree ≤ k + 3 := by
  have h_idempotent_eq : ∀ s t : flat_variable_index_type ι Φ Ψ, (X s * X t : MvPolynomial (flat_variable_index_type ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    flat_condition_e.total_degree_mul_X_le s (by rw [totalDegree_X])
  have hX : ∀ s : flat_variable_index_type ι Φ Ψ, (X s : MvPolynomial (flat_variable_index_type ι Φ Ψ) ℤ).totalDegree ≤ 1 := fun s => by rw [totalDegree_X]
  have h_j_single : ∀ s : flat_variable_index_type ι Φ Ψ, ((j : MvPolynomial (flat_variable_index_type ι Φ Ψ) ℤ) * X s).totalDegree ≤ 1 := fun s => by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (flat_variable_index_type ι Φ Ψ) ℤ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  rcases r with i | b | ⟨f, ψ⟩
  · exact (totalDegree_rename_le _ _).trans (flat_condition_e.total_degree_builder_le k ρ Λ μ use hρ hΛ hμ i)
  · cases b
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hX _).trans (by omega)))) ((h_j_single _).trans (by omega)))
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((h_idempotent_eq _ _).trans (by omega)))) ((h_idempotent_eq _ _).trans (by omega)))
  · simp only [flat_polynomial_construction]
    split_ifs with hψ
    · exact (totalDegree_sub _ _).trans (max_le ((h_idempotent_eq _ _).trans (by omega))
        ((flat_condition_e.total_degree_mul_X_le _ ((totalDegree_rename_le _ _).trans (hμ f ψ hψ))).trans (by omega)))
    · simp

theorem linear_bound_from_degree (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * bound_k k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ) (y : ℝ) (hy : y ≤ 4 * k + 3 * L) :
    (Q : ℝ) * y ≤ bound_k k * θ := by
  have h_s_q_le_eta : Q * (4 * k + 3) ≤ 100 * bound_k k * (Q + 1) := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : bound_k k = 1000 * k ^ 4 := rfl
    rw [this]; nlinarith
  have hs1 : 1 ≤ 100 * bound_k k * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < bound_k k := by show 0 < 1000 * k ^ 4; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)
    positivity)
  set s : ℕ := 100 * bound_k k * (Q + 1) with hs
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hQs : ((Q * (4 * k + 3) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast h_s_q_le_eta.trans hss
  push_cast at hQs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_siegel_exists : 0 ≤ θ := le_trans (by positivity) hθ
  have hK : (1 : ℝ) ≤ bound_k k := by exact_mod_cast (show 1 ≤ bound_k k from Nat.one_le_iff_ne_zero.2 (by
    show 1000 * k ^ 4 ≠ 0; positivity))
  calc (Q : ℝ) * y ≤ Q * (4 * k + 3 * L) := mul_le_mul_of_nonneg_left hy hQ
    _ ≤ Q * ((4 * k + 3) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = (Q * (4 * k + 3)) * L := by ring
    _ ≤ ((s ^ 2 : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by push_cast; exact hQs) (by linarith)
    _ ≤ θ := hθ
    _ ≤ bound_k k * θ := le_mul_of_one_le_left h_siegel_exists hK

end flat_condition_b_defined

set_option maxHeartbeats 1000000 in
theorem main_result_190 : flat_condition_b_defined := by
  intro h_intro_89 h_intro_110 h_witness_22 h_weight_bound_11 h_intro E n a B hE hn ha h_tower_var
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c x hι hκ h_phi_eq hak hx group_convolution_form
  by_contra hlt
  push_neg at hlt
  have k_at_least_three : 3 ≤ k := ha.trans hak
  have h_house_bound : Fintype.card Φ ≤ k := by
    have : Fintype.card Φ ≤ Fintype.card Φ * (Fintype.card Ψ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨H⟩ := h_intro_89 F ι κ Φ Ψ n k c hn h_house_bound
  obtain ⟨j, a₁, M₁, β, hj, ha₁, hM₁, hβ, avoid_submodules, h_aux_8, sign_congruence, h_remaining_15, complex_sign_to_zmod2⟩ := h_witness_22 F ι κ Φ Ψ n k c H x hn k_at_least_three h_house_bound hx
  set k' : ℕ := bound_k k with hk'
  set J : ℝ := (k' : ℝ) * c.θ with left_kernel_of_one_minus_eps
  set t : ℝ := c.θ / J with ht
  have moller_column_decomposition : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg this]
  have hLE : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ moller_column_decomposition
  have h_intro_var_48 : ((bound_B_flatness_system_polynomials_and_solution_existence B k : ℕ) : ℝ) * (1 + Real.log (finrank ℚ F)) ≤ c.θ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ moller_column_decomposition (by omega)) (by positivity)) hlt
  have h_bound_sq_le_theta : (((100 * bound_k k * (B (bound_k k) + 1)) ^ 2 : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (by positivity) hLE) hlt
  have h_k_ge_one : (1 : ℝ) ≤ k' := by
    have : 1 ≤ k' := by
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      show 1 ≤ 1000 * k ^ 4; omega
    exact_mod_cast this
  have h_theta_le_bound : (1 : ℝ) ≤ c.θ := le_trans (by
    have : 1 ≤ (100 * bound_k k * (B (bound_k k) + 1)) ^ 2 := Nat.one_le_pow _ _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
        (Nat.succ_pos _))
    exact_mod_cast this) h_bound_sq_le_theta
  have h_siegel_exists : 0 < c.θ := by linarith
  have j_squared_eq_neg_one : 0 < J := by positivity
  have height_eq_one_when_in_ring : t = 1 / k' := by rw [ht, left_kernel_of_one_minus_eps]; field_simp
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [height_eq_one_when_in_ring]; positivity
  let τ : flat_variable_index_type ι Φ Ψ → ℝ := Sum.elim
    (Sum.elim (fun l => c.w l * t) (Sum.elim (fun i : Fin 4 => if i = 1 then t else 1 / 4)
      (Sum.elim (fun _ => 1 / 4) (fun y : Φ × Ψ × Bool => bif y.2.2 then 1 / 4 else
        ((10 * k ^ 3 - c.E - c.lam y.1 + min (c.mu y.1 y.2.1) (k ^ 2) : ℕ) : ℝ) * t))))
    (Sum.elim (fun i : Fin 5 => if i = 0 then t else if i = 3 then t / 2 else 1 / 4)
      (fun f => ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t))
  let pl : ℕ → flat_variable_index_type ι Φ Ψ := fun i => if i = 0 then .inl (.inr (.inl 0)) else .inr (.inl 0)
  let index_map_apply : ℕ → 𝓞 F := fun i => if i = 0 then H.U else a₁
  let g : ℕ → ℕ := fun i => if i = 0 then 1 else 60 * k ^ 4
  let γ : ℕ → ℝ := fun i => if i = 0 then (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t else
    (((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set graded_module_and_diophantine_approximation : 𝓞 F := H.M * Θ * H.U * a₁ * M₁ * β with hMb
  have h_shift_integrality := bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.height_function_properties_holds_diophantine_approximation_minkowski_2 F
  have h_applied_3 : ∀ f, c.E + c.lam f + 1 ≤ 10 * k ^ 3 := fun f => by
    have h1 := c.size.2.1
    have h2 := (c.lead f).1.2.2.2
    have h3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have tk_plus_one_le : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
  have h_k_prime_def : k' = 1000 * k ^ 4 := rfl
  have hk12 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have sq_le_cube : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have cube_le_fourth : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k_ge_three : (3 : ℝ) ≤ k := by exact_mod_cast k_at_least_three
  have k_prime_lower : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by rw [h_k_prime_def]; push_cast; ring
  have h_cube_le_fourth_2 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htJ : t * J = c.θ := by rw [ht]; field_simp
  have theta_le_j : c.θ ≤ J := by rw [left_kernel_of_one_minus_eps]; exact le_mul_of_one_le_left h_siegel_exists.le h_k_ge_one
  have h_pow_four_ge_one : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have house_pow_le_pow_house : ∀ m : ℕ, 3 * (k : ℝ) ^ m * c.θ ≤ (k : ℝ) ^ (m + 1) * c.θ := fun m => by
    apply mul_le_mul_of_nonneg_right _ h_siegel_exists.le
    rw [pow_succ, mul_comm 3]; exact mul_le_mul_of_nonneg_left k_ge_three (by positivity)
  have hp0 := house_pow_le_pow_house 0
  have hp1 := house_pow_le_pow_house 1
  have hp2 := house_pow_le_pow_house 2
  have hp3 := house_pow_le_pow_house 3
  norm_num at hp0 hp1 hp2 hp3
  have bilinear_form_sub_left : m3_bound_coefficient n F ≤ c.θ / 8 := by linarith [hx.2.1]
  have h_card_eq_degree : Fintype.card (flat_variable_index_type ι Φ Ψ) ≤ 7 * a := by
    simp only [flat_variable_index_type, Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [h_phi_eq]
  have card_ge_two : Fintype.card ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) ≤ 7 * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit]
    nlinarith [h_phi_eq]
  have hb_cast_k : B k' ≤ bound_B_flatness_system_polynomials_and_solution_existence B k := by
    unfold bound_B_flatness_system_polynomials_and_solution_existence
    calc B k' ≤ B k' + 1 := Nat.le_succ _
      _ ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h_bound_cj : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J := by
    have := (Nat.cast_le (α := ℝ)).2 hb_cast_k
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (bound_B_flatness_system_polynomials_and_solution_existence B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ c.θ := hlt
      _ ≤ J := theta_le_j
  have key : ∀ r : ℝ, 1 / 8 ≤ r → r ≤ k' / 4 → m3_bound_coefficient n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    constructor
    · rw [mul_assoc, htJ]; have := mul_le_mul_of_nonneg_right h1 h_siegel_exists.le; linarith
    · rw [height_eq_one_when_in_ring, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have bound_coefficient_range : ∀ r : ℕ, 1 ≤ r → r ≤ 250 * k ^ 4 → m3_bound_coefficient n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    refine key r (by have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                     linarith) ?_
    have : (r : ℝ) ≤ 250 * (k : ℝ) ^ 4 := by exact_mod_cast h2
    rw [k_prime_lower]; linarith
  have y_lt_bound : (k' : ℝ) / 4 * t = 1 / 4 := by rw [height_eq_one_when_in_ring]; field_simp
  have hτ : ∀ l, m3_bound_coefficient n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    have one_minus_s_sq : m3_bound_coefficient n F ≤ 1 / 4 * J ∧ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have := key (k' / 4) (by rw [k_prime_lower]; linarith) le_rfl
      rwa [y_lt_bound] at this
    rintro ((l | i | y | ⟨f, ψ, b⟩) | i | f)
    · have h1 := (c.size.2.2 l).1
      have h2 := (c.size.2.2 l).2.1
      exact bound_coefficient_range (c.w l) h1 (by omega)
    · show m3_bound_coefficient n F ≤ (if i = 1 then t else 1 / 4) * J ∧ (if i = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using bound_coefficient_range 1 le_rfl (by omega)
      · exact one_minus_s_sq
    · exact one_minus_s_sq
    · cases b
      · have h_eq_to_matrix := h_applied_3 f
        exact bound_coefficient_range (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) (by omega)
          (by have := Nat.min_le_right (c.mu f ψ) (k ^ 2); omega)
      · exact one_minus_s_sq
    · show m3_bound_coefficient n F ≤ (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) * J ∧
        (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using bound_coefficient_range 1 le_rfl (by omega)
      · have := key (1 / 2) (by norm_num) (by rw [k_prime_lower]; linarith)
        rwa [one_div_mul_eq_div] at this
      · exact one_minus_s_sq
    · have h_eq_to_matrix := h_applied_3 f
      exact bound_coefficient_range (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) (by omega) (by omega)
  have kernel_nonzero := H.ne
  have module_nonzero : graded_module_and_diophantine_approximation ≠ 0 := by
    simp only [hMb]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero kernel_nonzero.2.2.1 kernel_nonzero.2.2.2) kernel_nonzero.2.1) ha₁) hM₁) hβ
  have h_log_norm_bound_4 : ∀ y : 𝓞 F, y ≠ 0 → cone_height y ≤ log_house y := fun y hy => (h_shift_integrality y y hy hy).2.1
  have place_data : cone_height H.U ≤ 14 * k ^ 3 * c.θ := (h_log_norm_bound_4 _ kernel_nonzero.2.1).trans H.small.2.2.2.1
  have log_norm_height_le : cone_height a₁ ≤ 2 * c.θ := (h_log_norm_bound_4 _ ha₁).trans h_aux_8
  have h_recursive_bound : ∀ pair_element < 2, g pair_element ≤ k' ∧ index_map_apply pair_element ∣ graded_module_and_diophantine_approximation ∧ cone_height (index_map_apply pair_element) ≤ J / 4 ∧ 0 ≤ γ pair_element ∧
      γ pair_element + 1 / k' ≤ g pair_element * (cone_height (index_map_apply pair_element) / J) := by
    intro pair_element j_eq_j_prime
    have h_left_kernel_8 : J = k' * c.θ := left_kernel_of_one_minus_eps
    have h_bound_ratio : (1 : ℝ) / k' = c.θ / J := by rw [h_left_kernel_8]; field_simp
    interval_cases pair_element
    · simp only [g, index_map_apply, γ, if_pos rfl]
      refine ⟨by omega, ⟨H.M * Θ * a₁ * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [h_left_kernel_8, k_prime_lower]; linarith
      · have hp := H.place.2
        rw [← height_eq_one_when_in_ring, ht, Nat.cast_one, one_mul]
        rw [show (((10 * k ^ 3 : ℕ) : ℝ) + 1) * (c.θ / J) + c.θ / J = (((10 * k ^ 3 : ℕ) : ℝ) + 2) * c.θ / J by ring]
        apply div_le_div_of_nonneg_right _ j_squared_eq_neg_one.le
        push_cast at hp ⊢; linarith
    · simp only [g, index_map_apply, γ, if_neg one_ne_zero]
      refine ⟨by omega, ⟨H.M * Θ * H.U * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [h_left_kernel_8, k_prime_lower]; linarith
      · rw [h_bound_ratio, ht]
        rw [show ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * (c.θ / J) + c.θ / J)
          = ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 2 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * c.θ) / J by ring]
        rw [show ((60 * k ^ 4 : ℕ) : ℝ) * (cone_height a₁ / J) = (((60 * k ^ 4 : ℕ) : ℝ) * cone_height a₁) / J by ring]
        apply div_le_div_of_nonneg_right _ j_squared_eq_neg_one.le
        push_cast
        have := mul_le_mul_of_nonneg_left avoid_submodules (show (0 : ℝ) ≤ 60 * (k : ℝ) ^ 4 by positivity)
        linarith
  have height_bound_12 : cone_height graded_module_and_diophantine_approximation ≤ k' * J := by
    have e1 := (h_shift_integrality _ _ kernel_nonzero.2.2.1 kernel_nonzero.2.2.2).2.2.1
    have n1 := mul_ne_zero kernel_nonzero.2.2.1 kernel_nonzero.2.2.2
    have e2 := (h_shift_integrality _ _ n1 kernel_nonzero.2.1).2.2.1
    have shift_two_2 := mul_ne_zero n1 kernel_nonzero.2.1
    have eval_one_neg_three_sum_twelve := (h_shift_integrality _ _ shift_two_2 ha₁).2.2.1
    have degree_triple := mul_ne_zero shift_two_2 ha₁
    have eval_one_plus_three_sum_twelve := (h_shift_integrality _ _ degree_triple hM₁).2.2.1
    have square_cubic_bound := mul_ne_zero degree_triple hM₁
    have eval_zero_neg_poly_eq_t_minus_three_sq := (h_shift_integrality _ _ square_cubic_bound hβ).2.2.1
    have exponential_size_bound := (h_log_norm_bound_4 _ kernel_nonzero.2.2.1).trans H.small.2.2.1
    have product_le_exponential := H.small.2.2.2.2
    have complex_expression_le_bound := (h_log_norm_bound_4 _ hM₁).trans sign_congruence
    have bound_le_two_pow_threshold := (h_log_norm_bound_4 _ hβ).trans h_remaining_15
    rw [hMb, eval_zero_neg_poly_eq_t_minus_three_sq, eval_one_plus_three_sum_twelve, eval_one_neg_three_sum_twelve, e2, e1]
    have : (k' : ℝ) * J = 1000 * (k : ℝ) ^ 4 * (1000 * (k : ℝ) ^ 4 * c.θ) := by rw [left_kernel_of_one_minus_eps, k_prime_lower]
    rw [this]
    have hsum : cone_height H.M + cone_height Θ + cone_height H.U + cone_height a₁ + cone_height M₁ + cone_height β ≤
        1000 * (k : ℝ) ^ 4 * c.θ := by linarith
    refine hsum.trans ?_
    have k_nonneg : 0 ≤ 1000 * (k : ℝ) ^ 4 * c.θ := by positivity
    exact le_mul_of_one_le_left k_nonneg (by linarith)
  have h_nondeg_jacobian_lift := h_tower_var F (flat_variable_index_type ι Φ Ψ) ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) 2 k' J h_card_eq_degree card_ge_two (by omega)
    (by omega) h_bound_cj
  obtain ⟨q, hq, h_extra_75, hq'⟩ := h_nondeg_jacobian_lift pl index_map_apply g τ γ graded_module_and_diophantine_approximation (by linarith) hτ h_recursive_bound module_nonzero height_bound_12
  obtain ⟨hlq, h_weighted_bound_5⟩ := flat_condition_e.log_and_weighted_bound k (B (bound_k k)) c.θ k_at_least_three h_bound_sq_le_theta q hq.two_le h_extra_75
  have h_log_pos_5 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have i_le_r_p_pow : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg h_siegel_exists.le h_log_pos_5.le)
    rw [← hi] at this
    exact (le_div_iff₀ h_log_pos_5).1 this
  have h_theta_bound_5 : c.θ ≤ (i + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q)
    rw [← hi] at this
    exact ((div_le_iff₀ h_log_pos_5).1 this.le)
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < i := Nat.floor_pos.2 ((one_le_div h_log_pos_5).2 hlq)
  obtain ⟨Y, e, h_y_exists_9, hermitian_diag_result, ⟨m_sum_le_y, h_orth_nilp⟩, h_le_y_prime, ⟨h_decomp_15, h_remainder_10⟩, ⟨h_decomp_18, geometry_data⟩, h_monomial_factorization, h_def_11, h_w_property⟩ :=
    complex_sign_to_zmod2 q i hq.two_le i_le_r_p_pow h_theta_bound_5 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have existence_special_eigenvector : ∀ l, approximation_by_surjective_eval n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      ((B k' : ℕ) : ℝ) * (log_house (Y l) - e l * Real.log q) ≤ J := by
    have h_sum_bound_4 := flat_condition_b_defined.log_q_degree_bound k (B k') c.θ (1 + Real.log (finrank ℚ F)) k_at_least_three moller_column_decomposition h_intro_var_48 q hq.two_le h_extra_75
    have h_divisibility_cond : ∀ l, e l * Real.log q ≤ 1 / 4 * J := fun l => by
      have := (h_def_11 l).2.1
      have h_pow_theta_nonneg : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
      rw [left_kernel_of_one_minus_eps, k_prime_lower]; linarith
    have h_error_bound_eq : ∀ (r : ℕ) l, e l = r * i → e l * Real.log q ≤ r * t * J := fun r l hr => by
      rw [hr, mul_assoc, htJ]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left i_le_r_p_pow (by positivity)
    intro l
    obtain ⟨hf, slope_eq_lambda, hlh⟩ := h_def_11 l
    refine ⟨hf, ?_, ?_⟩
    · rcases l with ((l | i' | y | ⟨f, ψ, b⟩) | i' | f)
      · exact h_error_bound_eq (c.w l) _ (h_y_exists_9 l).2
      · show _ ≤ (if i' = 1 then t else 1 / 4) * J
        split_ifs with h1
        · subst h1; simpa using h_error_bound_eq 1 _ (by rw [h_orth_nilp, one_mul])
        · exact h_divisibility_cond _
      · exact h_divisibility_cond _
      · cases b
        · exact h_error_bound_eq _ _ (h_le_y_prime f ψ)
        · exact h_divisibility_cond _
      · show _ ≤ (if i' = 0 then t else if i' = 3 then t / 2 else 1 / 4) * J
        split_ifs with h0 h3
        · subst h0; simpa using h_error_bound_eq 1 _ (by rw [h_remainder_10, one_mul])
        · subst h3
          rw [geometry_data]
          have h2 : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := Nat.cast_div_le
          have : t / 2 * J = c.θ / 2 := by rw [div_mul_eq_mul_div, htJ]
          rw [this]
          nlinarith
        · exact h_divisibility_cond _
      · exact h_error_bound_eq _ _ (h_monomial_factorization f).2
    · calc ((B k' : ℕ) : ℝ) * (log_house (Y l) - e l * Real.log q)
          ≤ (B k' : ℝ) * (20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) :=
            mul_le_mul_of_nonneg_left hlh (by positivity)
        _ ≤ k' * c.θ := h_sum_bound_4
  have height_and_eval_zero : ∀ r, height_bound_algebraic_independence k' (B k') J (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j r) := by
    intro r
    have h_teichmuller_mem : ∀ i, flat_condition_e.witt_vector_poly_bound (c.ρ i) (2 ^ k) := fun i m => by
      obtain ⟨D, hD⟩ := (c.rel i).1
      have := hD.2.1 m; push_cast; exact this
    have h_mapped_matrix : ∀ f, flat_condition_e.witt_vector_poly_bound (c.Λ f) (2 ^ k) := fun f m => by
      have := (c.lead f).1.2.1 m; push_cast; exact this
    have w_is_integral : ∀ f, ∀ ψ ∈ c.use f, flat_condition_e.witt_vector_poly_bound (c.μ f ψ) (2 ^ k) := fun f ψ hψ m => by
      have := (c.term f ψ hψ).1.2.1 m; push_cast; exact this
    refine ⟨(flat_condition_b_defined.constructed_polynomial_degree_bound k j _ _ _ _ x (fun i => ?_) (fun f => (c.lead f).1.1)
      (fun f ψ hψ => (c.term f ψ hψ).1.1) r).trans (by omega), fun m => ?_⟩
    · obtain ⟨D, hD⟩ := (c.rel i).1; exact hD.1
    have hc := flat_condition_b_defined.constructed_polynomial_weight_bound k j _ _ _ _ x h_teichmuller_mem h_mapped_matrix w_is_integral r m
    have hA : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have ring_equiv_mul_div_identity := flat_condition_e.log_bound_le_log_coefficient_weight_bounds (by nlinarith) hc
    refine le_trans (mul_le_mul_of_nonneg_left ring_equiv_mul_div_identity (Nat.cast_nonneg _)) ?_
    apply flat_condition_b_defined.linear_bound_from_degree k (B k') c.θ (1 + Real.log (finrank ℚ F)) k_at_least_three moller_column_decomposition h_intro_var_48
    have moller_character_formula : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hA' : (1 : ℝ) ≤ ((2 * Fintype.card Φ + 3) * 2 ^ k : ℕ) := by exact_mod_cast hA
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log ((2 * Fintype.card Φ + 3) * 2 ^ k) ≤ 4 * k := by
      refine le_trans (Real.log_le_log (by positivity) ?_) (flat_condition_e.log_poly_exp_bound k k_at_least_three)
      push_cast
      have : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast h_house_bound
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 : Real.log ((j : ℝ) + 3) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      have z_sub_x_ne_zero : Real.log ((j : ℝ) + 3) ≤ Real.log (8 * finrank ℚ F) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at z_sub_x_ne_zero
      have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have h_last_bound := Real.log_nonneg moller_character_formula
      push_cast at z_sub_x_ne_zero
      linarith
    linarith
  obtain ⟨p, hp, σ, hpq, h_fixes_mem, hkp, h_forall_b_y⟩ := hq' Y e (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j) existence_special_eigenvector
    (fun r => ⟨height_and_eval_zero r, h_w_property r⟩) (fun pair_element j_eq_j_prime => by interval_cases pair_element <;> simp [pl, index_map_apply, hermitian_diag_result, h_decomp_15])
  obtain ⟨adjusted_quadratic_form, h_inv_ge_one⟩ : ∃ adjusted_quadratic_form : witt_vector_over_Zp p, (q : witt_vector_over_Zp p) * adjusted_quadratic_form = 1 := by
    have kernel_nonzero : ((q : ℕ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p q]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hd)
    have hu : IsUnit (q : witt_vector_over_Zp p) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      have := map_natCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) q
      rw [show (q : witt_vector_over_Zp p).coeff 0 = WittVector.constantCoeff (q : witt_vector_over_Zp p) from rfl, this]
      exact kernel_nonzero)
    exact hu.exists_right_inv
  let z' : flat_variable_index_type ι Φ Ψ → witt_vector_over_Zp p := fun l => adjusted_quadratic_form ^ e l * σ (Y l)
  have hz' : ∀ l, (q : witt_vector_over_Zp p) ^ e l * z' l = σ (Y l) := fun l => by
    simp only [z', ← mul_assoc, ← mul_pow, h_inv_ge_one, one_pow, one_mul]
  have hK := h_forall_b_y z' hz'
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hδ, hmem⟩ := group_convolution_form p (by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : bound_k k = 1000 * k ^ 4 := rfl
    omega)
  have hkk' : k + 3 ≤ k' := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : bound_k k = 1000 * k ^ 4 := rfl
    omega
  obtain ⟨witt_map_in_graded_ideal, h_pair_2⟩ := h_weight_bound_11 F ι κ Φ Ψ p n k k' (10 * k ^ 3) (13 * k ^ 4 + 10 * k ^ 3) j c x pl g τ γ t h hn hkk' height_of_finite_family_nonneg
    (by simp [pl]) (by simp [g]) (by simp [γ]) (fun l => rfl) (by simp [τ])
    (fun f ψ => by
      have hle : (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) + c.E + c.lam f ≤ 10 * k ^ 3 + c.mu f ψ := by
        have := h_applied_3 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) height_of_finite_family_nonneg)
    (fun f => by
      have hle : (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) + c.lam f ≤ 13 * k ^ 4 + 10 * k ^ 3 := by
        have := h_applied_3 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) height_of_finite_family_nonneg)
    hmem
  let n_le_T_choice_cardinality_bounds_2 : Fin 6 → flat_variable_index_type ι Φ Ψ :=
    ![.inl (.inl (x 0)), .inl (.inl (x 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]
  have h2 := h_intro p n k (2 * k + 2) k' (60 * k ^ 4) j δ (flat_variable_index_type ι Φ Ψ) _ n_le_T_choice_cardinality_bounds_2 (.inr (.inl false)) (.inr (.inl true))
    (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j) pl g τ γ (omega c.Λ) ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1) * t) h hn height_bound_with_discriminant_height_and_lattice_definitions hhom
    hδ (by
      have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      have : bound_k k = 1000 * k ^ 4 := rfl
      omega) rfl rfl (by simp [pl, n_le_T_choice_cardinality_bounds_2]) (by simp [g]) witt_map_in_graded_ideal (by
      apply le_of_eq
      simp [τ, γ, n_le_T_choice_cardinality_bounds_2]
      ring) h_pair_2
  have h0 := hK _ h2
  rw [(h_intro_110 p n k' (flat_variable_index_type ι Φ Ψ) _ (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j) z' hn).1] at h0
  have hu : IsUnit (aeval z' (omega c.Λ * X (n_le_T_choice_cardinality_bounds_2 2) ^ k * X (n_le_T_choice_cardinality_bounds_2 5) ^ (60 * k ^ 4 + k))) := by
    have is_unit_adjusted_form : IsUnit adjusted_quadratic_form := ⟨⟨adjusted_quadratic_form, q, by rw [mul_comm]; exact h_inv_ge_one, h_inv_ge_one⟩, rfl⟩
    have copy_2 := h_fixes_mem
    simp only [hMb, map_mul] at copy_2
    have uβ := isUnit_of_mul_isUnit_right copy_2
    have r1 := isUnit_of_mul_isUnit_left copy_2
    have is_unit_right := isUnit_of_mul_isUnit_right r1
    have r2 := isUnit_of_mul_isUnit_left r1
    have twisted_action_on_triple := isUnit_of_mul_isUnit_right r2
    have real_inequality_convexity := isUnit_of_mul_isUnit_left r2
    have zmod4_eval_ring_hom := isUnit_of_mul_isUnit_left real_inequality_convexity
    have outer_measure := isUnit_of_mul_isUnit_left zmod4_eval_ring_hom
    have h_is_unit_8 := isUnit_of_mul_isUnit_right zmod4_eval_ring_hom
    have log_height_bound : ∀ f, z' (.inr (.inr f)) * aeval (z' ∘ Sum.inl ∘ Sum.inl) (c.Λ f) =
        adjusted_quadratic_form ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * (H.y f * aeval c.z (c.Λ f))) := by
      intro f
      have hcomp : (z' ∘ Sum.inl ∘ Sum.inl) = fun l => (adjusted_quadratic_form ^ i) ^ c.w l * σ (c.z l) := by
        funext l
        simp only [Function.comp, z', (h_y_exists_9 l).1, (h_y_exists_9 l).2, ← pow_mul, mul_comm i]
      rw [hcomp, flat_condition_b_defined.aeval_weighted_homogeneous σ (c.lead f).1.2.2.1]
      simp only [z', (h_monomial_factorization f).1, (h_monomial_factorization f).2, map_mul]
      have h_eq_to_matrix := h_applied_3 f
      have hsplit : (13 * k ^ 4 + 10 * k ^ 3 - c.E) * i = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + i * c.lam f := by
        rw [mul_comm i, ← add_mul]; congr 1; omega
      rw [hsplit, pow_add, pow_mul adjusted_quadratic_form i]
      ring
    have sym_implies : aeval z' (omega c.Λ) =
        z' (.inl (.inr (.inl 1))) * (adjusted_quadratic_form ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * Θ)) := by
      simp only [omega, map_mul, map_sum, aeval_X, aeval_rename, log_height_bound]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.mul_sum]
      simp only [map_mul]
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, sym_implies]
    refine ((IsUnit.mul ?_ (is_unit_adjusted_form.pow _ |>.mul ?_)).mul ?_).mul ?_
    · exact (is_unit_adjusted_form.pow _).mul (by rw [m_sum_le_y]; exact outer_measure)
    · rw [map_mul]; exact uβ.mul h_is_unit_8
    · exact ((is_unit_adjusted_form.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 0)))); rw [h_decomp_15]; exact twisted_action_on_triple)).pow _
    · exact ((is_unit_adjusted_form.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 3)))); rw [h_decomp_18]; exact is_unit_right)).pow _
  have hc := (hu.map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).ne_zero
  exact pow_ne_zero _ hc h0

end bounded_height_framework.Flat
