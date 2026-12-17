import Proofs.multivariate_congruence_mod
import Proofs.minkowski_lattice_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial polynomial_congruence_approximation

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem nonneg_algebraic_number_theory_minkowski_5 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem house_degree_at_least_two : 2 ≤ approximation_constant F := by
  unfold approximation_constant
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp (nonneg_algebraic_number_theory_minkowski_5 F)
  have modular_difference_expression_derivative : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem at_least_one_algebraic_number_theory_minkowski : 1 ≤ log_three_times_bound_plus_house F := by
  unfold log_three_times_bound_plus_house
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * approximation_constant F) :=
    Real.log_le_log (by norm_num) (by linarith [house_degree_at_least_two F])
  linarith [nonneg_algebraic_number_theory_minkowski_5 F]

private theorem degree_bound_algebraic_number_theory_minkowski : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ house_bound_algebraic_number_theory_minkowski F := by
  unfold house_bound_algebraic_number_theory_minkowski
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have l_pos : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have z_sub_x_ne_zero : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right z_sub_x_ne_zero (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem infinite_place_le_house_algebraic_number_theory_minkowski_4 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem house_bound_from_infinite_places_algebraic_number_theory_minkowski_3 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

private theorem exists_differential_ideal_element_small_house : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (log_three_times_bound_plus_house F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have kernel_nonzero : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, h_u_exists_4⟩ := bounded_approximation_secondary_result F _ (fun _ => Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) kernel_nonzero
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := house_degree_at_least_two F
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp (nonneg_algebraic_number_theory_minkowski_5 F)
  have ideal_restriction_norm_bound : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (h_u_exists_4 w).1
    have h2 : 1 ≤ approximation_constant F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := ideal_restriction_norm_bound (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine house_bound_from_infinite_places_algebraic_number_theory_minkowski_3 fun w => (h_u_exists_4 w).2.trans (le_of_eq ?_)
    unfold log_three_times_bound_plus_house
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine house_bound_from_infinite_places_algebraic_number_theory_minkowski_3 fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (ideal_restriction_norm_bound w)

end Field

section exponential_log_bounds_2

private theorem card_finsupp_antidiag_le_pow (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard

private theorem exp_bound_inequality_algebraic_number_theory_minkowski (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have l_pos : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have h_pow_le_n : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have e_ge_four : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) e_ge_four _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have z_sub_x_ne_zero : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have h_bound_28 : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have exp_bound_x : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have h_exp_inequality_2 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have h_exp_bound_7 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right h_pow_le_n (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [z_sub_x_ne_zero, h_bound_28]
  have opaque_X_property_from_group_data : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha l_pos, mul_nonneg (sq_nonneg (a : ℝ)) l_pos, l_pos])
    have eval_rename_sum_inr_eq_aeval_map : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have bounded_height_and_index_main_implication := mul_le_mul_of_nonneg_right h_pow_le_n (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication]
  have analytic_approx : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul opaque_X_property_from_group_data (mul_le_mul_of_nonneg_left exp_bound_x (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha l_pos, mul_nonneg (sq_nonneg (a : ℝ)) l_pos, l_pos]
  have h_sum_elim_comp : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul h_exp_inequality_2
        (mul_le_mul_of_nonneg_left exp_bound_x (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set lie_algebra_map_structure := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with h_exp_product
  have lie_map_nonneg : 0 ≤ lie_algebra_map_structure := by positivity
  have h_exp_inequality : D * lie_algebra_map_structure + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have lie_adj_intertwining : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha l_pos, mul_nonneg (sq_nonneg (a : ℝ)) l_pos, l_pos])))
    calc D * lie_algebra_map_structure ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD h_sum_elim_comp lie_map_nonneg (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← lie_adj_intertwining]; ring
  have iterated_tower_bounds_2 : N * (Real.exp r * ((D * lie_algebra_map_structure + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * lie_algebra_map_structure + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul h_exp_inequality (mul_le_mul_of_nonneg_left h_exp_bound_7 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ analytic_approx iterated_tower_bounds_2
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha l_pos, mul_nonneg (sq_nonneg (a : ℝ)) l_pos, l_pos]

end exponential_log_bounds_2

theorem prop_chain_one_alias : prop_chain_1_implication := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P h_sum_eq_3 hle
  classical
  obtain ⟨nonneg_l, ell_r_le_ell_r, hΛ⟩ := hP.size
  have hs := hP.house_bounded_by_infinite_places_place_valuation_product_bounds
  have nonvanishing_log_representation : 0 ≤ Real.log (house_bound_algebraic_number_theory_minkowski F) := by unfold house_bound_algebraic_number_theory_minkowski; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have log_rank_bound : log_three_times_bound_plus_house F ≤ Λ := by linarith
  have one_le_lambda : 1 ≤ Λ := (at_least_one_algebraic_number_theory_minkowski F).trans log_rank_bound
  have r_le_lambda : (r : ℝ) ≤ Λ := by linarith [at_least_one_algebraic_number_theory_minkowski F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (degree_bound_algebraic_number_theory_minkowski F).trans ?_
    calc house_bound_algebraic_number_theory_minkowski F = Real.exp (Real.log (house_bound_algebraic_number_theory_minkowski F)) :=
          (Real.exp_log (by unfold house_bound_algebraic_number_theory_minkowski; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [at_least_one_algebraic_number_theory_minkowski F])
  obtain ⟨δ, delta_in_ideal, small_denominator_bound, h_delta_witness, h_small_denom⟩ := exists_differential_ideal_element_small_house F
  have h_house_bound_exp : house (δ : F) ≤ Real.exp Λ := h_delta_witness.trans (Real.exp_le_exp.2 log_rank_bound)
  choose derivation_sum_orthogonality h_subspace_data h_subspace using hD F r s ℓ Λ δ hP delta_in_ideal h_house_bound_exp
  have hsurj : Function.Surjective (tensor_table_evaluate s) := fun x => (hP.jacobian_like_matrix.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ small_denominator_bound hsurj (fun i => ⟨derivation_sum_orthogonality i, h_subspace_data i⟩) P h_sum_eq_3
  obtain ⟨κ, h_kappa_bound, h_kappa_prop_2⟩ := hK F r s ℓ Λ hP
  have h_nonneg_expression : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ kernel_eval_map s := h_kappa_bound ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← h_kappa_bound] at hmem
  obtain ⟨q, hq⟩ := ideal_power_approximation_2 s κ h_nonneg_expression a P hmem
  have delta_pow_ne_zero : δ ^ a ≠ 0 := pow_ne_zero _ small_denominator_bound
  choose c hc using fun f => division_approximation_property_holds F (q f) (δ ^ a) delta_pow_ne_zero
  obtain ⟨neg_twice_imag_part, hxr⟩ : ∃ neg_twice_imag_part : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, neg_twice_imag_part f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have h_approx_bound_8 : approximation_constant F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 log_rank_bound)
    unfold log_three_times_bound_plus_house
    rw [Real.exp_add, Real.exp_log (by linarith [house_degree_at_least_two F])]
    have := Real.one_le_exp (nonneg_algebraic_number_theory_minkowski_5 F)
    nlinarith [house_degree_at_least_two F]
  have house_neg_imag_bound : ∀ f, house ((neg_twice_imag_part f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have h_house_bound_9 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) h_house_bound_exp a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply house_bound_from_infinite_places_algebraic_number_theory_minkowski_3
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ approximation_constant F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul h_approx_bound_8 ((infinite_place_le_house_algebraic_number_theory_minkowski_4 w _).trans h_house_bound_9) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have h_tower_bound : ∀ j, mv_poly_agree_up_to_degree 1 (polynomial_evaluation_shift s (κ j)) 0 := fun j => by
    simpa [h_nonneg_expression j] using eval_map_approx_constant s (κ j)
  have opaque_proposition_trivial_proof : ∀ f : Fin a → Fin (4 ^ r), mv_poly_agree_up_to_degree a (polynomial_evaluation_shift s (∏ k, κ (f k))) 0 := fun f => by
    have h := (mv_poly_agree_up_to_degree.approx_prod Finset.univ (α := fun k => polynomial_evaluation_shift s (κ (f k)))
      (β := fun k => polynomial_evaluation_shift s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => h_tower_bound (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [eval_map_prod]
  obtain ⟨h_complexity_nn, h_nonneg_7⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * polynomial_evaluation_shift s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have h_cc_nonzero : mv_poly_agree_up_to_degree a h_complexity_nn 0 := by
    have h := mv_poly_agree_up_to_degree.finsum_x Finset.univ (fun f _ => mv_poly_agree_up_to_degree.valuation_ge_scalar_mul (c f) (opaque_proposition_trivial_proof f))
    simpa [← h_nonneg_7] using h
  have hsplit : (∑ f, C (q f) * polynomial_evaluation_shift s (∏ k, κ (f k))) =
      ∑ f, C (neg_twice_imag_part f) * polynomial_evaluation_shift s (∏ k, κ (f k)) + C (δ ^ a) * h_complexity_nn := by
    rw [h_nonneg_7, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have log_bound : mv_poly_agree_up_to_degree (a + 1) (polynomial_evaluation_shift s P)
      (∑ f, C (neg_twice_imag_part f) * polynomial_evaluation_shift s (∏ k, κ (f k)) + C (δ ^ a) * h_complexity_nn) :=
    hsplit ▸ hq
  have hhom := approx_truncation h_cc_nonzero
  have h_trunc_agreement : ∀ i, mv_poly_agree_up_to_degree 1 (polynomial_evaluation_shift s (derivation_sum_orthogonality i)) 0 := fun i => by
    refine mv_poly_agree_up_to_degree.trans' (mv_poly_agree_up_to_degree.mono (h_subspace_data i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      mv_poly_agree_up_to_degree (a + 1) (polynomial_evaluation_shift s (∏ i, derivation_sum_orthogonality i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      mv_poly_agree_up_to_degree a (polynomial_evaluation_shift s (∏ i, derivation_sum_orthogonality i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := mv_poly_agree_up_to_degree.approx_prod Finset.univ (α := fun i => polynomial_evaluation_shift s (derivation_sum_orthogonality i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => h_subspace_data i) (fun i _ => h_trunc_agreement i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [eval_map_prod_pow, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      bounded_degree_coeff_condition ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨tau_to_symplectic, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 tau_to_symplectic hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose filtration_conjugation_approximation l_x_prime_eq h_filtration_bound_2 using fun f => hlift (neg_twice_imag_part f)
  choose Le h_measure_bound_3 h_lift_coeff_2 using fun μ : Fin r →₀ ℕ => hlift (h_complexity_nn.coeff μ)
  have h_sub_bound : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), bounded_degree_coeff_condition ℓ k P B →
      bounded_degree_coeff_condition ℓ k' P' B' →
      bounded_degree_coeff_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have h_val_equiv : ∀ f : Fin a → Fin (4 ^ r), bounded_degree_coeff_condition ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := bounded_degree_coeff_condition.approx_prod h_sub_bound Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => h_kappa_prop_2 (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, filtration_conjugation_approximation f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, derivation_sum_orthogonality i ^ μ i, ?_, ?_⟩
  · have h1 : mv_poly_agree_up_to_degree (a + 1) (polynomial_evaluation_shift s (∑ f, filtration_conjugation_approximation f * ∏ k, κ (f k)))
        (∑ f, C (neg_twice_imag_part f) * polynomial_evaluation_shift s (∏ k, κ (f k))) := by
      rw [eval_map_sum]
      refine mv_poly_agree_up_to_degree.finsum_x _ fun f _ => ?_
      rw [approximable_mul_image]
      have h := mv_poly_agree_up_to_degree.mul (m := 0) (k := a) (α := polynomial_evaluation_shift s (filtration_conjugation_approximation f)) (β := C (neg_twice_imag_part f))
        (by simpa [h_filtration_bound_2 f] using eval_map_approx_constant s (filtration_conjugation_approximation f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (opaque_proposition_trivial_proof f)
      rwa [zero_add] at h
    have h2 : mv_poly_agree_up_to_degree (a + 1) (polynomial_evaluation_shift s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        derivation_sum_orthogonality i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (h_complexity_nn.coeff μ)) := by
      rw [eval_map_sum, Finset.mul_sum]
      refine mv_poly_agree_up_to_degree.finsum_x _ fun μ hμ => ?_
      rw [approximable_mul_image]
      have h := mv_poly_agree_up_to_degree.mul (m := 0) (k := a) (α := polynomial_evaluation_shift s (Le μ)) (β := C (h_complexity_nn.coeff μ))
        (by simpa [h_lift_coeff_2 μ] using eval_map_approx_constant s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := mv_poly_agree_up_to_degree.valuation_ge_scalar_mul (δ ^ a) (mv_poly_agree_up_to_degree.symm' hhom)
    have h4 := mv_poly_agree_up_to_degree.add h1 (mv_poly_agree_up_to_degree.trans' h2 h3)
    rw [← eval_map_additive] at h4
    exact mv_poly_agree_up_to_degree.trans' h4 (mv_poly_agree_up_to_degree.symm' log_bound)
  · have analytic_approx : ∀ f : Fin a → Fin (4 ^ r), bounded_degree_coeff_condition ℓ (4 * a + 1) (filtration_conjugation_approximation f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := h_sub_bound 1 (a * 2) _ _ _ _ (l_x_prime_eq f) (h_val_equiv f)
      refine bounded_degree_coeff_condition.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact house_neg_imag_bound f
    have hS1 := bounded_degree_coeff_condition.finsum_x Finset.univ (fun f _ => analytic_approx f)
    have h_deg : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((h_complexity_nn.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have total_coeff_degree : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := log_bound μ (by omega)
      have hc' : (polynomial_evaluation_shift s P).coeff μ =
          ∑ f, neg_twice_imag_part f * (polynomial_evaluation_shift s (∏ k, κ (f k))).coeff μ + δ ^ a * h_complexity_nn.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have h_det_eq_4 : (δ : F) ≠ 0 := by exact_mod_cast small_denominator_bound
      have he : ((h_complexity_nn.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((polynomial_evaluation_shift s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((neg_twice_imag_part f : 𝓞 F) : F) *
            (((polynomial_evaluation_shift s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h_det_eq_4, one_pow]
        rw [hc']; push_cast; linear_combination (-((h_complexity_nn.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((polynomial_evaluation_shift s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((polynomial_evaluation_shift s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (h_val_equiv f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((neg_twice_imag_part f : 𝓞 F) : F) *
          (((polynomial_evaluation_shift s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (house_neg_imag_bound f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((polynomial_evaluation_shift s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((neg_twice_imag_part f : 𝓞 F) : F) *
            (((polynomial_evaluation_shift s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((polynomial_evaluation_shift s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((neg_twice_imag_part f : 𝓞 F) : F) *
                (((polynomial_evaluation_shift s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) h_small_denom a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have iterated_tower_bounds_2 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        bounded_degree_coeff_condition ℓ (4 * a + 1) (Le μ * ∏ i, derivation_sum_orthogonality i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have h_approx_prod_bound := bounded_degree_coeff_condition.approx_prod h_sub_bound Finset.univ derivation_sum_orthogonality (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => h_subspace i)
      simp only [hsum, Nat.cast_ofNat] at h_approx_prod_bound
      have h := h_sub_bound 1 (a * 4) _ _ _ _ (h_measure_bound_3 μ) h_approx_prod_bound
      refine bounded_degree_coeff_condition.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact h_deg μ hμ
    have h_sum_bound_8 := bounded_degree_coeff_condition.add hS1 (bounded_degree_coeff_condition.finsum_x _ iterated_tower_bounds_2)
    refine bounded_degree_coeff_condition.mono h_sum_bound_8 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact exp_bound_inequality_algebraic_number_theory_minkowski a r Λ B _ _ one_le_lambda r_le_lambda hB (by positivity) hbl (card_finsupp_antidiag_le_pow r a)

end bounded_height_framework.algebraic_number_theory_minkowski
