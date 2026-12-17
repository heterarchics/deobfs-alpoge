import Proofs.flat_height_bound_proposal
import Proofs.house_weight_bounds
import Proofs.house_weight_log_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module

namespace flat_nonneg_house_bound

variable {F : Type} [Field F] [NumberField F]

theorem flat_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem two_not_unit_in_ring_of_integers : ¬ IsUnit ((2 : ℤ) : 𝓞 F) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) 2, Algebra.norm_algebraMap] at h
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  rw [isUnit_pow_iff hr.ne', Int.isUnit_iff] at h
  omega

theorem house_add_mul_bound (z w : 𝓞 F) (j : ℕ) :
    house (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) ≤ house (z : F) + j * house (w : F) := by
  have e : (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) = (z : F) + j • (w : F) := by
    push_cast
    rw [nsmul_eq_mul]
  rw [e]
  unfold house
  rw [map_add, map_nsmul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl norm_nsmul_le)

end flat_nonneg_house_bound

open flat_nonneg_house_bound flat_condition_d in
theorem flat_final_implication_chain_result : flat_nonneg_house_bound := by
  intro h_intro_53 h_intro_38 h_4 h_theta_diff_2 F _ _ ι κ Φ Ψ _ n k c H x hn hk hΦ hx
  classical
  obtain ⟨hw, bilinear_form_sub_left, hinf, hnorm⟩ := hx
  obtain ⟨-, hE, hwl⟩ := c.size
  obtain ⟨h_deg_le_s, h_small_component, -, -, -⟩ := H.small
  obtain ⟨flat_section, -, -, hy'⟩ := H.flat
  have h_ne_zero_right : H.Δ ≠ 0 := H.ne.1
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by linarith
  have log_le_id_2 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg moller_column_decomposition
  have h_nm : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := flat_nonneg
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have log_rank_bound_2 : 40 * (1 + Real.log (finrank ℚ F)) ≤ m3_bound_coefficient n F := by
    unfold m3_bound_coefficient
    have h1 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by nlinarith
    have h2 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F := by linarith
    have h3 : (1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F ≤
        (n : ℝ) ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F)
      linarith
    linarith
  have hθ : 320 * (1 + Real.log (finrank ℚ F)) ≤ c.θ := by linarith
  have h_siegel_exists : 0 ≤ c.θ := by linarith
  have h_witness_97 : 32 * (log_house H.Δ + Real.log (3 * approximation_constant F)) ≤ c.θ := by linarith
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have residue_ring_hom : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK 4
    norm_num at this
    linarith
  have h_cube_le_fourth : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_81c_theta_le : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right residue_ring_hom h_siegel_exists
  have h_log_two_nonneg : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have log_five_le_four : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have is_homogeneous_2 : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have sq_le_cube : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_k_le_cube : k ≤ k ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have h_applied_3 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := is_homogeneous_2 f; omega
  have hz : ∀ m : Fin 2, log_house (c.z (x m)) ≤ c.θ := fun m => by
    have := (hwl (x m)).2.2.2
    rw [hw m] at this
    simpa using this
  obtain ⟨j, M, hj, omega1_relation, h_extra_77, hM3, index_bound, hst⟩ := h_theta_diff_2 F (c.z (x 0)) (c.z (x 1)) H.Δ c.θ h_ne_zero_right (hz 0) (hz 1)
    h_witness_97 (by linarith) hinf hnorm
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, a = c.z (x 0) + (j : 𝓞 F) * c.z (x 1) := ⟨_, rfl⟩
  rw [← ha] at index_bound hst
  have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := index_bound (InfinitePlace.mk σ)
    have h2 : (InfinitePlace.mk σ) (((0 : 𝓞 F)) : F) = 0 := by simp
    rw [h0, h2, mul_zero] at h1
    linarith [Real.exp_pos (c.θ - 9)]
  have log_place_lower_bound : ∀ v : InfinitePlace F, c.θ - 9 - Real.log (finrank ℚ F) ≤ Real.log (v (a : F)) := by
    intro v
    have hpos : 0 < v (a : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast ha0)
    have h1 := Real.log_le_log (Real.exp_pos _) (index_bound v)
    rw [Real.log_exp, Real.log_mul moller_character_formula.ne' hpos.ne'] at h1
    linarith
  have log_bound_4 : c.θ - 9 - Real.log (finrank ℚ F) ≤ cone_height a := by
    have hs := house_place_log_bounds.ring_int_log_sum_formula a ha0
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c.θ - 9 - Real.log (finrank ℚ F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (log_place_lower_bound w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hm, ← hs] at hle
    exact le_of_mul_le_mul_left hle moller_character_formula
  have h_coeff_bound_2 : house ((a : 𝓞 F) : F) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ := by
    rw [ha]
    refine (house_add_mul_bound _ _ j).trans ?_
    have h0 := (house_le_exp_weight (c.z (x 0))).trans (Real.exp_le_exp.mpr (hz 0))
    have h1 := (house_le_exp_weight (c.z (x 1))).trans (Real.exp_le_exp.mpr (hz 1))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj' (Real.exp_pos c.θ).le]
  have house_log_bound_2 : log_house a ≤ c.θ + (Real.log 5 + Real.log (finrank ℚ F)) := by
    have hB : (1 : ℝ) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp h_siegel_exists)
    refine (weight_le_log_house_bound hB h_coeff_bound_2).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (1 + 4 * finrank ℚ F) ≤ Real.log 5 + Real.log (finrank ℚ F) := by
      rw [← Real.log_mul (by norm_num) moller_character_formula.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hu0 : ((2 : ℤ) : 𝓞 F) * H.Δ ≠ 0 := mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℤ) ≠ 0)) h_ne_zero_right
  obtain ⟨m, one_le_exp_beta, h_norm_sq_2⟩ := h_4 F Φ H.y (((2 : ℤ) : 𝓞 F) * H.Δ) 1 (12 * k ^ 3 * c.θ) hu0 H.mean
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, β = ((1 : ℤ) : 𝓞 F) + m * (((2 : ℤ) : 𝓞 F) * H.Δ) := ⟨_, rfl⟩
  rw [← hβ] at one_le_exp_beta h_norm_sq_2
  have beta_ne_zero : β ≠ 0 := by
    intro h0
    apply two_not_unit_in_ring_of_integers (F := F)
    refine isUnit_iff_exists_inv.mpr ⟨-(m * H.Δ), ?_⟩
    rw [hβ] at h0
    push_cast at h0 ⊢
    linear_combination -h0
  have h_log_house_bound_17 : log_house (((2 : ℤ) : 𝓞 F)) ≤ Real.log 2 := weight_le_log_house_bound (by norm_num) (by
    have e2 : ((((2 : ℤ) : 𝓞 F)) : F) = ((2 : ℤ) : F) := by norm_cast
    rw [e2, house_intCast]
    norm_num)
  have hcard : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have := mul_le_mul_of_nonneg_right (show (Fintype.card Φ : ℝ) ≤ k by exact_mod_cast hΦ)
      (by positivity : (0 : ℝ) ≤ 12 * k ^ 3 * c.θ)
    calc _ ≤ (k : ℝ) * (12 * k ^ 3 * c.θ) := this
      _ = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
  have h_det_norm_lower_bound : log_house (((2 : ℤ) : 𝓞 F) * H.Δ) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * approximation_constant F) ≤
      Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have exponential_size_bound := height_mul_le_add_height_bounds_and_polynomial_evaluation (((2 : ℤ) : 𝓞 F)) H.Δ
    have product_le_exponential : log_house H.Δ + Real.log (3 * approximation_constant F) ≤ c.θ / 32 := by linarith
    have card_le_two_pow_threshold : log_house (((2 : ℤ) : 𝓞 F) * H.Δ) ≤ Real.log 2 + log_house H.Δ := by linarith
    refine le_trans (add_le_add (add_le_add card_le_two_pow_threshold hcard) le_rfl) ?_
    linarith
  have log_house_bound_6 : log_house β ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := one_le_exp_beta.trans h_det_norm_lower_bound
  have h_log_house_bound_19 : ∀ f, log_house (β * H.y f) ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) :=
    fun f => (h_norm_sq_2 f).trans h_det_norm_lower_bound
  have h_deriv_vanishing : approximation_by_surjective_eval n β := by
    have hF := h_intro_53 (𝓞 F) n
    have e1 : β = ((1 : ℤ) : 𝓞 F) + H.Δ * (m * ((2 : ℤ) : 𝓞 F)) := by rw [hβ]; ring
    rw [e1]
    exact (hF.2.1 _ _ (hF.1 1) (flat_section _)).1
  have deriv_vanishing : approximation_by_surjective_eval n a := by
    have hF := h_intro_53 (𝓞 F) n
    have norm_nonneg_z := (hwl (x 0)).2.2.1
    have coordinate_satisfies_H := (hwl (x 1)).2.2.1
    have hj1 : approximation_by_surjective_eval n ((j : ℤ) : 𝓞 F) := hF.1 j
    rw [Int.cast_natCast] at hj1
    rw [ha]
    exact (hF.2.1 _ _ norm_nonneg_z (hF.2.1 _ _ hj1 coordinate_satisfies_H).2.2).1
  refine ⟨j, a, M, β, hj, ha0, omega1_relation, beta_ne_zero, by linarith, by linarith, by linarith [height_bound_monomial_system.height_nonneg_number_field_approximation_and_witt_vectors_2 M], by linarith, ?_⟩
  intro q i hq hi1 norm_inv_two_i_complex_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  obtain ⟨Y', e', h_y_lt_im, hU, h_defect_bound, h_orth_nilp, finite_set_x, h_remaining_19, h_alg_extension_eq⟩ := h_intro_38 F ι κ Φ Ψ n k c H q i hk hΦ hq hi1 norm_inv_two_i_complex_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have y_prime_eq_c_z : ∀ l, Y' (.inl l) = c.z l := fun l => (h_y_lt_im l).1
  have inl_embedding_eq : ∀ l, e' (.inl l) = c.w l * i := fun l => (h_y_lt_im l).2
  set L : ℝ := Real.log q with hessian_def
  have integral_valued_implies_bounded_denominator : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) integral_valued_implies_bounded_denominator
  have h_log_two_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have ik_le_jk_plus_lk : L ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hi hL.le; linarith
  have coeff_mul_hull : c.θ ≤ i * L + L := by linarith
  have h_mul_le_8 : 81 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right residue_ring_hom hL.le
  have cube_le_fourth_2 : (k : ℝ) ^ 3 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right h_cube_le_fourth hL.le
  have h_theta_upper_bound : (k : ℝ) ^ 4 * c.θ ≤ (k : ℝ) ^ 4 * (i * L) + (k : ℝ) ^ 4 * L := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left coeff_mul_hull (by positivity)
  have k_pow_le_theta : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
  have h_ineq : (i : ℝ) * L ≤ (k : ℝ) ^ 4 * (i * L) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) ^ 4 by linarith) (by positivity : (0 : ℝ) ≤ i * L)
    linarith
  have h_nonneg_k_pow4 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = i / 2 := ⟨_, rfl⟩
  have norm_le_one_2 : 2 * h ≤ i := by rw [hh]; exact Nat.mul_div_le i 2
  have h_infimum : i ≤ 2 * h + 1 := by omega
  have hNe : h ≤ 7 * i := by omega
  have h_double_le : 2 * (h : ℝ) ≤ i := by exact_mod_cast norm_le_one_2
  have h_i_leq : (i : ℝ) ≤ 2 * h + 1 := by exact_mod_cast h_infimum
  have double_h_le_il : 2 * ((h : ℝ) * L) ≤ i * L := by
    have := mul_le_mul_of_nonneg_right h_double_le hL.le; linarith
  have il_le_hl : (i : ℝ) * L ≤ 2 * ((h : ℝ) * L) + L := by
    have := mul_le_mul_of_nonneg_right h_i_leq hL.le; linarith
  have h_nonneg_product_5 : 0 ≤ (h : ℝ) * L := by positivity
  have hcs : ((7 * i - h : ℕ) : ℝ) = 7 * (i : ℝ) - h := by rw [Nat.cast_sub hNe]; push_cast; ring
  have log_bound_4 : Real.log (((q ^ (7 * i - h) : ℕ)) : ℝ) = (7 * (i : ℝ) - h) * L := by
    rw [Nat.cast_pow, Real.log_pow, hcs]
  have h_pos_n : (0 : ℝ) < (((q ^ (7 * i - h) : ℕ)) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (by linarith) _
  have h_scaled_bound_6 : Real.exp (3 * c.θ) ≤ (((q ^ (7 * i - h) : ℕ)) : ℝ) :=
    (Real.exp_le_exp.mpr (by rw [log_bound_4]; linarith)).trans_eq (Real.exp_log h_pos_n)
  obtain ⟨s, t, h_st_witness, eventually_good, hNM, hls, hlt⟩ := hst _ h_scaled_bound_6
  rw [log_bound_4] at hls hlt
  obtain ⟨Y, hY⟩ : ∃ Y : flat_variable_index_type ι Φ Ψ → 𝓞 F, Y = Sum.elim Y' (Sum.elim ![a, s, t, M, β] fun f => β * H.y f) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : flat_variable_index_type ι Φ Ψ → ℕ, e = Sum.elim e' (Sum.elim ![i, 6 * i, 6 * i, h, 13 * k ^ 4 * i]
      fun f => (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) := ⟨_, rfl⟩
  have algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ l, Y (.inl l) = Y' l := fun l => by rw [hY]; rfl
  have va : Y (.inr (.inl 0)) = a := by rw [hY]; rfl
  have perm_from_sum_and_group : Y (.inr (.inl 1)) = s := by rw [hY]; rfl
  have witt_vector_iterated_verschiebung : Y (.inr (.inl 2)) = t := by rw [hY]; rfl
  have unit_divisor : Y (.inr (.inl 3)) = M := by rw [hY]; rfl
  have valuation_ne_zero : Y (.inr (.inl 4)) = β := by rw [hY]; rfl
  have valuation_span_power_height_bound : ∀ f, Y (.inr (.inr f)) = β * H.y f := fun f => by rw [hY]; rfl
  have shift_odd_indexed_linear_map : ∀ l, e (.inl l) = e' l := fun l => by rw [he]; rfl
  have idempotent_commutes_with_a : e (.inr (.inl 0)) = i := by rw [he]; rfl
  have e_image_finset : e (.inr (.inl 1)) = 6 * i := by rw [he]; rfl
  have cylinder_indicator : e (.inr (.inl 2)) = 6 * i := by rw [he]; rfl
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : e (.inr (.inl 3)) = h := by rw [he]; rfl
  have eβ : e (.inr (.inl 4)) = 13 * k ^ 4 * i := by rw [he]; rfl
  have eval_mv_poly_map : ∀ f, e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i := fun f => by rw [he]; rfl
  have w_corollary_bound : ∀ (X : 𝓞 F) (E' : ℕ), 13 * k ^ 4 * i ≤ E' → E' ≤ 23 * k ^ 4 * i →
      log_house X ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) →
      (E' : ℝ) * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        log_house X - E' * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F)) := by
    intro X E' h1 h2 hX
    have c1 : (13 : ℝ) * k ^ 4 * i ≤ E' := by exact_mod_cast h1
    have c2 : (E' : ℝ) ≤ 23 * k ^ 4 * i := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right c1 hL.le
    have double_poly_map := mul_le_mul_of_nonneg_right c2 hL.le
    rw [← hessian_def]
    constructor <;> linarith
  have hef : ∀ f, 13 * k ^ 4 * i ≤ (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ∧
      (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ≤ 23 * k ^ 4 * i := fun f => by
    have h1 := h_applied_3 f
    have h3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    constructor
    · exact Nat.mul_le_mul_right i (by omega)
    · exact Nat.mul_le_mul_right i (by omega)
  have exp_nilpotent_intertiner : ∀ f ψ, (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
      13 * k ^ 4 * i + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := fun f ψ => by
    rw [← add_mul, ← add_mul]
    congr 1
    have := h_applied_3 f
    omega
  refine ⟨Y, e, fun l => ⟨by rw [algebraic_dependence_scaling_algebraic_dependence_bounds]; exact y_prime_eq_c_z l, by rw [shift_odd_indexed_linear_map]; exact inl_embedding_eq l⟩, by rw [algebraic_dependence_scaling_algebraic_dependence_bounds]; exact hU,
    ⟨by rw [algebraic_dependence_scaling_algebraic_dependence_bounds]; exact h_defect_bound, by rw [shift_odd_indexed_linear_map]; exact h_orth_nilp⟩, fun f ψ => by rw [shift_odd_indexed_linear_map]; exact (finite_set_x f ψ).1, ⟨va, idempotent_commutes_with_a⟩,
    ⟨unit_divisor, by rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, hh]⟩, fun f => ⟨valuation_span_power_height_bound f, eval_mv_poly_map f⟩, ?_, ?_⟩
  ·
    intro l
    rcases l with l | r | f
    · rw [algebraic_dependence_scaling_algebraic_dependence_bounds, shift_odd_indexed_linear_map]
      obtain ⟨h1, h2, h3⟩ := h_remaining_19 l
      exact ⟨h1, h2, by linarith⟩
    · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        fin_cases r <;> simp
      ·
        rw [va, idempotent_commutes_with_a]
        refine ⟨deriv_vanishing, by linarith, by linarith⟩
      ·
        rw [perm_from_sum_and_group, e_image_finset]
        obtain ⟨s', hs'⟩ := h_st_witness
        refine ⟨by rw [hs']; exact flat_section s', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [witt_vector_iterated_verschiebung, cylinder_indicator]
        obtain ⟨t', ht'⟩ := eventually_good
        refine ⟨by rw [ht']; exact flat_section t', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [unit_divisor, derivation_mul_valuation_bound_valuation_quadratic_form_bounds]
        obtain ⟨M', hM'⟩ := h_extra_77
        refine ⟨by rw [hM']; exact flat_section M', by linarith, by linarith⟩
      ·
        rw [valuation_ne_zero, eβ]
        exact ⟨h_deriv_vanishing, w_corollary_bound β _ le_rfl (Nat.mul_le_mul_right i (by omega)) log_house_bound_6⟩
    ·
      rw [valuation_span_power_height_bound, eval_mv_poly_map]
      obtain ⟨y'', h_destructured_2⟩ := hy' f
      refine ⟨by rw [h_destructured_2, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact flat_section _,
        w_corollary_bound _ _ (hef f).1 (hef f).2 (h_log_house_bound_19 f)⟩
  ·
    have zero_character_bounded_denominator : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have smul_zero_is_zero : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (Y' l : F) / (q : F) ^ e' l := by
      funext l; simp only [Function.comp_apply, algebraic_dependence_scaling_algebraic_dependence_bounds, shift_odd_indexed_linear_map]
    have h_composition_eq : (fun l => (Y l : F) / (q : F) ^ e l) ∘ (Sum.inl ∘ Sum.inl) =
        fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, algebraic_dependence_scaling_algebraic_dependence_bounds, shift_odd_indexed_linear_map, y_prime_eq_c_z, inl_embedding_eq]
    intro r
    rcases r with r | (_ | _) | ⟨f, ψ⟩
    · simp only [flat_polynomial_construction]
      rw [aeval_rename, smul_zero_is_zero]
      exact h_alg_extension_eq r
    ·
      simp only [flat_polynomial_construction, map_sub, map_mul, map_natCast, aeval_X]
      simp only [va, idempotent_commutes_with_a, algebraic_dependence_scaling_algebraic_dependence_bounds, shift_odd_indexed_linear_map, y_prime_eq_c_z, inl_embedding_eq, hw 0, hw 1, one_mul]
      rw [ha]
      push_cast
      ring
    ·
      simp only [flat_polynomial_construction, map_sub, map_mul, aeval_X]
      simp only [unit_divisor, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, perm_from_sum_and_group, e_image_finset, va, idempotent_commutes_with_a, witt_vector_iterated_verschiebung, cylinder_indicator, algebraic_dependence_scaling_algebraic_dependence_bounds, shift_odd_indexed_linear_map, y_prime_eq_c_z, inl_embedding_eq, hw 1, one_mul]
      rw [power_fraction_product_rule _ _ (show 6 * i + i = 7 * i by ring),
        power_fraction_product_rule _ _ (show 6 * i + i = 7 * i by ring)]
      have house_pow_le_pow_house : (q : F) ^ (7 * i) = (q : F) ^ (7 * i - h) * (q : F) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hNe]
      have hMq : (M : F) / (q : F) ^ h = ((((q ^ (7 * i - h) : ℕ) : 𝓞 F) * M : 𝓞 F) : F) / (q : F) ^ (7 * i) := by
        rw [house_pow_le_pow_house]
        push_cast
        rw [mul_div_mul_left _ _ (pow_ne_zero _ zero_character_bounded_denominator)]
      rw [hMq, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      rw [hNM]
      push_cast
      ring
    ·
      simp only [flat_polynomial_construction]
      split_ifs with hψ
      · have hμ := (c.term f ψ hψ).1
        have h_mu_bound_2 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, h_composition_eq, aeval_divide_homogeneous c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [valuation_ne_zero, eβ, algebraic_dependence_scaling_algebraic_dependence_bounds, shift_odd_indexed_linear_map, (finite_set_x f ψ).2 hψ, (finite_set_x f ψ).1, valuation_span_power_height_bound, eval_mv_poly_map, min_eq_left h_mu_bound_2]
        rw [power_fraction_product_rule _ _ rfl, power_fraction_product_rule _ _ (exp_nilpotent_intertiner f ψ)]
        push_cast
        ring
      · simp

end bounded_height_framework.Flat
