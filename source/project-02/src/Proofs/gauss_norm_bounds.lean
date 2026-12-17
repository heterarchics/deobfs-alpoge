import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

theorem recursive_sequence_norm_bound (e t : ℕ → ℂ) (n : ℕ) (B Q μ : ℝ) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (he0 : e 0 = 1)
    (he : ∀ j : ℕ, (j : ℂ) * e j = -∑ i ∈ Finset.range j, e i * t (j - i))
    (ht : ∀ i, 1 ≤ i → i ≤ n → ‖t i‖ ≤ B * Q ^ i * μ) :
    ∀ j, 1 ≤ j → j ≤ n → ‖e j‖ ≤ ((1 + B) * Q) ^ j * μ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj1 hjn
  have wronskian_valuation_bounds : 1 ≤ 1 + B := by linarith
  have canonical_in_open : 0 ≤ (1 + B) * Q := mul_nonneg (by linarith) hQ
  have h_j_bound_5 : ∀ i < j, ‖e i‖ ≤ ((1 + B) * Q) ^ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [he0]
    · calc ‖e i‖ ≤ ((1 + B) * Q) ^ i * μ := ih i hi hpos (by omega)
        _ ≤ ((1 + B) * Q) ^ i * 1 := mul_le_mul_of_nonneg_left hμ1 (pow_nonneg canonical_in_open i)
        _ = _ := mul_one _
  have log_height_bound : ∀ i ∈ Finset.range j, ‖e i * t (j - i)‖ ≤ ((1 + B) * Q) ^ j * μ := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul]
    have h1 := h_j_bound_5 i hi
    have h2 := ht (j - i) (by omega) (by omega)
    have house_pow_le_pow_house : (1 + B) ^ i * B ≤ (1 + B) ^ j := by
      calc (1 + B) ^ i * B ≤ (1 + B) ^ i * (1 + B) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) i)
        _ = (1 + B) ^ (i + 1) := (pow_succ _ _).symm
        _ ≤ (1 + B) ^ j := pow_le_pow_right₀ wronskian_valuation_bounds (by omega)
    have h_good_pair : Q ^ i * Q ^ (j - i) = Q ^ j := by rw [← pow_add]; congr 1; omega
    have h_coeff_ne_zero_5 : 0 ≤ Q ^ j := pow_nonneg hQ j
    calc ‖e i‖ * ‖t (j - i)‖ ≤ ((1 + B) * Q) ^ i * (B * Q ^ (j - i) * μ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg canonical_in_open i)
      _ = ((1 + B) ^ i * B) * (Q ^ i * Q ^ (j - i)) * μ := by rw [mul_pow]; ring
      _ ≤ (1 + B) ^ j * Q ^ j * μ := by
          rw [h_good_pair]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right house_pow_le_pow_house h_coeff_ne_zero_5) hμ0
      _ = ((1 + B) * Q) ^ j * μ := by rw [mul_pow]
  have hsum : ‖∑ i ∈ Finset.range j, e i * t (j - i)‖ ≤ j * (((1 + B) * Q) ^ j * μ) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ‖e i * t (j - i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range j, ((1 + B) * Q) ^ j * μ := Finset.sum_le_sum log_height_bound
      _ = j * (((1 + B) * Q) ^ j * μ) := by simp
  have hj : (0 : ℝ) < j := by exact_mod_cast hj1
  have key : (j : ℝ) * ‖e j‖ ≤ j * (((1 + B) * Q) ^ j * μ) := by
    have h := congrArg norm (he j)
    rw [norm_mul, norm_neg, Complex.norm_natCast] at h
    rw [h]; exact hsum
  exact le_of_mul_le_mul_left key hj

theorem root_norm_bound_from_coefficients (z : ℂ) (d : ℕ) (hd : 1 ≤ d) (c : ℕ → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hc : ∀ j, 1 ≤ j → j ≤ d → ‖c j‖ ≤ b ^ j)
    (hz : z ^ d = ∑ j ∈ Finset.range d, c (j + 1) * z ^ (d - (j + 1))) : ‖z‖ ≤ d * b := by
  by_contra hlt
  rw [not_le] at hlt
  have finrank_pos_3 : (0 : ℝ) < d := by exact_mod_cast hd
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hlt
  have hbz : b < ‖z‖ / d := by rw [lt_div_iff₀ finrank_pos_3]; linarith [mul_comm (d : ℝ) b]
  have log_height_bound : ∀ j ∈ Finset.range d, ‖c (j + 1) * z ^ (d - (j + 1))‖ < ‖z‖ ^ d / d := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [norm_mul, norm_pow]
    have h1 : ‖c (j + 1)‖ ≤ b ^ (j + 1) := hc (j + 1) (by omega) (by omega)
    have h2 : b ^ (j + 1) < (‖z‖ / d) ^ (j + 1) := pow_lt_pow_left₀ hbz hb (by omega)
    have h3 : (‖z‖ / d) ^ (j + 1) ≤ ‖z‖ ^ (j + 1) / d := by
      rw [div_pow]
      apply div_le_div_of_nonneg_left (by positivity) finrank_pos_3
      calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (d : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by exact_mod_cast hd) (by omega)
    have h_extra_76 : ‖z‖ ^ (j + 1) * ‖z‖ ^ (d - (j + 1)) = ‖z‖ ^ d := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < ‖z‖ ^ (d - (j + 1)) := by positivity
    calc ‖c (j + 1)‖ * ‖z‖ ^ (d - (j + 1))
        < ‖z‖ ^ (j + 1) / d * ‖z‖ ^ (d - (j + 1)) := by
          apply mul_lt_mul_of_pos_right _ hpos
          linarith
      _ = ‖z‖ ^ d / d := by rw [div_mul_eq_mul_div, h_extra_76]
  have kernel_nonzero : (Finset.range d).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have h_max_lt : ‖z‖ ^ d < ‖z‖ ^ d := by
    calc ‖z‖ ^ d = ‖∑ j ∈ Finset.range d, c (j + 1) * z ^ (d - (j + 1))‖ := by
          rw [← norm_pow, hz]
      _ ≤ ∑ j ∈ Finset.range d, ‖c (j + 1) * z ^ (d - (j + 1))‖ := norm_sum_le _ _
      _ < ∑ j ∈ Finset.range d, ‖z‖ ^ d / d := Finset.sum_lt_sum_of_nonempty kernel_nonzero log_height_bound
      _ = ‖z‖ ^ d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  exact lt_irrefl _ h_max_lt

theorem gauss_norm_invariant_under_ring_hom_map (σ : dual_algebraic_closure_Q →+* ℂ) (p : dual_algebraic_closure_Q[X]) (c : dual_algebraic_closure_Q) (ρ : ℝ) :
    val_ev_dominated_by_const (fun z : ℂ => ‖z‖) (p.map σ) (σ c) ρ = val_ev_dominated_by_const (fun a => ‖σ a‖) p c ρ := by
  unfold val_ev_dominated_by_const
  congr 1; funext j
  rw [← map_taylor, coeff_map]

theorem alg_hom_aeval_eval_map {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (χ : K →+* ℂ) (x : K)
    (p : dual_algebraic_closure_Q[X]) : χ (aeval x p) = (p.map (χ.comp (algebraMap dual_algebraic_closure_Q K))).eval (χ x) := by
  rw [aeval_def, hom_eval₂, eval_map]

theorem opaque_theorem_type_8 : theorem_type_8 := by
  intro hL hT hV hB N₀ N w
  obtain ⟨A₁, hA₁⟩ := hT N₀ N w
  refine ⟨N₀ * (1 + (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁|), ?_⟩
  intro K _ _ _ F s b log_height_bound_7 total_coeff_degree hN hw χ r R φ hφ h_bound_56 lt_max_right
  set B₁ : ℝ := (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁| with hB₁
  have h_b1_nonneg_2 : 0 ≤ B₁ := by positivity
  set σ : dual_algebraic_closure_Q →+* ℂ := χ.comp (algebraMap dual_algebraic_closure_Q K) with hσ
  let vA : AbsoluteValue dual_algebraic_closure_Q ℝ :=
    { toFun := fun a => ‖χ (algebraMap dual_algebraic_closure_Q K a)‖
      map_mul' := by intro a c; simp only [map_mul, norm_mul]
      nonneg' := fun a => norm_nonneg _
      eq_zero' := by intro a; simp
      add_le' := by intro a c; simp only [map_add]; exact norm_add_le _ _ }
  have h_exists_poly : ∀ a, vA a = ‖σ a‖ := fun a => rfl
  have logHeight_nat_bound : ∀ j : ℕ, vA j = j := by
    intro j; rw [h_exists_poly, map_natCast, Complex.norm_natCast]
  obtain ⟨h_valuation_filtration, hfin, finrank_pos_3, -, -⟩ := hL.index_indicator dual_algebraic_closure_Q K F s b log_height_bound_7
  have pfaffian_as_determinant_of_submatrix := log_height_bound_7.two
  have h_symplectic_invariance := hA₁ K F s b log_height_bound_7 total_coeff_degree hN hw vA φ hφ h_bound_56
  set T : ℂ := χ F.x with hT
  have h_t_upper : ∀ l, T - σ (b l) ≠ 0 := by
    intro l h
    have h' : χ (F.x - algebraMap dual_algebraic_closure_Q K (b l)) = 0 := by rw [map_sub]; exact h
    rw [map_eq_zero] at h'
    apply h_valuation_filtration
    rw [sub_eq_zero.mp h']
    exact isAlgebraic_algebraMap (b l)
  obtain ⟨i₀, -, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image Finset.univ (fun l => ‖T - σ (b l)‖)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, fun ρ hρ => ?_⟩
  have h_one_le_rho : ρ = ‖T - σ (b i₀)‖ := by rw [hρ, map_sub]; rfl
  have h_delta_bound_3 : 0 < ρ := by rw [h_one_le_rho]; exact norm_pos_iff.mpr (h_t_upper i₀)
  refine ⟨h_delta_bound_3, ?_⟩
  have h_proj_converges_2 : eventually_proj_converges (fun z : ℂ => ‖z‖) (fun l => σ (b l)) r R := by
    refine ⟨lt_max_right.1, fun i j hij => ?_⟩
    have h := lt_max_right.2 i j hij
    simp only [← map_sub σ]
    exact h
  have hR : 0 < R := by
    have h := lt_max_right.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    linarith [lt_max_right.1, h.1, h.2]
  set μ : ℝ := min 1 (min (ρ / r) (R / ρ)) with hμ
  have hμ0 : 0 ≤ μ := by
    have := lt_max_right.1
    exact le_min zero_le_one (le_min (by positivity) (by positivity))
  have hμ1 : μ ≤ 1 := min_le_left _ _
  set P : ℝ := ∏ l ∈ Finset.univ.erase i₀, ‖T - σ (b l)‖ with hP
  have hP0 : 0 < P := Finset.prod_pos fun l _ => norm_pos_iff.mpr (h_t_upper l)
  set ψ : K := φ * minimal_poly_product F b ^ w with hψ
  set L := IntermediateField.adjoin dual_algebraic_closure_Q {F.x} with hessian_def
  have : CharZero dual_algebraic_closure_Q := inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q L).injective
  have : FiniteDimensional L K := hfin
  set h_ring_hom_4 : L →+* ℂ := χ.comp (algebraMap L K) with h_ball_event
  have htv : ∀ i, 1 ≤ i → i ≤ N₀ →
      ‖h_ring_hom_4 (Algebra.trace L K (ψ ^ i))‖ ≤ B₁ * (P ^ w) ^ i * μ := by
    intro i hi1 epsilon_bound_v2
    obtain ⟨h_poly_exists_3, h_prime_root_set⟩ := hL.polynomial_X_pow_times_renamed dual_algebraic_closure_Q K F s b log_height_bound_7 w φ hφ i
    set p := sqrt_eight_lambda_eta F (ψ ^ i) with hp
    have complex_sign_to_zmod2 : h_ring_hom_4 (Algebra.trace L K (ψ ^ i)) = (p.map σ).eval T := by
      rw [← h_poly_exists_3]
      show χ (algebraMap L K (aeval (IntermediateField.AdjoinSimple.gen dual_algebraic_closure_Q F.x) p)) = _
      rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
        alg_hom_aeval_eval_map]
    have h_cond_3 := ((h_symplectic_invariance i hi1 epsilon_bound_v2).2 logHeight_nat_bound)
    have deriv_basis : bounded_dependence_structure (fun z : ℂ => ‖z‖) (fun l => σ (b l)) (p.map σ) (w * i) 1 A₁ := by
      intro i' j hj
      have h := h_cond_3 i' j hj
      simp only [h_exists_poly] at h
      simp only [← map_sub σ]
      rw [gauss_norm_invariant_under_ring_hom_map]
      exact h
    have h_homogeneous_in_set : (p.map σ).eval (σ (b i₀)) = 0 := by
      rw [eval_map, eval₂_at_apply, hV K F s b log_height_bound_7 w i hw hi1 φ hφ i₀, map_zero]
    have nat_degree_bound_2 : (p.map σ).natDegree ≤ (s - 2) * (w * i) := by
      rw [← mul_assoc]; exact (natDegree_map_le).trans h_prime_root_set
    have h_range_3 := hB s (w * i) (fun l => σ (b l)) (p.map σ) A₁ r R T i₀ pfaffian_as_determinant_of_submatrix
      (Nat.mul_pos hw hi1) h_proj_converges_2 nat_degree_bound_2 h_homogeneous_in_set deriv_basis (fun l => exists_orthogonal_nilpotent_element l (Finset.mem_univ _))
    rw [complex_sign_to_zmod2]
    have theta_series_eq : s * (w * i) ≤ N₀ * (w * N₀) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ epsilon_bound_v2)
    have hc : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * A₁ ≤ B₁ := by
      have h1 : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) ≤ (N₀ * (w * N₀) + 1 : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr theta_series_eq
        push_cast at h ⊢
        linarith
      have h2 : (2 : ℝ) ^ (s * (w * i)) ≤ 2 ^ (N₀ * (w * N₀)) :=
        pow_le_pow_right₀ (by norm_num) theta_series_eq
      calc _ ≤ ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * |A₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ B₁ := by
            rw [hB₁]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← h_one_le_rho] at h_range_3
    refine le_trans h_range_3 ?_
    rw [← pow_mul]
    apply mul_le_mul_of_nonneg_right _ hμ0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hc
  obtain ⟨e, he0, hrec, bounded_integral_power_and_root⟩ := hL.power_sum_newton_identity L K ψ
  set d := Module.finrank L K with hd
  have term_kwanss : d ≤ N₀ := by
    have : degree_2 F = d := rfl
    omega
  have moller_column_decomposition : 1 ≤ d := finrank_pos_3
  have j_times_chi_eq : ∀ j : ℕ, (j : ℂ) * χ (algebraMap L K (e j)) =
      -∑ i ∈ Finset.range j, χ (algebraMap L K (e i)) *
        χ (algebraMap L K (Algebra.trace L K (ψ ^ (j - i)))) := by
    intro j
    have h := congrArg χ (congrArg (algebraMap L K) (hrec j))
    simp only [map_mul, map_natCast, map_neg, map_sum] at h
    exact h
  have chi_e_zero : χ (algebraMap L K (e 0)) = 1 := by rw [he0, map_one, map_one]
  have continuous_on_ball := recursive_sequence_norm_bound (fun j => χ (algebraMap L K (e j)))
    (fun i => χ (algebraMap L K (Algebra.trace L K (ψ ^ i)))) d B₁ (P ^ w) μ h_b1_nonneg_2
    (pow_nonneg hP0.le w) hμ0 hμ1 chi_e_zero j_times_chi_eq (fun i h1 h2 => htv i h1 (h2.trans term_kwanss))
  set u : ℝ := μ ^ ((d : ℝ)⁻¹) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hμ0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  have hud : u ^ d = μ := Real.rpow_inv_natCast_pow hμ0 (by omega)
  have hz : χ ψ ^ d = ∑ j ∈ Finset.range d,
      (-χ (algebraMap L K (e (j + 1)))) * χ ψ ^ (d - (j + 1)) := by
    have h := congrArg χ bounded_integral_power_and_root
    rw [map_sum, map_zero, Finset.sum_range_succ'] at h
    simp only [Algebra.smul_def, map_mul, map_pow] at h
    rw [he0, map_one, map_one, one_mul, Nat.sub_zero] at h
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h
  have canonical_in_open : 0 ≤ (1 + B₁) * P ^ w := mul_nonneg (by linarith) (pow_nonneg hP0.le w)
  have hzb := root_norm_bound_from_coefficients (χ ψ) d moller_column_decomposition (fun j => -χ (algebraMap L K (e j)))
    ((1 + B₁) * P ^ w * u) (mul_nonneg canonical_in_open hu0) (by
      intro j h1 h2
      show ‖-χ (algebraMap L K (e j))‖ ≤ _
      rw [norm_neg]
      calc ‖χ (algebraMap L K (e j))‖ ≤ ((1 + B₁) * P ^ w) ^ j * μ := continuous_on_ball j h1 h2
        _ ≤ ((1 + B₁) * P ^ w) ^ j * u ^ j := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg canonical_in_open j)
            rw [← hud]
            exact pow_le_pow_of_le_one hu0 hu1 h2
        _ = _ := (mul_pow _ _ _).symm) hz
  have h_deriv_formula : χ (minimal_poly_product F b) = ∏ l, (T - σ (b l)) := by
    unfold minimal_poly_product
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => map_sub χ _ _
  have hnz : ‖χ ψ‖ = ‖χ φ‖ * ρ ^ w * P ^ w := by
    rw [hψ, map_mul, map_pow, norm_mul, norm_pow, h_deriv_formula, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← h_one_le_rho, mul_pow, mul_assoc]
  have sup_tangent_det_pos : 0 < P ^ w := pow_pos hP0 w
  have h1 : ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := by
    rw [hnz] at hzb
    have e' : (d : ℝ) * ((1 + B₁) * P ^ w * u) = (d * (1 + B₁) * u) * P ^ w := by ring
    rw [e'] at hzb
    exact le_of_mul_le_mul_right hzb sup_tangent_det_pos
  have h_d_le_n_2 : (d : ℝ) ≤ N₀ := by exact_mod_cast term_kwanss
  have hu' : u ≤ μ ^ (1 / (N₀ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge' hμ0 hμ1 (by positivity)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast moller_column_decomposition) h_d_le_n_2
  calc ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := h1
    _ ≤ N₀ * (1 + B₁) * μ ^ (1 / (N₀ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h_d_le_n_2 (by linarith)) hu' hu0 (by positivity)

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
