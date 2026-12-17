module
public import Proofs.mahler_measure_lattice_reduction
public import Proofs.symplectic_reduction_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

section Helpers

variable {g : ℕ}

private def lift_zmod_to_int_gaussian_theta_transformations (n : ℕ) (t : Fin g → ZMod n) : Fin g → ℤ := fun j => ((t j).val : ℤ)

private def int_to_zmod_map (n : ℕ) (s : Fin g → ℤ) : Fin g → ZMod n := fun j => (s j : ZMod n)

private lemma zmod_lift_roundtrip_gaussian_theta_transformations (n : ℕ) [NeZero n] (t : Fin g → ZMod n) :
    int_to_zmod_map n (lift_zmod_to_int_gaussian_theta_transformations n t) = t := by
  funext j
  simp [int_to_zmod_map, lift_zmod_to_int_gaussian_theta_transformations]

private lemma gaussian_sum_periodic_shift (n : ℕ) (hn : 0 < n) (τ : Matrix (Fin g) (Fin g) ℂ)
    (s k : Fin g → ℤ) : theta_series_sum_gaussian_theta_transformations_3 n τ (s + (n : ℤ) • k) = theta_series_sum_gaussian_theta_transformations_3 n τ s := by
  funext z
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let T : (Fin g → ℂ) → ℂ := fun w =>
    exp (Real.pi * I * n * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * n * (w ⬝ᵥ z))
  change ∑' m : Fin g → ℤ, T (fun j => (m j : ℂ) + (((s + (n : ℤ) • k) j : ℤ) : ℂ) / n) =
    ∑' m : Fin g → ℤ, T (fun j => (m j : ℂ) + ((s j : ℤ) : ℂ) / n)
  rw [← (Equiv.addRight k).tsum_eq (fun m : Fin g → ℤ => T (fun j => (m j : ℂ) + (s j : ℂ) / n))]
  congr 1
  funext m
  congr 1
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma gaussian_sum_zmod_lift_invariance (n : ℕ) (hn : 0 < n) (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : Fin g → ℤ) : theta_series_sum_gaussian_theta_transformations_3 n τ (lift_zmod_to_int_gaussian_theta_transformations n (int_to_zmod_map n s)) = theta_series_sum_gaussian_theta_transformations_3 n τ s := by
  have : NeZero n := ⟨hn.ne'⟩
  have h : s = lift_zmod_to_int_gaussian_theta_transformations n (int_to_zmod_map n s) + (n : ℤ) • fun j => s j / n := by
    funext j
    simp only [lift_zmod_to_int_gaussian_theta_transformations, int_to_zmod_map, ZMod.val_intCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (s j) n).symm
  conv_rhs => rw [h]
  rw [gaussian_sum_periodic_shift n hn]

private def weighted_round_split (a b : ℕ) (s : Fin g → ℤ) : Fin g → ℤ :=
  fun j => round ((a : ℝ) * s j / (a + b))

private lemma weighted_round_error_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (s : Fin g → ℤ) (j : Fin g) :
    |((weighted_round_split a b s j : ℤ) : ℝ) / a - (((s - weighted_round_split a b s) j : ℤ) : ℝ) / b| ≤
      1 / (2 * ((a * b : ℝ) / (a + b))) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set x : ℝ := (a : ℝ) * s j / (a + b) with hx
  have hu : ((weighted_round_split a b s j : ℤ) : ℝ) = ((round x : ℤ) : ℝ) := rfl
  have key : ((weighted_round_split a b s j : ℤ) : ℝ) / a - (((s - weighted_round_split a b s) j : ℤ) : ℝ) / b =
      ((a + b) / (a * b)) * (((round x : ℤ) : ℝ) - x) := by
    simp only [Pi.sub_apply, Int.cast_sub]
    rw [hu, hx]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  calc (a + b) / (a * b) * |x - ((round x : ℤ) : ℝ)| ≤ (a + b) / (a * b) * (1 / 2) := by
        gcongr
        exact abs_sub_round x
    _ = 1 / (2 * ((a * b : ℝ) / (a + b))) := by
        field_simp

private lemma gaussian_kernel_norm_formula (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) :
    ‖mixed_theta_factor a b τ u v d‖ = Real.exp (-(Real.pi * ((a * b : ℝ) / (a + b)) *
      ((fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b)) ⬝ᵥ τ.map Complex.im *ᵥ
        fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b)))) := by
  set w : Fin g → ℝ := fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b) with hw
  have hwc : (fun j => (d j : ℂ) + (u j : ℂ) / a - (v j : ℂ) / b) = fun j => ((w j : ℝ) : ℂ) := by
    funext j
    simp only [hw]
    push_cast
    ring
  have hasFDeriv_im_of_hasDerivAt : ((fun j => ((w j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((w j : ℝ) : ℂ)).im =
      w ⬝ᵥ τ.map Complex.im *ᵥ w := by
    simp only [dotProduct, mulVec, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.im_mul_ofReal]
  have hκ : (Real.pi : ℂ) * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) =
      I * ((Real.pi * ((a * b : ℝ) / (a + b)) : ℝ) : ℂ) := by
    push_cast
    ring
  unfold mixed_theta_factor
  dsimp only
  rw [hwc, Complex.norm_exp]
  congr 1
  rw [hκ, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, hasFDeriv_im_of_hasDerivAt]

private lemma gaussian_kernel_norm_zero_shift (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ) :
    ‖mixed_theta_factor a b τ u v 0‖ = Real.exp (-(Real.pi * ((a * b : ℝ) / (a + b)) *
      ((fun j => (u j : ℝ) / a - (v j : ℝ) / b) ⬝ᵥ τ.map Complex.im *ᵥ
        fun j => (u j : ℝ) / a - (v j : ℝ) / b))) := by
  rw [gaussian_kernel_norm_formula]
  simp only [Pi.zero_apply, Int.cast_zero, zero_add]

private lemma sum_reindex_by_classification {S : Type*} [Fintype S] [DecidableEq S]
    (cls : (Fin g → ℤ) → S) (c : (Fin g → ℤ) → ℂ) (hc : Summable fun d => ‖c d‖) (Φ : S → ℂ) :
    ∑' d, c d * Φ (cls d) = ∑ t, (∑' d, if cls d = t then c d else 0) * Φ t := by
  have hs : ∀ t, Summable fun d => if cls d = t then c d else 0 := fun t =>
    Summable.of_norm_bounded hc fun d => by split_ifs <;> simp
  have h1 : ∀ d, c d * Φ (cls d) = ∑ t, (if cls d = t then c d else 0) * Φ t := by
    intro d
    simp [ite_mul, Finset.sum_ite_eq]
  simp only [h1]
  rw [Summable.tsum_finsetSum fun t _ => (hs t).mul_right (Φ t)]
  exact Finset.sum_congr rfl fun t _ => Summable.tsum_mul_right (Φ t) (hs t)

private lemma dominant_term_strictly_larger {S : Type*} [Fintype S] [DecidableEq S]
    (cls : (Fin g → ℤ) → S) (c : (Fin g → ℤ) → ℂ) (t : S) (h0 : cls 0 = t)
    (hc : Summable fun d => ‖c d‖)
    (hdom : 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖c d.1‖ < ‖c 0‖) :
    ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖ <
      ‖∑' d, if cls d = t then c d else 0‖ := by
  set R : ℝ := ∑' d, if d = 0 then (0 : ℝ) else ‖c d‖ with hR
  have hRs : Summable fun d => if d = (0 : Fin g → ℤ) then (0 : ℝ) else ‖c d‖ :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> simp) (fun d => by split_ifs <;> simp) hc
  have hasFDeriv_re_of_hasDerivAt : ∀ t', Summable fun d => if cls d = t' then ‖c d‖ else 0 := fun t' =>
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> simp) (fun d => by split_ifs <;> simp) hc
  have hs : ∀ t', Summable fun d => if cls d = t' then c d else 0 := fun t' =>
    Summable.of_norm_bounded hc fun d => by split_ifs <;> simp
  have support_subset_2 : ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖c d.1‖ = R := by
    refine (tsum_subtype {d : Fin g → ℤ | d ≠ 0} fun d => ‖c d‖).trans ?_
    congr 1
    funext d
    by_cases hd : d = 0 <;> simp [hd]
  have r_nonneg : 0 ≤ R := tsum_nonneg fun d => by split_ifs <;> simp
  have hA : ‖(∑' d, if cls d = t then c d else 0) - c 0‖ ≤ R := by
    rw [(hs t).tsum_eq_add_tsum_ite 0]
    simp only [h0, ↓reduceIte, add_sub_cancel_left]
    have hn : Summable fun d => ‖if d = 0 then 0 else if cls d = t then c d else 0‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun d => by split_ifs <;> simp) hRs
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    exact Summable.tsum_le_tsum (fun d => by split_ifs <;> simp) hn hRs
  have hB : ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖ ≤ R := by
    calc ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖
        ≤ ∑ t' ∈ Finset.univ.erase t, ∑' d, (if cls d = t' then ‖c d‖ else 0) := by
          refine Finset.sum_le_sum fun t' _ => ?_
          have hn : Summable fun d => ‖if cls d = t' then c d else 0‖ :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun d => by split_ifs <;> simp) (hasFDeriv_re_of_hasDerivAt t')
          exact (norm_tsum_le_tsum_norm hn).trans
            (Summable.tsum_le_tsum (fun d => by split_ifs <;> simp) hn (hasFDeriv_re_of_hasDerivAt t'))
      _ = ∑' d, ∑ t' ∈ Finset.univ.erase t, (if cls d = t' then ‖c d‖ else 0) :=
          (Summable.tsum_finsetSum fun t' _ => hasFDeriv_re_of_hasDerivAt t').symm
      _ ≤ R := by
          refine Summable.tsum_le_tsum (fun d => ?_) (summable_sum fun t' _ => hasFDeriv_re_of_hasDerivAt t') hRs
          rw [Finset.sum_ite_eq]
          by_cases hd : d = 0
          · subst hd
            simp [h0]
          · simp only [hd, ↓reduceIte]
            split_ifs <;> simp
  have hdiag : ‖c 0‖ - R ≤ ‖∑' d, if cls d = t then c d else 0‖ := by
    have := norm_sub_norm_le (c 0) (∑' d, if cls d = t then c d else 0)
    rw [norm_sub_rev] at this
    linarith
  rw [support_subset_2] at hdom
  linarith

private lemma gaussian_sum_membership (theta_spanning : theta_spanning_property_gaussian_theta_transformations_2) (h_param_13 : theta_product_formula_gaussian_theta_transformations)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (u : (Fin g → ZMod (a + b)) → Fin g → ℤ)
    (hsum : ∀ t, Summable fun d =>
      ‖mixed_theta_factor a b τ (u t) (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - u t) d‖)
    (hdom : ∀ t, 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0},
      ‖mixed_theta_factor a b τ (u t) (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - u t) d.1‖ <
        ‖mixed_theta_factor a b τ (u t) (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - u t) 0‖)
    (t : Fin g → ZMod (a + b)) :
    theta_series_sum_gaussian_theta_transformations_3 (a + b) τ (lift_zmod_to_int_gaussian_theta_transformations (a + b) t) ∈ product_submodule_of_transforming_functions a b τ := by
  have hn : 0 < a + b := by omega
  have : NeZero (a + b) := ⟨hn.ne'⟩
  set M : Matrix (Fin g → ZMod (a + b)) (Fin g → ZMod (a + b)) ℂ := fun t t' =>
    ∑' d, if int_to_zmod_map (a + b) (lift_zmod_to_int_gaussian_theta_transformations (a + b) t + (a : ℤ) • d) = t' then
      mixed_theta_factor a b τ (u t) (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - u t) d else 0 with hM
  have differentiability_of_matrix_determinant : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    exact dominant_term_strictly_larger (fun d => int_to_zmod_map (a + b) (lift_zmod_to_int_gaussian_theta_transformations (a + b) k + (a : ℤ) • d))
      (fun d => mixed_theta_factor a b τ (u k) (lift_zmod_to_int_gaussian_theta_transformations (a + b) k - u k) d) k
      (by simp [zmod_lift_roundtrip_gaussian_theta_transformations]) (hsum k) (hdom k)
  have exp_nilpotent_intertiner : ∀ z, (fun t => theta_series_sum_gaussian_theta_transformations_3 a τ (u t) z * theta_series_sum_gaussian_theta_transformations_3 b τ (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - u t) z)
      = M *ᵥ fun t' => theta_series_sum_gaussian_theta_transformations_3 (a + b) τ (lift_zmod_to_int_gaussian_theta_transformations (a + b) t') z := by
    intro z
    funext t
    have hs : u t + (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - u t) = lift_zmod_to_int_gaussian_theta_transformations (a + b) t := by abel
    rw [h_param_13 g a b τ ha hb hτ (u t) _ z, hs]
    have hper : ∀ d, theta_series_sum_gaussian_theta_transformations_3 (a + b) τ (lift_zmod_to_int_gaussian_theta_transformations (a + b) t + (a : ℤ) • d) z =
        theta_series_sum_gaussian_theta_transformations_3 (a + b) τ (lift_zmod_to_int_gaussian_theta_transformations (a + b)
          (int_to_zmod_map (a + b) (lift_zmod_to_int_gaussian_theta_transformations (a + b) t + (a : ℤ) • d))) z := fun d => by
      rw [gaussian_sum_zmod_lift_invariance _ hn]
    simp only [hper]
    exact sum_reindex_by_classification (fun d => int_to_zmod_map (a + b) (lift_zmod_to_int_gaussian_theta_transformations (a + b) t + (a : ℤ) • d))
      (fun d => mixed_theta_factor a b τ (u t) (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - u t) d) (hsum t)
      (fun t' => theta_series_sum_gaussian_theta_transformations_3 (a + b) τ (lift_zmod_to_int_gaussian_theta_transformations (a + b) t') z)
  have hinv : theta_series_sum_gaussian_theta_transformations_3 (a + b) τ (lift_zmod_to_int_gaussian_theta_transformations (a + b) t) = ∑ t', M⁻¹ t t' •
      (theta_series_sum_gaussian_theta_transformations_3 a τ (u t') * theta_series_sum_gaussian_theta_transformations_3 b τ (lift_zmod_to_int_gaussian_theta_transformations (a + b) t' - u t')) := by
    funext z
    have h1 := congrArg (fun w => (M⁻¹ *ᵥ w) t) (exp_nilpotent_intertiner z)
    simp only [mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr differentiability_of_matrix_determinant), one_mulVec] at h1
    rw [← h1]
    simp [mulVec, dotProduct, Finset.sum_apply]
  rw [hinv]
  refine Submodule.sum_mem _ fun t' _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_, _, theta_spanning g a τ ha hτ (u t'), theta_spanning g b τ hb hτ _, rfl⟩

private lemma harmonic_mean_lower_bound (K : ℝ) {a b : ℕ} (ha : ⌈2 * K⌉₊ + 1 ≤ a) (hb : ⌈2 * K⌉₊ + 1 ≤ b) :
    K ≤ (a * b : ℝ) / (a + b) := by
  have hN : 2 * K ≤ (⌈2 * K⌉₊ : ℝ) := Nat.le_ceil _
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ (⌈2 * K⌉₊ : ℝ) := Nat.cast_nonneg _
  have h_ceil_bound_3 : (⌈2 * K⌉₊ : ℝ) + 1 ≤ a := by exact_mod_cast ha
  have h_ceil_bound_4 : (⌈2 * K⌉₊ : ℝ) + 1 ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < a + b := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - ⌈2 * K⌉₊) (by linarith : (0 : ℝ) ≤ b),
    mul_nonneg (by linarith : (0 : ℝ) ≤ b - ⌈2 * K⌉₊) (by linarith : (0 : ℝ) ≤ a)]

end Helpers

theorem ceiling_of_K_gives_fourier_bound_gaussian_theta_transformations : height_discriminant_degree_bounds.ceiling_of_K_gives_fourier_bound_height_discriminant_degree_bounds := by
  intro K₀ theta_spanning theta_span_submodule_2 h_param_13 gaussian_summability_bound g c hc
  have hK := gaussian_summability_bound g c hc
  beta_reduce
  generalize K₀ g c = K at hK ⊢
  intro a b ha hb τ hτ h_main_bound_2 F hF
  have ha0 : 0 < a := by omega
  have corollary_Q : 0 < b := by omega
  have quadratic_form_real_part_nonnegativity : 0 < a + b := by omega
  have hκ : K ≤ (a * b : ℝ) / (a + b) := harmonic_mean_lower_bound K ha hb
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ t : Fin g → ZMod (a + b),
      (Summable fun d => ‖mixed_theta_factor a b τ (weighted_round_split a b (lift_zmod_to_int_gaussian_theta_transformations (a + b) t))
        (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - weighted_round_split a b (lift_zmod_to_int_gaussian_theta_transformations (a + b) t)) d‖) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖mixed_theta_factor a b τ
        (weighted_round_split a b (lift_zmod_to_int_gaussian_theta_transformations (a + b) t))
        (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - weighted_round_split a b (lift_zmod_to_int_gaussian_theta_transformations (a + b) t)) d.1‖ <
        ‖mixed_theta_factor a b τ (weighted_round_split a b (lift_zmod_to_int_gaussian_theta_transformations (a + b) t))
          (lift_zmod_to_int_gaussian_theta_transformations (a + b) t - weighted_round_split a b (lift_zmod_to_int_gaussian_theta_transformations (a + b) t)) 0‖ := by
    intro t
    obtain ⟨h1, h2⟩ := hK τ hτ h_main_bound_2 _ hκ _
      (weighted_round_error_bound a b ha0 corollary_Q (lift_zmod_to_int_gaussian_theta_transformations (a + b) t))
    refine ⟨?_, ?_⟩
    · simp only [gaussian_kernel_norm_formula]
      exact h1
    · rw [gaussian_kernel_norm_zero_shift]
      simp only [gaussian_kernel_norm_formula]
      exact h2
  refine Submodule.span_le.mpr ?_ (theta_span_submodule_2 g (a + b) τ quadratic_form_real_part_nonnegativity hτ F hF)
  rintro _ ⟨s, rfl⟩
  rw [← gaussian_sum_zmod_lift_invariance (a + b) quadratic_form_real_part_nonnegativity τ s]
  exact gaussian_sum_membership theta_spanning h_param_13 ha0 corollary_Q hτ
    (fun t => weighted_round_split a b (lift_zmod_to_int_gaussian_theta_transformations (a + b) t)) (fun t => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation t).1) (fun t => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation t).2)
    (int_to_zmod_map (a + b) s)

end bounded_height_framework.gaussian_theta_transformations
