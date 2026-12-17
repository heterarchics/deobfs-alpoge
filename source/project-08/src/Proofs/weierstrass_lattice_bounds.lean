module
public import Proofs.sin_norm_bounds

@[expose] public section


namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_p_norm_exponential_bounds

open Real Filter Topology valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_function_sin_norm_bounds

theorem sp_bound_with_lattice_params (E A B d l S P : ℝ) (hl : 10 ≤ l) (hd : 0 < d) (hdl : d * l ≤ 1 / 4) (hE : 0 ≤ E)
    (hB0 : 0 ≤ B) (hB : B ≤ A) (hS : S ≤ (2 * π * d) ^ 2 * E) (hP0 : 0 ≤ P)
    (hP : P ≤ B / d ^ 2 + 300 * l ^ 2 * A) : S * P ≤ A * (325 * l ^ 2 * E) := by
  have hA : 0 ≤ A := hB0.trans hB
  have h_sum_eq_13 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have h_sq_bound_3 : (d * l) ^ 2 ≤ 1 / 16 := by nlinarith [mul_pos hd (by linarith : (0 : ℝ) < l)]
  calc S * P ≤ ((2 * π * d) ^ 2 * E) * (B / d ^ 2 + 300 * l ^ 2 * A) :=
        mul_le_mul hS hP hP0 (by positivity)
    _ = 4 * π ^ 2 * E * B + 1200 * π ^ 2 * (d * l) ^ 2 * E * A := by
        field_simp; ring
    _ ≤ 4 * 16 * E * A + 1200 * 16 * (1 / 16) * E * A := by gcongr
    _ ≤ A * (325 * l ^ 2 * E) := by
        have lam_ge_hundred : (100 : ℝ) ≤ l ^ 2 := by nlinarith
        have subalgebra_le_e : 0 ≤ E * A := by positivity
        nlinarith [mul_le_mul_of_nonneg_right lam_ge_hundred subalgebra_le_e]

theorem sp_bound_simplified (E A B l S P : ℝ) (hE : 0 ≤ E) (hB : B ≤ A) (hS : S ≤ E)
    (hP0 : 0 ≤ P) (hP : P ≤ 16 * l ^ 2 * B + 300 * l ^ 2 * A) : S * P ≤ A * (325 * l ^ 2 * E) := by
  have linear_le_tower : 0 ≤ l ^ 2 := sq_nonneg l
  have h1 : P ≤ 316 * l ^ 2 * A := by nlinarith
  have hA : 0 ≤ 316 * l ^ 2 * A := hP0.trans h1
  calc S * P ≤ E * (316 * l ^ 2 * A) := mul_le_mul hS h1 hP0 hE
    _ ≤ A * (325 * l ^ 2 * E) := by nlinarith [mul_nonneg hE hA]

theorem weierstrass_p_norm_bound (h_finrank_le_s : lattice_norm_and_truncation_bounds) (p : ℕ) (hp : Odd p) (Λ : PeriodPair) (h_main_bound : good_basis_structure_valuation_transcendence_main Λ)
    (l Y : ℝ) (hl : 10 ≤ l) (hτ : ‖Λ.ω₂ / Λ.ω₁‖ ≤ l) (ω σ : ℂ)
    (lattice_ratio : ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂) (hσ : 1 / (2 * l) ≤ |σ.im|)
    (a : Fin 2 → ZMod p) (u : ℂ) (hu : |u.im| < Y + 1 + 1 / l)
    (hnot : ω / 2 + u * ω / p + lattice_point_from_zmod_pair Λ a ∉ Λ.lattice) :
    ‖product_sin_shifted σ ⌊(Y + 2) / |σ.im|⌋₊ u ^ 2 * Λ.weierstrassP (ω / 2 + u * ω / p + lattice_point_from_zmod_pair Λ a)‖ ≤
      (p / ‖Λ.ω₁‖) ^ 2 * (325 * l ^ 2 * Real.exp (2 * π * (2 * ⌊(Y + 2) / |σ.im|⌋₊ + 1) *
        (|u.im| + ⌊(Y + 2) / |σ.im|⌋₊ * |σ.im|))) := by
  set K := ⌊(Y + 2) / |σ.im|⌋₊ with hK
  set z := ω / 2 + u * ω / p + lattice_point_from_zmod_pair Λ a with hz
  set E := Real.exp (2 * π * (2 * K + 1) * (|u.im| + K * |σ.im|)) with h_e_def_2
  have h_last_bound : 0 < l := by linarith
  have h_sigma_exists : 0 < |σ.im| := lt_of_lt_of_le (by positivity) hσ
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    rcases lattice_ratio with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h1
    · simpa using Λ.indep.ne_zero 1
  have norm_omega_eq : ‖Λ.ω₁‖ ≤ ‖ω‖ := by
    rcases lattice_ratio with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact le_rfl
    · exact h_main_bound.1
  have hp1 : (1 : ℝ) ≤ p := by
    obtain ⟨r, rfl⟩ := hp; push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hn1 : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr h1
  have h_norm_pos : 0 < ‖ω‖ := norm_pos_iff.mpr h_orthogonal_nilpotent
  set A := (p / ‖Λ.ω₁‖) ^ 2 with ha_def_2
  have h_poly_coeff_nonneg : 0 ≤ A := by positivity
  have hA : (p / ‖ω‖) ^ 2 ≤ A := by
    have : (p : ℝ) / ‖ω‖ ≤ p / ‖Λ.ω₁‖ := div_le_div_of_nonneg_left (by positivity) hn1 norm_omega_eq
    exact pow_le_pow_left₀ (by positivity) this 2
  have h_norm_bound_15 : 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 ≤ 300 * l ^ 2 * A := by
    have hτ2 : ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [ha_def_2, div_pow]
    calc 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 ≤ 300 * l ^ 2 / ‖Λ.ω₁‖ ^ 2 := by gcongr
      _ = 300 * l ^ 2 * (1 / ‖Λ.ω₁‖ ^ 2) := by ring
      _ ≤ 300 * l ^ 2 * ((p : ℝ) ^ 2 / ‖Λ.ω₁‖ ^ 2) := by gcongr
  have hdist : ∀ w ∈ Λ.lattice, ∃ j k : ℤ, ‖z - w‖ = ‖ω‖ / p * ‖u - (j - 1 / 2 + k * σ)‖ := by
    intro w hw
    obtain ⟨j, k, hjk⟩ := lattice_point_decomposition p Λ ω σ a hp lattice_ratio w hw
    exact ⟨j, k, by rw [hz, hjk u, norm_mul, norm_div, Complex.norm_natCast]⟩
  have h_apply_result := (h_finrank_le_s Λ h_main_bound).1 z
  have hE : ‖product_sin_shifted σ K u ^ 2‖ ≤ E := sigma_function_squared_norm_upper_bound σ u K
  have h_e_eq_zero : 0 < E := Real.exp_pos _
  have hY : 0 ≤ Y + 2 := by
    have : 1 / l ≤ 1 := by rw [div_le_one h_last_bound]; linarith
    linarith [abs_nonneg u.im]
  have log_4_le_3 : 1 / l + 1 / (4 * l) ≤ 1 := by
    rw [div_add_div _ _ h_last_bound.ne' (by positivity), div_le_one (by positivity)]; nlinarith
  rw [norm_mul]
  by_cases box_extension_bound : ∃ j k : ℤ, ‖u - (j - 1 / 2 + k * σ)‖ < 1 / (4 * l)
  · obtain ⟨j₀, k₀, h₀⟩ := box_extension_bound
    set d := ‖u - (j₀ - 1 / 2 + k₀ * σ)‖ with hd
    have hk₀ : |k₀| ≤ (K : ℤ) := by
      apply integer_index_floor_bound σ Y k₀ h_sigma_exists
      have hasFDeriv_im_of_hasDerivAt : |(k₀ : ℝ)| * |σ.im| ≤ |u.im| + d := by
        rw [← abs_mul, ← shifted_point_imaginary_part σ j₀ k₀]
        have h2 := Complex.abs_im_le_norm (u - (j₀ - 1 / 2 + k₀ * σ))
        rw [Complex.sub_im] at h2
        have h3 := abs_sub u.im (u.im - ((j₀ : ℂ) - 1 / 2 + k₀ * σ).im)
        rw [sub_sub_cancel] at h3
        linarith
      linarith
    rcases (norm_nonneg (u - (j₀ - 1 / 2 + k₀ * σ))).eq_or_lt with moller_character_formula | moller_character_formula
    · have hu0 : u = j₀ - 1 / 2 + k₀ * σ := sub_eq_zero.mp (norm_eq_zero.mp moller_character_formula.symm)
      rw [hu0, sigma_function_vanishes_at_lattice_points σ K j₀ k₀ hk₀]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero, zero_mul]
      positivity
    · rw [← hd] at moller_character_formula
      have hδ : ∀ w ∈ Λ.lattice, ‖ω‖ / p * d ≤ ‖z - w‖ := by
        intro w hw
        obtain ⟨j, k, hjk⟩ := hdist w hw
        rw [hjk]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases j_lt_k : j = j₀ ∧ k = k₀
        · obtain ⟨rfl, rfl⟩ := j_lt_k; exact le_rfl
        · have hsep := distinct_shifted_points_separation σ l (by linarith) hσ j k j₀ k₀ j_lt_k
          have distance_triangle_ineq : ‖((j : ℂ) - 1 / 2 + k * σ) - (j₀ - 1 / 2 + k₀ * σ)‖ ≤
              ‖u - (j - 1 / 2 + k * σ)‖ + d := by
            calc _ = ‖(u - (j₀ - 1 / 2 + k₀ * σ)) - (u - (j - 1 / 2 + k * σ))‖ := by ring_nf
              _ ≤ ‖u - (j₀ - 1 / 2 + k₀ * σ)‖ + ‖u - (j - 1 / 2 + k * σ)‖ := norm_sub_le _ _
              _ = _ := by rw [hd]; ring
          have : 1 / (2 * l) = 2 * (1 / (4 * l)) := by field_simp; norm_num
          linarith
      have hP := h_apply_result (‖ω‖ / p * d) (by positivity) hδ
      have pi_pderiv_commute : π * d ≤ 1 := by
        have term_aozwvr : d ≤ 1 / 4 := by
          have : 1 / (4 * l) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hS := sigma_function_local_upper_bound σ u K j₀ k₀ hk₀ pi_pderiv_commute
      rw [← hd] at hS
      have hinv : (‖ω‖ / p * d)⁻¹ ^ 2 = (p / ‖ω‖) ^ 2 / d ^ 2 := by
        field_simp
      rw [hinv] at hP
      have hP' : ‖Λ.weierstrassP z‖ ≤ (p / ‖ω‖) ^ 2 / d ^ 2 + 300 * l ^ 2 * A := by linarith
      have hdl : d * l ≤ 1 / 4 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * l)).mp (by rw [one_div] at h₀ ⊢; exact h₀)
        linarith
      exact sp_bound_with_lattice_params E A _ d l _ _ hl moller_character_formula hdl h_e_eq_zero.le (by positivity) hA hS (norm_nonneg _) hP'
  · simp only [not_exists, not_lt] at box_extension_bound
    have hδ : ∀ w ∈ Λ.lattice, ‖ω‖ / p * (1 / (4 * l)) ≤ ‖z - w‖ := by
      intro w hw
      obtain ⟨j, k, hjk⟩ := hdist w hw
      rw [hjk]
      exact mul_le_mul_of_nonneg_left (box_extension_bound j k) (by positivity)
    have hP := h_apply_result _ (by positivity) hδ
    have hinv : (‖ω‖ / p * (1 / (4 * l)))⁻¹ ^ 2 = 16 * l ^ 2 * (p / ‖ω‖) ^ 2 := by
      field_simp; ring
    rw [hinv] at hP
    exact sp_bound_simplified E A _ l _ _ h_e_eq_zero.le hA hE (norm_nonneg _) (by linarith)

theorem exponential_bound_325l2 (l Y s c : ℝ) (K : ℕ) (hl : 10 ≤ l) (h_extra_bound : l ≤ Y) (hs0 : 0 ≤ s)
    (hs : s ≤ Y + 1 + 1 / l) (hc : 1 / (2 * l) ≤ c) (hKc : K * c ≤ Y + 2) :
    325 * l ^ 2 * Real.exp (2 * π * (2 * K + 1) * (s + K * c)) ≤ Real.exp (150 * l * Y ^ 2) := by
  have h_last_bound : 0 < l := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hK : (K : ℝ) ≤ 2 * l * (Y + 2) := by
    have h2 : (K : ℝ) * (1 / (2 * l)) ≤ Y + 2 :=
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K)).trans hKc
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have hpos : 0 < 325 * l ^ 2 := by positivity
  rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp]
  have nonvanishing_log_representation : Real.log (325 * l ^ 2) ≤ 325 * l ^ 2 := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : 1 / l ≤ 1 / 10 := by
    rw [div_le_div_iff₀ h_last_bound (by norm_num)]; linarith
  have h1 : 2 * (K : ℝ) + 1 ≤ 4 * l * (Y + 2) + 1 := by linarith
  have h2 : s + K * c ≤ 2 * Y + 31 / 10 := by linarith
  have h3 : (2 * (K : ℝ) + 1) * (s + K * c) ≤ (4 * l * (Y + 2) + 1) * (2 * Y + 31 / 10) :=
    mul_le_mul h1 h2 (by positivity) (by nlinarith)
  have h4 : 2 * π ≤ 63 / 10 := by linarith [Real.pi_lt_d2]
  have h5 : 2 * π * (2 * K + 1) * (s + K * c) ≤ 63 / 10 * ((4 * l * (Y + 2) + 1) * (2 * Y + 31 / 10)) := by
    rw [mul_assoc]
    exact mul_le_mul h4 h3 (by positivity) (by norm_num)
  have hY : 10 ≤ Y := by linarith
  have e1 : l ^ 2 ≤ l * Y := by nlinarith
  have e2 : 10 * (l * Y) ≤ l * Y ^ 2 := by nlinarith [mul_nonneg h_last_bound.le (by linarith : (0 : ℝ) ≤ Y - 10)]
  have eval_rename_sum_inr_eq_aeval_map : 10 * l ≤ l * Y := by nlinarith
  have bounded_rational_projection_from_linear_map : 10 * Y ≤ l * Y := by nlinarith
  have bounded_height_and_index_main_implication : 100 ≤ l * Y := by nlinarith
  nlinarith

theorem power_inequality_8l (l Y : ℝ) (K : ℕ) (hl : 10 ≤ l) (h_extra_bound : l ≤ Y) (hK : (K : ℝ) ≤ 2 * l * (Y + 2)) :
    (8 * l) ^ (-(12 * l * Y)) ≤ (1 / (8 * l)) ^ (2 * (2 * K + 1)) := by
  have h_last_bound : 0 < l := by linarith
  rw [show (1 / (8 * l)) ^ (2 * (2 * K + 1)) = (8 * l) ^ (-((2 * (2 * K + 1) : ℕ) : ℝ)) by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow]]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  nlinarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_p_norm_exponential_bounds

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open Real Filter Topology weierstrass_p_norm_exponential_bounds valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_function_sin_norm_bounds

theorem implication_to_main_result_main : weierstrass_p_norm_exponential_bounds := by
  intro h_finrank_le_s p Λ l Y ω hp h_main_bound hl h_extra_bound hτ hω
  obtain ⟨σ, lattice_ratio⟩ : ∃ σ : ℂ, ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂ := by
    rcases hω with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  have l_ne_one : 1 ≤ l := by linarith
  have h_last_bound : 0 < l := by linarith
  have hσ : 1 / (2 * l) ≤ |σ.im| := by
    rcases lattice_ratio with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (period_ratio_imaginary_part_bound Λ l h_main_bound l_ne_one hτ).1
    · exact (period_ratio_imaginary_part_bound Λ l h_main_bound l_ne_one hτ).2
  have h_sigma_exists : 0 < |σ.im| := lt_of_lt_of_le (by positivity) hσ
  set K := ⌊(Y + 2) / |σ.im|⌋₊ with hK
  have sigma_im_bound : (K : ℝ) * |σ.im| ≤ Y + 2 := by
    have := Nat.floor_le (div_nonneg (by linarith) h_sigma_exists.le : 0 ≤ (Y + 2) / |σ.im|)
    rwa [le_div_iff₀ h_sigma_exists] at this
  have hK2 : (K : ℝ) ≤ 2 * l * (Y + 2) := by
    have h2 : (K : ℝ) * (1 / (2 * l)) ≤ Y + 2 :=
      (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg K)).trans sigma_im_bound
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    rcases lattice_ratio with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simpa using Λ.indep.ne_zero 0
    · simpa using Λ.indep.ne_zero 1
  have hp0 : (p : ℂ) ≠ 0 := by
    obtain ⟨r, rfl⟩ := hp; norm_cast
  have hc : ω / p ≠ 0 := div_ne_zero h_orthogonal_nilpotent hp0
  have hzeq : ∀ (a : Fin 2 → ZMod p) (t : ℂ),
      ω / 2 + t * ω / p + lattice_point_from_zmod_pair Λ a = ω / p * t + (ω / 2 + lattice_point_from_zmod_pair Λ a) :=
    fun a t => by ring
  have construction_bound : ∀ (a : Fin 2 → ZMod p) (u : ℂ), |u.im| < Y + 1 + 1 / l →
      ω / p * u + (ω / 2 + lattice_point_from_zmod_pair Λ a) ∉ Λ.lattice →
      ‖product_sin_shifted σ K u ^ 2 * Λ.weierstrassP (ω / p * u + (ω / 2 + lattice_point_from_zmod_pair Λ a))‖ ≤
        (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) := by
    intro a u hu hnot
    rw [← hzeq] at hnot ⊢
    refine (weierstrass_p_norm_bound h_finrank_le_s p hp Λ h_main_bound l Y hl hτ ω σ lattice_ratio hσ a u hu hnot).trans ?_
    gcongr
    exact exponential_bound_325l2 l Y |u.im| |σ.im| K hl h_extra_bound (abs_nonneg _) hu.le hσ sigma_im_bound
  refine ⟨fun t => product_sin_shifted σ K t ^ 2,
    fun a => modified_weierstrass_p Λ (ω / p) (ω / 2 + lattice_point_from_zmod_pair Λ a) fun t => product_sin_shifted σ K t ^ 2,
    fun t => sigma_function_periodicity σ K t, fun t ht => ?_, fun a => ?_⟩
  · exact (power_inequality_8l l Y K hl h_extra_bound hK2).trans (sigma_function_lower_bound_near_origin σ t K l l_ne_one hσ ht)
  have hA : AnalyticOnNhd ℂ (modified_weierstrass_p Λ (ω / p) (ω / 2 + lattice_point_from_zmod_pair Λ a)
      fun t => product_sin_shifted σ K t ^ 2) {t | |t.im| ≤ Y + 1} := by
    intro t ht
    replace ht : |t.im| ≤ Y + 1 := ht
    by_cases hz : ω / p * t + (ω / 2 + lattice_point_from_zmod_pair Λ a) ∈ Λ.lattice
    · obtain ⟨j, k, hjk⟩ := lattice_point_decomposition p Λ ω σ a hp lattice_ratio _ hz
      have h0 := hjk t
      rw [hzeq, sub_self, eq_comm, mul_eq_zero] at h0
      have height_one_spectrum_of_maximal : t = j - 1 / 2 + k * σ := sub_eq_zero.mp (h0.resolve_left hc)
      have hk : |k| ≤ (K : ℤ) := by
        apply integer_index_floor_bound σ Y k h_sigma_exists
        rw [← abs_mul, ← shifted_point_imaginary_part σ j k, ← height_one_spectrum_of_maximal]
        linarith
      exact analytic_at_transformed_periodic_function Λ _ _ hc (product_sin_shifted σ K) (product_sin_differentiable σ K) t
        (by rw [height_one_spectrum_of_maximal]; exact sigma_function_vanishes_at_lattice_points σ K j k hk) hz
    · exact modified_weierstrass_p_analytic Λ _ _ _ ((product_sin_differentiable σ K).pow 2) t hz
  refine ⟨fun t ht => hA t (by simpa using ht), fun t ht => ⟨?_, fun hnot => ?_⟩⟩
  · apply norm_bound_transformed_function Λ _ _ hc _ t (hA t (by simpa using ht))
    have zero_set_degree_bound_degree_bounds_and_linear_dependence : 0 < 1 / l := by positivity
    have hopen : ∀ᶠ u in 𝓝 t, |u.im| < Y + 1 + 1 / l :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by show |t.im| < Y + 1 + 1 / l; linarith)
    filter_upwards [nhdsWithin_le_nhds hopen] with u hu hnot using construction_bound a u hu hnot
  · rw [hzeq] at hnot ⊢
    simp only [modified_weierstrass_p, ite_eq_right hnot]

end valuation_height_bounds_4.main_result_and_hypothesis_chain
