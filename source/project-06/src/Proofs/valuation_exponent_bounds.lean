import Proofs.irreducibility_height_bounds
import Proofs.minkowski_ideal_existence
import Proofs.height_log_norm_identity
import Proofs.adelic_height_bound
import Proofs.homogeneous_poly_house_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Module IsDedekindDomain

namespace valuation_exponent_bounds
variable {F : Type} [Field F] [NumberField F]

def max_degree_exponent (v : HeightOneSpectrum (𝓞 F)) (t : F) : ℕ := (WithZero.log (v.valuation F t)).toNat

theorem valuation_le_exp_exponent (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    v.valuation F t ≤ WithZero.exp ((max_degree_exponent v t : ℕ) : ℤ) :=
  WithZero.le_exp_of_log_le (Int.self_le_toNat _)

theorem mem_ideal_pow_of_valuation_bound {v : HeightOneSpectrum (𝓞 F)} {t : F} (ht : t ≠ 0) {y : 𝓞 F}
    (hy : v.valuation F (t * y) ≤ 1) : y ∈ v.asIdeal ^ max_degree_exponent v t := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
  have h0 : v.valuation F t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have exp_nilpotent_intertiner : v.valuation F t = WithZero.exp (WithZero.log (v.valuation F t)) := (WithZero.exp_log h0).symm
  rw [map_mul, exp_nilpotent_intertiner] at hy
  unfold max_degree_exponent
  generalize WithZero.log (v.valuation F t) = k at hy
  rcases le_or_gt k 0 with transition_matrix_existence | transition_matrix_existence
  · rw [Int.toNat_of_nonpos transition_matrix_existence]
    simpa using HeightOneSpectrum.valuation_le_one (K := F) v y
  · rw [Int.toNat_of_nonneg transition_matrix_existence.le]
    calc v.valuation F (y : F) = WithZero.exp (-k) * (WithZero.exp k * v.valuation F (y : F)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-k) * 1 := mul_le_mul' le_rfl hy
      _ = _ := mul_one _

theorem exists_x_eq_t_y_pow_m {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ v ∉ S, v.valuation F t ≤ 1) {y : 𝓞 F}
    (hy : y ∈ ∏ v ∈ S, v.asIdeal ^ ((max_degree_exponent v t + m - 1) / m)) :
    ∃ x : 𝓞 F, (x : F) = t * (y : F) ^ m := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (t * (y : F) ^ m)
    fun v => by
      rw [map_mul, map_pow]
      by_cases boolean_component_weight : v ∈ S
      · have hle : (∏ v ∈ S, v.asIdeal ^ ((max_degree_exponent v t + m - 1) / m)) ≤
            v.asIdeal ^ ((max_degree_exponent v t + m - 1) / m) :=
          Ideal.prod_le_inf.trans (Finset.inf_le (f := fun v => v.asIdeal ^ ((max_degree_exponent v t + m - 1) / m)) boolean_component_weight)
        have hyv : y ∈ v.asIdeal ^ ((max_degree_exponent v t + m - 1) / m) := hle hy
        have complex_sign_to_zmod2 := (HeightOneSpectrum.intValuation_le_pow_iff_mem v y _).2 hyv
        rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)] at complex_sign_to_zmod2
        have hq := Nat.div_add_mod (max_degree_exponent v t + m - 1) m
        have hr := Nat.mod_lt (max_degree_exponent v t + m - 1) (by omega : 0 < m)
        have hle : (max_degree_exponent v t : ℤ) ≤ (m : ℤ) * (((max_degree_exponent v t + m - 1) / m : ℕ) : ℤ) := by
          have : max_degree_exponent v t ≤ m * ((max_degree_exponent v t + m - 1) / m) := by omega
          exact_mod_cast this
        calc v.valuation F t * v.valuation F (y : F) ^ m
            ≤ WithZero.exp ((max_degree_exponent v t : ℕ) : ℤ) *
                WithZero.exp (-(((max_degree_exponent v t + m - 1) / m : ℕ) : ℤ)) ^ m :=
              mul_le_mul' (valuation_le_exp_exponent v t) (pow_le_pow_left' complex_sign_to_zmod2 m)
          _ = WithZero.exp ((max_degree_exponent v t : ℤ) - m * (((max_degree_exponent v t + m - 1) / m : ℕ) : ℤ)) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
          _ ≤ 1 := by rw [WithZero.exp_le_one_iff]; linarith
      · calc v.valuation F t * v.valuation F (y : F) ^ m ≤ 1 * 1 ^ m :=
              mul_le_mul' (hS v boolean_component_weight) (pow_le_pow_left' (HeightOneSpectrum.valuation_le_one (K := F) v y) m)
          _ = 1 := by rw [one_pow, one_mul]
  exact ⟨x, hx⟩

theorem abs_norm_product_bound_valuation_exponent_bounds (S : Finset (HeightOneSpectrum (𝓞 F))) {t : F} (ht : t ≠ 0) :
    ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ max_degree_exponent v t : ℕ) : ℝ) ≤
      Real.exp (finrank ℚ F * diophantine_approximation_height_bounds.ht t - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))) := by
  obtain ⟨a', c', h_division_eq, log_height_division_bound⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_division_eq
  have matrix_entry_decomp : (a' : F) / (c' : F) = t := log_height_division_bound
  have c_ne_zero_x : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have hypotheses_imply_all_satisfying : (a' : F) = t * c' := by rw [← matrix_entry_decomp]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (Ideal.dvd_iff_le).2 hle
  have h_span_ne_bot : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have j_nonzero : J ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at left_kernel_of_one_minus_eps; exact h_span_ne_bot left_kernel_of_one_minus_eps
  have h_d_nonempty : Ideal.span {a', c'} ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at left_kernel_of_one_minus_eps; exact h_span_ne_bot left_kernel_of_one_minus_eps
  have key : (S.inf fun v => v.asIdeal ^ max_degree_exponent v t) = ∏ v ∈ S, v.asIdeal ^ max_degree_exponent v t :=
    HeightOneSpectrum.inf_pow_eq_prod S (fun v => max_degree_exponent v t) (fun v => v) (fun _ _ _ _ h => h)
  have h_j_le_integral : J ≤ ∏ v ∈ S, v.asIdeal ^ max_degree_exponent v t := by
    rw [← key]
    refine Finset.le_inf fun v _ y hy => mem_ideal_pow_of_valuation_bound ht ?_
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [left_kernel_of_one_minus_eps]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast congrArg (fun r : 𝓞 F => (r : F)) hz
    have hzt : t * (y : F) = z := by
      apply mul_right_cancel₀ c_ne_zero_x; rw [hz', hypotheses_imply_all_satisfying]; ring
    rw [hzt]; exact HeightOneSpectrum.valuation_le_one (K := F) v z
  have h_abs_norm_ne_zero : Ideal.absNorm J ≠ 0 := fun h => j_nonzero (Ideal.absNorm_eq_zero_iff.1 h)
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le h_j_le_integral
  rw [map_prod] at hdvd
  simp only [map_pow] at hdvd
  have hle' : ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ max_degree_exponent v t : ℕ) : ℝ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_abs_norm_ne_zero) hdvd
  refine hle'.trans (le_of_eq ?_)
  have abs_norm_pos_3 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h_abs_norm_ne_zero
  have h_abs_norm_pos_3 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_d_nonempty (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : bounded_height_framework.F.local_height_weight c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [left_kernel_of_one_minus_eps, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold bounded_height_framework.F.local_height_weight
    rw [← Real.log_mul h_abs_norm_pos_3.ne' abs_norm_pos_3.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  have spectrum_map_composition_2 := bounded_height_framework.F.height_log_norm_identity_main F a' c' hc0
  rw [matrix_entry_decomp, hnorm] at spectrum_map_composition_2
  rw [← Real.exp_log abs_norm_pos_3]; congr 1; linarith

theorem abs_norm_ceil_div_bound (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F) (m : ℕ) :
    Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ ((max_degree_exponent v t + m - 1) / m)) ^ m ≤
      (∏ v ∈ S, Ideal.absNorm v.asIdeal ^ max_degree_exponent v t) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ m := by
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => ?_
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  rw [map_pow, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hN (by have := Nat.div_mul_le_self (max_degree_exponent v t + m - 1) m; omega)

theorem log_sum_eq_infinite_places {y : 𝓞 F} (hy : y ≠ 0) :
    bounded_height_framework.F.local_height_weight y = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) := by
  have primitive_recursive_primitive_recursive_approximation_3 : (y : F) ≠ 0 := by exact_mod_cast hy
  unfold bounded_height_framework.F.local_height_weight
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  have h3 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (y : F) ^ w.mult := by
    rw [h1, ← h2]; push_cast; rfl
  rw [h3, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.2 primitive_recursive_primitive_recursive_approximation_3) _).ne')]
  exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _

theorem k_log_bound_by_lift {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 * m * d ≤ (10 * m * d) ^ 3 ∧ 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ (10 * m * d) ^ 3 ∧
      2 * m * ((d + 2) ^ 2 + 1) ≤ (10 * m * d) ^ 3 := by
  have m_ge_three : m ≤ m ^ 3 := by simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by norm_num)
  have h_poly_expr : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have h_half_dim : m * d ^ 2 ≤ m ^ 3 * d ^ 3 := mul_le_mul m_ge_three h_poly_expr (by positivity) (by positivity)
  have h1 : (d + 2) ^ 2 + 2 * d + 4 ≤ 15 * d ^ 2 := by nlinarith
  have h2 : 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ 30 * (m * d ^ 2) := by nlinarith
  have h3 : (10 * m * d) ^ 3 = 1000 * (m ^ 3 * d ^ 3) := by ring
  have h4 : d ≤ d ^ 2 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 2 by norm_num)
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith


theorem bounded_point_existence {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} {Y : ℝ} (height_of_finite_family_nonneg : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1)
    (hY : 1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Y) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧
      ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (diophantine_approximation_height_bounds.ht t + 2 * m * Y - Real.log (max 1 (w t))) := by
  have h_mul_le_mul_17 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have floor_log_pos : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := floor_log_pos.ne'
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_sigma_exists : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  obtain ⟨σ, sigma_def⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  rw [sigma_def] at h_sigma_exists hY
  have h_log_d_le_e : bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F = 1 + Real.log |(discr F : ℝ)| := rfl
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin := abs_norm_product_bound_valuation_exponent_bounds S height_of_finite_family_nonneg
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  obtain ⟨L, hL⟩ : ∃ L, diophantine_approximation_height_bounds.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  have norm_times_unit : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, b_def_3⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((max_degree_exponent v t + m - 1) / m) = b := ⟨_, rfl⟩
  have main_result_assembled_ultrametric_germ_davenport := abs_norm_ceil_div_bound S t m
  rw [b_def_3] at main_result_assembled_ultrametric_germ_davenport
  have abs_norm_ne_zero : Ideal.absNorm b ≠ 0 := by
    rw [← b_def_3, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (norm_times_unit v)
  have hb : b ≠ ⊥ := fun h0 => abs_norm_ne_zero (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← sigma_def, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_times_unit v))).symm
  have h_abs_norm_bound : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ max_degree_exponent v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast main_result_assembled_ultrametric_germ_davenport
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have h_le_t_2 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact h_abs_norm_bound
  obtain ⟨T, hT⟩ : ∃ T : InfinitePlace F → ℝ,
      T = fun w => Real.exp (-bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + (L - Real.log (max 1 (w t))) / m) := ⟨_, rfl⟩
  have h_nilpotent_3 : (Ideal.absNorm b : ℝ) ≤ ∏ w, T w ^ w.mult := by
    have e2 : ∏ w, T w ^ w.mult =
        Real.exp (-((finrank ℚ F : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) + ((finrank ℚ F : ℝ) * L - Λ) / m) := by
      rw [hT]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      have : ∀ w : InfinitePlace F, (w.mult : ℝ) * (-bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + (L - Real.log (max 1 (w t))) / m) =
          (w.mult : ℝ) * (-bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + L / m) - (w.mult : ℝ) * Real.log (max 1 (w t)) / m :=
        fun w => by ring
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, aeval_homogeneous_scaling_span_integrality_transcendence, ← Finset.sum_div, hΛ]
      ring
    rw [e2]
    refine h_le_t_2.trans (Real.exp_le_exp.2 ?_)
    have eval_rename_sum_inr_eq_aeval_map : ((finrank ℚ F : ℝ) * L - Λ) / m - ((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ) / m =
        2 * (finrank ℚ F : ℝ) * Y := by
      rw [← hL]; field_simp; ring
    have ceiling_quotient_formula : σ ≤ (finrank ℚ F : ℝ) * σ := le_mul_of_one_le_left h_sigma_exists h_mul_le_mul_17
    have degree_formula_local_embedding_approximation : (finrank ℚ F : ℝ) * (bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + σ) ≤ (finrank ℚ F : ℝ) * Y :=
      mul_le_mul_of_nonneg_left (by rw [h_log_d_le_e]; linarith) (by linarith)
    have unit_shift_lemma : 0 ≤ (finrank ℚ F : ℝ) * Y := mul_nonneg (by linarith) (by linarith [Real.log_nonneg hD])
    linarith
  obtain ⟨u, select_local_pick_structure, hu0, huw⟩ :=
    bounded_height_framework.F.minkowski_existence_holds F b hb T (fun w => by rw [hT]; exact Real.exp_pos _) h_nilpotent_3
  rw [← b_def_3] at select_local_pick_structure
  obtain ⟨x, hx⟩ := exists_x_eq_t_y_pow_m hm hS select_local_pick_structure
  refine ⟨x, u, hu0, hx, fun w => ?_⟩
  have hw := huw w
  rw [hT] at hw
  simp only at hw
  rw [← Real.exp_add, add_neg_cancel_left] at hw
  rw [map_pow, hL]
  calc w (u : F) ^ m ≤ Real.exp ((L - Real.log (max 1 (w t))) / m) ^ m :=
        pow_le_pow_left₀ (w.1.nonneg _) hw m
    _ = Real.exp (L - Real.log (max 1 (w t))) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]

theorem ideal_span_log_bound {t : F} {m : ℕ} {L : ℝ} (height_of_pair_u_one : ∀ w : InfinitePlace F, 1 / 2 ≤ w t) (height_of_finite_family_nonneg : t ≠ 0)
    {x u : 𝓞 F} (hu0 : u ≠ 0) (hx : (x : F) = t * (u : F) ^ m)
    (forall_infinite_place : ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (L - Real.log (max 1 (w t)))) :
    Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) ≤ finrank ℚ F * (L - diophantine_approximation_height_bounds.ht t) ∧
      (finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - finrank ℚ F ≤ bounded_height_framework.F.local_height_weight x := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero height_of_finite_family_nonneg (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hum : ((u ^ m : 𝓞 F) : F) = (u : F) ^ m := by push_cast; rfl
  have h_pow_ne_zero_3 : u ^ m ≠ 0 := pow_ne_zero _ hu0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  have hfr := bounded_height_framework.F.height_log_norm_identity_main F x (u ^ m) h_pow_ne_zero_3
  have hxt : (x : F) / ((u ^ m : 𝓞 F) : F) = t := by rw [hum, hx]; field_simp
  rw [hxt, hΛ] at hfr
  have height_bound_specialization_2 : bounded_height_framework.F.local_height_weight (u ^ m) ≤ (finrank ℚ F : ℝ) * L - Λ := by
    rw [log_sum_eq_infinite_places h_pow_ne_zero_3, ← hΛ, ← aeval_homogeneous_scaling_span_integrality_transcendence L, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hum, Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF))]
    exact forall_infinite_place w
  have h_poly_coeff_nonneg : Ideal.span {x, u ^ m} ≠ ⊥ := by
    intro h0
    have : x ∈ Ideal.span {x, u ^ m} := Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have log_abs_norm_nonneg : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) := Real.log_natCast_nonneg _
  have h_finite_place_norm : bounded_height_framework.F.local_height_weight x =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w t) + bounded_height_framework.F.local_height_weight (u ^ m) := by
    rw [log_sum_eq_infinite_places hx0, log_sum_eq_infinite_places h_pow_ne_zero_3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hx, hum, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 height_of_finite_family_nonneg).ne'
      (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF)).ne', mul_add]
  have hs : ∑ w : InfinitePlace F, (w.mult : ℝ) * (-1) ≤ ∑ w : InfinitePlace F,
      ((w.mult : ℝ) * Real.log (w t) - (w.mult : ℝ) * Real.log (max 1 (w t))) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases le_total 1 (w t) with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1, Real.log_one, sub_zero]
      have h4 := Real.log_le_log (by norm_num) (height_of_pair_u_one w)
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, Finset.sum_sub_distrib, hΛ] at hs
  constructor
  · rw [mul_sub]; linarith
  · linarith

end valuation_exponent_bounds

open valuation_exponent_bounds in
theorem rational_point_existence_number_field_height_descent : valuation_exponent_bounds := by
  intro d m F _ _ S t Y hd hm height_of_pair_u_one hS hY
  subst hd
  have h_mul_le_mul_17 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have floor_log_pos : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := floor_log_pos.ne'
  have height_bound_5 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := height_of_pair_u_one w.embedding; rwa [w.norm_embedding_eq] at this
  have height_of_finite_family_nonneg : t ≠ 0 := by
    intro h0
    have := height_bound_5 (inferInstance : Nonempty (InfinitePlace F)).some
    rw [h0, map_zero] at this; norm_num at this
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_sigma_exists : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have h_r_bound_le_qy : 1 + Real.log |(discr F : ℝ)| ≤ Y := by linarith
  have h_cy_ne_zero : 0 ≤ Y := by linarith
  have hh : 0 ≤ diophantine_approximation_height_bounds.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, forall_infinite_place⟩ := bounded_point_existence height_of_finite_family_nonneg hm hS hY
  obtain ⟨h_ideal_span_log_bound, h_psi_sub_deriv⟩ := ideal_span_log_bound height_bound_5 height_of_finite_family_nonneg hu0 hx forall_infinite_place
  obtain ⟨L, hL⟩ : ∃ L, diophantine_approximation_height_bounds.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  rw [hL] at forall_infinite_place h_ideal_span_log_bound
  have l_pos : 0 ≤ L := by rw [← hL]; positivity
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero height_of_finite_family_nonneg (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L := fun w => by
    have hwt : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    rw [hx, map_mul]
    calc w t * w ((u : F) ^ m) ≤ Real.exp (Real.log (max 1 (w t))) * Real.exp (L - Real.log (max 1 (w t))) :=
          mul_le_mul hwt (forall_infinite_place w) (w.1.nonneg _) (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have h_log_house_eq_4 : bounded_height_framework.height_bound_monomial_system.log_house x ≤ L := bounded_height_framework.F.adelic_bound_from_places x L l_pos hwx
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (L / m) := fun w => by
    have h1 : w (u : F) ^ m ≤ Real.exp (L / m) ^ m := by
      rw [← map_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
      refine (forall_infinite_place w).trans (Real.exp_le_exp.2 ?_)
      linarith [Real.log_nonneg (le_max_left 1 (w t))]
    exact (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 h1
  have h_log_house_bound_6 : bounded_height_framework.height_bound_monomial_system.log_house u ≤ L / m := bounded_height_framework.F.adelic_bound_from_places u _ (div_nonneg l_pos floor_log_pos.le) hwu
  have log_house_bound_11 : (m : ℝ) * bounded_height_framework.height_bound_monomial_system.log_house u ≤ L := by
    have := mul_le_mul_of_nonneg_left h_log_house_bound_6 floor_log_pos.le
    rwa [mul_div_cancel₀ _ hm0] at this
  obtain ⟨e_two_arg_function, h_poly_coeff_nonneg⟩ : ∃ e_two_arg_function : Ideal (𝓞 F), Ideal.span {x, u ^ m} = e_two_arg_function := ⟨_, rfl⟩
  rw [h_poly_coeff_nonneg] at h_ideal_span_log_bound
  have coefficients_ne_bot : e_two_arg_function ≠ ⊥ := by
    intro h0
    have : x ∈ e_two_arg_function := h_poly_coeff_nonneg ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have approx_height_bound : Ideal.absNorm e_two_arg_function ≠ 0 := fun h0 => coefficients_ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  have h_abs_norm_pos : (0 : ℝ) < Ideal.absNorm e_two_arg_function := by exact_mod_cast Nat.pos_of_ne_zero approx_height_bound
  have h_log_abs_norm_3 : Real.log (Ideal.absNorm e_two_arg_function : ℝ) ≤ 2 * m * (finrank ℚ F : ℝ) * Y := by
    have e : (finrank ℚ F : ℝ) * (L - diophantine_approximation_height_bounds.ht t) = 2 * m * (finrank ℚ F : ℝ) * Y := by rw [← hL]; ring
    linarith
  have h_abs_norm_cast : (((Ideal.absNorm e_two_arg_function : ℕ) : 𝓞 F) : F) = ((Ideal.absNorm e_two_arg_function : ℤ) : F) := by push_cast; rfl
  have house_abs_norm : house ((((Ideal.absNorm e_two_arg_function : ℕ) : 𝓞 F)) : F) = Ideal.absNorm e_two_arg_function := by
    rw [h_abs_norm_cast, house_intCast]; simp
  have hmem : ((Ideal.absNorm e_two_arg_function : ℕ) : 𝓞 F) ∈ Ideal.span {u, x} := by
    have h1 : e_two_arg_function ≤ Ideal.span {u, x} := by
      rw [← h_poly_coeff_nonneg, Ideal.span_le]
      intro z hz
      rcases hz with rfl | hz
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) m (by omega)
    exact h1 (Ideal.absNorm_mem e_two_arg_function)
  have map_witt_vector_eq : Y ≤ m * Y := le_mul_of_one_le_left h_cy_ne_zero hm1
  have h_bound_plus_kappa : 1 + Real.log |(discr F : ℝ)| ≤ 2 * m * Y := by linarith
  have hxh : house (x : F) ≤ Real.exp (diophantine_approximation_height_bounds.ht t + 2 * m * Y) :=
    (bounded_height_framework.D.auxiliary_solution_data.house_le_exp_log x).trans (Real.exp_le_exp.2 (by linarith))
  have h_house_bound_4 : house (u : F) ≤ Real.exp (diophantine_approximation_height_bounds.ht t + 2 * (2 * m * Y)) := by
    refine (bounded_height_framework.D.auxiliary_solution_data.house_le_exp_log u).trans (Real.exp_le_exp.2 ?_)
    have bounded_rational_projection_from_linear_map : L / m = diophantine_approximation_height_bounds.ht t / m + 2 * Y := by rw [← hL]; field_simp
    have bounded_height_and_index_main_implication : diophantine_approximation_height_bounds.ht t / m ≤ diophantine_approximation_height_bounds.ht t := div_le_self hh hm1
    linarith
  have h_house_bound_m : house (((Ideal.absNorm e_two_arg_function : ℕ) : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * (2 * m * Y)) := by
    rw [house_abs_norm, ← Real.exp_log h_abs_norm_pos]
    refine Real.exp_le_exp.2 ?_
    have e : (finrank ℚ F : ℝ) * (2 * m * Y) = 2 * m * (finrank ℚ F : ℝ) * Y := by ring
    linarith
  have h_norm_pos_7 : (0 : ℝ) < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 hx0)
  have h_descent_approx : Real.exp (finrank ℚ F * diophantine_approximation_height_bounds.ht t - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log h_norm_pos_7]; exact Real.exp_le_exp.2 (by unfold bounded_height_framework.F.local_height_weight at h_psi_sub_deriv; linarith)
  have ring_equiv_mul_div_identity : bounded_height_framework.F.local_height_weight x ≤ bounded_height_framework.negation_vector (Algebra.norm ℤ x) := by
    unfold bounded_height_framework.F.local_height_weight bounded_height_framework.negation_vector; exact Real.log_le_log h_norm_pos_7 (le_max_right _ _)
  obtain ⟨u₁, sum_problem_instance_parameters, hrel, hu₂, hu₁⟩ :=
    bounded_height_framework.D.auxiliary_solution_data.existence_bezout_with_house_bound x u _ hx0 hh h_bound_plus_kappa hxh h_house_bound_4 h_house_bound_m h_descent_approx hmem
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := k_log_bound_by_lift h_mul_le_mul_17 hm1
  have v_lm_nonneg : bounded_height_framework.height_bound_monomial_system.log_house ((Ideal.absNorm e_two_arg_function : ℕ) : 𝓞 F) = Real.log (Ideal.absNorm e_two_arg_function : ℝ) := by
    unfold bounded_height_framework.height_bound_monomial_system.log_house
    rw [house_abs_norm, max_eq_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 approx_height_bound)]
  have hb1 : 2 * m * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have : 2 * (m : ℝ) ≤ 2 * m * finrank ℚ F := le_mul_of_one_le_right (by positivity) h_mul_le_mul_17
    exact mul_le_mul_of_nonneg_right (this.trans c1) h_cy_ne_zero
  have hb2 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) ≤
      (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right c2 h_cy_ne_zero; linarith
  have h_growth_bound_7 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right matrix_divisibility_implies_subspace_preservation h_cy_ne_zero; linarith
  have h_vanishing_lift : 2 * m * (finrank ℚ F : ℝ) * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y :=
    mul_le_mul_of_nonneg_right c1 h_cy_ne_zero
  have transfer_prop_a : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) := by positivity
  have k_at_least_three : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) := by positivity
  refine ⟨x, u, u₁, sum_problem_instance_parameters, ((Ideal.absNorm e_two_arg_function : ℕ) : 𝓞 F), hx, hx0, hu0, ?_, hrel.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun r : 𝓞 F => (r : F)) h0
    simp only [h_abs_norm_cast, map_zero] at this
    exact approx_height_bound (by exact_mod_cast this)
  · linarith
  · linarith
  · have := bounded_height_framework.D.auxiliary_solution_data.mahler_measure_log_bound u₁ (by linarith) hu₁; linarith
  · have := bounded_height_framework.D.auxiliary_solution_data.mahler_measure_log_bound sum_problem_instance_parameters (by linarith) hu₂; linarith
  · rw [v_lm_nonneg]; linarith
  · linarith

end bounded_height_framework.irreducibility_height_bounds
