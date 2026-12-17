import Proofs.bounded_height_approximation
import Proofs.genus_discriminant_height_bounds
import Proofs.genus_height_conjecture

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.summability_height_bound_assembly
open CategoryTheory Module NumberField IsDedekindDomain smooth_proper_integral_curve algebraic_independence_bounding

theorem comp₂ {f : ℕ × ℕ → ℝ} (h : admissible_growth f) : ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ p, f p ≤ A p :=
  let ⟨B, c, _, b⟩ := h
  ⟨fun p => B (p.1 + p.2), c.comp (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd),
    fun p => (le_abs_self _).trans (size_real_le_iff_abs_le.1 (b p))⟩

theorem summable_inverse_shift {α : Type} [has_nat_size α] {f : α → ℕ} (h : admissible_growth f) : admissible_growth fun a => mk_positive_real (1 / (f a + 1)) :=
  admissible_growth.bounded_ratio_of_bounded_functions (.const (mk_positive_real 1)) (by fun_prop) fun a => le_add_of_nonneg_left (f a).cast_nonneg

theorem summable_triple_computable_bound {f : ℕ × ℕ × positive_real → ℝ} (h : admissible_growth f) :
    ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ g d n : ℕ, f (g, d, mk_positive_real (1 / (n + 1))) ≤ A (g, d, n) := by
  obtain ⟨B, c, -, b⟩ : admissible_growth fun p : ℕ × ℕ × ℕ => f (p.1, p.2.1, mk_positive_real (1 / (p.2.2 + 1))) :=
    h.comp (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) (summable_inverse_shift (by fun_prop))))
  exact ⟨fun p => B (p.1 + (p.2.1 + p.2.2)), c.comp (Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))),
    fun g d n => (le_abs_self _).trans (size_real_le_iff_abs_le.1 (b (g, d, n)))⟩

theorem height_bound_with_error_thm (f : finiteness_and_characterization_property) (h : counting_function_upper_bound_scheme_height_bounds) : ∃ c : ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧ ∀ (g d : ℕ) (ε : ℝ),
    2 ≤ g → 0 < ε → ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F), finrank ℚ F ≤ d → C.genus_2 = g →
      frame_degree C 2 - frame_degree C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
        ∑ᶠ (l) (_ : count_in_N C l ≠ 0), (minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + c (g, d, mk_positive_real ε) := by
  obtain ⟨c, matrix_product_identity_implication, h⟩ := h
  have t : admissible_growth fun p : ℕ × ℕ × positive_real => mk_positive_real (p.2.2.val / 2) :=
    admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, 2, mk_positive_real (p.2.2.val / 2)),
    matrix_product_identity_implication.comp (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) t))), fun g d ε hg hε F _ _ C hd e => ?_⟩
  obtain ⟨A, rfl, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.genus_2 - 2 : ℝ) (genus_slope_function C.genus_2 '' {s | scheme_height_bound_property C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < minimal_height_bound C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | count_in_N C l ≠ 0}, _ + _
  linarith

theorem local_multiplicity_bounds {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) {g : ℕ} (hg : 2 ≤ g) (e : C.genus_2 = g)
    (l : HeightOneSpectrum (𝓞 F)) (hl : count_in_N C l ≠ 0) : (1 : ℝ) ≤ threshold_power C l ∧ (threshold_power C l : ℝ) ≤ 2 * g - 2 := by
  have : 1 ≤ threshold_power C l ∧ threshold_power C l + 2 ≤ 2 * g := by
    obtain t | ⟨ν, -, s⟩ := uniform_measure_bound.generalized_permanent_either_attained_or_zero C l
    · rw [threshold_power, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
      omega
    · have : ν ≠ 0 := fun z => hl (by rw [s, z, Nat.cast_zero])
      rw [show threshold_power C l = min (2 * g - 2) (3 * ν) by
        rw [threshold_power, s, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]]
      omega
  exact ⟨by exact_mod_cast this.1, le_sub_iff_add_le.2 (by exact_mod_cast this.2)⟩

theorem height_one_set (f : finiteness_and_characterization_property) (s : global_height_conjecture) (h : counting_function_upper_bound_scheme_height_bounds) (h' : counting_function_pair_bound) : ∃ c : ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧
    ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F), 2 ≤ g → 0 < ε →
      c (g, d, mk_positive_real ε) ≤ A → finrank ℚ F ≤ d → C.genus_2 = g → weak_weight_structure C g ε A := by
  obtain ⟨c₁, t₁, h⟩ := height_bound_with_error_thm f h
  obtain ⟨c₂, t₂, h'⟩ := h'
  obtain ⟨u, unit_type_decidable, exists_derivative_operator⟩ : ∃ u : ℕ × ℕ × positive_real → positive_real, admissible_growth u ∧ ∀ p, u p = mk_positive_real (p.2.2.val / 6) :=
    ⟨_, admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) (by fun_prop) fun _ => by norm_num, fun _ => rfl⟩
  refine ⟨fun p => 5 * |c₁ (p.1, p.2.1, u p)| + |c₂ (p.1, p.2.1, u p)|, by fun_prop,
    fun g d ε A F _ _ C hg hε hA hd e => ?_⟩
  simp only [exists_derivative_operator] at hA
  have δ0 : 0 < ε / 6 := by positivity
  obtain ⟨f1, f2⟩ := f F C
  have h1 := h g d _ hg δ0 F C hd e
  obtain ⟨_, rfl, h'⟩ := h' g d _ hg δ0
  have h2 := (h' F C f1.toFinset _ hd e (fun l hl => (f2 l).1 (by simpa using hl)) rfl).1
  generalize c₁ _ = A₁ at hA h1
  generalize c₂ _ = A₂ at hA h2
  obtain ⟨c, e_map_i_idempotent, c0, shifted_cl_index, c1⟩ := main_arithmetic_geometry_results.ratio_mod_p hg
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : count_in_N C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have sp (a b : ℝ) : ∑ l ∈ f1.toFinset, (a * minimal_height_bound C l + b) * Real.log (Ideal.absNorm l.asIdeal) =
      a * ∑ l ∈ f1.toFinset, minimal_height_bound C l * Real.log (Ideal.absNorm l.asIdeal) +
        b * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have main_result_assembly_reduction_mod_ideal_transfer := fun b => by simpa only [one_mul] using sp 1 b
  have hT : ∑ l ∈ f1.toFinset, minimal_height_bound C l * Real.log (Ideal.absNorm l.asIdeal) ≤
      (2 * g - 2) * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ((uniform_measure_bound.minimal_height_bound_properties_thm F C l (e ▸ hg)).2.1.trans
      (local_multiplicity_bounds C hg e l (f1.mem_toFinset.1 hl)).2) (Real.log_natCast_nonneg _)
  have hC : ∑ l ∈ f1.toFinset, (minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      (1 + ε) * ∑ᶠ l, threshold_power C l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
      simpa using fun z : count_in_N C l = 0 => left_ne_zero_of_mul hl (by simp [threshold_power, z]), Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    linarith [(uniform_measure_bound.minimal_height_bound_properties_thm F C l (e ▸ hg)).2.1,
      mul_le_mul_of_nonneg_left (local_multiplicity_bounds C hg e l (f1.mem_toFinset.1 hl)).1 hε.le]
  have hL : 0 ≤ ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD := main_arithmetic_geometry_results.affine_ratio_map F
  have eL := mul_nonneg hε.le hL
  have scaled_product_param := mul_nonneg hε.le hD
  have a1 := le_abs_self A₁
  have a2 := le_abs_self A₂
  have a3 := abs_nonneg A₁
  have a_le_t_minus_invR_times_J_with_Q := abs_nonneg A₂
  rw [fs, main_result_assembly_reduction_mod_ideal_transfer] at h1
  rw [main_result_assembly_reduction_mod_ideal_transfer] at hC
  rw [e_map_i_idempotent] at h2
  have exponential_size_bound := mul_le_mul_of_nonneg_left h1 c0.le
  have product_le_exponential := mul_le_mul_of_nonneg_right shifted_cl_index eL
  have card_le_two_pow_threshold := mul_le_mul_of_nonneg_right shifted_cl_index scaled_product_param
  have complex_expression_le_bound := (mul_le_mul_of_nonneg_left a1 c0.le).trans (mul_le_mul_of_nonneg_right shifted_cl_index a3)
  have bound_le_two_pow_threshold := congrArg (· * Real.log |(discr F : ℝ)|) c1
  have poly_struct_invariance := mul_le_mul_of_nonneg_left hT c0.le
  have p_adic_quotient_comp := congrArg (· * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal)) c1
  refine ⟨by linarith, ?_, filter_structure_shift_lift_convexity.le s (main_arithmetic_geometry_results.mono h2 ?_), filter_structure_shift_lift_convexity.le s (main_arithmetic_geometry_results.mono h2 ?_)⟩
  · rw [fs, main_result_assembly_reduction_mod_ideal_transfer]
    linarith
  · rw [fs]
    linarith
  · rw [fs, e_map_i_idempotent, sp]
    linarith

theorem quadratic_integral_bound (f : finiteness_and_characterization_property) (s : global_height_conjecture) (h : counting_function_pair_bound) : computable_linear_bound_exists := by
  obtain ⟨c, t, h⟩ := h
  obtain ⟨A, combined_param, hA⟩ := summable_triple_computable_bound t
  refine ⟨A, combined_param, fun g d n F _ _ C e hg hd hC he => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  obtain ⟨_, rfl, h⟩ := h g d (1 / (n + 1)) hg (by positivity)
  obtain ⟨h1, h2⟩ := h F C f1.toFinset _ hd hC (fun l hl => (f2 l).1 (by simpa using hl)) rfl
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : count_in_N C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  rw [fs, div_eq_mul_one_div] at he
  have := hA g d n
  exact ⟨filter_structure_shift_lift_convexity.le s (main_arithmetic_geometry_results.mono h1 (by linarith)), by linarith⟩

theorem error_term_def {g m : ℕ} (hg : 2 ≤ g) (hm : 3 * (2 * g + 1) < m ^ 2 * (g - 1)) :
    (1 / 4 : ℝ) ≤ (g - 1) * m - (2 * g + 1) * 3 / m := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hm)
  push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
  rw [le_sub_comm, div_le_iff₀ m0]
  rcases le_total (m : ℝ) 4 with h | h
  · linarith
  · have h1 : 4 * (g - 1 : ℝ) - 1 / 4 ≤ (g - 1) * m - 1 / 4 := by nlinarith
    have h2 := mul_le_mul h1 h (by norm_num) (by linarith)
    linarith

theorem perturbed_point (f : finiteness_and_characterization_property) {c : ℕ × ℕ × positive_real → ℝ} (t : admissible_growth c)
    (h : ∀ (g d : ℕ) (ε A : ℝ) (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F), 2 ≤ g → 0 < ε →
      c (g, d, mk_positive_real ε) ≤ A → finrank ℚ F ≤ d → C.genus_2 = g → weak_weight_structure C g ε A) : computable_prime_sum_bound_exists := by
  obtain ⟨u, unit_type_decidable, exists_derivative_operator⟩ : ∃ u : ℕ × ℕ → positive_real, admissible_growth u ∧ ∀ p, u p = mk_positive_real (1 / ((8 * p.1 : ℕ) + 1)) :=
    ⟨_, summable_inverse_shift (by fun_prop), fun _ => rfl⟩
  obtain ⟨A, combined_param, hA⟩ := comp₂ (f := fun p => (8 * p.1 + 1) * (4 * p.1 + 3 + |c (p.1, p.2, u p)|)) (by fun_prop)
  refine ⟨A, combined_param, fun g d m F _ _ C hg hd hC hm hν => ?_⟩
  have hA := hA (g, d)
  simp only [exists_derivative_operator] at hA
  obtain ⟨ε, h_lam_eq_2⟩ : ∃ ε : ℝ, ε = 1 / ((8 * g : ℕ) + 1) := ⟨_, rfl⟩
  rw [← h_lam_eq_2] at hA
  have ε0 : 0 < ε := by rw [h_lam_eq_2]; positivity
  have h_radius_5 : ε * (8 * g + 1) = 1 := by rw [h_lam_eq_2]; push_cast; field_simp
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have eta_pos := error_term_def hg hm
  have mp : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm
  obtain ⟨κ, e, -, -, c1⟩ := main_arithmetic_geometry_results.ratio_mod_p hg
  have hk : ∀ l, count_in_N C l ≠ 0 → ∃ k : ℕ, height_one_bound_property C (l.valuation F).valuationSubring k ∧
      κ * minimal_height_bound C l + ε + ε ≤ k := fun l hl => by
    obtain ⟨ν, h1, h2⟩ := filter_structure_shift_lift_convexity.valuation_scaling_existence_valuation_ring_core mp (hν l hl)
    have nu_nonzero_parabolic : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
      (le_antisymm (iInf₂_le 0 (main_arithmetic_geometry_results.valuation_subring_implication_main_arithmetic_geometry_results (by simpa [h] using h1))) bot_le))
    have a1 := ((uniform_measure_bound.minimal_height_bound_properties_thm F C l (hC ▸ hg)).2.2 _ h1).trans (uniform_measure_bound.bounds_formal_smoothness_and_integral_closure (hC ▸ hg) (by positivity)).2
    have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
    have a3 := mul_le_mul_of_nonneg_left nu_nonzero_parabolic (le_trans (by norm_num) eta_pos)
    refine ⟨_, h2, le_of_mul_le_mul_left ?_ g1⟩
    simp only [div_eq_mul_inv _ (m : ℝ)] at a2 a3 eta_pos
    push_cast
    linarith [congrArg (· * minimal_height_bound C l) c1]
  choose! k h1 h2 using hk
  obtain ⟨f1, -⟩ := f F C
  have fs (k : HeightOneSpectrum (𝓞 F) → ℝ) : ∑ᶠ (l) (_ : count_in_N C l ≠ 0), k l = ∑ l ∈ f1.toFinset, k l :=
    finsum_mem_eq_finite_toFinset_sum k f1
  have a1 := (h g d ε _ F C hg ε0 (le_abs_self _) hd hC).discriminant_prime_sum_genus_bound F C (𝟙 _) f1.toFinset k main_arithmetic_geometry_results.self
    fun l hl => h1 l (f1.mem_toFinset.1 hl)
  rw [fs, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : ∑ l ∈ f1.toFinset, (κ * minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + ε * ∑ l ∈ f1.toFinset,
      Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (h2 l (f1.mem_toFinset.1 hl)) (Real.log_natCast_nonneg _)
  have hD := main_arithmetic_geometry_results.affine_ratio_map F
  have a0 := abs_nonneg (c (g, d, mk_positive_real ε))
  rw [fs]
  refine le_trans (le_of_mul_le_mul_left ?_ ε0) (mul_le_mul_of_nonneg_right hA (by linarith))
  rw [← mul_assoc, ← mul_assoc, h_radius_5, one_mul]
  have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_right (show ε ≤ 1 by nlinarith) hD
  linarith [mul_nonneg a0 hD]

end bounded_height_framework.scheme_height_bounds.summability_height_bound_assembly

namespace bounded_height_framework.algebraic_independence_bounding
open scheme_height_bounds summability_height_bound_assembly

theorem conjunction_of_three_props_transcendence_main_implications : four_hypothesis_conjunction_triple := fun f s h h' => by
  obtain ⟨c, t, b⟩ := summability_height_bound_assembly.height_one_set f s h h'
  obtain ⟨A, combined_param, hA⟩ := summable_triple_computable_bound t
  exact ⟨⟨A, combined_param, fun g d n F _ _ C hg hd e => b g d _ _ F C hg (by positivity) (hA g d n) hd e⟩, quadratic_integral_bound f s h',
    perturbed_point f t b⟩

end bounded_height_framework.algebraic_independence_bounding
