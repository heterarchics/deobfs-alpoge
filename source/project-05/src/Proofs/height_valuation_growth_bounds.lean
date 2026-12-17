module
public import Proofs.orbit_prime_divisors
import Proofs.valuation_height_properties
import Proofs.height_ratio_normalization
import Proofs.iterate_homogeneous_eval

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding rigid_pair

private theorem nat_square_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

private theorem nat_linear_times_two_pow_bound {k C E : ℕ} (hk : 2 * (C + E + 2) ≤ k) :
    E * (k + C + 1) < 2 ^ k := by
  refine lt_of_lt_of_le ?_ (nat_square_le_two_pow (by omega))
  nlinarith [Nat.mul_le_mul (show 2 * E ≤ k by omega) (show 2 * (k + C + 1) ≤ 3 * k by omega)]

private theorem lift_growth_lower_bound_algebraic_height_bounds_2_3 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    10 + G g + 2 * (G g + (G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) + 2) ≤ G' g := by
  have hG := h.1
  have eval_sum_result : 10 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have h1 : g + 10 ≤ G^[3] g := hG.c_plus_8_le_C (hG.le_iterate_self 2 g) eval_sum_result
  have h2 : G (g + 10) ≤ G^[4] g := hG.iterate_bound_apply_g h1
  have h3 : G (G (g + 10)) ≤ G^[5] g := hG.iterate_bound_apply_g h2
  have h4 : G (g + 10) ≤ G^[5] g := hG.up h2 (by norm_num)
  have h5 : G g ≤ G^[5] g := hG.up (hG.iterate_bound_apply_g (hG.le_iterate_self 0 g)) (by norm_num)
  have reduction_coordinate_height_dichotomy : g ≤ G^[5] g := hG.le_iterate_self 5 g
  have h7 : 1 ≤ G^[5] g := hG.up (le_trans (by norm_num) (hG.thousand_le_double_iterate g)) (by norm_num)
  have z_sub_x_ne_zero : 37 ≤ G^[6] g := hG.up (le_trans (by norm_num) (hG.thousand_le_double_iterate g)) (by norm_num)
  have h_sub_ne_zero : 37 * (G^[5] g * G^[5] g) ≤ G^[7] g := hG.entropy_subadditive z_sub_x_ne_zero (hG.entropy_subadditive le_rfl le_rfl)
  refine h.le (i := 7) (le_trans ?_ h_sub_ne_zero) (by norm_num)
  nlinarith [Nat.mul_le_mul h4 h4]

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem normalized_log_height_vanishes_when_second_zero {x : Fin 2 → F} (hx : x 1 = 0) : normalized_log_height_resultant_iteration x = 0 := by
  have hx' : x = ![x 0, 0] := by
    ext j
    fin_cases j <;> simp [hx]
  rw [normalized_log_height_resultant_iteration, hx', Height.logHeight_cons_cons_zero, Height.logHeight_eq_zero_of_subsingleton,
    zero_div]

private theorem valuation_bound_by_height_one_spectrum {P : Polynomial F} {a : F}
    (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 →
      v.valuation F (P.eval a) < 1 → v ∈ U) :
    count_roots_mod_n P a ≤ sum_log_abs_norm_valuation_height_bounds_5 U := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}.Finite :=
    U.finite_toSet.subset fun v boolean_component_weight => hU v boolean_component_weight.1 boolean_component_weight.2
  rw [count_roots_mod_n, sum_log_abs_norm_valuation_height_bounds_5]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
    v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v boolean_component_weight => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  rw [Set.Finite.mem_toFinset] at boolean_component_weight
  exact hU v boolean_component_weight.1 boolean_component_weight.2

private theorem ideal_supported_on_set_smul_invariant {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : ideal_supported_on_set v β (c • x) ↔ ideal_supported_on_set v β x := by
  have boolean_component_weight : 0 < v.valuation F c := (Valuation.pos_iff _).2 hc
  simp only [ideal_supported_on_set, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, Valuation.map_mul,
    Valuation.map_mul]
  exact mul_lt_mul_iff_right₀ boolean_component_weight

omit [NumberField F] in
private theorem binary_vector_decomposition {x : Fin 2 → F} (hx : x 1 ≠ 0) : x = x 1 • ![ratio_of_pair x, 1] := by
  ext j
  fin_cases j
  · simp only [ratio_of_pair, Pi.smul_apply, smul_eq_mul]
    rw [eq_comm, mul_comm]
    exact div_mul_cancel₀ (x 0) hx
  · simp

end Field

theorem lift_implies_height_inequality : lift_implies_algebraic_height_bounds_2_2 := by
  intro G G' hL hRoot h_field_ext_2 h_weight_bound_11 h_root_data h_transfer_9 g F _ _ hF h_growth_lower_bound_3 d f α β hd hf hβ hα0 hα
    h_integrable_5 n hn
  classical
  have hG := hL.1
  obtain ⟨i, hi, P, total_coeff_degree, hP⟩ := h_weight_bound_11 F d f β hd h_integrable_5
  have hf' : bounded_form_condition (g + 10) f := ⟨hf.1.trans (by omega), fun e => (hf.2 e).mono (by omega)⟩
  have hβ' : ht β ≤ ((g + 10 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega : g ≤ g + 10))
  obtain ⟨hPb, S, hS, h_span_eq_germ_submodule⟩ := h_transfer_9 (g + 10) F d f β i P (by omega) hf' hβ' (by omega) hP
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1) := ⟨_, rfl⟩
  have hbound := lift_growth_lower_bound_algebraic_height_bounds_2_3 hL g
  rw [← hE] at hbound
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + G g := ⟨N - G g, by omega⟩
  have hk : 2 * (G g + E + 2) ≤ k := by omega
  obtain ⟨hsum, size_bound_2⟩ := h_root_data g F d f α hF hd hf hα0 hα (k + G g)
  set x := f.iterate_apply α (k + G g) with hx
  have hxk : (2 : ℝ) ^ k ≤ normalized_log_height_resultant_iteration x := by simpa using size_bound_2 (by omega)
  have h_det_norm_lower_bound : ((E * (k + G g + 1) : ℕ) : ℝ) < normalized_log_height_resultant_iteration x :=
    lt_of_lt_of_le (by exact_mod_cast nat_linear_times_two_pow_bound hk) hxk
  have h_nonneg_14 : (G g + g + 1) * (k + G g) + (G (g + 10) + G (G (g + 10)) +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) ≤ E * (k + G g + 1) := by
    rw [mul_add_one E (k + G g)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have nat_poly_ineq : ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) + (G (g + 10) + G (G (g + 10)) +
      (2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1)) ≤ ((E * (k + G g + 1) : ℕ) : ℝ) := by
    exact_mod_cast h_nonneg_14
  have hpos : 0 ≤ ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) := by positivity
  have hx1 : x 1 ≠ 0 := fun h => by
    rw [normalized_log_height_vanishes_when_second_zero h] at h_det_norm_lower_bound
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    nlinarith
  set a := ratio_of_pair x
  have h_factor_nonzero : ht a = normalized_log_height_resultant_iteration x := height_of_ratio_equals_normalized_log_height F x hx1
  have hPa : P.eval a ≠ 0 := fun h => by
    have hle := hRoot F F P (G (g + 10)) (G (g + 10)) a hP.1.ne_zero hPb.1 hPb.2
      (by simpa [Polynomial.aeval_def] using h)
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    linarith
  have hg2 : g ≤ G (g + 10) := (by omega : g ≤ g + 10).trans (hG.lower_tail_sup (g + 10)).le
  have bounded_integral_power_and_root := (h_growth_lower_bound_3 (G (g + 10)) P hg2 hPb hP.2.1 a hPa).1
  have h_deriv_degree_le : (2 : ℝ) ≤ P.natDegree - 3 := by
    have : (5 : ℝ) ≤ P.natDegree := by exact_mod_cast total_coeff_degree
    linarith
  have h_aeval_zero_20 : 2 * normalized_log_height_resultant_iteration x - G (G (g + 10)) ≤ count_roots_mod_n P a := by
    have := mul_le_mul_of_nonneg_right h_deriv_degree_le ((height_elem_nonneg a).trans_eq h_factor_nonzero)
    rw [h_factor_nonzero] at bounded_integral_power_and_root
    linarith
  obtain ⟨T, hT, h_moller_condition⟩ := h_field_ext_2 F (f.iterate_apply α) β (k + G g)
  obtain ⟨v, hva, neg_j_matrix_linear_form, term_intlnh⟩ : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 ∧
      v.valuation F (P.eval a) < 1 ∧ v ∉ S ∪ T := by
    by_contra! hno
    have h1 := (valuation_bound_by_height_one_spectrum (S ∪ T) hno).trans (union_le_x S T)
    have h_mem_norm : ((k + G g : ℕ) : ℝ) * (ht β + 1) ≤ ((k + G g : ℕ) : ℝ) * (g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have : 0 ≤ 2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1 := by positivity
    push_cast at h_det_norm_lower_bound nat_poly_ineq hT h_mem_norm hsum
    linarith
  rw [Finset.mem_union, not_or] at term_intlnh
  have hx' : x = x 1 • ![a, 1] := binary_vector_decomposition hx1
  have hshift : ∀ s, f.iterate_apply α (k + G g + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := fun s => by
    rw [← iterate_apply_scaling, ← hx']
    simp only [hx, iterate_apply]
    rw [Nat.add_comm _ s, Function.iterate_add_apply]
  obtain ⟨third_component_6, h_second_component⟩ := h_span_eq_germ_submodule v term_intlnh.1 a hva neg_j_matrix_linear_form
  refine ⟨v, by rw [hshift, ideal_supported_on_set_smul_invariant (pow_ne_zero _ hx1)]; exact third_component_6, fun m hm kernel_nonzero => ?_⟩
  rcases lt_or_ge m (k + G g) with hmN | hmN
  · exact h_moller_condition v term_intlnh.2 m hmN kernel_nonzero
  · obtain ⟨s, rfl⟩ : ∃ s, m = k + G g + s := ⟨m - (k + G g), by omega⟩
    rw [hshift, ideal_supported_on_set_smul_invariant (pow_ne_zero _ hx1)]
    exact h_second_component s (by omega)

end valuation_height_bounds_4.algebraic_height_bounds
