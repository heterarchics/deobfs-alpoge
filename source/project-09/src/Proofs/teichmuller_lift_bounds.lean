import Proofs.witt_vector_teichmuller_transfer
import Proofs.polynomial_height_bounds
import Proofs.canonical_height_bounds

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open NumberField Module bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.height_bounds_and_polynomial_evaluation
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

private theorem iterate_growth_lower_bound_field_extension_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[j] x ≤ (G^[j] x + 2) ^ (G^[j] x + 2) :=
      (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    exact ih.trans (h1.trans (hG.2 _))

private theorem lifted_function_lower_bound {G G' : ℕ → ℕ} (h : Lift G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : (n + 2) ^ 2 ≤ G n :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 n)
  have h2 : 3 * (n + 1) ≤ G n + 2 := by nlinarith
  have h3 : (G n + 2) ^ 4 ≤ G (G n) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans (hG.2 (G n))
  have h4 : G (G n) ≤ G^[99] n := by
    rw [show 99 = 97 + 2 from rfl, Function.iterate_add_apply]
    exact iterate_growth_lower_bound_field_extension_transfer hG 97 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ (G n + 2) ^ 4 := Nat.pow_le_pow_left h2 4
    _ ≤ G' n := h3.trans (h4.trans (h.2 n))

private theorem approximation_in_number_field_ring (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      log_house y ≤ negation_vector m + (2 * (d : ℝ) * (cubic_degree_bound_bounded_height_framework d : ℝ) + d) * discr_log_bound_height_bound_monomial_system F := by
  have f_is_additive := height_function_axioms_number_field_p_adic_transfer_3
  obtain ⟨θ, f, Δ, co, hT⟩ := integral_basis_existence_height_bounds_and_polynomial_evaluation F d hd
  have hD : 1 ≤ discr_log_bound_height_bound_monomial_system F := unit_lower_bound f_is_additive
  have hK : log_house θ ≤ (cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F := hT.hθ
  have hΔ : negation_vector Δ ≤ (cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F := hT.negation_vector_bound_3
  have h_delta_m_ne_zero : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_ne_zero_right : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := height_mul_lower_bound_height_bounds_and_polynomial_evaluation f_is_additive y h_ne_zero_right
  rw [hd, height_int_eq_abs f_is_additive] at h1
  have log_height_bound : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      log_house ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ negation_vector Δ + negation_vector m + d * log_house θ := by
    intro a _
    have r1 := height_zsmul_le_add f_is_additive (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : negation_vector (co x a % (Δ * m)) ≤ negation_vector (Δ * m) := by
      apply log_bound_monotone
      have hn := Int.emod_nonneg (co x a) h_delta_m_ne_zero
      have hl := Int.emod_lt (co x a) h_delta_m_ne_zero
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have real_inequality_convexity := p_adic_mul_le_add Δ m
    have zmod4_eval_ring_hom := height_pow_le_mul_height_bounds_and_polynomial_evaluation f_is_additive θ a
    have etale_lifting_2 : (a : ℝ) * log_house θ ≤ d * log_house θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ)
    linarith
  have hB : 0 ≤ negation_vector Δ + negation_vector m + d * log_house θ := by
    have := valuation_nonneg_witt_vector_weight_filtration Δ; have := valuation_nonneg_witt_vector_weight_filtration m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ)
    linarith
  have h2 := height_sum_bound_p_adic_valuation_height_identities_2 f_is_additive Finset.univ _ hB log_height_bound
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have moller_column_decomposition : ((d : ℝ) - 1) * negation_vector Δ ≤ d * negation_vector Δ := by nlinarith [valuation_nonneg_witt_vector_weight_filtration Δ]
  have h_log_le_linear : (d : ℝ) * negation_vector Δ ≤ d * ((cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_log_bound_12 : (d : ℝ) * log_house θ ≤ d * ((cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_finrank_pos : (d : ℝ) ≤ d * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem quartic_bound_on_degree_expression_number_field_approximation_and_witt_vectors (d : ℕ) :
    2 * (d : ℝ) * (cubic_degree_bound_bounded_height_framework d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [cubic_degree_bound_bounded_height_framework]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem lift_preserves_property_teichmuller_lift_construction {G G' : ℕ → ℕ} (h : Lift G G') : approximate_divisibility G' := by
  intro F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := approximation_in_number_field_ring _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ discr_log_bound_height_bound_monomial_system F := zero_le_one.trans (unit_lower_bound height_function_axioms_number_field_p_adic_transfer_3)
  have h1 := quartic_bound_on_degree_expression_number_field_approximation_and_witt_vectors (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast lifted_function_lower_bound h (finrank ℚ F)
  gcongr
  exact h1.trans h2

private theorem degree_k_bound_inequality (d k : ℕ) :
    ((d : ℝ) + 1) * (cubic_degree_bound_bounded_height_framework d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d * (cubic_degree_bound_bounded_height_framework d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (cubic_degree_bound_bounded_height_framework d : ℝ) + d) 0 + 3 ≤ 81 * (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [cubic_degree_bound_bounded_height_framework]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem auxiliary_height_bound_with_matrix_det (indep : height_bound_implications.Core.basis_existence_property_core_diophantine_approximation) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, log_house (y i) ≤ Y) → L + Y + C * discr_log_bound_height_bound_monomial_system F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * discr_log_bound_height_bound_monomial_system F ∧
          log_house (t b) ≤ 2 * Real.log w ∧ log_house (v b i) ≤ 2 * Real.log w := by
  classical
  have f_is_additive := height_function_axioms_number_field_p_adic_transfer_3
  set analytic_stratification_jets : ℝ := 2 * (d : ℝ) * (cubic_degree_bound_bounded_height_framework d : ℝ) + d with h_main_val
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (cubic_degree_bound_bounded_height_framework d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with spectrum_map_comp
  set h_max_def_2 : ℝ := max analytic_stratification_jets 0 with h_max_def
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_max_def_2 + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [spectrum_map_comp, hMk]
    exact degree_k_bound_inequality d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_max_def_2 + 3 with hC
  set D : ℝ := discr_log_bound_height_bound_monomial_system F with hd_def
  have hD : 1 ≤ D := unit_lower_bound f_is_additive
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_max_nonneg : 0 ≤ h_max_def_2 := le_max_right _ _
  have h_derivations_le_max : analytic_stratification_jets ≤ h_max_def_2 := le_max_left _ _
  have h_coeff_bound_7 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [spectrum_map_comp]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D - 1 by linarith)]
  have h_c1d_nonneg : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D by linarith)
    linarith
  have h_expand_product : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + h_max_def_2 * D + 3 * D := by
    rw [hC]; ring
  have h_det_eq_d : (M : ℝ) ≤ M * D := le_mul_of_one_le_right omega1_relation hD
  have h_finrank_pos : (d : ℝ) ≤ d * D := le_mul_of_one_le_right moller_character_formula hD
  have d_k_d_nonneg : 0 ≤ d * K * D := mul_nonneg (mul_nonneg moller_character_formula hK0) (by linarith)
  have h_main_bound_2 : analytic_stratification_jets * D ≤ h_max_def_2 * D := mul_le_mul_of_nonneg_right h_derivations_le_max (by linarith)
  have prod_nonneg_2 : 0 ≤ h_max_def_2 * D := mul_nonneg h_max_nonneg (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have log_height_nonneg_2 : 0 ≤ Y := (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_partial_choice : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have exp_log_w : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_log_height_4 : log_house (w : 𝓞 F) = Real.log w := by
    have := height_int_eq_abs f_is_additive (F := F) (w : ℤ)
    rwa [Int.cast_natCast, log_bound_eq_log_nat hw1] at this
  have h_log_nonneg_8 : 0 ≤ Real.log w := Real.log_nonneg h_partial_choice
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with b_def
  rcases Nat.eq_zero_or_pos B with hB0 | b_pos_x
  ·
    have h_local_bound_3 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag :
          (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases main_hypothesis_chain_two_unconditional : b = i
        · simp [main_hypothesis_chain_two_unconditional]
        · simp [main_hypothesis_chain_two_unconditional]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases main_hypothesis_chain_two_unconditional : b = i
        · rw [ite_eq_left main_hypothesis_chain_two_unconditional, zero_mul, zero_add, mul_one, h_log_height_4]
          linarith
        · rw [ite_eq_right main_hypothesis_chain_two_unconditional, zero_mul, zero_add, mul_zero, height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
          linarith
      · rw [height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
        linarith
      · by_cases main_hypothesis_chain_two_unconditional : b = i
        · rw [ite_eq_left main_hypothesis_chain_two_unconditional, height_one_height_bounds_and_polynomial_evaluation f_is_additive]
          linarith
        · rw [ite_eq_right main_hypothesis_chain_two_unconditional, height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
          linarith
  have hB1 : 1 ≤ B := b_pos_x
  have h_b_le_c_n : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have b_le_g_sub_u : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_exp_bound : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have log_b_nonneg : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr b_le_g_sub_u
  obtain ⟨θ, f, Δ, co, hT⟩ := integral_basis_existence_height_bounds_and_polynomial_evaluation F d hd
  have hθ : log_house θ ≤ K * D := hT.hθ
  have h_siegel_exists := height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ
  have hind := house_and_aeval_bounds.oeF_linear_indep_lifts d θ hT.indep
  have h_j_bound_5 : Real.log B + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 b_le_g_sub_u (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := exp_log_w
  have core_estimate := core_main_estimate f_is_additive hT y w B hB1 hY hsize h_j_bound_5 hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (affine_subgroup y w).comap (polynomial_eval_map (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, affine_subgroup_mem_iff]
    refine ⟨0, polynomial_eval_map θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, polynomial_eval_map_apply, polynomial_eval_map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_det_bound_3, det_bound_divisibility, h_bounded_dep_3⟩ :=
    indep (μ × Fin d) ((affine_subgroup y w).comap (polynomial_eval_map (d := d) θ)) w B
    (by omega) (by omega) hU core_estimate
  rw [← hM] at h_bounded_dep_3
  obtain ⟨e, he⟩ := exists_nonsingular_eval_matrix hind hd v det_bound_divisibility
  have exists_mv_poly : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = polynomial_eval_map θ (v (e k)) i := by
    intro k
    have := h_det_bound_3 (e k)
    rwa [AddSubgroup.mem_comap, affine_subgroup_mem_iff] at this
  choose P U hP using exists_mv_poly
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ log_house t ≤ negation_vector (w : ℤ) + analytic_stratification_jets * D :=
    fun k => approximation_in_number_field_ring d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_res_snd residual_property using hres
  choose Q hQ using h_res_snd
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = polynomial_eval_map θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_theta_transformations : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_bounded_dep_3 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have eval_rename_sum_inr_eq_aeval_map : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have numeric_bound : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have h_mul_le_9 := mul_le_mul_of_nonneg_right numeric_bound hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have reduction_coordinate_height_dichotomy : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right omega1_relation h5
      have z_sub_x_ne_zero : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map z_sub_x_ne_zero
      have bounded_rational_projection_from_linear_map : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have bounded_height_and_index_main_implication : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [bounded_height_and_index_main_implication]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [exp_log_w]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have h_log_house_bound_10 : ∀ k i, log_house (polynomial_eval_map θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_e_eq_zero : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := height_polynomial_eval_bound_height_bounds_and_polynomial_evaluation f_is_additive θ (v (e k)) i h_e_eq_zero (fun a => h_theta_transformations k (i, a))
    have h2 : (d : ℝ) * log_house θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ moller_character_formula
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_matrix_def_2 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => polynomial_eval_map θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_matrix_def_2]
    exact he
  · intro k i
    have analytic_approx : log_house (T k) ≤ Real.log w + analytic_stratification_jets * D := by
      have := residual_property k
      rwa [log_bound_eq_log_nat hw1] at this
    have h_t_eq_s : log_house (T k * y i) ≤ Real.log w + analytic_stratification_jets * D + Y := by
      linarith [height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_log_house_bound_10 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := height_mul_nat_ge f_is_additive hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = polynomial_eval_map θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := height_add_le_max_add_one_height_bounds_and_polynomial_evaluation f_is_additive (polynomial_eval_map θ (v (e k)) i) (-(T k * y i))
      rw [height_neg_eq_height_bounds_and_polynomial_evaluation f_is_additive] at h1
      have h2 := h_log_house_bound_10 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (log_house (polynomial_eval_map θ (v (e k)) i)) (log_house (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) := max_le_max h2 h_t_eq_s
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

theorem conditional_lift_preserves_properties : conditional_lift_preserves_properties_d_e := fun indep _ _ h =>
  ⟨lift_preserves_property_teichmuller_lift_construction h, fun d μ _ _ => by
    obtain ⟨C, hC, hP⟩ := auxiliary_height_bound_with_matrix_det indep d μ
    exact ⟨C, hC.trans (by exact_mod_cast lifted_function_lower_bound h _), hP⟩⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
