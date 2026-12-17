import Proofs.witt_vector_approximation
import Proofs.polynomial_eval_height_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework NumberField Module
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)
private theorem exists_approximation_number_field (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      log_house y ≤ bounded_height_framework.negation_vector m + (2 * (d : ℝ) * (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) + d) * discr_log_bound_height_bound_monomial_system
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := approximation_teichmuller.number_field_p_adic_transfer.existence_of_integral_basis_data F d hd
  have hD : 1 ≤ discr_log_bound_height_bound_monomial_system F := approximation_teichmuller.number_field_p_adic_transfer.unit_lower_bound
  have hK : log_house θ ≤ (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) * discr_log_bound_height_bound_monomial_system F := hT.log_house_bound_house_infinite_place_bounds
  have hΔ : bounded_height_framework.negation_vector Δ ≤ (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) * discr_log_bound_height_bound_monomial_system F := hT.negation_bound_2
  have h_delta_m_ne_zero : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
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
    rw [e1, ← hT.product_expansion_via_structure_constants x, e2, hy]
    ring
  have h_ne_zero_right : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := weil_height_bounds_2.valuation_quotient_bound_weil_height_bounds y _ h_ne_zero_right
  rw [hd, weil_height_bounds_2.height_int_coe] at h1
  have log_height_bound : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      log_house ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ bounded_height_framework.negation_vector Δ + bounded_height_framework.negation_vector m + d * log_house θ := by
    intro a _
    have r1 := approximation_teichmuller.number_field_p_adic_transfer.max_abs_log_smul_le_add (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : bounded_height_framework.negation_vector (co x a % (Δ * m)) ≤ bounded_height_framework.negation_vector (Δ * m) := by
      apply approximation_teichmuller.number_field_p_adic_transfer.log_abs_monotone
      have hn := Int.emod_nonneg (co x a) h_delta_m_ne_zero
      have hl := Int.emod_lt (co x a) h_delta_m_ne_zero
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have real_inequality_convexity := approximation_teichmuller.number_field_p_adic_transfer.abs_log_mul_le_add Δ m
    have zmod4_eval_ring_hom := weil_height_bounds_2.log_house_pow_le θ a
    have etale_lifting_2 : (a : ℝ) * log_house θ ≤ d * log_house θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (approximation_teichmuller.number_field_p_adic_transfer.log_house_nonneg θ)
    linarith
  have hB : 0 ≤ bounded_height_framework.negation_vector Δ + bounded_height_framework.negation_vector m + d * log_house θ := by
    have := approximation_teichmuller.number_field_p_adic_transfer.floor_nonneg_2 Δ; have := approximation_teichmuller.number_field_p_adic_transfer.floor_nonneg_2 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (approximation_teichmuller.number_field_p_adic_transfer.log_house_nonneg θ)
    linarith
  have h2 := approximation_teichmuller.number_field_p_adic_transfer.max_abs_log_sum_le Finset.univ _ hB log_height_bound
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have moller_column_decomposition : ((d : ℝ) - 1) * bounded_height_framework.negation_vector Δ ≤ d * bounded_height_framework.negation_vector Δ := by nlinarith [approximation_teichmuller.number_field_p_adic_transfer.floor_nonneg_2 Δ]
  have h_log_le_linear : (d : ℝ) * bounded_height_framework.negation_vector Δ ≤ d * ((number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) * discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_log_bound_17 : (d : ℝ) * log_house θ ≤ d * ((number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) * discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_finrank_pos : (d : ℝ) ≤ d * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem polynomial_inequality_bound_witt_vector_approximation_2 (d k : ℕ) :
    ((d : ℝ) + 1) * (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d *
        (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) + d) 0 + 3 ≤ 81 *
          (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [number_field_height_witt.cubic_degree_bound_number_field_height_witt]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem number_field_approximation_existence_witt_vector_approximation_2 (indep : basis_existence_property_core_diophantine_approximation) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, log_house (y i) ≤ Y) → L + Y + C * discr_log_bound_height_bound_monomial_system F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * discr_log_bound_height_bound_monomial_system F ∧
          log_house (t b) ≤ 2 * Real.log w ∧ log_house (v b i) ≤ 2 * Real.log w := by
  classical
  set analytic_stratification_jets : ℝ := 2 * (d : ℝ) * (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) + d with h_main_val
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with spectrum_map_comp
  set h_max_def_2 : ℝ := max analytic_stratification_jets 0 with h_max_def
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_max_def_2 + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [spectrum_map_comp, hMk]
    exact polynomial_inequality_bound_witt_vector_approximation_2 d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_max_def_2 + 3 with hC
  set D : ℝ := discr_log_bound_height_bound_monomial_system F with hd_def
  have hD : 1 ≤ D := approximation_teichmuller.number_field_p_adic_transfer.unit_lower_bound
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_max_nonneg : 0 ≤ h_max_def_2 := le_max_right _ _
  have h_derivations_le_max : analytic_stratification_jets ≤ h_max_def_2 := le_max_left _ _
  have h_coeff_bound_13 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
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
  have h_main_bound_3 : analytic_stratification_jets * D ≤ h_max_def_2 * D := mul_le_mul_of_nonneg_right h_derivations_le_max (by linarith)
  have prod_nonneg_2 : 0 ≤ h_max_def_2 * D := mul_nonneg h_max_nonneg (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have log_height_nonneg_2 : 0 ≤ Y := (approximation_teichmuller.number_field_p_adic_transfer.log_house_nonneg (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_partial_choice : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have exp_log_w : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_log_height_2 : log_house (w : 𝓞 F) = Real.log w := by
    have := weil_height_bounds_2.height_int_coe (F := F) (w : ℤ)
    rwa [Int.cast_natCast, approximation_teichmuller.number_field_p_adic_transfer.log_abs_nat_eq_log hw1] at this
  have h_log_nonneg_14 : 0 ≤ Real.log w := Real.log_nonneg h_partial_choice
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with b_def
  rcases Nat.eq_zero_or_pos B with hB0 | b_pos_x
  ·
    have h_local_bound : L < C1 * D := by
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
        · rw [ite_eq_left main_hypothesis_chain_two_unconditional, zero_mul, zero_add, mul_one, h_log_height_2]
          linarith
        · rw [ite_eq_right main_hypothesis_chain_two_unconditional, zero_mul, zero_add, mul_zero, approximation_teichmuller.number_field_p_adic_transfer.log_house_zero]
          linarith
      · rw [approximation_teichmuller.number_field_p_adic_transfer.log_house_zero]
        linarith
      · by_cases main_hypothesis_chain_two_unconditional : b = i
        · rw [ite_eq_left main_hypothesis_chain_two_unconditional, weil_height_bounds_2.height_one_eq_zero_weil_height_bounds]
          linarith
        · rw [ite_eq_right main_hypothesis_chain_two_unconditional, approximation_teichmuller.number_field_p_adic_transfer.log_house_zero]
          linarith
  have hB1 : 1 ≤ B := b_pos_x
  have h_b_le_c_n : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have b_le_g_sub_u : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_exp_bound : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have log_b_nonneg : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr b_le_g_sub_u
  obtain ⟨θ, f, Δ, co, hT⟩ := approximation_teichmuller.number_field_p_adic_transfer.existence_of_integral_basis_data F d hd
  have hθ : log_house θ ≤ K * D := hT.log_house_bound_house_infinite_place_bounds
  have h_siegel_exists := approximation_teichmuller.number_field_p_adic_transfer.log_house_nonneg θ
  have hind := power_basis_discriminant.int_to_rat_linear_independence d θ hT.linearIndependent
  have h_j_bound_2 : Real.log B + (d + 1) * number_field_height_witt.cubic_degree_bound_number_field_height_witt d * discr_log_bound_height_bound_monomial_system F + 2 * d ≤
      L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
          number_field_height_witt.cubic_degree_bound_number_field_height_witt d * discr_log_bound_height_bound_monomial_system F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 b_le_g_sub_u (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
        number_field_height_witt.cubic_degree_bound_number_field_height_witt d * discr_log_bound_height_bound_monomial_system F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := exp_log_w
  have core_estimate := approximation_teichmuller.number_field_p_adic_transfer.weight_filter_nondegeneracy hT y w B hB1 hY hsize h_j_bound_2 hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (approximation_teichmuller.number_field_p_adic_transfer.affine_subgroup y w).comap (approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map (d := d)
          θ) := by
    intro m
    rw [AddSubgroup.mem_comap, approximation_teichmuller.number_field_p_adic_transfer.module_membership_characterization]
    refine ⟨0, approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map_apply, approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map_apply,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_det_bound_3, det_bound_divisibility, h_bounded_dep⟩ :=
    indep (μ × Fin d) ((approximation_teichmuller.number_field_p_adic_transfer.affine_subgroup y w).comap (approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map (d := d)
        θ)) w B
    (by omega) (by omega) hU core_estimate
  rw [← hM] at h_bounded_dep
  obtain ⟨e, he⟩ := approximation_teichmuller.number_field_p_adic_transfer.det_nonvanishing_reindexing hind hd v det_bound_divisibility
  have exists_mv_poly : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map θ (v (e k)) i := by
    intro k
    have := h_det_bound_3 (e k)
    rwa [AddSubgroup.mem_comap, approximation_teichmuller.number_field_p_adic_transfer.module_membership_characterization] at this
  choose P U hP using exists_mv_poly
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ log_house t ≤ bounded_height_framework.negation_vector (w : ℤ) + analytic_stratification_jets * D :=
    fun k => exists_approximation_number_field d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_res_snd residual_property using hres
  choose Q hQ using h_res_snd
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_theta_transformations : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_bounded_dep (e k) p).trans ?_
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
        have h_mul_le_8 := mul_le_mul_of_nonneg_right numeric_bound hu.le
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
  have h_log_house_bound_15 : ∀ k i, log_house (approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) *
      D := by
    intro k i
    have h_e_eq_zero : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := approximation_teichmuller.number_field_p_adic_transfer.height_bound_coefficient_height_function_properties θ (v (e k)) i h_e_eq_zero (fun a => h_theta_transformations k (i, a))
    have h2 : (d : ℝ) * log_house θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ moller_character_formula
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_matrix_def : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_matrix_def]
    exact he
  · intro k i
    have analytic_approx : log_house (T k) ≤ Real.log w + analytic_stratification_jets * D := by
      have := residual_property k
      rwa [approximation_teichmuller.number_field_p_adic_transfer.log_abs_nat_eq_log hw1] at this
    have h_t_eq_s : log_house (T k * y i) ≤ Real.log w + analytic_stratification_jets * D + Y := by
      linarith [weil_height_bounds_2.log_house_mul_le (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_log_house_bound_15 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := approximation_teichmuller.number_field_p_adic_transfer.max_abs_log_mul_nat_le hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map θ (v (e k)) i + -(T k *
          y i) := by
        rw [← hentry]
        ring
      have h1 := weil_height_bounds_2.valuation_add_ultrametric (approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map θ (v (e k)) i) (-(T k * y i))
      rw [weil_height_bounds_2.valuation_neg_symmetric_weil_height_bounds] at h1
      have h2 := h_log_house_bound_15 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (log_house (approximation_teichmuller.number_field_p_adic_transfer.polynomial_eval_map θ (v (e k)) i)) (log_house (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) := max_le_max h2 h_t_eq_s
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

private theorem le_iterate_G_mono_right {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hG _)

private theorem lower_bound_gprime_quartic {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have h_growth_axioms : ∀ b, (b + 2) ^ 4 * 2 ^ 96 ≤ G b := by
    intro b
    have h1 : (b + 2) ^ 100 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b := by
      unfold tower_growth_function_number_field_approximation_and_witt_vectors
      calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            (by simpa using Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
    have h2 : (b + 2) ^ 4 * 2 ^ 96 ≤ (b + 2) ^ 100 := by
      rw [show 100 = 4 + 96 from rfl, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact h2.trans (h1.trans (h.1.2 b))
  have fiber_product_construction : ∀ x, x ≤ G x := by
    intro x
    have h1 : x ≤ (x + 2) ^ 4 * 2 ^ 96 :=
      (Nat.le_add_right x 2).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _
        (by positivity)))
    exact h1.trans (h_growth_axioms x)
  have h3 : G n ≤ G^[9] n := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_add_apply]
    exact le_iterate_G_mono_right fiber_product_construction 8 _
  have h4 : 81 * (n + 1) ^ 4 ≤ (n + 2) ^ 4 * 2 ^ 96 := by
    have : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    calc 81 * (n + 1) ^ 4 ≤ 2 ^ 96 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num) this
      _ = (n + 2) ^ 4 * 2 ^ 96 := by ring
  exact h4.trans ((h_growth_axioms n).trans (h3.trans (h.2 n)))

theorem algorithm_requirements_bundle.induction_scheme_matrix_nonsingularity : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_main.matrix_nonsingularity_statement := by
  intro a G G' h d μ _ _
  obtain ⟨C, hC, hP⟩ :=
    number_field_approximation_existence_witt_vector_approximation_2 (approximation_implies_basis_trivial_identity lattice_approximation_property_proof) d μ
  exact ⟨C, hC.trans (by exact_mod_cast lower_bound_gprime_quartic h _), hP⟩

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
