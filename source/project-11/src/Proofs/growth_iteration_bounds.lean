import Proofs.witt_vector_approximation
import Proofs.integral_basis_approximation

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework NumberField Module
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

private theorem iterate_le_under_growth_condition {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem iterate_j_le_under_growth_condition {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (iterate_le_under_growth_condition hG _)

private theorem lower_bound_gprime_quartic {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact iterate_j_le_under_growth_condition hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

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

private theorem height_bound_polynomial_inequality (d : ℕ) :
    2 * (d : ℝ) * (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [number_field_height_witt.cubic_degree_bound_number_field_height_witt]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

theorem algorithm_requirements_bundle.residue_map_and_valuation_subring : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_main.approximation_by_multiples := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := exists_approximation_number_field _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ discr_log_bound_height_bound_monomial_system F := zero_le_one.trans (approximation_teichmuller.number_field_p_adic_transfer.unit_lower_bound (F := F))
  have h1 := height_bound_polynomial_inequality (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast lower_bound_gprime_quartic h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
