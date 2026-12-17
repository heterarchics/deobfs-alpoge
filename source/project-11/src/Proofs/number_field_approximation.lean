import Proofs.witt_vector_approximation
import Proofs.diophantine_complexity_bound
import Proofs.specialize_map_norm_bounds
import Proofs.integral_basis_approximation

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

private theorem height_bound_polynomial_inequality (d : ℕ) :
    2 * (d : ℝ) * (number_field_height_witt.cubic_degree_bound_number_field_height_witt d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [number_field_height_witt.cubic_degree_bound_number_field_height_witt]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem exists_approximation_simplified_bound (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ log_house y ≤ bounded_height_framework.negation_vector m + 81 * ((d : ℝ) + 1) ^ 4 * discr_log_bound_height_bound_monomial_system F := by
  obtain ⟨y, hy, hle⟩ := exists_approximation_number_field d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ discr_log_bound_height_bound_monomial_system F := zero_le_one.trans (approximation_teichmuller.number_field_p_adic_transfer.unit_lower_bound (F := F))
  gcongr
  exact height_bound_polynomial_inequality d

private theorem power_inequality_1000_81 (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring

private theorem exponential_bound_via_relation {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, h_growth_axioms⟩, is_match_at⟩ := h
  have fiber_product_construction : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := h_growth_axioms x
  have exp_nilpotent_intertiner : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) exp_nilpotent_intertiner
    _ ≤ G b := h_growth_axioms b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le fiber_product_construction 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := is_match_at b

theorem algorithm_requirements_bundle.main_result_proof : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_main.placewise_construction_statement := by
  intro a G G' reduce_polynomial_identity_to_S ζ φ _ _ d A g C hg strong_kernel_prop
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (power_inequality_1000_81 g).trans (exponential_bound_via_relation reduce_polynomial_identity_to_S g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have h_g_le_n_2 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have g_le_poly_bound : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg h_g_le_n_2 2, pow_nonneg h_g_le_n_2 3, pow_nonneg h_g_le_n_2 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans g_le_poly_bound
  refine height_bound_main.main_auxiliary_result approximation_teichmuller.number_field_p_adic_transfer.minkowski_lattice_point_existence_height_function_properties_3
    approximation_teichmuller.number_field_p_adic_transfer.denominator_clearing_existence_height_function_properties_3 d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) +
        1) ^ 4)
    (exists_approximation_simplified_bound d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (strong_kernel_prop.trans g_le_poly_bound) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have main_theorem_assembly_3 : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
