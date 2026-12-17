import Proofs.integral_point_height_bound
import Proofs.bivariate_height_bound_2

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system

private theorem height_nonneg_height_bound_main_3 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem field_lower_bound (K : Type) [Field K] [NumberField K] : 1 ≤ height_bound_constant_def K := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h1 : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_nonneg hd
  have h2 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski K := div_nonneg (Real.log_nonneg hD) (by linarith)
  unfold height_bound_constant_def
  nlinarith

private theorem gheight_support_bound {K : Type} [CommRing K] (G : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ deg_lex_monomial_order ∈ G.support, ∀ k, deg_lex_monomial_order k ≤ δ := fun deg_lex_monomial_order hmo k =>
    ((Finsupp.le_degree k deg_lex_monomial_order).trans (MvPolynomial.le_totalDegree hmo)).trans hδ
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun deg_lex_monomial_order => (deg_lex_monomial_order 0, deg_lex_monomial_order 1)) (fun deg_lex_monomial_order hmo => ?_) (fun a _ b _ hab => ?_)
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle deg_lex_monomial_order hmo 0), Nat.lt_succ_of_le (hle deg_lex_monomial_order hmo 1)⟩
        · simp only [Prod.mk.injEq] at hab
          ext k
          fin_cases k
          · exact hab.1
          · exact hab.2
    _ = (δ + 1) ^ 2 := by simp [sq]

private def shift_by_real {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (h : Λ ≤ Λ')
    (M : height_bound_transcendence.auxiliary_polynomial_system_height_bound_transcendence K δ Λ) : height_bound_transcendence.auxiliary_polynomial_system_height_bound_transcendence K δ Λ' :=
  { M with
    sized := by
      have w : ∀ P n, height_bound_transcendence.field_extension_data (K := K) P n Λ → height_bound_transcendence.field_extension_data P n Λ' := fun P n hP =>
        ⟨hP.1, fun i => ⟨(hP.2 i).1, fun j => ((hP.2 i).2 j).trans h⟩⟩
      exact ⟨w _ _ M.sized.1, w _ _ M.sized.2.1, w _ _ M.sized.2.2.1, w _ _ M.sized.2.2.2⟩ }

theorem schanuel_height_bound_main_result : schanuel_height_bound_statement := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, y, hm0, -, hy⟩ := scaled_integral_point_existence_conclusion K _ G.support fun deg_lex_monomial_order => G.coeff deg_lex_monomial_order
  set L := ∑ deg_lex_monomial_order ∈ G.support, diophantine_approximation_height_bounds.ht (G.coeff deg_lex_monomial_order) + 2 * height_bound_constant_def K with hessian_def
  have h_alg_indep_apply : 0 ≤ H := (height_nonneg_height_bound_main_3 _).trans (hH 0)
  have hfE := field_lower_bound K
  have hS : ∑ deg_lex_monomial_order ∈ G.support, diophantine_approximation_height_bounds.ht (G.coeff deg_lex_monomial_order) ≤ (δ + 1) ^ 2 * H := by
    calc ∑ deg_lex_monomial_order ∈ G.support, diophantine_approximation_height_bounds.ht (G.coeff deg_lex_monomial_order) ≤ ∑ idx_sum ∈ G.support, H := Finset.sum_le_sum fun deg_lex_monomial_order _ => hH deg_lex_monomial_order
      _ = G.support.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ + 1) ^ 2 * H := by
        gcongr
        exact_mod_cast gheight_support_bound G hδ
  have hS0 : 0 ≤ ∑ deg_lex_monomial_order ∈ G.support, diophantine_approximation_height_bounds.ht (G.coeff deg_lex_monomial_order) := Finset.sum_nonneg fun deg_lex_monomial_order _ => height_nonneg_height_bound_main_3 _
  have hL : 0 ≤ L := by rw [hessian_def]; linarith
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ deg_lex_monomial_order ∈ G.support, MvPolynomial.monomial deg_lex_monomial_order (y deg_lex_monomial_order)
  have hcoeff : ∀ deg_lex_monomial_order, G₀.coeff deg_lex_monomial_order = if deg_lex_monomial_order ∈ G.support then y deg_lex_monomial_order else 0 := fun deg_lex_monomial_order => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have is_unit_preserved_under_ring_map : G₀.map (algebraMap (𝓞 K) K) = (m : K) • G := by
    ext deg_lex_monomial_order
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs with hmo
    · exact (hy deg_lex_monomial_order hmo).1
    · rw [MvPolynomial.notMem_support_iff.mp hmo, map_zero, mul_zero]
  have h_log_house_bound : ∀ deg_lex_monomial_order, Real.log (max 1 (house ((G₀.coeff deg_lex_monomial_order : 𝓞 K) : K))) ≤ L := fun deg_lex_monomial_order => by
    rw [hcoeff]
    split_ifs with hmo
    · exact (hy deg_lex_monomial_order hmo).2
    · simpa [NumberField.house] using hL
  have hm : (m : K) ≠ 0 := by exact_mod_cast hm0
  obtain ⟨M, Ω, _, _, C, y', g, hgen, h_second_component_3, hg, gen_bound, h_cone_admissibility⟩ :=
    height_bound_transcendence.main_bivariate_height_bound δ K i G H hδ hG hH G₀ m hm is_unit_preserved_under_ring_map L hL h_log_house_bound
  have hsize : 5 * ((δ + 2 : ℕ) : ℝ) ^ 9 * (L + 1) ≤ ((δ + 2 : ℕ) : ℝ) ^ 16 * (H + height_bound_constant_def K) := by
    have h_delta_nonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hq : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := by nlinarith
    have hX : 0 ≤ H + height_bound_constant_def K := by linarith
    have complexification_tensor_lift : L + 1 ≤ 3 * ((δ : ℝ) + 1) ^ 2 * (H + height_bound_constant_def K) := by
      have h1 : ((δ : ℝ) + 1) ^ 2 * H ≤ 3 * ((δ : ℝ) + 1) ^ 2 * H := by nlinarith
      have h2 : 3 * height_bound_constant_def K ≤ 3 * ((δ : ℝ) + 1) ^ 2 * height_bound_constant_def K := by nlinarith
      rw [hessian_def]
      linarith
    have h2 : (2 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have pow_k_eq_16 : (16 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ ((δ : ℝ) + 2) ^ 4 := by gcongr
    have h1 : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have hc : 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 7 := by
      have hs : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
      have hp : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
      calc 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 4 * ((δ : ℝ) + 2) ^ 2 := by
            gcongr
            linarith
        _ = ((δ : ℝ) + 2) ^ 6 := by ring
        _ ≤ ((δ : ℝ) + 2) ^ 7 := hp
    have hp : (0 : ℝ) ≤ ((δ : ℝ) + 2) ^ 9 := by positivity
    push_cast
    calc 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * ((δ : ℝ) + 1) ^ 2 * (H + height_bound_constant_def K)) := by
          gcongr
      _ = ((δ : ℝ) + 2) ^ 9 * (15 * ((δ : ℝ) + 1) ^ 2) * (H + height_bound_constant_def K) := by ring
      _ ≤ ((δ : ℝ) + 2) ^ 9 * ((δ : ℝ) + 2) ^ 7 * (H + height_bound_constant_def K) := by gcongr
      _ = ((δ : ℝ) + 2) ^ 16 * (H + height_bound_constant_def K) := by ring
  push_cast at hsize
  have h_ratio_well_def : (shift_by_real hsize M).good_hypothesis i C y' := hgen
  exact ⟨shift_by_real hsize M, Ω, ‹_›, ‹_›, C, y', g, h_ratio_well_def, h_second_component_3, hg, gen_bound, h_cone_admissibility⟩

end bounded_height_framework.algebraic_number_theory_minkowski
