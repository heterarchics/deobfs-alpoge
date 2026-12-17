import Proofs.witt_vector_teichmuller_transfer
import Proofs.fast_growing_iterate_bounds
import Proofs.number_field_height_bounds
import Proofs.canonical_height_bounds

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer Height
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

namespace ideal_scaling_transfer

def height_bound_coefficient_height_bounds_evaluation (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem iterate_bound_sum_product {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b ∧ x * y ≤ G^[max i j + 1] b :=
  ⟨hG.c_plus_8_le_C (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _)),
    hG.entropy_subadditive (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))⟩

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem upward_closed_field_jacobian_criterion_main_3 {γ ι ζ φ : Type} {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ} {g g' : ℕ} (h : is_good_parameter g 𝒜) (hg : g ≤ g') :
    is_good_parameter g' 𝒜 :=
  ⟨integrality_degree_monotone_polynomial_homogenization_lift h.1 hg, ⟨h.2.1.1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem height_of_power_bound_height_bounds_evaluation (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, finsupp_weight_filtration.ht_one_valuation_height_bounds_5, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := finsupp_weight_filtration.height_subadditive_multiplication (x ^ i) x
    push_cast
    linarith

theorem height_of_finite_sum_bound (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, finsupp_weight_filtration.height_of_zero_is_zero_height_bound_transcendence, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := finsupp_weight_filtration.height_subadditive_addition (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem height_mv_poly_eval_bound {G : ℕ → ℕ} (hQ : height_bound_from_witness G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : main_estimates_and_descent g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (ring_hom_from_pq c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : bounded_rational_expression g (Sum.elim c t) (ring_hom_from_pq c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_min_spec : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (ring_hom_from_pq c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_min_spec

theorem height_univariate_poly_eval_bound {G : ℕ → ℕ} (hQ : height_bound_from_witness G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : bounded_univariate_poly_of_mv g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (h_threshold_pos : ht ϑ ≤ L) :
    ht (poly_eval_via_split_hom c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_min_spec : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold poly_eval_via_split_hom
  rw [Polynomial.eval₂_eq_sum_range]
  have log_height_bound_2 : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (ring_hom_from_pq c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := finsupp_weight_filtration.height_subadditive_multiplication (ring_hom_from_pq c t (P.coeff i)) (ϑ ^ i)
    have h2 := height_of_power_bound_height_bounds_evaluation ϑ i
    have h3 := height_mv_poly_eval_bound hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold diophantine_approximation_height_bounds.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have total_coeff_degree : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), ring_hom_from_pq c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (ring_hom_from_pq c t (P.coeff i) * ϑ ^ i)) :=
        height_of_finite_sum_bound _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum log_height_bound_2
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right total_coeff_degree hB0

theorem height_polynomial_quotient_bound {G : ℕ → ℕ} (hQ : height_bound_from_witness G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : bounded_univariate_poly_of_mv g P) (hD : main_estimates_and_descent g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (h_threshold_pos : ht ϑ ≤ (g + 1) * J) :
    ht (poly_eval_via_split_hom c t ϑ P / ring_hom_from_pq c t D) ≤ height_bound_coefficient_height_bounds_evaluation G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_min_spec : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := height_univariate_poly_eval_bound hQ hP c t ϑ hL hc ht' h_threshold_pos
  have h2 := height_mv_poly_eval_bound hQ hD c t hc ht'
  have h3 := finsupp_weight_filtration.ht_div_le (poly_eval_via_split_hom c t ϑ P) (ring_hom_from_pq c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 h_min_spec
    linarith
  have reduction_coordinate_height_dichotomy : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by positivity : (0 : ℝ) ≤ g + 1)
  unfold height_bound_coefficient_height_bounds_evaluation
  push_cast
  nlinarith

end Height

end ideal_scaling_transfer

open ideal_scaling_transfer finsupp_weight_filtration in
theorem namespace_parametrized_height_bounds_3 : ideal_scaling_transfer := by
  intro denominator G G' hGG' polynomial_bound_implies_main merge rho_def input h_denom_nonzero quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C0 r hW hn h_coeff_4 h_bound_57 hsize hcover hδ valuation_compat_3 hr
  classical
  have hG := hGG'.1
  have f_is_additive := height_function_axioms_number_field_p_adic_transfer_3
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have h_g_le_n_2 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have h_delta_nonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, h_denom, h_pres, term_bscqoh, hpres⟩ := rho_def γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (upward_closed_field_jacobian_criterion_main_3 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (upward_closed_field_jacobian_criterion_main_3 hcover (by omega)) (integrality_degree_monotone_polynomial_homogenization_lift h_denom (by omega)) (integrality_degree_monotone_polynomial_homogenization_lift h_pres (by omega))
    (fun l => integrality_degree_monotone_polynomial_homogenization_lift (term_bscqoh l) (by omega))
  obtain ⟨index_type_2, h_shifted_threshold⟩ : ∃ index_type_2 : ℕ, index_type_2 = height_bound_coefficient_height_bounds_evaluation G g := ⟨_, rfl⟩
  obtain ⟨almost_commutes_with_matrix, seminorm_bound, mem_adjoin_inverse_eval⟩ := merge ζ φ d (n * k) (index_type_2 + g * g + g) (index_type_2 : ℝ) (by omega)
    (by exact_mod_cast (show index_type_2 ≤ index_type_2 + g * g + g by omega))
  obtain ⟨km, final_assembly_result⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + almost_commutes_with_matrix + (g + 1) ^ 4 := ⟨_, rfl⟩
  have main_theorem_assembly_3 : d ≤ g := by omega
  have h_card_bound_17 : card (σ ⊕ ν) ≤ g := by omega
  have nonneg_eight_m0 : 2 * g * g * g + g * g + 2 * g + 1 ≤ (g + 1) ^ 4 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), Nat.zero_le g]
  have hdc : 2 * d * card (σ ⊕ ν) * g ≤ 2 * g * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl main_theorem_assembly_3) h_card_bound_17) le_rfl
  have h_d_card_le : d * card γ ≤ g * g := Nat.mul_le_mul main_theorem_assembly_3 (by omega)
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have degree_le_x : k + 1 ≤ km := by omega
  have km_pos : 0 < km := by omega
  have transition_bound : (almost_commutes_with_matrix : ℝ) ≤ km := by exact_mod_cast (show almost_commutes_with_matrix ≤ km by omega)
  have h_det_ne_zero_9 : 2 * d * card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast (show 2 * d * card (σ ⊕ ν) * g ≤ km by omega)
  have card_plus_two_le_km : (d : ℝ) * card γ ≤ km := by exact_mod_cast (show d * card γ ≤ km by omega)
  have h_two_g_le_km : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have h_km_pos : (0 : ℝ) < km := by exact_mod_cast km_pos
  have h_inv_km_le : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_km_pos two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right h_two_g_le_km h_delta_nonneg.le, hδ]
  obtain ⟨ceil_ratio_k, h_vec_mul_zero_2⟩ : ∃ ceil_ratio_k : ℕ, ceil_ratio_k = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have h_root_unity_map : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have poly_ineq : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨h_main_result_7, rho_le_bound, h_polynomial_bound⟩ := polynomial_bound_implies_main (Option γ) (independent_pair_structure (σ ⊕ ν) φ) (germ_implicit_function ζ φ) (Option σ) den num
    independent_pair_structure.embed_option_sigma (.inr (.inr 0)) n km d e ceil_ratio_k r hn km_pos
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (integrality_degree_monotone_polynomial_homogenization_lift h_denom (by omega)) (fun l => integrality_degree_monotone_polynomial_homogenization_lift (term_bscqoh l) (by omega))
    (by
      have : (g : ℝ) ≤ ceil_ratio_k := by exact_mod_cast (show g ≤ ceil_ratio_k by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have h_pos_3 : 0 < h_main_result_7 := by
    by_contra h
    have : (G ceil_ratio_k : ℝ) * h_main_result_7 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [rho_le_bound, this]
  obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ : ∃ product_triple_homomorphism : ℝ,
      product_triple_homomorphism = min 1 (min (h_main_result_7 / (2 * d * card γ + 1)) (δ / (2 * (d + 1) * almost_commutes_with_matrix + 1))) := ⟨_, rfl⟩
  have h_pos_4 : 0 < product_triple_homomorphism := by rw [h_delta_bound_4]; positivity
  have h_product_le_one : product_triple_homomorphism ≤ 1 := by rw [h_delta_bound_4]; exact min_le_left _ _
  have hom_bound : product_triple_homomorphism ≤ h_main_result_7 / (2 * d * card γ + 1) := by
    rw [h_delta_bound_4]; exact (min_le_right _ _).trans (min_le_left _ _)
  have triple_hom_le_delta : product_triple_homomorphism ≤ δ / (2 * (d + 1) * almost_commutes_with_matrix + 1) := by
    rw [h_delta_bound_4]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_num_ne_zero : (0 : ℝ) < 2 * d * card γ + 1 := by positivity
  have b_pos_x : (0 : ℝ) < 2 * (d + 1) * almost_commutes_with_matrix + 1 := by positivity
  have h_card_product_bound : 2 * d * card γ * product_triple_homomorphism ≤ h_main_result_7 := by
    have := (le_div_iff₀ h_num_ne_zero).mp hom_bound
    linear_combination this + h_pos_4.le
  have h_delta_le_rho_delta : ((d : ℝ) + 1) * almost_commutes_with_matrix * product_triple_homomorphism ≤ δ / 2 := by
    have := (le_div_iff₀ b_pos_x).mp triple_hom_le_delta
    linear_combination this / 2 + h_pos_4.le / 2
  have rho_lower_bound : 1 ≤ (G' g : ℝ) * product_triple_homomorphism := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * d * card γ + 1) * G ceil_ratio_k + (2 * (d + 1) * almost_commutes_with_matrix + 1) * g + 1 := ⟨_, rfl⟩
    have relative_measure_of_cell_submodule : g ≤ G^[0] g := le_rfl
    have l_sq_le_g : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.g_lower_bound_linear g; show g + 1 ≤ G g; omega
    have zeta_dependence : 1 ≤ G^[1] g := by have := hG.g_lower_bound_linear g; show 1 ≤ G g; omega
    have h_growth_bound_5 : 2 ≤ G^[1] g := by have := hG.g_lower_bound_linear g; show 2 ≤ G g; omega
    have h_iterate_bound_13 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have h_eight_le_iterate : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
    have ld : d ≤ G^[0] g := main_theorem_assembly_3
    have h_card_gamma_bound : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have main_result_88 : d + 1 ≤ G^[1] g := by omega
    have sq := hG.two_pow_q_le_C l1 h_growth_bound_5
    have four_arg_typed_product := hG.two_pow_q_le_C l1 h_iterate_bound_13
    have a1 := (iterate_bound_sum_product hG l_sq_le_g sq).2
    have a2 := (iterate_bound_sum_product hG relative_measure_of_cell_submodule l1).2
    have a3 := (iterate_bound_sum_product hG zeta_dependence a1).1
    have a_le_t_minus_invR_times_J_with_Q := (iterate_bound_sum_product hG a3 a2).1
    have ackermann_bound_by_A := (iterate_bound_sum_product hG l1 a_le_t_minus_invR_times_J_with_Q).2
    have iterate_ack_four_le_ack_six := (le_of_eq h_shifted_threshold).trans (iterate_bound_sum_product hG ackermann_bound_by_A a1).1
    have exponential_size_bound := (iterate_bound_sum_product hG relative_measure_of_cell_submodule relative_measure_of_cell_submodule).2
    have card_le_two_pow_threshold := (iterate_bound_sum_product hG (iterate_bound_sum_product hG iterate_ack_four_le_ack_six exponential_size_bound).1 relative_measure_of_cell_submodule).1
    have nm := seminorm_bound.trans (hG.iterate_bound_apply_g card_le_two_pow_threshold)
    have c2 := hG.iterate_bound_apply_g (iterate_bound_sum_product hG relative_measure_of_cell_submodule exponential_size_bound).1
    have four_element_fin_vector := hG.iterate_bound_apply_g (iterate_bound_sum_product hG c2 relative_measure_of_cell_submodule).1
    have iterate_bound_result := (le_of_eq final_assembly_result).trans (iterate_bound_sum_product hG (iterate_bound_sum_product hG four_element_fin_vector nm).1 four_arg_typed_product).1
    have iterate_bound_result_2 := (le_of_eq h_vec_mul_zero_2).trans (iterate_bound_sum_product hG (iterate_bound_sum_product hG iterate_bound_result c2).1 (iterate_bound_sum_product hG h_eight_le_iterate sq).2).1
    have f1 := hG.iterate_bound_apply_g iterate_bound_result_2
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := (iterate_bound_sum_product hG (iterate_bound_sum_product hG (iterate_bound_sum_product hG h_growth_bound_5 ld).2 h_card_gamma_bound).2 zeta_dependence).1
    have symplectic_action_implies_matrix_en := (iterate_bound_sum_product hG bound_on_bind_one_pow_lie_lattice_entry_bounds f1).2
    have roundtrip_2 := (iterate_bound_sum_product hG (iterate_bound_sum_product hG (iterate_bound_sum_product hG h_growth_bound_5 main_result_88).2 nm).2 zeta_dependence).1
    have t10 := (iterate_bound_sum_product hG (iterate_bound_sum_product hG symplectic_action_implies_matrix_en (iterate_bound_sum_product hG roundtrip_2 relative_measure_of_cell_submodule).2).1 zeta_dependence).1
    have h_ideal_gen_prop : T ≤ G' g := hGG'.le ((le_of_eq hT).trans t10) (by decide)
    have hTR : (T : ℝ) = (2 * d * card γ + 1) * G ceil_ratio_k + (2 * (d + 1) * almost_commutes_with_matrix + 1) * g + 1 := by rw [hT]; push_cast; ring
    have h_nonneg_ratio_2 : (0 : ℝ) ≤ G ceil_ratio_k := Nat.cast_nonneg _
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ almost_commutes_with_matrix := Nat.cast_nonneg _
    have analytic_approx : 1 ≤ (T : ℝ) * product_triple_homomorphism := by
      rw [h_delta_bound_4, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (2 * d * card γ + 1) * G ceil_ratio_k + (2 * (d + 1) * almost_commutes_with_matrix + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ h_num_ne_zero, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left rho_le_bound h_num_ne_zero.le
        have h2 : (0 : ℝ) ≤ ((2 * (d + 1) * almost_commutes_with_matrix + 1) * g + 1) * h_main_result_7 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ b_pos_x, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ b_pos_x.le
        have h2 : (0 : ℝ) ≤ ((2 * d * card γ + 1) * G ceil_ratio_k + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact analytic_approx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_ideal_gen_prop) h_pos_4.le)
  refine ⟨product_triple_homomorphism, rho_lower_bound, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_norm_sq_nonneg h_threshold_pos hD bounded_integral_power_and_root hβ hfin hinf horder
  have ball_weighted_finsupp : discr_log_bound_height_bound_monomial_system F ≤ product_triple_homomorphism * J := hdisc
  have h_discr_bound : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have j_squared_eq_neg_one : 0 < J := by
    by_contra h
    have : product_triple_homomorphism * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_pos_4.le (not_lt.mp h)
    linarith only [this, ball_weighted_finsupp, h_discr_bound]
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one
    linarith only [this, ball_weighted_finsupp, h_discr_bound]
  have h_discr_log_le_j : discr_log_bound_height_bound_monomial_system F ≤ J := ball_weighted_finsupp.trans (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
  have log_house_nonneg_2 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((f_is_additive F).2 x 0).2.2.2.1
  have h_log_house_eq : ∀ m : ℤ, log_house (m : 𝓞 F) = negation_vector m := fun m => ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have gj_nonneg : (0 : ℝ) ≤ g * J := by positivity
  have h_nonneg_prod_2 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right valuation_compat_3 j_squared_eq_neg_one.le
  have h_mul_le_succ : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [j_squared_eq_neg_one]
  have supported_by_k : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by
    have := mul_le_mul_of_nonneg_right h_product_le_one j_squared_eq_neg_one.le
    linarith only [hc i, this, gj_nonneg]
  have h_intro_24 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (h_norm_sq_nonneg l).trans (h_nonneg_prod_2.trans h_mul_le_succ)
  have ht_bound_2 : ht ϑ ≤ (g + 1) * J := h_threshold_pos.trans (h_nonneg_prod_2.trans h_mul_le_succ)
  have hz : ∀ f i, ht (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) ≤ (index_type_2 : ℝ) * J := fun f i => by
    rw [h_shifted_threshold]; exact height_polynomial_quotient_bound quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ supported_by_k h_intro_24 ht_bound_2
  have h_bound_23 : ∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D ≠ 0 ∧
      ht (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) ≤ (index_type_2 : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [h_shifted_threshold]; exact height_polynomial_quotient_bound quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ supported_by_k h_intro_24 ht_bound_2⟩
  obtain ⟨star_direction_dichotomy, point_y_coordinate, denominator_bound_2, denominator_bound, hyc⟩ := denominator F γ c
  obtain ⟨analytic_polynomial_approximation, opaque_satisfies_relation_at_tau, h_denominator_rel, h_denominator_prop, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (product_triple_homomorphism * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, product_triple_homomorphism * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J := Finset.sum_le_sum fun l _ => (h_norm_sq_nonneg l).trans h_nonneg_prod_2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_log_bound_19 : Real.log star_direction_dichotomy ≤ d * (Fintype.card γ * (product_triple_homomorphism * J)) := by
    rw [← hdR]; exact denominator_bound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have mem_hypothesis : ∀ g, log_house (point_y_coordinate g) ≤ 2 * d * (Fintype.card γ * (product_triple_homomorphism * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have log_prime_ideal_bound : Real.log analytic_polynomial_approximation ≤ d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by
    rw [← hdR]; exact h_denominator_prop.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_log_house_bound_17 : ∀ l, log_house (opaque_satisfies_relation_at_tau l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have log_house_eq_log : log_house (star_direction_dichotomy : 𝓞 F) = Real.log star_direction_dichotomy := by
    rw [← log_eq_cast_log star_direction_dichotomy denominator_bound_2, ← h_log_house_eq]; norm_cast
  have log_house_eq : log_house (analytic_polynomial_approximation : 𝓞 F) = Real.log analytic_polynomial_approximation := by
    rw [← log_eq_cast_log analytic_polynomial_approximation h_denominator_rel, ← h_log_house_eq]; norm_cast
  have h_card_bound_28 : 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_det_ne_zero_9 j_squared_eq_neg_one.le
    linarith only [this]
  obtain ⟨nn, ww, indexed_scalar_family, gg, U, M, μ, h_main_6, obtain_second_component_2, norm_sq_bound, hyg, h_10, fiber_product, h_bound_29, obtain_witness_2, omega1_relation, h_last_11, obtain_component_2, hS0, fiber_product_construction, hnorm⟩ :=
    mem_adjoin_inverse_eval F hd J (fun f i => poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D)
      (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b h_discr_log_le_j hz h_bound_23 hfin hinf
  obtain ⟨pair_zero_eq_encode_decode_state, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_nonneg_4 : 0 ≤ h_main_6 := (log_house_nonneg_2 _).trans (norm_sq_bound pair_zero_eq_encode_decode_state true).2.1
  have h_sum_nonneg_5 : 0 ≤ obtain_second_component_2 := (log_house_nonneg_2 _).trans (hyg pair_zero_eq_encode_decode_state).1
  let x : independent_pair_structure (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (analytic_polynomial_approximation : 𝓞 F) opaque_satisfies_relation_at_tau)
    (Sum.elim (fun q => if q.2 = 2 then indexed_scalar_family q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : germ_implicit_function ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let off_diagonal_block : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (star_direction_dichotomy : 𝓞 F) point_y_coordinate
  let τ : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then obtain_second_component_2 / J else if q.2 = 3 then (km : ℝ) else h_main_6 / J)
        (fun j => if j = 0 then (km : ℝ) else log_house M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_main_6 / J)
  have hxd : ∀ f s, x (independent_pair_structure.mk_n_pair f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = indexed_scalar_family f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (point_y_coordinate g) = algebraMap (𝓞 F) F (star_direction_dichotomy : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (opaque_satisfies_relation_at_tau l) = algebraMap (𝓞 F) F (analytic_polynomial_approximation : 𝓞 F) * t l
      rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).1) bounded_integral_power_and_root
  dsimp only at hP
  obtain ⟨h_first_component_4, -, h_p_witness⟩ := hP
  have h_tau_2 := fun j s => bilinear_form_expansion_height_multivariate_poly_evaluation_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (ring_hom_from_pq c t 𝒜.D)
    (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f true)) ^ (n * k)
      / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (indexed_scalar_family f : F) * nn f true ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have det_diophantine : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f false)) ^ (n * k)
      / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have H_product_rule : ∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_first_component_4.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero (Nat.cast_ne_zero.mpr denominator_bound_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero (Nat.cast_ne_zero.mpr h_denominator_rel.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_29)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
    · rw [h_tau_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
  have hden : algebraMap (𝓞 F) F (ring_hom_from_pq c' x den) =
      ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := split_eval_commutes_algebra_map _ _ _
  have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show ring_hom_from_pq c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) := ((norm_sq_bound f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_tau_2, h_tau_2, hS, det_diophantine]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f)) * fiber_product_construction⟩
  have h_seminorm_le : (almost_commutes_with_matrix : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right transition_bound j_squared_eq_neg_one.le
  have h_extra_5 : 2 * ((d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J))) ≤ h_main_result_7 * J := by
    have := mul_le_mul_of_nonneg_right h_card_product_bound j_squared_eq_neg_one.le
    linear_combination this
  have h_nonneg_product_14 : 0 ≤ (d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by positivity
  have existence_special_eigenvector : auxiliary_solution_data den num km h_main_result_7 J c' off_diagonal_block τ (star_direction_dichotomy : ℤ) := by
    refine ⟨ball_weighted_finsupp.trans (mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : product_triple_homomorphism ≤ h_main_result_7 := hom_bound.trans (div_le_self h_pos_3.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show log_house (star_direction_dichotomy : 𝓞 F) ≤ h_main_result_7 * J
        rw [log_house_eq_log]
        linear_combination h_log_bound_19 + h_nonneg_product_14 + h_extra_5
      | some g =>
        show log_house (point_y_coordinate g) ≤ h_main_result_7 * J
        linear_combination mem_hypothesis g + h_extra_5
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show log_house (analytic_polynomial_approximation : 𝓞 F) ≤ km * J
          rw [log_house_eq]
          linear_combination log_prime_ideal_bound + hpost + h_card_bound_28
        | some l =>
          exact ⟨(h_log_house_bound_17 l).trans h_card_bound_28, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show log_house (nn f false) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f false).2.1
          · show h_main_6 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house (nn f true) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f true).2.1
          · show h_main_6 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house (indexed_scalar_family f) ≤ obtain_second_component_2 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · show obtain_second_component_2 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans h_seminorm_le
        · refine ⟨?_, le_rfl⟩
          show log_house (gg f) ≤ km * J
          exact (hyg f).2.trans h_seminorm_le
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show log_house U ≤ km * J
          exact obtain_witness_2.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house M ≤ log_house M / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · show log_house M / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_11.trans (mul_le_mul_of_nonneg_left h_discr_log_le_j (Nat.cast_nonneg almost_commutes_with_matrix))).trans h_seminorm_le
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show log_house μ ≤ km * J
          exact obtain_component_2.trans h_seminorm_le
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show log_house (ww f s i) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound f s).2.2 i).2
          · show h_main_6 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
    · intro h0
      have k_nonneg : ring_hom_from_pq c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, k_nonneg, map_zero])
    · intro l
      show ring_hom_from_pq c' x den * w' l = ring_hom_from_pq c' x (num l)
      apply inj
      rw [map_mul, hden, split_eval_commutes_algebra_map]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr denominator_bound_2.ne', ?_⟩
      rw [log_eq_cast_log star_direction_dichotomy denominator_bound_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right card_plus_two_le_km j_squared_eq_neg_one.le
      linear_combination h_log_bound_19 + h1 + h2
  have log_sum_bound_2 : 0 ≤ log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J) := by
    have := log_house_nonneg_2 M
    positivity
  have h_log_bound_24 : ((d : ℝ) * (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J)) + 1 / km) * J ≤
      negation_vector (Algebra.norm ℤ (off_diagonal_block (.inl (.inr (.inr 0))))) := by
    show _ ≤ negation_vector (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J)) + 1 / km) * J =
        d * log_house M + d * (obtain_second_component_2 + ((n * k : ℕ) : ℝ) * h_main_6) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * log_house M ≤ d * (almost_commutes_with_matrix * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left h_last_11 (Nat.cast_nonneg d)
    have h_seminorm_bound : ((d : ℝ) + 1) * almost_commutes_with_matrix * discr_log_bound_height_bound_monomial_system F ≤ ((d : ℝ) + 1) * almost_commutes_with_matrix * (product_triple_homomorphism * J) :=
      mul_le_mul_of_nonneg_left ball_weighted_finsupp (by positivity)
    have h_c : ((d : ℝ) + 1) * almost_commutes_with_matrix * product_triple_homomorphism * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_delta_le_rho_delta j_squared_eq_neg_one.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_inv_km_le j_squared_eq_neg_one.le
    linear_combination hnorm + horder + h_a + h_seminorm_bound + h_c + h_e
  have weighted_monomial_function : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (star_direction_dichotomy : ℤ) → ∀ s : 𝓞 F →+* WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) independent_pair_structure.embed_option_sigma (.inr (.inr 0)) τ
        (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J)) e km := by
    intro p _ hp h_prime_contains s
    have not_dvd : ¬ p ∣ star_direction_dichotomy := fun h => h_prime_contains (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (star_direction_dichotomy : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (star_direction_dichotomy : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 =
          WittVector.constantCoeff (star_direction_dichotomy : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => not_dvd ((CharP.cast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p star_direction_dichotomy).mp h0)
    have hu : s (star_direction_dichotomy : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_t_mem_invariant := ideal_scaling_preservation hI star_direction_dichotomy point_y_coordinate (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, height_bound_with_discriminant_height_and_lattice_definitions, h_middle, h_extra_41, hQ⟩ := h_bound_57 p (by omega) _ h_t_mem_invariant
    have s_comp_c_eq : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
      show s (point_y_coordinate g) = s (star_direction_dichotomy : 𝓞 F) * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ h_main_6 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ obtain_second_component_2 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_main_6 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ s_comp_c_eq m Q A R h height_bound_with_discriminant_height_and_lattice_definitions h_middle h_extra_41 hQ τ (h_main_6 / J) (obtain_second_component_2 / J) (div_nonneg h_nonneg_4 j_squared_eq_neg_one.le) hτ km hkk'
  have group_convolution_form := h_polynomial_bound F hd J _ c' off_diagonal_block τ (star_direction_dichotomy : ℤ) existence_special_eigenvector log_sum_bound_2 h_log_bound_24 weighted_monomial_function
  exact diophantine_approximation_transfer_height_multivariate_poly_evaluation_bounds f_is_additive _ (analytic_polynomial_approximation : 𝓞 F) (Nat.cast_ne_zero.mpr h_denominator_rel.ne') (fun l => opaque_satisfies_relation_at_tau (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n (.inl l)).1) group_convolution_form

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
