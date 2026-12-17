import Proofs.height_bound_construction
import Proofs.fast_growing_iterate_bounds
import Proofs.poly_specialize_rename
import Proofs.witt_vector_filtration_norm

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds
  bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

namespace witt_vector_monotonicity

theorem witt_function_monotone {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ}
    (h : k ≤ k') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem witt_poly_trunc_monotone_in_level {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n)) (h : k ≤ k') : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_function_monotone h))

theorem witt_condition_monotone_in_k_witt_vector_monotonicity {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : submodule_approximation_condition_number_field_p_adic_transfer_3 p K n den num e u τ γ a a' κ E k)
    (hk : k ≤ k') :
    submodule_approximation_condition_number_field_p_adic_transfer_3 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_alg_indep_apply, h_extra_9, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_function_monotone hk), h2, fun Q hQ => ?_, H, h_alg_indep_apply, h_extra_9,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_poly_trunc_monotone_in_level _ hk) _) (witt_function_monotone hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_function_monotone hk hB, SetLike.le_def.1
      (mul_le_mul' (witt_poly_trunc_monotone_in_level _ hk) (witt_function_monotone hk)) hB'⟩

theorem height_le_mono {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end witt_vector_monotonicity

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data

end

end

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds
  bounded_height_framework.V.number_field_p_adic_transfer Height
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

namespace ideal_scaling_transfer

def height_bound_formula_height_bounds_evaluation (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem height_le_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem upward_closed_field_jacobian_criterion_main_3 {γ ι ζ φ : Type} {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ} {g g' : ℕ} (h : is_good_parameter g 𝒜)
    (hg : g ≤ g') :
    is_good_parameter g' 𝒜 :=
  ⟨height_le_mono h.1 hg, ⟨h.2.1.1.trans hg, fun k => height_le_mono (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => height_le_mono ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => height_le_mono ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem height_of_power_bound_height_bounds_evaluation (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, finsupp_weight_filtration.height_one_height_function_algebraic_identities, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := finsupp_weight_filtration.ht_mul_le_valuation_height_bounds_5 (x ^ i) x
    push_cast
    linarith

theorem height_of_finite_sum_bound (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, finsupp_weight_filtration.height_zero_height_function_algebraic_identities, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := finsupp_weight_filtration.height_add_le_height_function_algebraic_identities (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem mv_poly_eval_height_bound_height_bounds_evaluation {G : ℕ → ℕ} (hQ : height_growth_bound_algebraic_independence_bounding G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : main_estimates_and_descent g P) (c : γ → F) (t : ι → F) {L : ℝ}
    (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (eval_split_vars_hom c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : bounded_rational_expression g (Sum.elim c t) (eval_split_vars_hom c t P) := by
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
  calc ht (eval_split_vars_hom c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_min_spec

theorem poly_eval_height_bound_height_bounds_evaluation {G : ℕ → ℕ} (hQ : height_growth_bound_algebraic_independence_bounding G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : bounded_univariate_poly_of_mv g P) (c : γ → F) (t : ι → F)
    (ϑ : F) {L : ℝ}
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
  have log_height_bound : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (eval_split_vars_hom c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := finsupp_weight_filtration.ht_mul_le_valuation_height_bounds_5 (eval_split_vars_hom c t (P.coeff i)) (ϑ ^ i)
    have h2 := height_of_power_bound_height_bounds_evaluation ϑ i
    have h3 := mv_poly_eval_height_bound_height_bounds_evaluation hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold diophantine_approximation_height_bounds.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have total_coeff_degree : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), eval_split_vars_hom c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (eval_split_vars_hom c t (P.coeff i) * ϑ ^ i)) :=
        height_of_finite_sum_bound _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum log_height_bound
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right total_coeff_degree hB0

theorem poly_ratio_height_bound {G : ℕ → ℕ} (hQ : height_growth_bound_algebraic_independence_bounding G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : bounded_univariate_poly_of_mv g P)
    (hD : main_estimates_and_descent g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J)
    (h_threshold_pos : ht ϑ ≤ (g + 1) * J) :
    ht (poly_eval_via_split_hom c t ϑ P / eval_split_vars_hom c t D) ≤ height_bound_formula_height_bounds_evaluation G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_min_spec : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := poly_eval_height_bound_height_bounds_evaluation hQ hP c t ϑ hL hc ht' h_threshold_pos
  have h2 := mv_poly_eval_height_bound_height_bounds_evaluation hQ hD c t hc ht'
  have h3 := finsupp_weight_filtration.ht_div_le (poly_eval_via_split_hom c t ϑ P) (eval_split_vars_hom c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) :=
        mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 h_min_spec
    linarith
  have reduction_coordinate_height_dichotomy : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by positivity : (0 : ℝ) ≤ g + 1)
  unfold height_bound_formula_height_bounds_evaluation
  push_cast
  nlinarith

end Height

end ideal_scaling_transfer

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data

end
