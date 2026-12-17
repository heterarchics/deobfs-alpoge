import Proofs.shifted_kernel_sum
import Proofs.twisted_exponential_orthogonality
import Proofs.lagrange_basis_bounds
import Proofs.quadratic_form_theta_norm
import Proofs.harmonic_transfer_structure
import Proofs.norm_reduction_quadratic_forms
import Proofs.theta_series_transformations
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial Complex
open scoped Nat

def growth_bound_expression_admissible_structure_main_existence (g n : ℕ) : ℕ :=
  4 * (shifted_kernel_sum_bounds.complexity_bound_gd g ((g + g) * n) + shifted_kernel_sum_bounds.bound_d_n_M (g + g) n + n + 1)

open bounded_height_framework.V.algebraic_independence_bounding in
theorem iterated_function_bound_admissible_structure_main_existence {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (g n : ℕ) : growth_bound_expression_admissible_structure_main_existence g n ≤ G^[50] (g + n) := by
  set b := g + n
  have hg : ∀ i, g ≤ G^[i] b := fun i => (Nat.le_add_right g n).trans (h.le_iterate_self i b)
  have hn : ∀ i, n ≤ G^[i] b := fun i => (Nat.le_add_left n g).trans (h.le_iterate_self i b)
  have hc : ∀ i c, c ≤ 1000 → c ≤ G^[i + 2] b := fun i c hc =>
    hc.trans ((h.thousand_le_double_iterate b).trans (h.lift_iterate_monotone (by omega) le_rfl))
  have h1 : g + g ≤ G^[3] b := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hg 2) (hg 2)
  have h2 : (g + g) * n ≤ G^[4] b := h.dual_scalar_mul_le (h.up h1 le_rfl) (hn 3)
  have h3 : g + (g + g) * n ≤ G^[5] b := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hg 4) h2
  have h4 : g + (g + g) * n + 4 ≤ G^[6] b := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h3 (hc 3 4 (by norm_num))
  have h5 : 4 * (g + (g + g) * n + 4) ≤ G^[7] b := h.dual_scalar_mul_le (hc 4 4 (by norm_num)) h4
  have reduction_coordinate_height_dichotomy : 2 ^ (4 * (g + (g + g) * n + 4)) ≤ G^[8] b := h.two_pow_le_next_iterate h5
  have h7 : (g + 1)! ≤ G^[4] b := h.factorial_le_iterate_succ_iterate_growth_coefficient (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hg 2) (hc 0 1 (by norm_num)))
  have z_sub_x_ne_zero : shifted_kernel_sum_bounds.complexity_bound_gd g ((g + g) * n) ≤ G^[9] b := by
    unfold shifted_kernel_sum_bounds.complexity_bound_gd
    exact h.dual_scalar_mul_le reduction_coordinate_height_dichotomy (h.up h7 (by omega))
  have h_sub_ne_zero : n + 1 ≤ G^[3] b := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hn 2) (hc 0 1 (by norm_num))
  have eval_sum_result : (n + 1) * (g + g) ≤ G^[4] b := h.dual_scalar_mul_le h_sub_ne_zero h1
  have hd_one_one : shifted_kernel_sum_bounds.bound_d_n_M (g + g) n ≤ G^[5] b := by
    unfold shifted_kernel_sum_bounds.bound_d_n_M
    exact h.two_pow_q_le_C (h.up h_sub_ne_zero (by omega)) eval_sum_result
  have h12 := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings z_sub_x_ne_zero (h.up hd_one_one (by omega))
  have h13 := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h12 (hn 10)
  have one_minus_s_sq := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h13 (hc 9 1 (by norm_num))
  have h_pow_le_2 := h.dual_scalar_mul_le (hc 10 4 (by norm_num)) one_minus_s_sq
  unfold growth_bound_expression_admissible_structure_main_existence
  exact h.up h_pow_le_2 (by norm_num)

namespace shifted_kernel_sum_bounds

variable {g : ℕ}

def vanishing_on_fixed_points (n M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M, shifted_eval_sum τ c P ≠ 0

theorem total_degree_bound_under_aeval {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ ℂ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (hf i)

theorem eval_aeval_commute_shifted_kernel_sum_bounds {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem aeval_aeval_commute_shifted_kernel_sum_bounds {σ ι κ : Type} (f : σ → MvPolynomial ι ℂ) (h : ι → MvPolynomial κ ℂ) (P : MvPolynomial σ ℂ) :
    aeval h (aeval f P) = aeval (fun i => aeval h (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, AlgHom.commutes, aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

def eval_partial_specialization (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  aeval (fun j => ∑ i, X i * C (A i j)) P

theorem matrix_substitution_multiplicative (A B : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    eval_partial_specialization B (eval_partial_specialization A P) = eval_partial_specialization (B * A) P := by
  rw [eval_partial_specialization, eval_partial_specialization, eval_partial_specialization, aeval_aeval_commute_shifted_kernel_sum_bounds]
  refine congrArg (fun f => aeval f P) (funext fun j => ?_)
  simp only [map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

theorem matrix_substitution_identity (P : MvPolynomial (Fin g) ℂ) : eval_partial_specialization 1 P = P := by
  rw [eval_partial_specialization]
  convert aeval_X_left_apply P
  simp [Matrix.one_apply]

theorem matrix_substitution_degree_bound (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    (eval_partial_specialization A P).totalDegree ≤ P.totalDegree := by
  refine total_degree_bound_under_aeval _ (fun j => ?_) P
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem unitary_equivalence_preserves_property (hL : theta_series_transformations) {n M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    {Ω W : Matrix (Fin g) (Fin g) ℂ} (sym_implies : symmetric_positive_definite_imag Ω) (st : matrix_quadratic_forms.matrix_reduction_relation Ω W) (hW : vanishing_on_fixed_points n M W) :
    vanishing_on_fixed_points n M Ω := by
  obtain ⟨T, f, rfl, hf⟩ := st.exists_transform_from_relation
  obtain ⟨h_kappa_exists, -, κ, hκ⟩ := hf Ω sym_implies
  obtain ⟨s, -, -, hs⟩ := hL g M hM h4 T
  obtain ⟨A, hA⟩ := hs Ω (f Ω) κ sym_implies h_kappa_exists hκ
  have h_nonneg_expression : κ ≠ 0 := hκ.1
  have h_poly_coeff_nonneg : A.det ≠ 0 := by
    intro h
    have h' := hA.det
    rw [h, zero_pow (by norm_num)] at h'
    exact h_nonneg_expression (pow_eq_zero_iff (by norm_num) |>.mp h'.symm)
  intro P hP total_coeff_degree
  have hP' : eval_partial_specialization A P ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (eval_partial_specialization A⁻¹) h0
    rwa [matrix_substitution_multiplicative, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h_poly_coeff_nonneg), matrix_substitution_identity,
      eval_partial_specialization, map_zero] at this
  obtain ⟨c', hc'⟩ := hW _ hP' ((matrix_substitution_degree_bound A P).trans total_coeff_degree)
  obtain ⟨c₁, e₁⟩ := s.surjective c'.1
  obtain ⟨c₂, e₂⟩ := s.surjective c'.2
  have hph : ∀ b, s.phase b ≠ 0 := fun b h0 => by
    have := s.root_of_unity_inner_product b
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at this
    exact zero_ne_one this
  refine ⟨(c₁, c₂), ?_⟩
  rw [hA.harmonic]
  show κ ^ 2 * s.phase c₁ * s.phase c₂ * shifted_eval_sum (f Ω) (s.map c₁, s.map c₂) (eval_partial_specialization A P) ≠ 0
  have hc : (s.map c₁, s.map c₂) = c' := by rw [e₁, e₂]
  rw [hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_nonneg_expression) (hph _)) (hph _)) hc'

theorem property_from_size_bound (hI : vanishing_shifted_sum_prop) (hG : multivariate_eval_bound_on_grid_shifted_kernel_sum_bounds_2) (hT : summable_series_exp_decay_bound) {n M : ℕ} (hM : 0 < M)
    (h_pos_zero_two : growth_bound_expression_admissible_structure_main_existence g n ≤ M) {W : Matrix (Fin g) (Fin g) ℂ} (hWs : symmetric_positive_definite_imag W) (hW : matrix_quadratic_forms.witt_polynomial_data W) :
    vanishing_on_fixed_points n M W := by
  intro P hP total_coeff_degree
  by_contra cubic_diophantine_bound_for_helper_fn
  push_neg at cubic_diophantine_bound_for_helper_fn
  have omega1_relation : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have tag_bound : shifted_kernel_sum_bounds.complexity_bound_gd g ((g + g) * n) + shifted_kernel_sum_bounds.bound_d_n_M (g + g) n + n + 1 ≤ M := by
    unfold growth_bound_expression_admissible_structure_main_existence at h_pos_zero_two
    omega
  set Q : MvPolynomial (Fin g ⊕ Fin g) ℂ :=
    aeval (fun j : Fin g => C ((M : ℂ)⁻¹) * (X (Sum.inl j) + C I * X (Sum.inr j))) P with hQ
  have eval_q_expand : ∀ y : Fin g ⊕ Fin g → ℝ, eval (fun i => (y i : ℂ)) Q =
      complex_eval_multivariate_poly P (fun j => y (Sum.inl j) / M) (fun j => y (Sum.inr j) / M) := fun y => by
    rw [hQ, eval_aeval_commute_shifted_kernel_sum_bounds, complex_eval_multivariate_poly]
    refine congrArg (fun x => eval x P) (funext fun j => ?_)
    simp only [map_mul, map_add, eval_C, eval_X, ofReal_div, ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have h_aeval_bound_2 : Q.totalDegree ≤ n := by
    refine (total_degree_bound_under_aeval _ (fun j => ?_) P).trans total_coeff_degree
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin g ⊕ Fin g → Fin (n + 1) =>
    ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖
  set m := ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ with hm
  set gb : ℝ := (shifted_kernel_sum_bounds.bound_d_n_M (g + g) n : ℝ) with gb_2
  have hbound := hG (Fin g ⊕ Fin g) n Q m h_aeval_bound_2 hj
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hF : ∀ x x' : Fin g → ℝ, ‖complex_eval_multivariate_poly P x x'‖ ≤ m * gb * (1 + M * (∑ i, |x i| + ∑ i, |x' i|)) ^ ((g + g) * n) :=
    fun x x' => by
      have h := hbound (Sum.elim (fun i => M * x i) fun i => M * x' i)
      rw [eval_q_expand] at h
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, abs_mul, Nat.abs_cast] at h
      have e1 : (fun i => (M : ℝ) * x i / M) = x := funext fun i => by field_simp
      have e2 : (fun i => (M : ℝ) * x' i / M) = x' := funext fun i => by field_simp
      rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h
      exact h
  have h_j_invariant : ∀ i, (j i : ℕ) < M := fun i => by have := (j i).isLt; omega
  set a : Fin g → Fin M := fun i => ⟨j (Sum.inl i), h_j_invariant _⟩
  set a' : Fin g → Fin M := fun i => ⟨j (Sum.inr i), h_j_invariant _⟩
  set v : Fin g → ℝ := fun i => ((a i : ℕ) : ℝ) / M
  set v' : Fin g → ℝ := fun i => ((a' i : ℕ) : ℝ) / M
  have h_j_bound_2 : ∀ b : Fin g → Fin M, (∀ i, (b i : ℕ) ≤ n) → ∀ i, |((b i : ℕ) : ℝ) / M| ≤ 1 := fun b hb i => by
    rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hM)]
    have := hb i
    exact_mod_cast (by omega : (b i : ℕ) ≤ M)
  have boolean_component_weight := h_j_bound_2 a fun i => Nat.lt_succ_iff.mp (j (Sum.inl i)).isLt
  have hv' := h_j_bound_2 a' fun i => Nat.lt_succ_iff.mp (j (Sum.inr i)).isLt
  obtain ⟨hsum, htail⟩ := hT g ((g + g) * n) M W (complex_eval_multivariate_poly P) (m * gb) v v' hW (by omega) boolean_component_weight hv' hF
  have h0 : shifted_kernel_sum M W (complex_eval_multivariate_poly P) v v' = 0 := hI g M W P hM hWs cubic_diophantine_bound_for_helper_fn a a'
  rw [shifted_kernel_sum, hsum.tsum_eq_add_tsum_ite 0] at h0
  have hlead : shifted_kernel_summand M W (complex_eval_multivariate_poly P) v v' 0 =
      eval (fun i => ((j i : ℕ) : ℂ)) Q * (theta_function_kernel W 0 v * theta_function_kernel W 0 v') := by
    have := eval_q_expand fun i => ((j i : ℕ) : ℝ)
    simp only [ofReal_natCast] at this
    simp [shifted_kernel_summand, v, v', a, a', this, mul_assoc]
  rw [hlead, add_eq_zero_iff_eq_neg] at h0
  have hθ : 0 < ‖theta_function_kernel W 0 v * theta_function_kernel W 0 v'‖ := by
    rw [norm_pos_iff, theta_function_kernel, theta_function_kernel]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hle : m * ‖theta_function_kernel W 0 v * theta_function_kernel W 0 v'‖ ≤ m * gb * Real.exp (-M) * ‖theta_function_kernel W 0 v * theta_function_kernel W 0 v'‖ := by
    have := congrArg norm h0
    rw [norm_mul, norm_neg] at this
    rw [hm, this]
    exact htail
  have hgb : gb * Real.exp (-M) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 : (gb : ℝ) + 1 ≤ M := by
      have : shifted_kernel_sum_bounds.bound_d_n_M (g + g) n + 1 ≤ M := by omega
      rw [gb_2]
      exact_mod_cast this
    linarith [Real.add_one_le_exp (M : ℝ)]
  have hm0 : m = 0 := by
    have hmn : 0 ≤ m := norm_nonneg _
    by_contra kernel_nonzero
    have floor_log_pos : 0 < m := lt_of_le_of_ne hmn (Ne.symm kernel_nonzero)
    have h2 : m ≤ m * gb * Real.exp (-M) := le_of_mul_le_mul_right hle hθ
    have h3 := mul_lt_mul_of_pos_left hgb floor_log_pos
    linarith
  apply hP
  refine MvPolynomial.funext fun z => ?_
  have h := hbound (Sum.elim (fun i => M * (z i).re) fun i => M * (z i).im)
  rw [hm0, zero_mul, zero_mul, norm_le_zero_iff, eval_q_expand] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [map_zero, ← h, complex_eval_multivariate_poly]
  refine congrArg (fun x => eval x P) (funext fun i => ?_)
  have e1 : (M : ℝ) * (z i).re / M = (z i).re := by field_simp
  have e2 : (M : ℝ) * (z i).im / M = (z i).im := by field_simp
  rw [e1, e2, mul_comm I, Complex.re_add_im]

theorem main_result_with_all_hypotheses (hL : theta_series_transformations) (hI : vanishing_shifted_sum_prop) (hG : multivariate_eval_bound_on_grid_shifted_kernel_sum_bounds_2) (hT : summable_series_exp_decay_bound) :
    shifted_kernel_sum_bounds growth_bound_expression_admissible_structure_main_existence := by
  intro g n _
  refine ⟨by unfold growth_bound_expression_admissible_structure_main_existence; positivity, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
  have hle : growth_bound_expression_admissible_structure_main_existence g n ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  obtain ⟨W, hWr, hchain⟩ := matrix_quadratic_forms.exists_scaling_with_height_bound hτ
  clear hy
  revert hτ
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hWs => property_from_size_bound hI hG hT hM hle hWs hWr
  | head st _ ih => exact fun sym_implies => unitary_equivalence_preserves_property hL hM h4 sym_implies st (ih (st.symm_implies sym_implies))

end shifted_kernel_sum_bounds

open shifted_kernel_sum_bounds in
theorem main_result_weaker_hypotheses (hL : theta_series_transformations) : shifted_kernel_sum_bounds growth_bound_expression_admissible_structure_main_existence :=
  main_result_with_all_hypotheses hL main_result_92 multivariate_eval_bound_on_grid_shifted_kernel_sum_bounds_3 main_result_implies_summability_with_exp_decay

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
