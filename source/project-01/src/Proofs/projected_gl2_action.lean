import Proofs.mobius_height_dynamics

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace valuation_ring_structure
variable {K : Type} [Field K]

theorem vector_x_one_ne_zero (x : Option K) : option_to_vector x ≠ 0 := by
  cases x with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some a => exact fun h => one_ne_zero (congrFun h 1)

theorem option_to_value_roundtrip (x : Option K) : to_additive_character (option_to_vector x) = x := by cases x <;> simp [to_additive_character, option_to_vector]

theorem option_to_value_scalar_invariant {c : K} (hc : c ≠ 0) (v : Fin 2 → K) : to_additive_character (c • v) = to_additive_character v := by
  simp [to_additive_character, hc, mul_div_mul_left]

theorem kernel_eq_image_pi_smul {v : Fin 2 → K} (ratio_le_sum_cross : v ≠ 0) : ∃ c : K, c ≠ 0 ∧ option_to_vector (to_additive_character v) = c • v := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => ratio_le_sum_cross (funext fun i => by fin_cases i <;> simp [h, h0])
    exact ⟨(v 0)⁻¹, inv_ne_zero h0, funext fun i => by fin_cases i <;> simp [to_additive_character, option_to_vector, h, h0]⟩
  · exact ⟨(v 1)⁻¹, inv_ne_zero h, funext fun i => by fin_cases i <;> simp [to_additive_character, option_to_vector, h, div_eq_inv_mul]⟩

theorem map_gl_mul_inv (u : GL (Fin 2) K) (v : Fin 2 → K) : (u⁻¹).1.mulVec (u.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem gl_matrix_mul_vec_ne_zero_iff (u : GL (Fin 2) K) {v : Fin 2 → K} (ratio_le_sum_cross : v ≠ 0) : u.1.mulVec v ≠ 0 := fun h =>
  ratio_le_sum_cross (by rw [← map_gl_mul_inv u v, h, Matrix.mulVec_zero])

def sigma_fst_is_type_fn (u : GL (Fin 2) K) (x : Option K) : Option K := to_additive_character (u.1.mulVec (option_to_vector x))

theorem projected_action_commutes (u : GL (Fin 2) K) {v : Fin 2 → K} (ratio_le_sum_cross : v ≠ 0) : sigma_fst_is_type_fn u (to_additive_character v) = to_additive_character (u.1.mulVec v) := by
  obtain ⟨c, hc, h⟩ := kernel_eq_image_pi_smul ratio_le_sum_cross
  rw [sigma_fst_is_type_fn, h, Matrix.mulVec_smul, option_to_value_scalar_invariant hc]

theorem projected_action_injective (u : GL (Fin 2) K) : Function.Injective (sigma_fst_is_type_fn u) :=
  Function.LeftInverse.injective (g := sigma_fst_is_type_fn u⁻¹) fun x => by
    rw [sigma_fst_is_type_fn.eq_1 u, projected_action_commutes _ (gl_matrix_mul_vec_ne_zero_iff u (vector_x_one_ne_zero x)), map_gl_mul_inv, option_to_value_roundtrip]

end valuation_ring_structure

theorem injective_derivative_and_divisibility_imply_size_preserving_reduction : limit_height_properties → valuation_integral_closure_convergence → size_preserving_reduction := by
  intro implication_chain_14 galois_division_valuation de hde K _ _ f T
  obtain ⟨C, -, implication_chain_14⟩ := implication_chain_14 de hde
  have i0 : 0 ≤ ⨅ u : GL (Fin 2) K, log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G) := Real.iInf_nonneg fun _ => logHeight_nonneg _
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ u : GL (Fin 2) K, log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G)))
  obtain ⟨g, h₁, h₂, h₃⟩ := galois_division_valuation de hde K f u
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  refine ⟨le_add_of_nonneg_right i0, g, T.image (valuation_ring_structure.sigma_fst_is_type_fn u), h₂, ?_, card_image_of_injective _ (valuation_ring_structure.projected_action_injective u),
    fun x' hx' => ?_⟩
  · rw [h₁, h₂, size]; linarith
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    refine ⟨x, hx, ?_⟩
    rw [map_eval_eq_eval_map, map_eval_eq_eval_map, valuation_ring_structure.sigma_fst_is_type_fn, (implication_chain_14 K g _ (valuation_ring_structure.gl_matrix_mul_vec_ne_zero_iff u (valuation_ring_structure.vector_x_one_ne_zero x))).2.2.2.2.2,
      (h₃ _).2 (valuation_ring_structure.vector_x_one_ne_zero x)]

theorem pair_one_eq_base : weighted_summable_submodule := by
  intro K L _ _ σ σ' a b c e X hX kernel_nonzero h
  obtain ⟨p, hp, q, hq, r, hr, project_to_tail, pr, rational_to_real_matrix⟩ := two_lt_card.1 hX
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 rational_to_real_matrix) (sub_ne_zero.2 project_to_tail.symm)) (sub_ne_zero.2 pr)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x hx t ht => ?_⟩
  have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [to_additive_character, v0, v1] at ht
  split_ifs at ht with h0
  obtain rfl := Option.some.inj ht
  have z : (!![σ x * σ' x, σ x, σ' x, 1; σ p * σ' p, σ p, σ' p, 1; σ q * σ' q, σ q, σ' q, 1; σ r * σ' r, σ r, σ' r, 1] :
      Matrix (Fin 4) (Fin 4) L).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨![a, b, c, e], fun h0 => kernel_nonzero
      ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination h x hx
    · linear_combination h p hp
    · linear_combination h q hq
    · linear_combination h r hr
  rw [map_div₀, map_div₀, div_eq_div_iff ((_root_.map_ne_zero σ).2 h0) ((_root_.map_ne_zero σ').2 h0)]
  simp only [map_mul, map_sub]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at z
  first | linear_combination z | linear_combination -z

theorem pair_three_eq_not : galois_pullback_actions → cardinality_bound_main_main_implication_chains → cardinality_bound_or_descent → size_preserving_reduction → ∀ de, submodule_weight_bounds de := by
  intro chart_existence main_result_implication_chain_main_implication_chains main_descent_theorem_main_implication_chains injective_derivative_and_divisibility_imply_size_preserving_reduction de hde sigma_tendsto_at_top
  obtain ⟨C, hC, sup⟩ := chart_existence de hde
  obtain ⟨c₀, ha⟩ := main_result_implication_chain_main_implication_chains de C hde hC sup sigma_tendsto_at_top
  have hb := main_descent_theorem_main_implication_chains de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have e_two_arg_function : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  refine ⟨2 * A, by omega, ?_⟩
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, dynamical_height f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 by
    intro K _ _ f T hT
    exact_mod_cast h _ K f T rfl fun x hx => by simpa using hT x hx
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, dynamical_height f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have trivial_type_class : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right trivial_type_class hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have sum_is_type_fn : ∀ x ∈ T, dynamical_height f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 trivial_type_class) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases coefficient_true_branch : ∀ σ σ' : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic, σ ≠ σ' → ¬ section_data σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ sum_is_type_fn coefficient_true_branch
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at coefficient_true_branch
  obtain ⟨σ, σ', hσ, coefficient_true_branch⟩ := coefficient_true_branch
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ sum_is_type_fn hσ coefficient_true_branch with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have h_finrank_pos_8 : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos h_finrank_pos_8 _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

end height_comparison_framework.valuation_compatible_data
