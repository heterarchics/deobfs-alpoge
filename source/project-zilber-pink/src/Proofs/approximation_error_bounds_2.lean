module

public import Proofs.counting_function_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace approximation_error_bounds

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (augmented_label → Q) → ℚ} {Y₁ Y₂ : Parameters m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
  {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def error_bound_expression_approximation_error_bounds_3_3 (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem epsilon_function_nonneg (hε : 0 ≤ ε) (h_kernel_cond : 1 ≤ ϱ) : 0 ≤ error_bound_expression_approximation_error_bounds_3_3 ε m q ϱ := by
  have h1 : (0 : ℝ) ≤ ϱ - 1 := by rw [sub_nonneg]; exact_mod_cast h_kernel_cond
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (by positivity)) (by positivity)

def morphism_structure (ε : ℝ) (q : ℕ) (L : Fin 3 → (augmented_label → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : resolution_approximation_system (2 * m * h) k) (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)),
    F.val (approx_of_leq_R (pushforward_operator q (extract_fin_option L p.1.1)) id) ≤
      filter_finset_by_bool p / (2 * m * h : ℕ) * F.val (approx_of_leq_R T₁ id) + entropy_correction_term ε q p * F.val (approx_of_leq_R T₂ id)

theorem sum_degree_identity_approximation_error_bounds_3 (hm : 0 < m) (hh : 0 < h) {ω : Fin j → resolution_approximation_system (2 * m * h) (k * ϱ)}
    (hω : ∑ i, filter_finset_by_bool (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (filter_finset_by_bool (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, hω]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sum_error_coefficient_identity (hh : 0 < h) {ω : Fin j → resolution_approximation_system (2 * m * h) (k * ϱ)}
    (hω : ∑ i, filter_finset_by_bool (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, entropy_correction_term ε q (ω i) = error_bound_expression_approximation_error_bounds_3_3 ε m q ϱ * (h * k * j : ℕ) := by
  simp only [entropy_correction_term, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, hω, error_bound_expression_approximation_error_bounds_3_3]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
    ring
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem rational_sqrt_t_bound (hL : matrix_split_data L e b) (h_sum_bound_4 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by rw [add_mul, Nat.add_sub_cancel_left]
  have he : 0 ≤ e := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have hp : (3 ^ (ρ + 2) * e ^ ρ * b ^ 2) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) h_sum_bound_4 M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  linarith [show (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M by ring]

theorem main_asymptotic_existence_approximation_error_bounds_3 (hL : matrix_split_data L e b) (h_sum_bound_4 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : morphism_structure ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        approximation_property_entropy_decomposition_determinant_3 θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (nat_poly_bound_growth_bound_predicates j (pushforward_operator q (tensor_balance_indicator_extended (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (proj_second_component (nat_poly_bound_growth_bound_predicates α T₁) (nat_poly_bound_growth_bound_predicates β T₂)) := by
  obtain ⟨r, hr⟩ := multi_term_approximation_bound
    (fun p : resolution_approximation_system (2 * m * h) (k * (ρ + 2)) => pushforward_operator q (extract_fin_option L p.1.1)) T₁ T₂ h₁ h₂ _ _
    (fun _ => by positivity) (entropy_correction_nonneg hε) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hα hβ θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨θ₁, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ :=
    approximation_bound_with_integer_correction (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (approximation_from_finite_decomposition (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z
    fun z => (one_point_weighted_sum_probabilistic_independence_bounds z).trans (rational_sqrt_t_bound hL h_sum_bound_4 hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (cardinality_bound_exponential ..) (Real.exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, omega_bound_4, omega2_eq⟩ := exists_extension_with_prescribed_sum hτ (by linarith)
    simpa only [omega_bound_4] using hj ω α β (by simpa only [sum_degree_identity_approximation_error_bounds_3 hm hh omega2_eq])
      (by simpa only [sum_error_coefficient_identity hh omega2_eq])
  · rw [← Real.exp_add]
    congr 1
    push_cast
    ring

theorem exp_lower_bound_by_power {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← Real.exp_log (two_pos (α := ℝ)), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])

theorem division_ceil_bounds {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := Nat.mul_le_mul_right _ hw
  rw [Nat.mul_add, mul_one]
  generalize n / w = d at *
  generalize n % w = r at *
  generalize w * d = p at *
  omega

theorem main_result_specialized [Nonempty Q] (hL : matrix_split_data L e b) (h_sum_bound_4 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : morphism_structure ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hβ : error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2) + 1 ≤ β) :
    sign_type_approximation_property growth_class_entropy_decomposition_determinant_3.predicate_invariant_under_lift (evaluated_atom m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (proj_second_component (nat_poly_bound_growth_bound_predicates (2 * m + 1) T₁) (nat_poly_bound_growth_bound_predicates β T₂)) := by
  refine asymptotic_approximation_implies_equivalence (V := Parameters m) ((h₁.1.nat_poly_bound_growth_bound_predicates _).proj_second_component (h₂.1.nat_poly_bound_growth_bound_predicates _)) fun η hη C hC => ?_
  set h := ⌈2 * C⌉₊
  have h_module_ext : 2 * C ≤ h := Nat.le_ceil _
  have hh : 0 < h := Nat.ceil_pos.2 (by linarith)
  obtain ⟨k, transfer_prop_a, hk⟩ := exists_k_with_log_bound (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := main_asymptotic_existence_approximation_error_bounds_3 hL h_sum_bound_4 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := le_mul_of_one_le_of_le hh transfer_prop_a
  have hR := epsilon_function_nonneg (m := m) (q := q) hε (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hη 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 h_n_ge_four θ
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := division_ceil_bounds hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := counting_function_reindexing (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) bound_iterated
  have quadratic_form_real_part_nonnegativity := le_of_add_le_right hn2
  have main_result_q_submodule_and_formal_series := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have linear_bound_coefficient : 1 ≤ h := hh
  rify at bound_iterated k_leq_R_bound card_le_two_pow_T quadratic_form_real_part_nonnegativity main_result_q_submodule_and_formal_series hm1 linear_bound_coefficient
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    linarith [mul_le_mul_of_nonneg_right linear_bound_coefficient (mul_nonneg k.cast_nonneg j.cast_nonneg)]
  refine ((approximation_transfer_along_morphism (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left k_leq_R_bound m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left k_leq_R_bound hR, mul_le_mul_of_nonneg_left hβ n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ => s) hs).right
    ((((group_element_mul T₁ n _).1.proj_second_component (group_element_mul T₂ n β).1).trans (shift_mul_compat _ _ n).2).approx_implies_bounded_approx le_rfl)).mono ?_
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hη.le])) ?_
  · rw [neg_mul]
    refine exp_lower_bound_by_power (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left bound_iterated h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right h_module_ext n.cast_nonneg]
  · rw [mul_one, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right h_n_ge_four n.cast_nonneg, mul_nonneg hη.le n.cast_nonneg,
      Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg)]

end approximation_error_bounds

end entropy_decomposition_determinant
