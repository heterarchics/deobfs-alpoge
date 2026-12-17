module

public import Proofs.diophantine_det_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace approximation_error_bounds

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ} {L : Fin 3 → (augmented_label → Q) → ℚ}
  {Y₁ Y₂ : bounded_by_Q m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def error_bound_expression_approximation_error_bounds_3_3 (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem error_bound_nonnegativity (hε : 0 ≤ ε) (h_kernel_cond : 1 ≤ ϱ) : 0 ≤ error_bound_expression_approximation_error_bounds_3_3 ε m q ϱ := by
  have : (0 : ℝ) ≤ ϱ - 1 := sub_nonneg.2 (by exact_mod_cast h_kernel_cond)
  unfold error_bound_expression_approximation_error_bounds_3_3
  positivity

def equiv_structure (ε : ℝ) (q : ℕ) (L : Fin 3 → (augmented_label → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : resolution_approximation_system (2 * m * h) k) (F : valuation_class_entropy_decomposition_determinant_2 (bounded_by_Q m)),
    F.val (approx_of_leq_R (pushforward_operator q (transport_object L p.1.1)) id) ≤
      filter_indices_by_bool p / (2 * m * h : ℕ) * F.val (approx_of_leq_R T₁ id) + error_bound_expression_approximation_error_bounds_3_2 ε q p * F.val (approx_of_leq_R T₂ id)

theorem sum_norm_sq_div_side (hm : 0 < m) (hh : 0 < h) {ω : Fin j → resolution_approximation_system (2 * m * h) (k * ϱ)}
    (hω : ∑ i, filter_indices_by_bool (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (filter_indices_by_bool (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hω]
  push_cast
  field_simp

theorem sum_weighted_energy_identity (hh : 0 < h) {ω : Fin j → resolution_approximation_system (2 * m * h) (k * ϱ)}
    (hω : ∑ i, filter_indices_by_bool (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, error_bound_expression_approximation_error_bounds_3_2 ε q (ω i) = error_bound_expression_approximation_error_bounds_3_3 ε m q ϱ * (h * k * j : ℕ) := by
  simp only [error_bound_expression_approximation_error_bounds_3_2, error_bound_expression_approximation_error_bounds_3_3, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hω, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem elementary_log_bound (hL : matrix_split_data L e b) (h_sum_bound_4 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ} (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  have he : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have h2 : N - ρ * M = 2 * M := by rw [hN, add_mul, Nat.add_sub_cancel_left]
  rw [h2, hN, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have := pow_le_pow_left₀ (by positivity) h_sum_bound_4 M
  rw [div_pow, one_pow] at this
  have h3 : (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M := by ring
  linarith

theorem existence_of_rate_bound (hL : matrix_split_data L e b) (h_sum_bound_4 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hB : equiv_structure ε q L T₁ T₂)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        approximation_property_entropy_decomposition_determinant_3 θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (power_sum_product_bound j (pushforward_operator q (tensor_balance_indicator_extended (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (kronecker_2 (power_sum_product_bound α T₁) (power_sum_product_bound β T₂)) := by
  obtain ⟨r, hr⟩ := fibrewise_decomposition_bound (fun p : resolution_approximation_system (2 * m * h) (k * (ρ + 2)) => pushforward_operator q (transport_object L p.1.1)) T₁ T₂ h₁ h₂
    (fun p => filter_indices_by_bool p / (2 * m * h : ℕ)) (error_bound_expression_approximation_error_bounds_3_2 ε q) (fun _ => by positivity) (error_bound_nonneg hε) (hB h _ hh)
  refine ⟨r, hr.mono fun j hj α β hα hβ θ => ?_⟩
  set M := j * k * (2 * m * h) ^ 2 with hM
  obtain ⟨θ₁, Z, morphism_evaluation_at_points⟩ := diophantine_approximation_bound_approximation_error_bounds_3_2 (m := m) (h := h) (k := k * (ρ + 2)) (q := q) (j := j) hL M (ρ * M) θ
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by rw [hM]; ring
  refine (approximation_from_decomposition (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z morphism_evaluation_at_points).mono (elementary_log_bound hL h_sum_bound_4 hN) ?_ le_rfl
  · obtain ⟨ω, weight_extension_exists, hω⟩ := weight_extension_with_sum_constraint (M := M) hτ (by rw [hN]; exact le_of_eq (by ring))
    simpa only [weight_extension_exists] using hj ω α β (by rwa [sum_norm_sq_div_side hm hh hω]) (by rwa [sum_weighted_energy_identity hh hω])
  · rw [add_mul, one_mul, Real.exp_add, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (cardinality_bound_of_set ..) (Real.exp_pos _).le

theorem exp_lower_bound_by_geometric {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) : (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [Real.log_two_gt_d9]

theorem division_rounding_bounds {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : 0 < w)
  have h3 := Nat.mul_le_mul_right (n / w) hw
  rw [mul_add, mul_add]
  omega

theorem witness_existence_under_bound [Nonempty Q] (hL : matrix_split_data L e b) (h_sum_bound_4 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : equiv_structure ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m)
    {β : ℕ} (hβ : error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2) + 1 ≤ β) :
    subexponential_approximation growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2 (evaluated_atom m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q)) (kronecker_2 (power_sum_product_bound (2 * m + 1) T₁) (power_sum_product_bound β T₂)) := by
  refine integral_implies_asymptotic_approximation ((h₁.1.power_sum_product_bound _).kronecker_2 (h₂.1.power_sum_product_bound _)) fun η hη C hC => ?_
  obtain ⟨h, hh, h_module_ext⟩ : ∃ h : ℕ, 0 < h ∧ 2 * C ≤ h := ⟨⌈2 * C⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _⟩
  obtain ⟨k, hk, hΛ⟩ := exists_divisible_large_index_log_bound (3 * (2 * m * h : ℕ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := existence_of_rate_bound hL h_sum_bound_4 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := hk.trans (Nat.le_mul_of_pos_left k hh)
  have hR : 0 ≤ error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2) := error_bound_nonnegativity hε (by omega)
  have hj : Tendsto (fun n : ℕ => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, exp_dominates_linear (|r| * (1 + (2 * m + 1) + β)) hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ((2 * m + error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2)) * (h * k : ℕ) + 1)),
    eventually_ge_atTop (h * k)] with n hn h_log_height_sum h_vanishing_graded main_result_q_submodule_and_formal_series θ
  obtain ⟨hn₁, hn₂, hn₃⟩ := division_rounding_bounds hw n
  generalize n / (h * k) + 1 = j at hn hn₁ hn₂ hn₃
  have hn₂' : ((h * k * j : ℕ) : ℝ) ≤ n + (h * k : ℕ) := by exact_mod_cast hn₂
  have h_two_j_le_n : (2 * j : ℝ) ≤ n + 2 := by exact_mod_cast hn₃
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hw0 : (0 : ℝ) ≤ (h * k : ℕ) := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ := determinant_reindexing_existence (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) hn₁
  have happ := hn (n * (2 * m + 1)) (n * β)
    (by rw [Nat.cast_mul n]; push_cast at *; nlinarith [mul_nonneg hR hw0])
    (by rw [Nat.cast_mul n]; nlinarith [mul_nonneg hm0 hw0, mul_le_mul_of_nonneg_left hn₂' hR]) θ
  have hres : integer_representable (kronecker_2 (power_sum_product_bound (n * (2 * m + 1)) T₁) (power_sum_product_bound (n * β) T₂)) (power_sum_product_bound n (kronecker_2 (power_sum_product_bound (2 * m + 1) T₁) (power_sum_product_bound β T₂))) :=
    ((submodule_power_mul T₁ n _).1.kronecker_2 (submodule_power_mul T₂ n β).1).trans (shift_mul_compat _ _ n).2
  refine ((approximation_property_monotone_approximation_error_bounds_3 happ (fun _ => s) hs).right (hres.approx_implies_bounded_approx le_rfl)).mono ?_ ?_ ?_
  ·
    have hM : 4 * h * n ≤ j * k * (2 * m * h) ^ 2 :=
      calc 4 * h * n ≤ 4 * h * (h * k * j) * m ^ 2 :=
            (Nat.mul_le_mul_left _ hn₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ = _ := by ring
    have hM' : (4 * h * n : ℝ) ≤ (j * k * (2 * m * h) ^ 2 : ℕ) := by exact_mod_cast hM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [neg_mul]
    exact exp_lower_bound_by_geometric (one_le_mul_of_one_le_of_one_le hC hn1)
      (by linarith [mul_le_mul_of_nonneg_right h_module_ext quadratic_form_real_part_nonnegativity])
  ·
    have hkj : k * j ≤ 2 * n := by
      have := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left k hh)
      omega
    have hkj' : (k * j : ℝ) ≤ 2 * n := by exact_mod_cast hkj
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hΛ j.cast_nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hkj' hη.le]
  ·
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    rw [mul_one]
    refine Real.exp_le_exp.2 (((mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity)).trans ?_).trans h_log_height_sum)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    push_cast
    linarith

end approximation_error_bounds

end entropy_decomposition_determinant
