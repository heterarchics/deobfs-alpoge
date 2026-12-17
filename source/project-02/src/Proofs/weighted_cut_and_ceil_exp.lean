module

public import Proofs.subrelation_dominates
public import Proofs.convex_approximation_bounds
import Proofs.entropy_edge_cardinality
import Proofs.fiber_integral_bounds_2

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open subadditive_monotone_functional summation_exp_bounds

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def norm_closure (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  singletons_iInf (X := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => constant_on_finset_indicator {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

private theorem nat_ceil_exp_nonempty (x : ℝ) : Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩

private theorem log_ceil_exp_lower_bound (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)

private theorem ceil_exp_upper_bound_entropy_decomposition_determinant_2 {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith

private theorem log_ceil_exp_le_two_x {x : ℝ} (hx : 0 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ x + 1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (ceil_exp_upper_bound_entropy_decomposition_determinant_2 hx)

private theorem weighted_cut_single_edge_value [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    norm_closure E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (dependent_choice_constant_section_eval (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) _ e fun _ => t).trans (by simp [constant_on_finset_indicator])

theorem weighted_cut_integral_averaging : Integral (norm_closure E len ρ) := Integral.singletons_iInf fun _ => basis_element_integral _

theorem weighted_cut_nonzero (hE : E.Nonempty) : norm_closure E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := nat_ceil_exp_nonempty (ρ / len e)
  have : Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (weighted_cut_single_edge_value ⟨e, he⟩ t).trans_ne one_ne_zero⟩

theorem weighted_cut_bounded_by_one (z) : |(norm_closure E len ρ z : ℝ)| ≤ 1 := by
  by_cases hz : norm_closure E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := dependent_choice_nonzero_implies_constant_section hz
  have : Nonempty Λ := ⟨e.1.1⟩
  rw [norm_closure, dependent_choice_constant_section_eval, constant_on_finset_indicator]
  split_ifs <;> simp

theorem log_card_sigma_type_bound (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hx : 0 ≤ ρ / l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have h_k_exists : (0 : ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤ #E * Real.exp (ρ / l + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ / l + 1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (ceil_exp_upper_bound_entropy_decomposition_determinant_2 (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := nat_ceil_exp_nonempty (ρ / len e)
  have : Nonempty (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul h_k_exists.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

theorem valuation_class_entropy_decomposition_determinant_2.unique_threshold_index (F : valuation_class_entropy_decomposition_determinant_2 Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (norm_closure E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.nonneg_order_subring _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.frame_degree_nonneg _ _) (hlen e he).le,
    fun e' coroot_commutes_with_other_e => (div_le_iff₀ (hlen e' coroot_commutes_with_other_e)).1 (hmax e' coroot_commutes_with_other_e), fun ρ _ => le_trans ?_ (F.val_le_val_product_component _ id ⟨e, he⟩)⟩
  rw [F.edge_indicator_pair_eq_ite, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (log_ceil_exp_lower_bound _) (F.frame_degree_nonneg _ _)

theorem valuation_class_entropy_decomposition_determinant_2.norm_le_bound_from_representation (F : valuation_class_entropy_decomposition_determinant_2 Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (norm_closure E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.sub_elimination_bound _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.edge_indicator_pair_eq_ite, Fintype.card_fin]
  calc _ ≤ len e * (ρ / len e + 1) :=
        mul_le_mul hd (log_ceil_exp_le_two_x (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ + len e := by field_simp
    _ ≤ ρ + L := by linarith

theorem main_probabilistic_flow_existence {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ) (hE : E.Nonempty) (hρ : 0 < ρ)
    (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    integer_representable (edge_indicator en A) (power_2 m (norm_closure E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := nat_ceil_exp_nonempty (ρ / len e₀)
  have : Nonempty Λ := ⟨e₀.1⟩
  let N : E → ℝ := fun e => ∑ w ∈ edge_set_from_boolean_assignment en e, Real.log (Fintype.card (A w))
  have hN : ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k : E → ℕ := fun e => ⌈len e * N e / ρ⌉₊
  have h_entropy_bound := entropy_bound_via_product_sets A en E k (fun e => ⌈Real.exp (ρ / len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => product_card_le_exp_pow A _ (by
      have h1 : len e * N e / ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (edge_sum_le_total_sum_fiber_card_integral_bound_2 en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, kernel_nonzero, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left kernel_nonzero).2
  have hk : (∑ e, k e : ℝ) ≤ m := by
    have h1 : (∑ e, k e : ℝ) ≤ ∑ e : E, (len e * N e / ρ + 1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have log_height_bound : ∀ e : E, integer_representable (constant_on_finset_indicator {e.1.1, e.1.2}) (norm_closure E len ρ) :=
    integer_representable.le_of_component_le (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => constant_on_finset_indicator {e.1.1, e.1.2}
  refine (h_entropy_bound.trans (integer_representable.indexed_mul fun i => log_height_bound i.1)).trans (existence_of_specialization_with_unit_value _ (weighted_cut_single_edge_value ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk

theorem existence_of_bounded_decomposition [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : valuation_class_entropy_decomposition_determinant_2 Λ), F.val (mk_valuation_data_entropy_decomposition_determinant (B i) id) ≤ a i * F.val (mk_valuation_data_entropy_decomposition_determinant T₁ id) + c i * F.val (mk_valuation_data_entropy_decomposition_determinant T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ), (J : ℝ) ≤ Real.exp (η * j) ∧
        indexed_mul (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          bounded_approximation_entropy_decomposition_determinant (Real.exp (r * (j + α + β))) (R t) (add_params (power_2 α T₁) (power_2 β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have eta_bound : 0 < η / 2 := half_pos hη
  have h0 : ∀ i, add_params (power_2 (a i) T₁) (power_2 (c i) T₂) ≠ 0 := fun i => mul_ne_zero_2 (tensor_power_nonzero_in_good_family h₁.2 _) (tensor_power_nonzero_in_good_family h₂.2 _)
  have house_pow_le_pow_house : ∀ i, ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, bounded_decomposition_fiber_card_integral_bound (K * Real.exp (η / 2 * n)) (H ^ n) (power_2 n (B i))
      (power_2 n (add_params (power_2 (a i) T₁) (power_2 (c i) T₂))) := fun i => by
    have h_matrix_identity_2 := approximation_data_structure_inner_product_convergence.subspace_approximation_bound (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (tensor_power_nonzero_in_good_family h₁.2 _) (tensor_power_nonzero_in_good_family h₂.2 _), F.pow, F.pow]
      exact h i F) eta_bound
    obtain ⟨m, hm, J, left_kernel_of_one_minus_eps, hres⟩ := ((eventually_gt_atTop 0).and h_matrix_identity_2).exists
    exact bounded_decomposition_fiber_card_integral_bound.discrete_valuation_values_powers (h0 i) eta_bound.le hm left_kernel_of_one_minus_eps hres
  choose K H hK hH house_pow_le_pow_house using house_pow_le_pow_house
  have h_alg_indep_apply : ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have h_apply_27 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => h_alg_indep_apply i
  have hl₁ := sum_abs_nonneg_summation_exp_bounds T₁
  have hl₂ := sum_abs_nonneg_summation_exp_bounds T₂
  refine ⟨∑ i, H i + mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding T₁ + mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding T₂, ?_⟩
  have h_vanishing_graded : Tendsto (fun j : ℕ => Real.exp (η / 2 * j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop eta_bound)
  filter_upwards [h_vanishing_graded.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (bounded_decomposition_fiber_card_integral_bound.conv_finset_prod_bound h₁ h₂ (H := ∑ i, H i) (fun i n => (house_pow_le_pow_house i n).mono le_rfl
    (pow_le_pow_left₀ (h_alg_indep_apply i) (single_le_sum (fun i _ => h_alg_indep_apply i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (pow_le_exp_mul h_apply_27 j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hα0 : (0 : ℝ) ≤ α := α.cast_nonneg
    have beta_ne_zero : (0 : ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg h_apply_27 hα0, mul_nonneg h_apply_27 beta_ne_zero, mul_nonneg hl₁ hj0, mul_nonneg hl₁ beta_ne_zero, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]

end entropy_decomposition_determinant
