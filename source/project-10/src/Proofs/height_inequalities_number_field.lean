module
public import Proofs.ideal_norm_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open bounded_height_framework.V bounded_height_framework.V.number_field_p_adic_transfer NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

namespace height_inequalities

variable {F : Type} [Field F] [NumberField F]

theorem height_mul_le_add_height_inequalities (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := ((f_is_additive F).2 x y).1

theorem house_add_le_max_add_one (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x y : 𝓞 F) : log_house (x + y) ≤ max (log_house x) (log_house y) + 1 := ((f_is_additive F).2 x y).2.1

theorem height_nonneg_height_bounds_and_polynomial_evaluation (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) : 0 ≤ log_house x := ((f_is_additive F).2 x x).2.2.2.1

theorem height_mul_ineq (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x y : 𝓞 F) (hy : y ≠ 0) :
    log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y := ((f_is_additive F).2 x y).2.2.2.2.1 hy

theorem norm_val_sum_places (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) (hx : x ≠ 0) :
    negation_vector (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ((f_is_additive F).2 x x).2.2.2.2.2.2.2.1 hx

theorem height_le_iff_place_bound (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    log_house x ≤ L ↔ ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L := ((f_is_additive F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem height_zero_height_inequalities (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) : log_house (0 : 𝓞 F) = 0 := by
  have h := ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 0
  simpa [negation_vector] using h

theorem height_one_height_inequalities (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) : log_house (1 : 𝓞 F) = 0 := by
  have h := ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 1
  simpa [negation_vector] using h

theorem height_pow_ineq (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  induction n with
  | zero => simp [height_one_height_inequalities f_is_additive]
  | succ n ih =>
    rw [pow_succ]
    have := height_mul_le_add_height_inequalities f_is_additive (x ^ n) x
    push_cast
    linarith

theorem height_sum_ineq (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {ι : Type} (s : Finset ι) (x : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, log_house (x i) ≤ B) : log_house (∑ i ∈ s, x i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_zero_height_inequalities f_is_additive, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := house_add_le_max_add_one f_is_additive (x a) (∑ i ∈ s, x i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (log_house (x a)) (log_house (∑ i ∈ s, x i)) ≤ B + s.card := max_le (by linarith) h3
    push_cast
    linarith

theorem height_div_ineq (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (filtration_shift_parameters : log_height_bounds_3) (n y : 𝓞 F) (x : F) (B : ℝ) (hB : 0 ≤ B)
    (hx : ht x ≤ B) (hy : (y : F) = n * x) : log_house y ≤ log_house n + finrank ℚ F * B := by
  have hL : 0 ≤ log_house n + finrank ℚ F * B := add_nonneg (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive n) (by positivity)
  refine (height_le_iff_place_bound f_is_additive y _ hL).2 fun v => ?_
  have hn := (height_le_iff_place_bound f_is_additive n (log_house n) (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive n)).1 le_rfl v
  have hxv : v x ≤ Real.exp (finrank ℚ F * B) := by
    by_cases hx0 : x = 0
    · simp [hx0, Real.exp_nonneg]
    · have hpos : 0 < v x := InfinitePlace.pos_iff.2 hx0
      have habs := (filtration_shift_parameters F).2 x hx0 v
      have nonvanishing_log_representation : Real.log (v x) ≤ finrank ℚ F * B :=
        (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      exact (Real.log_le_iff_le_exp hpos).1 nonvanishing_log_representation
  rw [hy, map_mul, Real.exp_add]
  exact mul_le_mul hn hxv (apply_nonneg v x) (Real.exp_nonneg _)

theorem finite_place_le_one_height_inequalities (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem finite_place_log_nonpos (w : FinitePlace F) (x : 𝓞 F) : Real.log (w (x : F)) ≤ 0 :=
  Real.log_nonpos (apply_nonneg w _) (finite_place_le_one_height_inequalities w x)

theorem finite_finitely_many_nonunit_places {ι : Type} [Fintype ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S → ∀ i, w (x i) = 1 := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (FinitePlace.hasFiniteMulSupport (hx i)).toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 h⟩)

theorem finsupp_sum_eq_finset_sum_height_inequalities {S : Finset (FinitePlace F)} (g : FinitePlace F → ℝ) (hg : ∀ w, w ∉ S → g w = 0) :
    ∑ᶠ w, g w = ∑ w ∈ S, g w :=
  finsum_eq_sum_of_support_subset g fun w hw => by
    by_contra h
    exact hw (hg w h)


theorem log_sum_lower_bound_height_inequalities {ζ φ : Type} [Fintype φ] (S : Finset (FinitePlace F)) (n : φ → 𝓞 F) (z : φ → ζ → F)
    (b : FinitePlace F → φ) (K : ℝ) (hb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hK : ∀ f, -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) ≤ K * discr_log_bound_height_bound_monomial_system F)
    (hS : ∀ w, w ∉ S → ∀ f, w (n f : F) = 1) :
    -(Fintype.card φ * (K * discr_log_bound_height_bound_monomial_system F)) ≤ ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
  classical
  have hf : ∀ f, ∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) =
      ∑ w ∈ S, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 := fun f => by
    calc _ = ∑ᶠ w : FinitePlace F, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 :=
          finsum_congr fun w => finsum_eq_if
      _ = _ := finsupp_sum_eq_finset_sum_height_inequalities _ fun w hw => by simp [hS w hw f]
  have existence_special_eigenvector : ∀ w : FinitePlace F,
      ∑ f, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤ Real.log (w (n (b w) : F)) := by
    intro w
    calc _ ≤ ∑ f, if f = b w then Real.log (w (n f : F)) else 0 := Finset.sum_le_sum fun f _ => by
          by_cases hfb : f = b w
          · subst hfb
            simp [hb w]
          · simp only [hfb, ↓reduceIte]
            split_ifs
            · exact finite_place_log_nonpos w _
            · exact le_rfl
      _ = _ := by simp
  have h1 : ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤
      ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => existence_special_eigenvector w
  have h2 : ∑ _f : φ, -(K * discr_log_bound_height_bound_monomial_system F) ≤
      ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) :=
    Finset.sum_le_sum fun f _ => by
      rw [← hf f]
      linarith [hK f]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem log_place_mul_pow (w : FinitePlace F) (n N β : F) (A : ℕ) (hn : n ≠ 0) (hN : N ≠ 0) (hβ : β ≠ 0) :
    Real.log (w (n ^ A * (N * β⁻¹))) = A * Real.log (w n) + Real.log (w N) - Real.log (w β) := by
  have h1 : 0 < w n := FinitePlace.pos_iff.2 hn
  have h2 : 0 < w N := FinitePlace.pos_iff.2 hN
  have h3 : 0 < w β := FinitePlace.pos_iff.2 hβ
  simp only [map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (pow_pos h1 A).ne' (mul_pos h2 (inv_pos.2 h3)).ne', Real.log_mul h2.ne' (inv_pos.2 h3).ne',
    Real.log_pow, Real.log_inv]
  ring

omit [NumberField F] in
theorem log_infinite_place_mul (v : InfinitePlace F) (N Θ : F) (hN : N ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (v (N * Θ)) = Real.log (v N) + Real.log (v Θ) := by
  rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hN).ne' (InfinitePlace.pos_iff.2 hΘ).ne']


end height_inequalities

open height_inequalities in
theorem main_assembly_theorem_ideal_norm_height_bounds : height_inequalities := by
  intro f_is_additive common filtration_shift_parameters product absNorm coprime quotient reduce infinite ζ φ _ _ d A C
  classical
  obtain ⟨K₁, hK₁⟩ := coprime d ζ
  obtain ⟨C₀, hC₀, intro_hypothesis_3⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C ≤ C₀ := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨K₁', h_nonneg_8, h_k_bound_4⟩ : ∃ K : ℝ, 0 ≤ K ∧ K₁ ≤ K := ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨nonsingular_jacobian_condition, h_jacobian_bound⟩ := infinite ζ φ d A (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1)
  obtain ⟨quotient_rep, h_spectral_bound⟩ := quotient d φ
  obtain ⟨dimension_equals_height, k_div_r_nonneg⟩ := reduce d φ
  obtain ⟨h_k_bound_2, h_upper_bound_6, k_upper_bound⟩ : ∃ K : ℝ, 0 ≤ K ∧ quotient_rep ≤ K := ⟨max quotient_rep 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨h_dim_bound_3, dimension_upper_bound, h_upper_bound_5⟩ : ∃ K : ℝ, 0 ≤ K ∧ dimension_equals_height ≤ K := ⟨max dimension_equals_height 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c, h_c_def_3⟩ : ∃ c : ℝ, c = Fintype.card φ := ⟨_, rfl⟩
  have hc : 0 ≤ c := h_c_def_3 ▸ Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h_jacobian_nonneg : (0 : ℝ) ≤ nonsingular_jacobian_condition := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨h_b_le_power, b_exists⟩ : ∃ B : ℝ, B = 2 * d * c * C₀ := ⟨_, rfl⟩
  have h_nonneg_2 : 0 ≤ h_b_le_power := by rw [b_exists]; positivity
  obtain ⟨X₀, h_x_zero_def⟩ : ∃ X : ℝ, X = nonsingular_jacobian_condition + A * nonsingular_jacobian_condition + h_b_le_power + c := ⟨_, rfl⟩
  have h_x_nonneg : 0 ≤ X₀ := by rw [h_x_zero_def]; positivity
  have hAK : 0 ≤ (A : ℝ) * K₁' * (C₀ + 1) := by positivity
  have h_nonneg_16 : 0 ≤ (d : ℝ) * h_k_bound_2 * (X₀ + 1) := by positivity
  obtain ⟨Y, h_y_def_3⟩ : ∃ Y : ℝ, Y = X₀ + 1 + A * K₁' * (C₀ + 1) + h_b_le_power + h_k_bound_2 + d * h_k_bound_2 * (X₀ + 1) := ⟨_, rfl⟩
  have hY : X₀ + 1 ≤ Y := by linarith
  have log_height_nonneg_3 : 0 ≤ Y := by linarith
  have h_mul_nonneg_4 : 0 ≤ h_k_bound_2 * (X₀ + 1) := by positivity
  have h_nonneg_product_19 : 0 ≤ h_dim_bound_3 * Y := by positivity
  have h_nonneg_product_7 : 0 ≤ (A : ℝ) * c * K₁' := by positivity
  obtain ⟨automorphic_form_group_action_relations, h_nonsingular_expr⟩ : ∃ N : ℝ, N = nonsingular_jacobian_condition + h_k_bound_2 * (X₀ + 1) + h_dim_bound_3 * Y + h_k_bound_2 + A * c * K₁' := ⟨_, rfl⟩
  refine ⟨⌈automorphic_form_group_action_relations⌉₊, ?_⟩
  have h_le_ceil : automorphic_form_group_action_relations ≤ (⌈automorphic_form_group_action_relations⌉₊ : ℝ) := Nat.le_ceil _
  intro F _ _ hd J z β a b left_kernel_of_one_minus_eps hz hβ hb ha
  have h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hd' : (finrank ℚ F : ℝ) = d := by exact_mod_cast hd
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    rw [← hd']
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have h_nonneg_prod_3 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right intro_hypothesis_3 j_squared_eq_neg_one
  have h_nonneg_prod_5 : 0 ≤ C₀ * J := by positivity
  have hzC₀ : ∀ f i, ht (z f i) ≤ C₀ * J := fun f i => (hz f i).trans h_nonneg_prod_3
  have hH : discr_log_bound_height_bound_monomial_system F ≤ (C₀ + 1) * J := by linarith
  choose n₀ hn₀ using fun f => hK₁ F hd (z f) ((C₀ + 1) * J) hH fun i => by linarith [hzC₀ f i]
  choose w₀ hw₀ using fun f i => (hn₀ f).2.1 i
  have h_log_house_bound_2 : ∀ f, log_house (n₀ f) ≤ K₁' * ((C₀ + 1) * J) := fun f =>
    (hn₀ f).2.2.1.trans (mul_le_mul_of_nonneg_right h_k_bound_4 (by positivity))
  obtain ⟨T, ht_def⟩ : ∃ T : ℝ, T = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) := ⟨_, rfl⟩
  have h_bound_23 : 0 ≤ (d : ℝ) * (C₀ * J) := by positivity
  have hKC : 0 ≤ K₁' * ((C₀ + 1) * J) := by positivity
  have valuation_subring_integral_2 : 0 ≤ T := by linarith
  have h_log_bound_15 : ∀ f, log_house (n₀ f) ≤ T := fun f => by linarith [h_log_house_bound_2 f]
  have in_witt_submodule : ∀ f i, log_house (w₀ f i) ≤ T := fun f i => by
    have h := height_div_ineq f_is_additive filtration_shift_parameters (n₀ f) (w₀ f i) (z f i) (C₀ * J) h_nonneg_prod_5 (hzC₀ f i) (hw₀ f i)
    rw [hd'] at h
    linarith [h_log_house_bound_2 f]
  have c0_j_bound : C₀ * J ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  have h_11 : T ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  obtain ⟨n₁, w₁, y, ν, ν', hn₁, hy, hTν, h_8, fiber_product, hΘ, hinf⟩ := h_jacobian_bound F hd J T z β a left_kernel_of_one_minus_eps
    (fun f i => (hzC₀ f i).trans c0_j_bound) (fun f => ⟨(hβ f).1, ((hβ f).2.trans h_nonneg_prod_3).trans c0_j_bound⟩) ha valuation_subring_integral_2 h_11
  obtain ⟨h_common_witness, tower_function_growth_tower_construction, tower_construction_result, -, h_place_height⟩ := common F φ fun f => (β f)⁻¹
  have h_sum_bound_11 : ∑ f, ht (β f)⁻¹ ≤ c * (C₀ * J) := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((filtration_shift_parameters F).1 (β f)).trans_le ((hβ f).2.trans h_nonneg_prod_3)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_c_def_3] at h
    exact h
  have log_house_tower_bound : ∀ f, log_house (tower_function_growth_tower_construction f) ≤ h_b_le_power * J := fun f => by
    have h := (h_place_height f).2
    rw [hd'] at h
    have h2 : 2 * (d : ℝ) * ∑ f, ht (β f)⁻¹ ≤ 2 * d * (c * (C₀ * J)) :=
      mul_le_mul_of_nonneg_left h_sum_bound_11 (by positivity)
    have h3 : h_b_le_power * J = 2 * d * (c * (C₀ * J)) := by rw [b_exists]; ring
    linarith
  have h_w_ne_zero_2 : (h_common_witness : F) ≠ 0 := Nat.cast_ne_zero.2 tower_construction_result.ne'
  obtain ⟨Θ, theta_def⟩ : ∃ Θ : F, Θ = ∑ f, (y f : F) * n₁ f ^ A / β f := ⟨_, rfl⟩
  rw [← theta_def] at hΘ hinf
  obtain ⟨L₀, l0_def⟩ : ∃ L₀ : 𝓞 F, L₀ = ∑ f, y f * n₁ f ^ A * tower_function_growth_tower_construction f := ⟨_, rfl⟩
  obtain ⟨L, hessian_def⟩ : ∃ L : φ → 𝓞 F, L = fun f => n₀ f ^ A * tower_function_growth_tower_construction f := ⟨_, rfl⟩
  have h_l0_eq : (L₀ : F) = h_common_witness * Θ := by
    rw [l0_def, theta_def, Finset.mul_sum]
    simp only [map_sum, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [(h_place_height f).1]
    ring
  have h_val_bound_9 : ∀ f, (L f : F) = (n₀ f : F) ^ A * (h_common_witness * (β f)⁻¹) := fun f => by
    rw [hessian_def]
    simp only [map_mul, map_pow, (h_place_height f).1]
  have l_nonneg : L₀ ≠ 0 := by
    intro h
    apply mul_ne_zero h_w_ne_zero_2 hΘ
    rw [← h_l0_eq, h]
    simp
  have n_nonzero : ∀ f, (n₀ f : F) ≠ 0 := fun f h => (hn₀ f).1 (by exact_mod_cast h)
  have hL : ∀ f, L f ≠ 0 := fun f h => by
    have h' := h_val_bound_9 f
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h, h0] at h'
    exact mul_ne_zero (pow_ne_zero _ (n_nonzero f)) (mul_ne_zero h_w_ne_zero_2 (inv_ne_zero (hβ f).1)) h'.symm
  have h_log_house_bound : log_house L₀ ≤ X₀ * J := by
    have hB : 0 ≤ (nonsingular_jacobian_condition + A * nonsingular_jacobian_condition + h_b_le_power) * J := by positivity
    have h := height_sum_ineq f_is_additive Finset.univ (fun f => y f * n₁ f ^ A * tower_function_growth_tower_construction f) _ hB fun f _ => by
      have h1 := height_mul_le_add_height_inequalities f_is_additive (y f * n₁ f ^ A) (tower_function_growth_tower_construction f)
      have h2 := height_mul_le_add_height_inequalities f_is_additive (y f) (n₁ f ^ A)
      have h3 := height_pow_ineq f_is_additive (n₁ f) A
      have h4 : (A : ℝ) * log_house (n₁ f) ≤ A * (nonsingular_jacobian_condition * J) := mul_le_mul_of_nonneg_left (((hn₁ f).2.1).trans h_8) hA
      have h5 := (hy f).trans fiber_product
      have reduction_coordinate_height_dichotomy := log_house_tower_bound f
      have h7 : (nonsingular_jacobian_condition + A * nonsingular_jacobian_condition + h_b_le_power) * J = nonsingular_jacobian_condition * J + A * (nonsingular_jacobian_condition * J) + h_b_le_power * J := by ring
      linarith
    rw [Finset.card_univ, ← h_c_def_3] at h
    have z_sub_x_ne_zero : X₀ * J = (nonsingular_jacobian_condition + A * nonsingular_jacobian_condition + h_b_le_power) * J + c * J := by rw [h_x_zero_def]; ring
    have h_sub_ne_zero : c ≤ c * J := le_mul_of_one_le_right hc (h_log_d_le_e.trans left_kernel_of_one_minus_eps)
    rw [l0_def]
    linarith
  have h_log_le : ∀ f, log_house (L f) ≤ A * (K₁' * ((C₀ + 1) * J)) + h_b_le_power * J := fun f => by
    have h1 := height_mul_le_add_height_inequalities f_is_additive (n₀ f ^ A) (tower_function_growth_tower_construction f)
    have h2 := height_pow_ineq f_is_additive (n₀ f) A
    have h3 : (A : ℝ) * log_house (n₀ f) ≤ A * (K₁' * ((C₀ + 1) * J)) := mul_le_mul_of_nonneg_left (h_log_house_bound_2 f) hA
    have h4 := log_house_tower_bound f
    rw [hessian_def]
    linarith
  have h_nonneg_prod_4 : 0 ≤ X₀ * J := by positivity
  have h_quotient_eq : discr_log_bound_height_bound_monomial_system F ≤ (X₀ + 1) * J := by linarith
  obtain ⟨U, M, x, hU, hM, h_dep_2, ps_val_galois, hxI, h_eval_eq_zero, hnorm⟩ :=
    h_spectral_bound F hd L₀ L ((X₀ + 1) * J) l_nonneg h_quotient_eq (by linarith)
  have star_map_eq : log_house U ≤ h_k_bound_2 * ((X₀ + 1) * J) := h_dep_2.trans (mul_le_mul_of_nonneg_right k_upper_bound (by positivity))
  have log_house_bound_6 : log_house M ≤ h_k_bound_2 * discr_log_bound_height_bound_monomial_system F := ps_val_galois.trans (mul_le_mul_of_nonneg_right k_upper_bound (by linarith))
  have h_anti_commute : (d * h_k_bound_2 * (X₀ + 1) + h_k_bound_2 + X₀ + 1 + A * K₁' * (C₀ + 1) + h_b_le_power) * J = Y * J := by rw [h_y_def_3]; ring
  have hp1 : 0 ≤ d * h_k_bound_2 * ((X₀ + 1) * J) := by positivity
  have hp2 : 0 ≤ h_k_bound_2 * J := by positivity
  have hp3 : 0 ≤ A * K₁' * ((C₀ + 1) * J) := by positivity
  have nonneg_eight_m0 : 0 ≤ h_b_le_power * J := by positivity
  have hxB : log_house x ≤ Y * J := by
    have h1 := height_mul_ineq f_is_additive x U hU
    rw [mul_comm x U, ← h_eval_eq_zero, hd'] at h1
    have h2 := height_mul_le_add_height_inequalities f_is_additive M L₀
    have h3 : ((d : ℝ) - 1) * log_house U ≤ d * (h_k_bound_2 * ((X₀ + 1) * J)) := by
      have h5 := height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive U
      have reduction_coordinate_height_dichotomy : ((d : ℝ) - 1) * log_house U ≤ (d - 1) * (h_k_bound_2 * ((X₀ + 1) * J)) :=
        mul_le_mul_of_nonneg_left star_map_eq (by linarith)
      have h7 : 0 ≤ h_k_bound_2 * ((X₀ + 1) * J) := by positivity
      linarith
    have h4 : h_k_bound_2 * discr_log_bound_height_bound_monomial_system F ≤ h_k_bound_2 * J := mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps h_upper_bound_6
    linarith
  obtain ⟨g, μ, hxg, hg, hμ⟩ := k_div_r_nonneg F hd L₀ L x (Y * J) l_nonneg (by linarith) (by linarith)
    (fun f => (h_log_le f).trans (by linarith)) hxB hxI
  have fiber_product_construction : (M : F) * Θ = U * (∑ f, (g f : F) * n₀ f ^ A / β f + μ * Θ) := by
    have h := congrArg (fun t : 𝓞 F => (t : F)) h_eval_eq_zero
    simp only [hxg, map_add, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap] at h
    rw [h_l0_eq] at h
    simp only [h_val_bound_9] at h
    have hs : ∑ f, (g f : F) * ((n₀ f : F) ^ A * (h_common_witness * (β f)⁻¹)) = h_common_witness * ∑ f, (g f : F) * n₀ f ^ A / β f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    apply mul_left_cancel₀ h_w_ne_zero_2
    linear_combination h
  obtain ⟨S₁, hS₁⟩ := finite_finitely_many_nonunit_places (fun f => (n₀ f : F)) n_nonzero
  obtain ⟨S₂, hS₂⟩ := finite_finitely_many_nonunit_places β fun f => (hβ f).1
  obtain ⟨S₃, h_product_condition⟩ := finite_finitely_many_nonunit_places (fun _ : Unit => (h_common_witness : F)) fun _ => h_w_ne_zero_2
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S →
      (∀ f, w (n₀ f : F) = 1) ∧ (∀ f, w (β f) = 1) ∧ w (h_common_witness : F) = 1 := by
    refine ⟨S₁ ∪ S₂ ∪ S₃, fun w hw => ?_⟩
    simp only [Finset.mem_union, not_or] at hw
    exact ⟨hS₁ w hw.1.1, hS₂ w hw.1.2, h_product_condition w hw.2 ()⟩
  have h_norm_bound_5 : ∑ᶠ w : FinitePlace F, Real.log (w (L (b w) : F)) = A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) +
      ∑ w ∈ S, Real.log (w (h_common_witness : F)) - ∑ w ∈ S, Real.log (w (β (b w))) := by
    rw [finsupp_sum_eq_finset_sum_height_inequalities (S := S) _ fun w hw => by
      rw [h_val_bound_9, log_place_mul_pow w _ _ _ A (n_nonzero _) h_w_ne_zero_2 (hβ _).1, (hS w hw).1, (hS w hw).2.1, (hS w hw).2.2]
      simp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [h_val_bound_9, log_place_mul_pow w _ _ _ A (n_nonzero _) h_w_ne_zero_2 (hβ _).1]
  have H_product_rule := product F (h_common_witness : F) h_w_ne_zero_2
  rw [finsupp_sum_eq_finset_sum_height_inequalities (S := S) _ fun w hw => by rw [(hS w hw).2.2, Real.log_one]] at H_product_rule
  have habs := absNorm F φ (Ideal.span (insert L₀ (Set.range L))) L
    (fun f => ⟨Ideal.subset_span (Set.mem_insert_of_mem _ ⟨f, rfl⟩), hL f⟩) b
  have hFn := log_sum_lower_bound_height_inequalities S n₀ z b K₁ hb (fun f => (hn₀ f).2.2.2) fun w hw => (hS w hw).1
  rw [← h_c_def_3] at hFn
  have hP : negation_vector (Algebra.norm ℤ L₀) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v (h_common_witness : F)) + ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    rw [norm_val_sum_places f_is_additive L₀ l_nonneg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [h_l0_eq, log_infinite_place_mul v _ _ h_w_ne_zero_2 hΘ]; ring
  have hQR : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have add_order_eq_n : logarithmic_height_sum_diophantine_approximation_framework_2 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    rw [logarithmic_height_sum_diophantine_approximation_framework_2, finsupp_sum_eq_finset_sum_height_inequalities (S := S) _ fun w hw => by rw [(hS w hw).2.1, Real.log_one]]
  have h_discr_nonneg : 0 ≤ discr_log_bound_height_bound_monomial_system F := by linarith
  have hAF : -(A * (c * (K₁' * discr_log_bound_height_bound_monomial_system F))) ≤ A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) := by
    have h1 : c * (K₁ * discr_log_bound_height_bound_monomial_system F) ≤ c * (K₁' * discr_log_bound_height_bound_monomial_system F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_k_bound_4 h_discr_nonneg) hc
    have h2 := mul_le_mul_of_nonneg_left
      (show -(c * (K₁' * discr_log_bound_height_bound_monomial_system F)) ≤ ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) by linarith) hA
    linarith
  have discr_bound_le : quotient_rep * discr_log_bound_height_bound_monomial_system F ≤ h_k_bound_2 * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right k_upper_bound h_discr_nonneg
  have h_deg : ((nonsingular_jacobian_condition : ℝ) + h_k_bound_2 + A * c * K₁') * discr_log_bound_height_bound_monomial_system F ≤ ⌈automorphic_form_group_action_relations⌉₊ * discr_log_bound_height_bound_monomial_system F :=
    mul_le_mul_of_nonneg_right (by linarith) h_discr_nonneg
  have abs_norm_pos : ∀ t : ℝ, t ≤ automorphic_form_group_action_relations → t * J ≤ ⌈automorphic_form_group_action_relations⌉₊ * J := fun t ht => mul_le_mul_of_nonneg_right (ht.trans h_le_ceil) j_squared_eq_neg_one
  have h_nonneg_prod_2 : 0 ≤ Y * J := by positivity
  have h_g_le_n : ∀ f, log_house (g f) ≤ ⌈automorphic_form_group_action_relations⌉₊ * J := fun f => by
    have h2 : dimension_equals_height * (Y * J) ≤ h_dim_bound_3 * (Y * J) := mul_le_mul_of_nonneg_right h_upper_bound_5 h_nonneg_prod_2
    have h3 := abs_norm_pos (h_dim_bound_3 * Y) (by linarith)
    linarith [hg f]
  have h_log_house_bound_17 : log_house μ ≤ ⌈automorphic_form_group_action_relations⌉₊ * J := by
    have h2 : dimension_equals_height * (Y * J) ≤ h_dim_bound_3 * (Y * J) := mul_le_mul_of_nonneg_right h_upper_bound_5 h_nonneg_prod_2
    have h3 := abs_norm_pos (h_dim_bound_3 * Y) (by linarith)
    linarith
  have h_param_8 : log_house U ≤ ⌈automorphic_form_group_action_relations⌉₊ * J := by
    have h3 := abs_norm_pos (h_k_bound_2 * (X₀ + 1)) (by linarith)
    linarith
  have hMN : log_house M ≤ ⌈automorphic_form_group_action_relations⌉₊ * discr_log_bound_height_bound_monomial_system F := log_house_bound_6.trans (mul_le_mul_of_nonneg_right (by linarith) h_discr_nonneg)
  refine ⟨fun f s => cond s (n₁ f) (n₀ f), fun f s i => cond s (w₁ f i) (w₀ f i), y, g, U, M, μ, ν, ν', ?_,
    fun f => ⟨hy f, h_g_le_n f⟩, h_8.trans (abs_norm_pos nonsingular_jacobian_condition (by linarith)), fiber_product.trans (abs_norm_pos nonsingular_jacobian_condition (by linarith)), hU, h_param_8, hM, hMN,
    h_log_house_bound_17, ?_, ?_, ?_⟩
  · intro f s
    cases s
    · exact ⟨(hn₀ f).1, (h_log_bound_15 f).trans hTν, fun i => ⟨hw₀ f i, (in_witt_submodule f i).trans hTν⟩⟩
    · exact hn₁ f
  · simp only [Bool.cond_true]
    rw [← theta_def]
    exact hΘ
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← theta_def]
    exact fiber_product_construction
  · linarith

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
