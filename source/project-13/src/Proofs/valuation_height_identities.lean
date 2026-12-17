import Proofs.chamber_height_bounds
import Proofs.tower_growth_iterate_bounds

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.field_jacobian_criterion_main.finite_place_product_formula column_update_matrix_identities
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

namespace bounded_property_from_hypotheses
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg_height_degree_bounds_3 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_zero_height_function_algebraic_identities : ht (0 : F) = 0 := by simp [ht]

theorem height_one_height_function_algebraic_identities : ht (1 : F) = 0 := by simp [ht]

theorem height_inv_height_function_algebraic_identities (x : F) : ht x⁻¹ = ht x := by rw [ht, ht, Height.logHeight₁_inv]

theorem height_neg_height_function_algebraic_identities (x : F) : ht (-x) = ht x := by rw [ht, ht, Height.logHeight₁_neg]

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem ht_mul_le_valuation_height_bounds_5 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← height_inv_height_function_algebraic_identities y]
  exact ht_mul_le_valuation_height_bounds_5 x y⁻¹

theorem height_add_le_height_function_algebraic_identities (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem height_finset_sum_le_height_function_algebraic_identities {ι : Type} (t : Finset ι) (f : ι → F) :
    ht (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ht (f i) + t.card * Real.log 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [height_zero_height_function_algebraic_identities]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := height_add_le_height_function_algebraic_identities (f a) (∑ i ∈ t, f i)
    push_cast
    linarith

theorem height_pow_le (x : F) (m : ℤ) : ht (x ^ m) ≤ m.natAbs * ht x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [ht_pow]
  · simp [height_inv_height_function_algebraic_identities, ht_pow]

theorem height_nat_le_height_function_algebraic_identities (n : ℕ) : ht (n : F) ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  induction n with
  | zero => simp [height_zero_height_function_algebraic_identities]
  | succ n ih =>
    push_cast
    have := height_add_le_height_function_algebraic_identities (n : F) 1
    rw [height_one_height_function_algebraic_identities] at this
    linarith

theorem height_int_le (n : ℤ) : ht (n : F) ≤ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using height_nat_le_height_function_algebraic_identities (F := F) m
  · simpa [height_neg_height_function_algebraic_identities] using height_nat_le_height_function_algebraic_identities (F := F) m

theorem height_nat_le_log_height_function_algebraic_identities (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    simpa using finite_place_rational_bounded w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  have boolean_component_weight (v : InfinitePlace F) : v (n : F) = n := by simp
  simp only [hfin, finsum_zero, add_zero, boolean_component_weight, Real.log_of_nat_eq_posLog]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ hd.ne']

theorem posLog_max_one {a : ℝ} (ha : 0 ≤ a) : Real.posLog (max 1 a) = Real.posLog a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff, abs_of_nonneg ha]
    exact h
  · rw [max_eq_right h]

theorem height_bound_from_places_height_function_algebraic_identities {x u : F} {B : ℝ} (hu : u ≠ 0) (hB : 0 ≤ B)
    (hinf : ∀ w : InfinitePlace F, w x ≤ Real.exp B)
    (hfin : ∀ w : FinitePlace F, w x ≤ max 1 (w u⁻¹)) : ht x ≤ B + ht u := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) ≤ finrank ℚ F * B := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * B :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            ((Real.posLog_le_posLog (by linarith [apply_nonneg v x]) (hinf v)).trans
              (by rw [Real.posLog_eq_log
                    (by rw [abs_of_pos (Real.exp_pos B)]; exact Real.one_le_exp hB),
                Real.log_exp])) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hsum]
  have hle : ∀ w : FinitePlace F, Real.posLog (w x) ≤ Real.posLog (w u⁻¹) := fun w =>
    (Real.posLog_le_posLog (by linarith [apply_nonneg w x]) (hfin w)).trans
      (le_of_eq (posLog_max_one (apply_nonneg w _)))
  have hg : (fun w : FinitePlace F => Real.posLog (w u⁻¹)).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hu)).subset fun w hw => ?_
    intro h1
    apply hw
    simp only [h1, Real.posLog_one]
  have hf : (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
    refine hg.subset fun w hw => ?_
    intro h0
    apply hw
    exact le_antisymm (h0 ▸ hle w) Real.posLog_nonneg
  have hF := finsum_le_finsum hf hg hle
  have hU : ∑ᶠ w : FinitePlace F, Real.posLog (w u⁻¹) ≤ Height.logHeight₁ u⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v u⁻¹) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    linarith
  rw [← height_inv_height_function_algebraic_identities u, ht, ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne',
    NumberField.logHeight₁_eq]
  linarith

theorem iterated_function_inequalities (hF : good_function_property_number_field_approximation_and_witt_vectors) (g : ℕ) :
    1000 ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g ∧ g ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g ∧ step_three 0 1 ((g + 1) ^ 3) ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g ∧
      ((tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g) ^ 16 ≤ step_three 0 2 g := by
  obtain ⟨h_growth_axioms, -, analyticity_hyp⟩ := hF 0
  obtain ⟨hmono, house_pow_le_pow_house, hmul, -⟩ := analyticity_hyp (tower_growth_function_number_field_approximation_and_witt_vectors 0) h_growth_axioms
  have hQ : ∀ i j, i ≤ j → (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[i] g ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[j] g := fun i j h =>
    hmono i j g g h le_rfl
  have hsq : ∀ i x, x ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[i] g → x ^ 2 ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[i + 1] g := fun i x hx => by
    have h := (hmul i g x x hx hx).1
    have : x ^ 2 ≤ 1000 * (x + x + x * x + 1) := by nlinarith
    exact this.trans h
  have h_finrank_bound_3 : 1000 ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[1] g := by
    have h := (hmul 0 g 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
    have e : 1000 * (0 + 0 + 0 * 0 + 1) = 1000 := by norm_num
    rw [e] at h
    exact h
  have h_poly_ineq : (g + 1) ^ 3 ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[1] g := by
    refine house_pow_le_pow_house 0 g (g + 1) 3 ?_ (by norm_num)
    rw [Function.iterate_zero, id]
    omega
  have hH : step_three 0 1 ((g + 1) ^ 3) ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g := by
    calc step_three 0 1 ((g + 1) ^ 3) = (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] ((tower_growth_function_number_field_approximation_and_witt_vectors 0)^[1] g) := hmono _ _ _ _ le_rfl h_poly_ineq
      _ = (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9 + 1] g := (Function.iterate_add_apply _ 9 1 g).symm
  refine ⟨h_finrank_bound_3.trans (hQ 1 10 (by norm_num)), hQ 0 10 (by norm_num), hH, ?_⟩
  have pow_k_eq_16 := hsq 13 _ (hsq 12 _ (hsq 11 _ (hsq 10 _ le_rfl)))
  have e : ((tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g) ^ 16 = (((((tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  exact pow_k_eq_16.trans (hQ 14 81 (by norm_num))

omit [NumberField F] in
theorem nat_ceil_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (⌈a / b⌉₊ : ℝ) * b ≤ a + b := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp [ha]
  · have := Nat.ceil_lt_add_one (div_nonneg ha hb)
    calc (⌈a / b⌉₊ : ℝ) * b ≤ (a / b + 1) * b := mul_le_mul_of_nonneg_right this.le hb
      _ = a + b := by field_simp

theorem matrix_height_bound_height_function_algebraic_identities (hQ : height_growth_bound_algebraic_independence_bounding (step_three 0 1)) (h_irreducible_decomp : irreducible_decomposition) {n : ℕ} {ι : Type}
    [Fintype ι] (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ l k, ht (M l k) ≤ B) :
    (∀ l i, ht ((choose_lu_decomposition M τ).1 l i) ≤ step_three 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B) ∧
      ∀ i k, ht ((choose_lu_decomposition M τ).2 i k) ≤ step_three 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := by
  have hG : (0 : ℝ) ≤ step_three 0 1 ((n + 1) ^ 2) := Nat.cast_nonneg _
  have hsum : ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ card ι * n * B := by
    calc ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ ∑ _q : ι × Fin n, B :=
          Finset.sum_le_sum fun q _ => hM q.1 q.2
      _ = card ι * n * B := by simp [Fintype.card_prod]
  have hquot : ∀ x : F, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) x →
      ht x ≤ step_three 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := fun x hx =>
    ((hQ _ F (ι × Fin n) _ x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hG)).trans
      (le_add_of_nonneg_right hB)
  have h_nonvanishing : (0 : ℝ) ≤ 1 + card ι * n * B := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card ι)) (Nat.cast_nonneg n)) hB
    linarith
  have ideal_restriction_norm_bound : ∀ x : F, ht x ≤ B → ht x ≤ step_three 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B :=
    fun x hx => hx.trans (le_add_of_nonneg_left (mul_nonneg hG h_nonvanishing))
  unfold choose_lu_decomposition
  split_ifs with h
  · obtain ⟨Y, B', h_y_b⟩ := h_irreducible_decomp F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
      bounded_lu_decomposition M τ p.1 p.2) ⟨(Y, B'), h_y_b⟩
    exact ⟨fun l i => hquot _ (hF.2.2.2.1 l i), fun i k => hquot _ (hF.2.2.2.2.1 i k)⟩
  · refine ⟨fun l i => ideal_restriction_norm_bound _ (hM l i), fun i k => ideal_restriction_norm_bound _ ?_⟩
    change ht ((1 : Matrix (Fin n) (Fin n) F) i k) ≤ B
    rw [Matrix.one_apply]
    split_ifs <;> simp [height_one_height_function_algebraic_identities, height_zero_height_function_algebraic_identities, hB]

theorem height_bound_of_pairwise_bilinear {ι : Type} [Fintype ι] [DecidableEq ι] {κ : monomial_kind ι} {u : F} {W : ℕ}
    (hu : u ≠ 0) (h_witness_3 : κ.bounded_error_term W) (a b : ι) : ht (place_transition_matrix κ u a b) ≤ ht u + 2 * W := by
  have hu0 := ht_nonneg_height_degree_bounds_3 u
  have he : ∀ l, ht (κ.e l : F) ≤ W := fun l =>
    (height_int_le _).trans (by exact_mod_cast h_witness_3.1 l)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have house_one_le_one_house_function_and_theta_polynomials : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ ht u + 2 * W := by
    rintro x (rfl | rfl) <;> simp [height_zero_height_function_algebraic_identities, height_one_height_function_algebraic_identities] <;> positivity
  by_cases hk : κ.kind = 1
  · have hM := column_update_matrix_inverse (Int.cast_ne_zero.2 (h_witness_3.2.2 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, column_update_matrix,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · linarith [ht_div_le u (κ.e κ.i₀ : F), he κ.i₀]
    · linarith [ht_div_le (-(κ.e a : F)) (κ.e κ.i₀ : F), height_neg_height_function_algebraic_identities (κ.e a : F), he a, he κ.i₀]
    · rw [Matrix.one_apply]
      exact house_one_le_one_house_function_and_theta_polynomials _ (by split_ifs <;> simp)
  · simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.one_apply]
    exact house_one_le_one_house_function_and_theta_polynomials _ (by split_ifs <;> simp)

variable {s r : ℕ} {φ : Type}

theorem log_term_bounds (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (left_kernel_of_one_minus_eps : 0 ≤ d.J) (opaque_proposition_trivial_proof : 1 ≤ 10 * (d.K : ℝ) * d.T) :
    0 ≤ d.log_threshold ∧ d.log_threshold ≤ d.J + Real.log 2 := by
  have hy0 : 0 ≤ d.J / (10 * d.K * d.T) := div_nonneg left_kernel_of_one_minus_eps (by linarith)
  have h_alg_map_mem : d.J / (10 * d.K * d.T) ≤ d.J := div_le_self left_kernel_of_one_minus_eps opaque_proposition_trivial_proof
  have hpos : 0 < d.loc_scale := Nat.ceil_pos.2 (Real.exp_pos _)
  have hle : (d.loc_scale : ℝ) ≤ 2 * Real.exp (d.J / (10 * d.K * d.T)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (d.J / (10 * d.K * d.T))).le
    have h2 := Real.one_le_exp hy0
    unfold data_bundle_witt_vector_valuation_filtration_3.loc_scale
    linarith
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  unfold data_bundle_witt_vector_valuation_filtration_3.log_threshold
  calc Real.log d.loc_scale ≤ Real.log (2 * Real.exp (d.J / (10 * d.K * d.T))) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = Real.log 2 + d.J / (10 * d.K * d.T) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ d.J + Real.log 2 := by linarith

theorem height_bound_power_size (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (b : Bool) (j : ℕ) (k : Fin (s + r)) {Λ : ℝ}
    (hΛ : ∀ a, d.L a ≤ Λ) (h_norm_nonzero : 0 ≤ Λ) (hS : 0 ≤ d.log_threshold) :
    ht (d.inverse_flag b ^ d.size j k) ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.log_threshold := by
  have linear_le_tower : 0 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  cases b
  · simp only [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, Bool.false_eq_true, ↓reduceIte, one_pow, height_one_height_function_algebraic_identities]
    linarith
  · simp only [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, ↓reduceIte]
    rw [ht_pow, height_inv_height_function_algebraic_identities]
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ht (d.loc_scale : F) ≤ d.log_threshold := height_nat_le_log_height_function_algebraic_identities (F := F) d.loc_scale
    have log_height_upper_bound_height_bounds_and_monotonicity : (d.size j k : ℝ) * d.log_threshold ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.log_threshold := by
      unfold data_bundle_witt_vector_valuation_filtration_3.size
      split_ifs with h
      · refine (nat_ceil_mul_le (add_nonneg (le_max_right _ _) linear_le_tower) hS).trans ?_
        have := max_le (hΛ ⟨k, h.2⟩) h_norm_nonzero
        linarith
      · exact (nat_ceil_mul_le linear_le_tower hS).trans (by linarith)
    calc (d.size j k : ℝ) * ht (d.loc_scale : F) ≤ d.size j k * d.log_threshold :=
          mul_le_mul_of_nonneg_left eval2_homogeneous_scaling_compatible_embedding_lifting (Nat.cast_nonneg _)
      _ ≤ _ := log_height_upper_bound_height_bounds_and_monotonicity

theorem height_bound_nu_entry (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hν : ∀ l a, ht (d.ν l a) ≤ B) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.param_matrix π j l k) ≤ B := by
  unfold data_bundle_witt_vector_valuation_filtration_3.param_matrix
  split_ifs
  · exact hν _ _
  · rwa [height_one_height_function_algebraic_identities]
  · rwa [height_zero_height_function_algebraic_identities]

theorem height_bound_composite_entry (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (ch : combinatorial_data_witt_vector_valuation_filtration_3 s r φ)
    (κ : monomial_kind (Fin s ⊕ Fin r)) (j : ℕ) {term_index_type cartan_matrix_val is_good_bilinear_set : ℝ} (h_cartan_matrix_nonneg : 0 ≤ cartan_matrix_val)
    (hs : ∀ a b, ht (place_transition_matrix κ (d.u κ.real) a b) ≤ term_index_type) (hν : ∀ l a, ht (d.ν l a) ≤ cartan_matrix_val)
    (boolean_component_weight : ∀ k, ht (d.inverse_flag κ.real ^ d.size j k) ≤ is_good_bilinear_set) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.reduction_matrix ch κ j l k) ≤ (s + r) * (term_index_type + cartan_matrix_val + Real.log 2) + is_good_bilinear_set := by
  unfold data_bundle_witt_vector_valuation_filtration_3.reduction_matrix
  rw [Matrix.mul_diagonal]
  refine (ht_mul_le_valuation_height_bounds_5 _ _).trans (add_le_add ?_ (boolean_component_weight k))
  rw [Matrix.mul_apply]
  refine (height_finset_sum_le_height_function_algebraic_identities _ _).trans ?_
  have h : ∑ m, ht (place_transition_matrix κ (d.u κ.real) l m * d.param_matrix (ch.π j) j m k) ≤
      ∑ _m : Fin s ⊕ Fin r, (term_index_type + cartan_matrix_val) := Finset.sum_le_sum fun m _ =>
    (ht_mul_le_valuation_height_bounds_5 _ _).trans (add_le_add (hs l m) (height_bound_nu_entry d _ j h_cartan_matrix_nonneg hν m k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith

theorem inverse_matrix_entry_height_bound {ι : Type} [Fintype ι] [DecidableEq ι] {m K D W : ℕ} {x : ι → F} {J : ℝ}
    {u : Bool → F} {infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι} {κ₁ : FinitePlace F → monomial_kind ι}
    {S : Finset (FinitePlace F)} {V : Matrix (Fin m) ι F} {ν : Matrix ι (Fin m) F}
    {L : Fin m → ℝ} (hK : auxiliary_height_condition_witt_vector_valuation_filtration_3 K D W x J u infinite_place_coefficient_data κ₁ S)
    (hMin : reduction_data_condition x V (fun w => place_transition_matrix (κ₁ w) (u false)) ν L) (hL : ∀ a, 0 ≤ L a)
    (l : ι) (a : Fin m) : ht (ν l a) ≤ L a + ht (u false) := by
  obtain ⟨hu, -, hfin, -⟩ := hK
  have hu0 := (hu false).1
  refine height_bound_from_places_height_function_algebraic_identities hu0 (hL a) (fun w => (hMin.2.2.1 l a).2 w) fun w => ?_
  obtain ⟨h_witness_3, -, -, -, -, -⟩ := hfin w
  have hΦ : ∀ i, w ((place_transition_matrix (κ₁ w) (u false) * ν) i a) ≤ 1 := fun i => (hMin.2.2.1 i a).1 w
  by_cases hk : (κ₁ w).kind = 1
  · have hM := column_update_matrix_inverse
      (Int.cast_ne_zero.2 (h_witness_3.2.2 hk) : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0) hu0
    have hs : place_transition_matrix (κ₁ w) (u false) = column_update_matrix (κ₁ w).i₀ (κ₁ w).e (u false) := by
      simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    rw [hs] at hΦ
    have hν : ν = Matrix.updateCol 1 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) *
        (column_update_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν) := by
      rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
    have hl : ν l a = (if l = (κ₁ w).i₀ then 0 else
        (column_update_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν) l a) +
        ((κ₁ w).e l : F) / u false * (column_update_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν)
            (κ₁ w).i₀ a := by
      conv_lhs => rw [hν]
      exact identity_update_col_mulVec _ _ (fun i =>
          (column_update_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν) i a) l
    rw [hl]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · split_ifs
      · simp
      · exact hΦ l
    · rw [map_mul, map_div₀, div_eq_mul_inv, ← map_inv₀]
      calc w ((κ₁ w).e l : F) * w (u false)⁻¹ *
            w ((column_update_matrix (κ₁ w).i₀ (κ₁ w).e (u false) * ν) (κ₁ w).i₀ a)
          ≤ 1 * w (u false)⁻¹ * 1 := by
            gcongr
            · exact finite_place_rational_bounded w _
            · exact hΦ _
        _ = w (u false)⁻¹ := by ring
  · have hs : place_transition_matrix (κ₁ w) (u false) = 1 := by simp [place_transition_matrix, hk]
    rw [hs] at hΦ
    simpa using (hΦ l).trans (le_max_left _ _)

omit [NumberField F] in
theorem factor_1000_le_N {N J : ℝ} (hN : 1000 ≤ N) (left_kernel_of_one_minus_eps : 0 ≤ J) (a : ℕ) :
    1000 * (N ^ a * J) ≤ N ^ (a + 1) * J := by
  have h0 : 0 ≤ N ^ a * J := mul_nonneg (pow_nonneg (by linarith) a) left_kernel_of_one_minus_eps
  rw [pow_succ, mul_comm (N ^ a) N, mul_assoc]
  exact mul_le_mul_of_nonneg_right hN h0

end bounded_property_from_hypotheses
open bounded_property_from_hypotheses

theorem main_theorem_6 : bounded_property_from_hypotheses := by
  intro hF hQ h_irreducible_decomp F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨hk, hs, -, hK, h_d_in_adjoin, -, hKW, -, -, h_first, -, -, left_kernel_of_one_minus_eps, hsum, -, h_integrality_prop, h_sum_bound_4, hMin, hL, -⟩ := hP
  obtain ⟨h_finrank_bound_3, h_g_le_n, hHN, three_n_le_gn⟩ := iterated_function_inequalities hF g
  generalize (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[10] g = ceiling_of_N at h_finrank_bound_3 h_g_le_n hHN three_n_le_gn
  obtain ⟨N, card_def_2⟩ : ∃ N : ℝ, N = ceiling_of_N := ⟨_, rfl⟩
  have hN : (1000 : ℝ) ≤ N := by rw [card_def_2]; exact_mod_cast h_finrank_bound_3
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hG : N ^ 16 ≤ (step_three 0 2 g : ℝ) := by rw [card_def_2]; exact_mod_cast three_n_le_gn
  have d_k_le_g : d.K ≤ g := (Nat.lt_pow_self (by omega : 1 < d.K + 1)).le.trans (hKW.trans h_first)
  have hKN : (d.K : ℝ) ≤ N := by rw [card_def_2]; exact_mod_cast d_k_le_g.trans h_g_le_n
  have h_size_component : (d.W : ℝ) ≤ N := by rw [card_def_2]; exact_mod_cast h_first.trans h_g_le_n
  have hnN : (s : ℝ) + r ≤ N := by rw [card_def_2]; exact_mod_cast (hK.trans d_k_le_g).trans h_g_le_n
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ s + r := add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg r)
  have hsN : (s : ℝ) ≤ N := by
    have : (s : ℝ) ≤ s + r := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have threshold_le_n : (step_three 0 1 ((g + 1) ^ 3) : ℝ) ≤ N := by rw [card_def_2]; exact_mod_cast hHN
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfe : 0 ≤ height_offset F := by
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have h2 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg hD') (Nat.cast_nonneg _)
    unfold height_offset
    positivity
  have hc1 : 1 ≤ conductor_sum c := by
    have h : 0 ≤ ∑ i, ht (c i) := Finset.sum_nonneg fun i _ => ht_nonneg_height_degree_bounds_3 (c i)
    unfold conductor_sum
    linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ step_three 0 2 g := le_trans (one_le_pow₀ hN1) hG
  have h_extra_3 : conductor_sum c + height_offset F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) wronskian_valuation_bounds_2) left_kernel_of_one_minus_eps
  have hJ1 : 1 ≤ d.J := by linarith
  have j_squared_eq_neg_one : 0 ≤ d.J := by linarith
  have hst : ∀ a b : ℕ, a + 1 = b → 1000 * (N ^ a * d.J) ≤ N ^ b * d.J := fun a b h =>
    h ▸ factor_1000_le_N hN j_squared_eq_neg_one a
  have hmo : ∀ {a b : ℕ}, a ≤ b → N ^ a * d.J ≤ N ^ b * d.J := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 h) j_squared_eq_neg_one
  have hP0 : ∀ a : ℕ, 0 ≤ N ^ a * d.J := fun a => mul_nonneg (pow_nonneg valuation_bound_submodule_2 a) j_squared_eq_neg_one
  have h_j_le_integral : ∀ a : ℕ, d.J ≤ N ^ a * d.J := fun a => by simpa using hmo (Nat.zero_le a)
  have hxs : ∑ l, ht (d.x l) ≤ N ^ 1 * d.J :=
    hsum.trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKN j_squared_eq_neg_one)
  have hx : ∀ l, ht (d.x l) ≤ N ^ 1 * d.J := fun l =>
    (Finset.single_le_sum (fun i _ => ht_nonneg_height_degree_bounds_3 (d.x i)) (Finset.mem_univ l)).trans hxs
  have hu : ∀ a, ht (d.u a) ≤ N ^ 2 * d.J := by
    intro a
    have h := (h_sum_bound_4.1 a).2
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right hKN j_squared_eq_neg_one
    have e : (6 * (d.K : ℝ) + 1) * d.J = 6 * (d.K * d.J) + d.J := by ring
    linarith [hst 1 2 rfl, hP0 1, h_j_le_integral 1]
  have h_decomp_component : ∀ a l, ht (V a l) ≤ N ^ 3 * d.J := by
    intro a l
    have hq := hQ _ F _ _ _ (h_integrality_prop a l)
    rw [Fintype.sum_sum_type] at hq
    simp only [Sum.elim_inl, Sum.elim_inr] at hq
    have hc : 1 + ∑ i, ht (c i) ≤ d.J := by unfold conductor_sum at h_extra_3; linarith
    have hB : 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) ≤ N ^ 1 * d.J + N ^ 1 * d.J := by
      linarith [h_j_le_integral 1]
    have h0 : 0 ≤ 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (d.x i)]
    have h1 := mul_le_mul threshold_le_n hB h0 valuation_bound_submodule_2
    have h2 : N * (N ^ 1 * d.J + N ^ 1 * d.J) = 2 * (N ^ 2 * d.J) := by ring
    linarith [hst 2 3 rfl, hP0 2]
  have hlc : ∀ l b, ht (scaled_matrix_by_vector d.x V l b) ≤ N ^ 4 * d.J := fun l b => by
    have := ht_div_le (V b l) (d.x l)
    unfold scaled_matrix_by_vector
    linarith [h_decomp_component b l, hx l, hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hP0 3]
  have l_pos : ∀ a, 0 ≤ d.L a := fun a =>
    le_trans (div_nonneg j_squared_eq_neg_one (Nat.cast_nonneg k)) (hL a).le
  have h_good_structure_bound : ∀ a, d.L a ≤ N ^ 7 * d.J := by
    intro a
    have h := hMin.2.2.2.1 a
    have hs1 : ∀ l, ∑ b, ht (scaled_matrix_by_vector d.x V l b) ≤ N * (N ^ 4 * d.J) := fun l =>
      (Finset.sum_le_sum fun b _ => hlc l b).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsN (hP0 4))
    have pfaffian_as_determinant_of_submatrix : ∑ l, ∑ b, ht (scaled_matrix_by_vector d.x V l b) ≤ N * (N * (N ^ 4 * d.J)) :=
      (Finset.sum_le_sum fun l _ => hs1 l).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right hnN (mul_nonneg valuation_bound_submodule_2 (hP0 4)))
    have nonzero_weight_existence_main_implication_chains_2 : N * (N * (N ^ 4 * d.J)) = N ^ 6 * d.J := by ring
    linarith [hst 6 7 rfl, h_j_le_integral 6, hP0 6]
  have hν : ∀ l a, ht (d.ν l a) ≤ N ^ 8 * d.J := fun l a => by
    have := inverse_matrix_entry_height_bound h_sum_bound_4 hMin l_pos l a
    linarith [h_good_structure_bound a, hu false, hmo (show 2 ≤ 7 by norm_num), hst 7 8 rfl, hP0 7]
  have opaque_proposition_trivial_proof : 1 ≤ 10 * (d.K : ℝ) * d.T := by
    have h1 : (1 : ℝ) ≤ d.K := by exact_mod_cast (show 1 ≤ d.K by omega)
    have h2 : (1 : ℝ) ≤ d.T := by exact_mod_cast (show 1 ≤ d.T by omega)
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    linarith
  obtain ⟨hS0, hS1⟩ := log_term_bounds d j_squared_eq_neg_one opaque_proposition_trivial_proof
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have boolean_component_weight : ∀ b, ht (d.inverse_flag b) ≤ N ^ 1 * d.J := by
    intro b
    cases b
    · simp only [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, Bool.false_eq_true, ↓reduceIte, height_one_height_function_algebraic_identities]; exact hP0 1
    · simp only [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, ↓reduceIte, height_inv_height_function_algebraic_identities]
      have := height_nat_le_log_height_function_algebraic_identities (F := F) d.loc_scale
      have : Real.log d.loc_scale = d.log_threshold := rfl
      linarith [h_j_le_integral 0, hst 0 1 rfl, hP0 0]
  have hvp : ∀ b j ceil_t_pow, ht (d.inverse_flag b ^ d.size j ceil_t_pow) ≤ N ^ 8 * d.J := by
    intro b j ceil_t_pow
    have h := height_bound_power_size d b j ceil_t_pow h_good_structure_bound (hP0 7) hS0
    have hsq : (((s + r) ^ 2 : ℕ) : ℝ) ≤ N ^ 2 := by
      push_cast; exact pow_le_pow_left₀ quadratic_form_real_part_nonnegativity hnN 2
    have h2 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ N ^ 2 * d.J :=
      mul_le_mul hsq (linear_le_tower.trans hJ1) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hmo (show 2 ≤ 7 by norm_num), h_j_le_integral 7, hst 7 8 rfl, hP0 7]
  have hsF : ∀ f a b, ht (place_transition_matrix (ch.shape f) (d.u (ch.shape f).real) a b) ≤ N ^ 3 * d.J := by
    intro f a b
    have := height_bound_of_pairwise_bilinear (h_sum_bound_4.1 (ch.shape f).real).1 (hC.1 f) a b
    have inv_decomp_hypotheses : 2 * (d.W : ℝ) ≤ 2 * (N ^ 1 * d.J) := by
      have h := mul_le_mul_of_nonneg_right h_size_component j_squared_eq_neg_one
      have h' : (d.W : ℝ) ≤ d.W * d.J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
      linarith
    linarith [hu (ch.shape f).real, hmo (show 1 ≤ 2 by norm_num), hst 2 3 rfl, hP0 2]
  have hM : ∀ f j l ceil_t_pow, ht (d.reduction_matrix ch (ch.shape f) j l ceil_t_pow) ≤ N ^ 10 * d.J := by
    intro f j l ceil_t_pow
    have h := height_bound_composite_entry d ch (ch.shape f) j (hP0 8) (hsF f) hν (hvp _ j) l ceil_t_pow
    have hB : N ^ 3 * d.J + N ^ 8 * d.J + Real.log 2 ≤ 3 * (N ^ 8 * d.J) := by
      linarith [hmo (show 3 ≤ 8 by norm_num), h_j_le_integral 8]
    have h1 := mul_le_mul hnN hB (by linarith [hP0 3, hP0 8, h_log_two_nonneg]) valuation_bound_submodule_2
    have bilinear_vanishing_main_implication : N * (3 * (N ^ 8 * d.J)) = 3 * (N ^ 9 * d.J) := by ring
    linarith [hmo (show 8 ≤ 9 by norm_num), hst 9 10 rfl, hP0 9]
  have hfac : ∀ f (j : ℕ), (∀ l i, ht ((d.step_decomposition_threshold_weight_reduction_data ch f j).1 l i) ≤ N ^ 14 * d.J) ∧
      ∀ i ceil_t_pow, ht ((d.step_decomposition_threshold_weight_reduction_data ch f j).2 i ceil_t_pow) ≤ N ^ 14 * d.J := by
    intro f j
    have h := matrix_height_bound_height_function_algebraic_identities hQ h_irreducible_decomp (d.reduction_matrix ch (ch.shape f) j)
      (ch.order f (Fin.ofNat _ j)) (hP0 10) (hM f j)
    have hlv : (step_three 0 1 ((s + r + 1) ^ 2) : ℝ) ≤ N := by
      refine le_trans ?_ threshold_le_n
      have : (s + r + 1) ^ 2 ≤ (g + 1) ^ 3 := by
        have h1 : s + r + 1 ≤ g + 1 := by omega
        calc (s + r + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast ((hF 0).2.2 (tower_growth_function_number_field_approximation_and_witt_vectors 0) (hF 0).1).1 (9 ^ 1) (9 ^ 1) _ _ le_rfl this
    have hcard : (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
        N ^ 12 * d.J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      have := mul_le_mul (mul_le_mul hnN hnN quadratic_form_real_part_nonnegativity valuation_bound_submodule_2) (le_refl (N ^ 10 * d.J))
        (hP0 10) (mul_nonneg valuation_bound_submodule_2 valuation_bound_submodule_2)
      have e : N * N * (N ^ 10 * d.J) = N ^ 12 * d.J := by ring
      linarith
    have hB : (step_three 0 1 ((s + r + 1) ^ 2) : ℝ) *
        (1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J)) + N ^ 10 * d.J ≤
        N ^ 14 * d.J := by
      have h1 : 1 + (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
          2 * (N ^ 12 * d.J) := by linarith [h_j_le_integral 12, hP0 12]
      have hc0 : (0 : ℝ) ≤ 1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card (Fin s ⊕ Fin r)))
          (Nat.cast_nonneg (s + r))) (hP0 10)
        linarith
      have h2 := mul_le_mul hlv h1 hc0 valuation_bound_submodule_2
      have e : N * (2 * (N ^ 12 * d.J)) = 2 * (N ^ 13 * d.J) := by ring
      linarith [hmo (show 10 ≤ 13 by norm_num), hst 13 14 rfl, hP0 13]
    unfold data_bundle_witt_vector_valuation_filtration_3.step_decomposition_threshold_weight_reduction_data
    exact ⟨fun l i => (h.1 l i).trans hB, fun i ceil_t_pow => (h.2 i ceil_t_pow).trans hB⟩
  have key : ∀ a : ℕ, a ≤ 14 → ∀ y : F, ht y ≤ N ^ a * d.J → ht y ≤ step_three 0 2 g * d.J :=
    fun a ha y hy => hy.trans ((hmo (ha.trans (by norm_num : 14 ≤ 16))).trans
      (mul_le_mul_of_nonneg_right hG j_squared_eq_neg_one))
  refine ⟨fun l => ⟨key 1 (by norm_num) _ (hx l), fun ceil_t_pow => key 8 (by norm_num) _ (hν l ceil_t_pow)⟩,
    fun a => ⟨key 2 (by norm_num) _ (hu a), key 1 (by norm_num) _ (boolean_component_weight a)⟩, fun j f i => ?_⟩
  have h_witness_3 := hC.1 f
  have hu' : ∀ l, ht (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)) ≤ N ^ 4 * d.J := by
    intro l
    have h1 := ht_mul_le_valuation_height_bounds_5 (d.x l) (d.u (ch.shape f).real ^ (-(ch.shape f).e l))
    have h2 := height_pow_le (d.u (ch.shape f).real) (-(ch.shape f).e l)
    have h3 : ((-(ch.shape f).e l).natAbs : ℝ) ≤ N := by
      rw [Int.natAbs_neg]; exact le_trans (by exact_mod_cast h_witness_3.1 l) h_size_component
    have h4 := mul_le_mul h3 (hu (ch.shape f).real) (ht_nonneg_height_degree_bounds_3 _) valuation_bound_submodule_2
    have eval_rename_sum_inr_eq_aeval_map : N * (N ^ 2 * d.J) = N ^ 3 * d.J := by ring
    linarith [hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hx l, hP0 3]
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · refine key 2 (by norm_num) _ ?_
    simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way] using hu (ch.shape f).real
  · refine key 4 (by norm_num) _ ?_
    simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way] using hu' l
  · refine key 5 (by norm_num) _ ?_
    simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, Sum.elim_inl, Sum.elim_inr]
    refine (ht_div_le _ _).trans ?_
    have h1 : ht (d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0)) ≤
        N ^ 2 * d.J := by
      split_ifs
      · rw [pow_one]; exact hu _
      · rw [pow_zero, height_one_height_function_algebraic_identities]; exact hP0 2
    linarith [hu' l, hmo (show 2 ≤ 4 by norm_num), hst 4 5 rfl, hP0 4]
  · refine key 14 le_rfl _ ?_
    simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact (hfac f _).1 _ _
    · rw [height_zero_height_function_algebraic_identities]; exact hP0 14
  · refine key 14 le_rfl _ ?_
    simp only [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [height_zero_height_function_algebraic_identities]; exact hP0 14
    · exact (hfac f _).1 _ _
  · refine key 1 (by norm_num) _ ?_
    simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way] using boolean_component_weight (ch.shape f).real
  · refine key 14 le_rfl _ ?_
    simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map, data_bundle_witt_vector_valuation_filtration_3.build_chain_data, data_bundle_witt_vector_valuation_filtration_3.sum_elim_three_way] using (hfac f _).2 q.1 q.2

end bounded_height_framework.witt_vector_valuation_filtration
