module
public import Proofs.bounded_expression_complexity

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds Finset valuation_height_bounds_4.heights_valuations_kahler.bounded_expression_complexity_2

section approximation_condition_weighted_triple_approximation
variable {G : ℕ → ℕ}

private def bound_factor_a (g : ℕ) : ℕ := 3 * (g.factorial * (g * (g + 3) + 3) + 1)

private def bound_factor_b (g : ℕ) : ℕ := g * (g + 5) + 4

private def bound_factor_c (g : ℕ) : ℕ := (g + 1) ^ 2 * (bound_factor_a g + 6)

private def aux_bound_g_D (g D : ℕ) : ℕ :=
  2 * ((2 * D).factorial + 1) + (bound_factor_c g * bound_factor_b g) ^ (4 ^ (2 * D))

private def aux_product_g_D (g D : ℕ) : ℕ :=
  D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (aux_bound_g_D g D + 3)) ^ D + 1) + 1

private lemma chain_antitone (g X : ℕ) (hX : bound_factor_c g ≤ X) (h1 : 1 ≤ X) :
    (g + 1) * ((g + 1) * (bound_factor_a g + 2 * X ^ 3 + 1) + 1 + 1) + 1 ≤ X ^ 4 := by
  have hY : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ h1
  unfold bound_factor_c at hX
  generalize hS : bound_factor_a g = S at hX ⊢
  have ha : 1 ≤ g + 1 := by omega
  generalize g + 1 = a at ha hX ⊢
  generalize hY' : X ^ 3 = Y at hY
  have four_a_sq_bound : X ^ 4 = X * Y := by rw [← hY']; ring
  rw [four_a_sq_bound]
  have e1 : S + 2 * Y + 4 ≤ (S + 6) * Y := by nlinarith
  have e2 : a * (a * (S + 2 * Y + 1) + 1 + 1) + 1 ≤ a ^ 2 * (S + 2 * Y + 4) := by nlinarith
  have eval_rename_sum_inr_eq_aeval_map : a ^ 2 * (S + 2 * Y + 4) ≤ a ^ 2 * ((S + 6) * Y) := Nat.mul_le_mul_left _ e1
  have bounded_rational_projection_from_linear_map : a ^ 2 * ((S + 6) * Y) ≤ X * Y := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hX
  omega

private lemma iterate_geq_self (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private lemma iterate_monotone_heights_valuations_kahler_2 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : Monotone fun i => G^[i] b :=
  monotone_nat_of_le_succ fun i => by
    simp only [Function.iterate_succ_apply']
    exact iterate_geq_self hG _

private lemma iterate_le_of_le_earlier (hG : good_function_structure_probabilistic_independence_bounds G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_monotone_heights_valuations_kahler_2 hG b hij)

private lemma pow_le_G_of_le_B (hG : good_function_structure_probabilistic_independence_bounds G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x ^ y ≤ G B :=
  calc x ^ y ≤ (B + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma mul_le_G_of_le_B (hG : good_function_structure_probabilistic_independence_bounds G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x * y ≤ G B :=
  calc x * y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma add_le_G_of_le_B (hG : good_function_structure_probabilistic_independence_bounds G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x + y ≤ G B :=
  calc x + y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma add_le_next_iterate_heights_valuations_kahler (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact add_le_G_of_le_B hG hx hy

private lemma mul_le_next_iterate_heights_valuations_kahler (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact mul_le_G_of_le_B hG hx hy

private lemma pow_le_next_iterate_heights_valuations_kahler (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact pow_le_G_of_le_B hG hx hy

private lemma factorial_le_next_iterate_heights_valuations_kahler (hG : good_function_structure_probabilistic_independence_bounds G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.factorial_le_pow x).trans (pow_le_G_of_le_B hG hx hx)

private lemma small_const_le_iterate (hG : good_function_structure_probabilistic_independence_bounds G) {c : ℕ} (hc : c ≤ 4) (i b : ℕ) :
    c ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h : 2 ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := hG.2 (G^[i] b)
  omega

private lemma product_le_iterate_99 (hG : good_function_structure_probabilistic_independence_bounds G) (g D : ℕ) :
    aux_product_g_D g D * (G (g + 2 * D) + (2 * D).factorial + 1) ≤ G^[99] (g + D) := by
  set b := g + D
  have hg : g ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hD : D ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] b := small_const_le_iterate hG (by norm_num) 0 b
  have h2 : 2 ≤ G^[1] b := small_const_le_iterate hG (by norm_num) 0 b
  have h3 : 3 ≤ G^[1] b := small_const_le_iterate hG (by norm_num) 0 b
  have h4 : 4 ≤ G^[1] b := small_const_le_iterate hG (by norm_num) 0 b
  have h5 : 5 ≤ G^[2] b := by simpa using add_le_next_iterate_heights_valuations_kahler hG h4 h1
  have reduction_coordinate_height_dichotomy : 6 ≤ G^[2] b := by simpa using add_le_next_iterate_heights_valuations_kahler hG h3 h3
  have hg1 : g + 1 ≤ G^[2] b := add_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hg (by norm_num)) h1
  have hg3 : g + 3 ≤ G^[2] b := add_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hg (by norm_num)) h3
  have mul_le_next_iterate : g * (g + 3) ≤ G^[3] b := mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hg (by norm_num)) hg3
  have hA : g * (g + 3) + 3 ≤ G^[4] b := add_le_next_iterate_heights_valuations_kahler hG mul_le_next_iterate (iterate_le_of_le_earlier hG h3 (by norm_num))
  have hf : g.factorial ≤ G^[1] b := factorial_le_next_iterate_heights_valuations_kahler hG hg
  have hB : g.factorial * (g * (g + 3) + 3) ≤ G^[5] b :=
      mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hf (by norm_num)) hA
  have hC : g.factorial * (g * (g + 3) + 3) + 1 ≤ G^[6] b :=
    add_le_next_iterate_heights_valuations_kahler hG hB (iterate_le_of_le_earlier hG h1 (by norm_num))
  have hInv : bound_factor_a g ≤ G^[7] b := mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG h3 (by norm_num)) hC
  have h_bound_factor_le : bound_factor_a g + 6 ≤ G^[8] b := add_le_next_iterate_heights_valuations_kahler hG hInv (iterate_le_of_le_earlier hG reduction_coordinate_height_dichotomy (by norm_num))
  have hsq : (g + 1) ^ 2 ≤ G^[3] b := pow_le_next_iterate_heights_valuations_kahler hG hg1 (iterate_le_of_le_earlier hG h2 (by norm_num))
  have h_finite_dim_field : bound_factor_c g ≤ G^[9] b := mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hsq (by norm_num)) h_bound_factor_le
  have entropy_bound_2 : g + 5 ≤ G^[3] b := add_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hg (by norm_num)) h5
  have mul_le_iterate : g * (g + 5) ≤ G^[4] b := mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hg (by norm_num)) entropy_bound_2
  have h_n_ne_zero_2 : bound_factor_b g ≤ G^[5] b := add_le_next_iterate_heights_valuations_kahler hG mul_le_iterate (iterate_le_of_le_earlier hG h4 (by norm_num))
  have h_param_11 : bound_factor_c g * bound_factor_b g ≤ G^[10] b :=
      mul_le_next_iterate_heights_valuations_kahler hG h_finite_dim_field (iterate_le_of_le_earlier hG h_n_ne_zero_2 (by norm_num))
  have h2D : 2 * D ≤ G^[1] b := by rw [two_mul]; exact add_le_next_iterate_heights_valuations_kahler hG hD hD
  have h_pow_le_iterate_2 : 4 ^ (2 * D) ≤ G^[2] b := pow_le_next_iterate_heights_valuations_kahler hG h4 h2D
  have hX : (bound_factor_c g * bound_factor_b g) ^ (4 ^ (2 * D)) ≤ G^[11] b :=
    pow_le_next_iterate_heights_valuations_kahler hG h_param_11 (iterate_le_of_le_earlier hG h_pow_le_iterate_2 (by norm_num))
  have nat_degree_eq_d : (2 * D).factorial ≤ G^[2] b := factorial_le_next_iterate_heights_valuations_kahler hG h2D
  have factorial_le_iterate : (2 * D).factorial + 1 ≤ G^[3] b := add_le_next_iterate_heights_valuations_kahler hG nat_degree_eq_d (iterate_le_of_le_earlier hG h1 (by norm_num))
  have h2f : 2 * ((2 * D).factorial + 1) ≤ G^[4] b :=
      mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG h2 (by norm_num)) factorial_le_iterate
  have hE : aux_bound_g_D g D ≤ G^[12] b := add_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG h2f (by norm_num)) hX
  have hS : (g + 1) ^ (2 * D) ≤ G^[3] b := pow_le_next_iterate_heights_valuations_kahler hG hg1 (iterate_le_of_le_earlier hG h2D (by norm_num))
  have hS1 : (g + 1) ^ (2 * D) + 1 ≤ G^[4] b := add_le_next_iterate_heights_valuations_kahler hG hS (iterate_le_of_le_earlier hG h1 (by norm_num))
  have lie_adj_intertwining : aux_bound_g_D g D + 3 ≤ G^[13] b := add_le_next_iterate_heights_valuations_kahler hG hE (iterate_le_of_le_earlier hG h3 (by norm_num))
  have hM : ((g + 1) ^ (2 * D) + 1) * (aux_bound_g_D g D + 3) ≤ G^[14] b :=
    mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hS1 (by norm_num)) lie_adj_intertwining
  have h_det_eq_d : (((g + 1) ^ (2 * D) + 1) * (aux_bound_g_D g D + 3)) ^ D ≤ G^[15] b :=
    pow_le_next_iterate_heights_valuations_kahler hG hM (iterate_le_of_le_earlier hG hD (by norm_num))
  have two_dvd_m : 2 * (((g + 1) ^ (2 * D) + 1) * (aux_bound_g_D g D + 3)) ^ D ≤ G^[16] b :=
    mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG h2 (by norm_num)) h_det_eq_d
  have bound_g_d_power : 2 * (((g + 1) ^ (2 * D) + 1) * (aux_bound_g_D g D + 3)) ^ D + 1 ≤ G^[17] b :=
    add_le_next_iterate_heights_valuations_kahler hG two_dvd_m (iterate_le_of_le_earlier hG h1 (by norm_num))
  have hDf : D.factorial ≤ G^[1] b := factorial_le_next_iterate_heights_valuations_kahler hG hD
  have hH : D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (aux_bound_g_D g D + 3)) ^ D + 1) ≤
      G^[18] b := mul_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hDf (by norm_num)) bound_g_d_power
  have h_height_axiom : aux_product_g_D g D ≤ G^[19] b := add_le_next_iterate_heights_valuations_kahler hG hH (iterate_le_of_le_earlier hG h1 (by norm_num))
  have h_g_d_bound : g + 2 * D ≤ G^[2] b := add_le_next_iterate_heights_valuations_kahler hG (iterate_le_of_le_earlier hG hg (by norm_num)) h2D
  have h_thousand_le : G (g + 2 * D) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply']; exact hG.1 h_g_d_bound
  have analytic_approx : G (g + 2 * D) + (2 * D).factorial ≤ G^[4] b :=
    add_le_next_iterate_heights_valuations_kahler hG h_thousand_le (iterate_le_of_le_earlier hG nat_degree_eq_d (by norm_num))
  have hT : G (g + 2 * D) + (2 * D).factorial + 1 ≤ G^[5] b :=
    add_le_next_iterate_heights_valuations_kahler hG analytic_approx (iterate_le_of_le_earlier hG h1 (by norm_num))
  exact iterate_le_of_le_earlier hG (mul_le_next_iterate_heights_valuations_kahler hG h_height_axiom (iterate_le_of_le_earlier hG hT (by norm_num))) (by norm_num)

end approximation_condition_weighted_triple_approximation

section Main
variable {F L : Type} [Field F] [Field L]

private lemma val_map_det (z : valuation_data_diophantine_approximation_framework_2 L F) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L)
    (h : ∀ i j, A i j ∈ z.A) : z.val A.det = (A.map z.val).det := by
  let A' : Matrix ι ι z.A := fun i j => ⟨A i j, h i j⟩
  have hA : A = A'.map z.A.subtype := by ext i j; rfl
  have det_bound_divisibility : A.det = z.A.subtype A'.det := by rw [hA, RingHom.map_det]; rfl
  rw [det_bound_divisibility]
  change z.val ((A'.det : z.A) : L) = _
  rw [val_agrees_with_phi_valuation_filtration_derivatives (A'.det).2, Subtype.coe_eta, RingHom.map_det]
  congr 1
  ext i j
  change z.φ (A' i j) = z.val (A i j)
  rw [val_agrees_with_phi_valuation_filtration_derivatives (h i j)]



end Main

public theorem lift_preserves_strong_bound_instance : lift_preserves_strong_bound := by
  intro _ G G' hL _ hT F K _ _ _ _ 𝓑 P₀ y g H q P z hS hq hN hE e he D β
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have hcard : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  have hH : 0 ≤ H := (ht_nonneg_heights_valuations_kahler_3 _).trans (hS.table 0 0 0 0)
  have h_dual_in_q : ∀ j l r, 𝓑.D^[r] (𝓑.dual l) ∈ (q j).1 := by
    intro j l r
    induction r with
    | zero => exact ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (hq j).1 _ ih
  have t_in_o : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hq j).2.2 _ (Or.inl rfl)).1
  have h_remainder_6 : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => by
    unfold witt_polynomial_data.s
    exact mul_mem (pow_mem (t_in_o j) _) (h_dual_in_q j b.1 0)
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = valuation_apply_x (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  let gen : ℕ → Set P.L := fun k => {a | ∃ j, a = P.x (.inl j) 𝓑.t} ∪
    {a | ∃ j l r, r ≤ k ∧ a = P.x (.inl j) (𝓑.D^[r] (𝓑.dual l))}
  let c : ℝ := G (g + 2 * D) * (1 + H) + (2 * D).factorial + 1
  have wronskian_valuation_bounds_2 : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 b)
  have hc : 1 ≤ c := by
    have : 0 ≤ (G (g + 2 * D) : ℝ) * (1 + H) := by positivity
    simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
  have h_poly_eval_bound : ∀ k ≤ 2 * D, ∀ a ∈ gen k, a ∈ z.A ∧ ht (z.val a) ≤ c := by
    intro k hk a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := hmem j _ (t_in_o j)
      refine ⟨h1, ?_⟩
      rw [h2]
      have boolean_component_weight := ((hq j).2.2 _ (Or.inl rfl)).2
      have : H ≤ G (g + 2 * D) * (1 + H) := by
        have : (1 : ℝ) ≤ G (g + 2 * D) := by exact_mod_cast wronskian_valuation_bounds_2 _
        nlinarith
      simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
    · obtain ⟨h1, h2⟩ := hmem j _ (h_dual_in_q j l r)
      refine ⟨h1, ?_⟩
      rw [h2]
      set v := valuation_apply_x (q j) (𝓑.D^[r] (𝓑.dual l))
      have hT' := hT F K 𝓑 P₀ y g H (q j) hS (hq j) l r
      have hfac : (r.factorial : F) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have boolean_component_weight : v = v / r.factorial * r.factorial := by field_simp
      have h3 : ht v ≤ G (g + r) * (1 + H) + r.factorial := by
        rw [boolean_component_weight]
        exact (ht_mul_le_add_integral_point_heights _ _).trans (add_le_add hT' (ht_le_log_bound _))
      have measurable_g : (G (g + r) : ℝ) ≤ G (g + 2 * D) := by
        exact_mod_cast hG.1 (by omega)
      have hfm : (r.factorial : ℝ) ≤ (2 * D).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have : (G (g + r) : ℝ) * (1 + H) ≤ G (g + 2 * D) * (1 + H) :=
        mul_le_mul_of_nonneg_right measurable_g (by linarith)
      simp only [c]; linarith
  have hd : ∀ j' k, ∀ a ∈ gen k, bounded_expression_complexity z gen (k + 1) 2 (P.pd (.inl j') a) := by
    intro j' k a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · rw [P.pd_diagonal]
      split_ifs
      · rw [𝓑.det_t_eq_one, map_one]; exact one_has_complexity le_rfl
      · exact zero_has_complexity (by omega)
    · rw [P.pd_diagonal]
      split_ifs with hj
      · have : P.x (.inl j') (𝓑.D (𝓑.D^[r] (𝓑.dual l))) ∈ gen (k + 1) := by
          refine Or.inr ⟨j', l, r + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
        exact (bounded_expression_complexity.gen this).mono le_rfl (by omega)
      · exact zero_has_complexity (by omega)
  let M : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type P.L := Matrix.of fun j b => one_point_coords P (.inl j) b
  have norm_sum_eq_m : ∀ j b, M j b = P.x (.inl j) 𝓑.t ^ (b.2 : ℕ) * P.x (.inl j) (𝓑.dual b.1) := by
    intro j b
    simp [M, one_point_coords, witt_polynomial_data.s, map_mul, map_pow]
  have h_bounded_expr : ∀ j, bounded_expression_complexity z gen 0 1 (P.x (.inl j) 𝓑.t) :=
    fun j => bounded_expression_complexity.gen (Or.inl ⟨j, rfl⟩)
  have h_bounded_complexity : ∀ j l, bounded_expression_complexity z gen 0 1 (P.x (.inl j) (𝓑.dual l)) :=
    fun j l => bounded_expression_complexity.gen (Or.inr ⟨j, l, 0, le_rfl, rfl⟩)
  have hb2 : ∀ b : 𝓑.witt_polynomial_data_index_type, (b.2 : ℕ) ≤ g := fun b => by
    have := b.2.2
    have := hS.degree_index_bound b.1
    omega
  have ps_val_galois : ∀ j b, bounded_expression_complexity z gen 0 (g + 3) (M j b) := by
    intro j b
    rw [norm_sum_eq_m]
    exact (bounded_expression_complexity.mul (bounded_pred_power_step (h_bounded_expr j) (hb2 b)) (h_bounded_complexity j b.1)).mono le_rfl (by omega)
  have matrix_bound : bounded_expression_complexity z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) M.det := bounded_matrix_det_bounded_expression_complexity M ps_val_galois hcard
  have h_in_z_a : ∀ j b, M j b ∈ z.A := fun j b => (hmem j _ (h_remainder_6 j b)).1
  have h_det_ne_zero_4 : z.val M.det ≠ 0 := by
    rw [val_map_det z M h_in_z_a]
    have : M.map z.val = Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b) := by
      ext j b
      exact (hmem j _ (h_remainder_6 j b)).2
    rw [this]
    exact hN.2.2
  have h_adjugate_bound_2 : ∀ a j, bounded_expression_complexity z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) (M.adjugate a j) := by
    intro a j
    rw [Matrix.adjugate_apply]
    refine bounded_matrix_det_bounded_expression_complexity _ (fun i b => ?_) hcard
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_has_complexity (by omega)
      · exact zero_has_complexity (by omega)
    · exact ps_val_galois i b
  have inv_f_in_b : ∀ a j, bounded_expression_complexity z gen 0 (bound_factor_a g) (M⁻¹ a j) := by
    intro a j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (bounded_expression_complexity.mul (bounded_expression_complexity.inv matrix_bound h_det_ne_zero_4) (h_adjugate_bound_2 a j)).mono le_rfl
      (le_of_eq (by unfold bound_factor_a; ring))
  have h_diag_product : 1 ≤ bound_factor_a g := by unfold bound_factor_a; omega
  have h_intro_var_13 : ∀ a k n x, bounded_expression_complexity z gen k n x →
      bounded_expression_complexity z gen (k + 1) ((g + 1) * (bound_factor_a g + 2 * n ^ 3 + 1) + 1) (derived_automorphism P a x) := by
    intro a k n x hx
    have happ : derived_automorphism P a x = ∑ j, M⁻¹ a j * P.pd (.inl j) x := by
      simp [derived_automorphism, M]
    rw [happ]
    refine finite_sum_complexity_bound _ _ (fun j _ => ?_) (by rw [Finset.card_univ]; omega)
    exact bounded_expression_complexity.mul ((inv_f_in_b a j).mono (by omega) le_rfl) (bounded_expression_complexity.analytic_family_deriv (P.pd (.inl j)) (hd j) hx)
  have reduce_polynomial_identity_to_S : ∀ k n s (p : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L), poly_bounded_bounded_expression_complexity z gen k n s p →
      poly_bounded_bounded_expression_complexity z gen (k + 1) ((g + 1) * ((g + 1) * (bound_factor_a g + 2 * n ^ 3 + 1) + 1 + 1) + 1)
        ((g + 1) * s) (mv_polynomial_derivation_lift P p) := by
    intro k n s p hp
    unfold mv_polynomial_derivation_lift
    refine poly_property_sum _ _ (fun a _ => ?_) (by rw [Finset.card_univ]; omega)
    exact (hp.poly_property_map_coeff (derived_automorphism P a) (map_zero _) (fun x hx => h_intro_var_13 a k n x hx)).poly_bounded_X_mul a
  let f := characteristic_polynomial_value P e / characteristic_polynomial_value P 0
  have hxv : ∀ j, z.val (P.x (.inl j) 𝓑.t) ≠ 0 := fun j => by
    rw [(hmem j _ (t_in_o j)).2]
    have := hN.2.1 j 0 (Nat.zero_le _)
    simpa using this
  have hfB : bounded_expression_complexity z gen 0 (bound_factor_b g) f := by
    have h1 : characteristic_polynomial_value P e = ∏ j, ((e : P.L) + -P.x (.inl j) 𝓑.t) := by
      simp [characteristic_polynomial_value, sub_eq_add_neg]
    have h2 : (characteristic_polynomial_value P 0)⁻¹ = ∏ j, -(P.x (.inl j) 𝓑.t)⁻¹ := by
      rw [characteristic_polynomial_value]
      simp only [Nat.cast_zero, zero_sub, ← Finset.prod_inv_distrib, inv_neg]
    have hA := finite_product_complexity_bound (N := g) Finset.univ _ (fun j _ =>
      (bounded_expression_complexity.add (bounded_expression_complexity.nat 0 e) (bounded_expression_complexity.neg (h_bounded_expr j))).mono le_rfl
        (show e + 1 + 1 + 1 ≤ g + 3 by omega)) (by rw [Finset.card_univ]; exact hcard)
    have hB := finite_product_complexity_bound (N := g) Finset.univ _ (fun j _ =>
      bounded_expression_complexity.neg (bounded_expression_complexity.inv (h_bounded_expr j) (hxv j))) (by rw [Finset.card_univ]; exact hcard)
    have := bounded_expression_complexity.mul hA hB
    change bounded_expression_complexity z gen 0 (bound_factor_b g) (characteristic_polynomial_value P e / characteristic_polynomial_value P 0)
    rw [div_eq_mul_inv, h1, h2]
    exact this.mono le_rfl (le_of_eq (by unfold bound_factor_b; ring))
  have hΛ : 0 < bound_factor_c g * bound_factor_b g := by unfold bound_factor_c bound_factor_b; positivity
  have one_le_lambda : bound_factor_c g ≤ bound_factor_c g * bound_factor_b g :=
    Nat.le_mul_of_pos_right _ (by unfold bound_factor_b; omega)
  have hTm : ∀ m, poly_bounded_bounded_expression_complexity z gen m ((bound_factor_c g * bound_factor_b g) ^ (4 ^ m)) ((g + 1) ^ m)
      ((mv_polynomial_derivation_lift P)^[m] (MvPolynomial.C f)) := by
    intro m
    induction m with
    | zero =>
      change poly_bounded_bounded_expression_complexity z gen 0 ((bound_factor_c g * bound_factor_b g) ^ (4 ^ 0)) ((g + 1) ^ 0)
        (MvPolynomial.C f)
      rw [pow_zero, pow_one, pow_zero]
      exact (const_poly_bounded hfB).mono le_rfl
        (Nat.le_mul_of_pos_left _ (by unfold bound_factor_c; positivity)) le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hX : bound_factor_c g ≤ (bound_factor_c g * bound_factor_b g) ^ (4 ^ m) :=
        one_le_lambda.trans (Nat.le_self_pow (by positivity) _)
      have hX1 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (4 ^ m) hΛ.ne')
      refine (reduce_polynomial_identity_to_S _ _ _ _ ih).mono le_rfl ((chain_antitone g _ hX hX1).trans
        (le_of_eq (by rw [← pow_mul, ← pow_succ]))) (le_of_eq (by ring))
  have factorial_nonzero : ∀ m : ℕ, z.val ((m.factorial : ℕ) : P.L) ≠ 0 := by
    intro m
    have h := hE.const (m.factorial : F)
    rw [map_natCast] at h
    rw [h.2]
    exact_mod_cast m.factorial_ne_zero
  have h_p_divides : ∀ m ≤ 2 * D, poly_bounded_bounded_expression_complexity z gen (2 * D) (aux_bound_g_D g D) ((g + 1) ^ (2 * D))
      (partial_derivative_coeff_test_matrix_bilinear_expansion P f m) := by
    intro m hm
    unfold partial_derivative_coeff_test_matrix_bilinear_expansion
    have := poly_bounded_bounded_expression_complexity.smul (bounded_expression_complexity.inv (bounded_expression_complexity.nat m m.factorial) (factorial_nonzero m)) (hTm m)
    refine this.mono hm ?_ (Nat.pow_le_pow_right (by omega) hm)
    unfold aux_bound_g_D
    have h1 : m.factorial ≤ (2 * D).factorial := Nat.factorial_le hm
    have h2 : (bound_factor_c g * bound_factor_b g) ^ (4 ^ m) ≤
        (bound_factor_c g * bound_factor_b g) ^ (4 ^ (2 * D)) :=
      Nat.pow_le_pow_right hΛ (Nat.pow_le_pow_right (by omega) hm)
    omega
  have sum_nonneg_2 : poly_bounded_bounded_expression_complexity z gen (2 * D) (aux_product_g_D g D)
      (D.factorial * ((g + 1) ^ (2 * D) + 1) ^ D) (normalized_derivation_polynomial P e D) := by
    unfold normalized_derivation_polynomial hankel_determinant
    refine poly_property_det _ (fun i j => h_p_divides _ ?_) (by unfold aux_bound_g_D; omega) (by simp)
    have := i.isLt
    have := j.isLt
    omega
  rw [eval_coeff_bounded_expression_complexity]
  have hc0 := (sum_nonneg_2.2 β).max_coeff_nat_abs h_poly_eval_bound hE.inv hc le_rfl
  refine hc0.2.trans ?_
  have hcast : ((aux_product_g_D g D : ℕ) : ℝ) * (G (g + 2 * D) + (2 * D).factorial + 1) ≤
      G' (g + D) := by
    exact_mod_cast (product_le_iterate_99 hG g D).trans (hL.2 _)
  have rational_in_zmultiples_implies_zero : (0 : ℝ) ≤ (2 * D).factorial := Nat.cast_nonneg _
  calc (aux_product_g_D g D : ℝ) * c
      ≤ (aux_product_g_D g D : ℝ) * ((G (g + 2 * D) + (2 * D).factorial + 1) * (1 + H)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simp only [c]
        nlinarith
    _ ≤ G' (g + D) * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcast (by linarith)

end valuation_height_bounds_4.heights_valuations_kahler
