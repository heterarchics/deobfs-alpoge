import Proofs.abelian_variety_heights
set_option autoImplicit false

noncomputable section
open Matrix

namespace theta_abelian_variety_heights.P.bilinear_degree_reindexing

theorem tower_factorial_lower_bound_bilinear_degree_reindexing (t : ℕ) (h : 10 ≤ t) : 10 * t ≤ (t ^ t ^ t ^ t ^ t).factorial := by
  have h0 : 0 < t := by omega
  have h1 : 2 ≤ t ^ t ^ t ^ t := le_trans (by omega) (Nat.le_self_pow (pow_pos h0 _).ne' t)
  calc 10 * t ≤ t * t := Nat.mul_le_mul_right t h
    _ = t ^ 2 := (pow_two t).symm
    _ ≤ t ^ t ^ t ^ t ^ t := Nat.pow_le_pow_right h0 h1
    _ ≤ _ := Nat.self_le_factorial _

variable {ι κ : Type}

theorem monomial_nonvanishing {x : ι → Q} (h : x ≠ 0) (e : ℕ) : product_powers e x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  intro h0
  have h1 : ∏ _s : Fin e, x i = 0 := congrFun h0 fun _ => i
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) h1

theorem bilinear_form_nonzero {x : ι → Q} {y : κ → Q} (hx : x ≠ 0) (hy : y ≠ 0) : to_function x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h0
  have h1 : x i * y j = 0 := congrFun h0 (i, j)
  exact mul_ne_zero hi hj h1

theorem index_map_fin3_avoids_six {x y : ι → Q} (h : sieve_parameter_conditions x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  exact smul_ne_zero hc hy

theorem monomial_scaling (e : ℕ) (c : Q) (x : ι → Q) : product_powers e (c • x) = c ^ e • product_powers e x := by
  funext w
  simp [product_powers, Finset.prod_mul_distrib]

def primrec_double (L : arithmetic_geometry_heights ι) : Matrix (ι × ι) (Fin 4 → ι) Q :=
  Matrix.of fun p w => L p ((Fin.appendEquiv (α := ι) 2 2).symm w)

theorem degree_four_as_bilinear_of_degree_two (y : ι → Q) (u : (Fin 2 → ι) × (Fin 2 → ι)) :
    product_powers 4 y (Fin.appendEquiv (α := ι) 2 2 u) = to_function (product_powers 2 y) (product_powers 2 y) u := by
  have h := Fin.prod_univ_add (a := 2) (b := 2) fun s => y (Fin.append u.1 u.2 s)
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

theorem from_blocks_mul [Fintype ι] (L : arithmetic_geometry_heights ι) (y : ι → Q) : primrec_double L *ᵥ product_powers 4 y = ad_equiv_t_scalar_action L y y := by
  funext p
  show ∑ w : Fin (2 + 2) → ι, L p ((Fin.appendEquiv (α := ι) 2 2).symm w) * product_powers 4 y w =
    ∑ u, L p u * to_function (product_powers 2 y) (product_powers 2 y) u
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv (α := ι) 2 2) _ _ fun u => ?_
  rw [Equiv.symm_apply_apply, degree_four_as_bilinear_of_degree_two]

theorem index_type_constructor (growack_function_properties_holds : growack_function_properties) (hk : tensor_extension_with_matrix_compatibility) (r_log_bound : height_inequality_from_valuation_bound_theta_abelian_variety_heights) (rational_theta_series : existence_filter_structure) (near_quadratic_approximation_theorem : is_fraction_of_algebraic) {T : Type} [Fintype ι] [AddCommGroup T]
    {R β : ℕ} (x : T → ι → Q) (L : arithmetic_geometry_heights ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q)
    (hR : Fintype.card ι + β + 5 ≤ R) (curry_pair : additive_characteroid_structure x L) (cut : ∀ y ≠ 0, G *ᵥ product_powers β y = 0 ↔ ∃ a, sieve_parameter_conditions y (x a)) :
    gowers_sphere_energy_bounds (ht ∘ x) ∧ ∀ a, ht (x a) ≤ quadratic_limit_function (ht ∘ x) a + iterated_power_tower_bounded_height_finiteness 3 R * (ht (co L G) + 1) := by
  have pushforward_nonzero : ∀ a b, ad_equiv_t_scalar_action L (x a) (x b) ≠ 0 := fun a b => index_map_fin3_avoids_six (curry_pair.add a b) (bilinear_form_nonzero (curry_pair.ne _) (curry_pair.ne _))
  have analyticity_hyp_2 : ∀ a b, ht (ad_equiv_t_scalar_action L (x a) (x b)) = ht (x (a + b)) + ht (x (a - b)) := fun a b =>
    ((hk (ι × ι) ι (ad_equiv_t_scalar_action L (x a) (x b)) (x a)).2.1 _ (curry_pair.add a b)).trans
      ((hk ι ι (x (a + b)) (x (a - b))).2.2.2.1 (curry_pair.ne _) (curry_pair.ne _))
  have hH : 0 ≤ ht (co L G) := (hk _ ι (co L G) 0).1
  have hL : ht (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2) ≤ ht (co L G) :=
    (hk _ _ (co L G) (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2)).2.2.2.2.2.1 fun p =>
      Or.inr ⟨some (Sum.inl p), 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hF : ht (co (primrec_double L) G) ≤ ht (co L G) :=
    (hk _ _ (co L G) (co (primrec_double L) G)).2.2.2.2.2.1 fun p => Or.inr (by
      rcases p with _ | p | p
      · exact ⟨none, 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inl (p.1, (Fin.appendEquiv (α := ι) 2 2).symm p.2)), 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inr p), 1, IsOfFinOrder.one, (one_mul _).symm⟩)
  have height_of_pair_u_one : R + 65536 ≤ iterated_power_tower_bounded_height_finiteness 2 R := growack_function_properties_holds.2.1 2 R
  have height_of_triple_le_sum : 10 * iterated_power_tower_bounded_height_finiteness 2 R ≤ iterated_power_tower_bounded_height_finiteness 3 R :=
    (tower_factorial_lower_bound_bilinear_degree_reindexing (iterated_power_tower_bounded_height_finiteness 2 R) (le_trans (by omega) height_of_pair_u_one)).trans (growack_function_properties_holds.2.2.1 2 R (iterated_power_tower_bounded_height_finiteness 2 R) le_rfl)
  obtain ⟨Δ, hΔ, -, ratio_le_sum_cross⟩ := rational_theta_series ι (ι × ι) (Fin β → ι) R 4 β (primrec_double L) G (by omega) (by
    intro y h1 h2
    by_contra hy
    obtain ⟨a, c, hc, rfl⟩ := (cut y hy).1 h1
    rw [monomial_scaling, Matrix.mulVec_smul, from_blocks_mul] at h2
    exact smul_ne_zero (pow_ne_zero 4 hc) (pushforward_nonzero a a) h2)
  have co_intertwining : co (primrec_double L) G ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have ideal_restriction_norm_bound : ∀ a, (4 : ℕ) * ht (x a) ≤ Real.log (iterated_power_tower_bounded_height_finiteness 2 R : ℕ) + (iterated_power_tower_bounded_height_finiteness 2 R : ℕ) * ht (co (primrec_double L) G) +
      ht (primrec_double L *ᵥ product_powers 4 (x a)) := fun a =>
    r_log_bound _ _ _ (x a) (co (primrec_double L) G) (primrec_double L *ᵥ product_powers 4 (x a)) Δ 4 (iterated_power_tower_bounded_height_finiteness 2 R) (iterated_power_tower_bounded_height_finiteness 2 R) hΔ co_intertwining
      (by rw [from_blocks_mul]; exact pushforward_nonzero a a) (lt_of_lt_of_le (by omega) height_of_pair_u_one) fun v =>
        (ratio_le_sum_cross v).2 (x a) (curry_pair.ne a) ((cut (x a) (curry_pair.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ a b, ht (ad_equiv_t_scalar_action L (x a) (x b)) ≤ ht (co L G) + (2 * ht (x a) + 2 * ht (x b)) + 4 * (R : ℝ) := by
    intro a b
    have h1 := (hk _ (ι × ι) (to_function (product_powers 2 (x a)) (product_powers 2 (x b))) 0).2.2.2.2.2.2.2 L
    have h2 := (hk _ _ (product_powers 2 (x a)) (product_powers 2 (x b))).2.2.2.1 (monomial_nonvanishing (curry_pair.ne a) 2) (monomial_nonvanishing (curry_pair.ne b) 2)
    have h3 := (hk ι ι (x a) 0).2.2.2.2.1 2
    have h4 := (hk ι ι (x b) 0).2.2.2.2.1 2
    have h5 : Real.log (Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) : ℕ) ≤ 4 * (R : ℝ) := by
      have reduction_coordinate_height_dichotomy : Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) = Fintype.card ι ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
      have h7 : (Fintype.card ι : ℝ) ≤ R := by exact_mod_cast (by omega : Fintype.card ι ≤ R)
      have z_sub_x_ne_zero := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      rw [reduction_coordinate_height_dichotomy, Nat.cast_pow, Real.log_pow]
      push_cast
      linarith
    rw [h2, h3, h4] at h1
    push_cast at h1
    have h_sub_ne_zero : ht (ad_equiv_t_scalar_action L (x a) (x b)) = ht (L *ᵥ to_function (product_powers 2 (x a)) (product_powers 2 (x b))) := rfl
    linarith
  generalize iterated_power_tower_bounded_height_finiteness 3 R = bound_on_bind_one_pow_height_bound_parameters at height_of_triple_le_sum ⊢
  generalize iterated_power_tower_bounded_height_finiteness 2 R = t at height_of_pair_u_one height_of_triple_le_sum ideal_restriction_norm_bound
  have height_bound_8 : (R : ℝ) + 65536 ≤ t := by exact_mod_cast height_of_pair_u_one
  have h_bound_le_2 : 10 * (t : ℝ) ≤ bound_on_bind_one_pow_height_bound_parameters := by exact_mod_cast height_of_triple_le_sum
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have nonvanishing_log_representation := Real.log_le_self (Nat.cast_nonneg (α := ℝ) t)
  have htF : (t : ℝ) * ht (co (primrec_double L) G) ≤ t * ht (co L G) := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg t)
  have w_height_bound : ht (co L G) ≤ (t : ℝ) * ht (co L G) := le_mul_of_one_le_left hH (by linarith)
  have ten_t_times_bound : 10 * (t : ℝ) * (ht (co L G) + 1) ≤ bound_on_bind_one_pow_height_bound_parameters * (ht (co L G) + 1) :=
    mul_le_mul_of_nonneg_right h_bound_le_2 (by linarith)
  generalize ht (co L G) = H at hH homogeneous_poly_norm_bound_variety_ideal_tools htF w_height_bound ten_t_times_bound ⊢
  have hA : ∀ a b, ht (x (a + b)) + ht (x (a - b)) ≤ 2 * ht (x a) + 2 * ht (x b) + 4 * (t * H + t) := by
    intro a b
    have h1 := homogeneous_poly_norm_bound_variety_ideal_tools a b
    rw [analyticity_hyp_2] at h1
    linarith
  have hB0 : ∀ a, 4 * ht (x a) ≤ (t * H + t) + ht (x (a + a)) + ht (x 0) := by
    intro a
    have h1 := ideal_restriction_norm_bound a
    rw [from_blocks_mul, analyticity_hyp_2, sub_self] at h1
    push_cast at h1
    linarith
  have h_val_bound_12 : 2 * ht (x 0) ≤ t * H + t := by
    have h1 := hB0 0
    rw [add_zero] at h1
    linarith
  have hB : ∀ a b, 2 * ht (x a) + 2 * ht (x b) ≤ ht (x (a + b)) + ht (x (a - b)) + 4 * (t * H + t) := by
    intro a b
    have h1 := hA (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by abel
    have e2 : a + b - (a - b) = b + b := by abel
    rw [e1, e2] at h1
    have h2 := hB0 a
    have h3 := hB0 b
    linarith
  have hneg : ∀ a b : T, a + -b = a - b ∧ a - -b = a + b := fun a b => ⟨by abel, by abel⟩
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := near_quadratic_approximation_theorem T (ht ∘ x) (4 * (t * H + t)) (fun a => (hk ι ι (x a) 0).1) (by
    intro a b
    have h1 := hA a b
    have h2 := hB a b
    have h3 := hA a (-b)
    have h4 := hB a (-b)
    rw [(hneg a b).1, (hneg a b).2] at h3 h4
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith)
  refine ⟨field_extension_valuation_closure, fun a => ?_⟩
  have h1 := (abs_le.1 (existence_of_t_and_pi a)).2
  simp only [Function.comp_apply] at h1
  have h2 := hB 0 a
  have h3 := hA 0 (-a)
  rw [(hneg 0 a).1, (hneg 0 a).2] at h3
  linarith

end theta_abelian_variety_heights.P.bilinear_degree_reindexing

theorem theta_abelian_variety_heights.P.main_result_54 (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (r_log_bound : theta_abelian_variety_heights.height_inequality_from_valuation_bound_theta_abelian_variety_heights) (rational_theta_series : theta_abelian_variety_heights.existence_filter_structure) (near_quadratic_approximation_theorem : theta_abelian_variety_heights.is_fraction_of_algebraic) : theta_abelian_variety_heights.approximation_height_bound_theta_abelian_variety_heights := by
  intro ι T D _ _ _ k R β x ξ τ m L G e
  exact theta_abelian_variety_heights.P.bilinear_degree_reindexing.index_type_constructor growack_function_properties_holds hk r_log_bound rational_theta_series near_quadratic_approximation_theorem x L G m.le.1 e.box_set e.cut
