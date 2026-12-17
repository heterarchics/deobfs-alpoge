module
public import Proofs.teichmuller_lift_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly

variable {G : ℕ → ℕ}

private theorem monotone_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => monotone_growth_bound hG b) hij b).trans (hG.1.iterate j hb)

private theorem iterate_upper_bound_transitivity_teichmuller_lift_construction (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG hij hb)

private theorem iterate_square_bound (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem iterate_growth_bound_growing_function_iteration_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j) le_rfl
  have hy' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j) le_rfl
  have := iterate_square_bound hG (max i j) b
  nlinarith

private theorem iterate_grow_fun_product_bound (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j) le_rfl
  have hy' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j) le_rfl
  have := iterate_square_bound hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem iterate_growth_power_bound (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b := by
  have hx' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j) le_rfl
  have hy' := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j) le_rfl
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[max i j] b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (G^[max i j] b + 2) ^ (G^[max i j] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hG.2 _

private theorem iterate_growth_max_bound (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    max x y ≤ G^[max i j] b :=
  max_le (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hx (le_max_left i j) le_rfl)
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hy (le_max_right i j) le_rfl)

private theorem iterate_two_step_bound (hG : good_function_structure_probabilistic_independence_bounds G) {k : ℕ} (hk : k ≤ 6 ^ 6) (b : ℕ) : k ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  exact hk.trans ((hG.2 4).trans (hG.1 h4))

private theorem membership_monotone_in_upper_bound {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem prime_not_divides_smaller_abs {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem conditional_lift_preserves_property_b_result : conditional_lift_preserves_property_b_teichmuller_lift_construction_2 := by
  intro hom loc G G' hGG' univ γ Φ B _ _ _ s 𝓜 g hs h_size_bound_7
  classical
  have hG := hGG'.1
  obtain ⟨g₁, ρ, w_rho_exists, hU⟩ := univ γ Φ B s 𝓜 g h_size_bound_7
  have hsg : s ≤ G^[0] g := by have := h_size_bound_7.1; simp only [Function.iterate_zero_apply]; omega
  have hBg : Fintype.card B ≤ G^[0] g := by
    have := h_size_bound_7.1; simp only [Function.iterate_zero_apply]; omega
  have hg₁ : g₁ ≤ G^[1] g := (Nat.le_add_right _ _).trans w_rho_exists
  have hρ : ρ ≤ G^[1] g := (Nat.le_add_left _ _).trans w_rho_exists
  have hE := iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG
    (iterate_two_step_bound hG (k := 100) (by norm_num) g) hBg) (iterate_grow_fun_product_bound hG (iterate_growth_bound_growing_function_iteration_bounds hG hρ
      (iterate_two_step_bound hG (k := 1) (by norm_num) g)) (iterate_growth_power_bound hG hg₁ hsg)))
    (iterate_growth_power_bound hG (iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG
      (iterate_two_step_bound hG (k := 2000) (by norm_num) g) hg₁)
      (iterate_growth_power_bound hG hsg (iterate_two_step_bound hG (k := 3) (by norm_num) g))) hsg)
  have hc' : 100 * Fintype.card B * ((ρ + 1) * g₁ ^ s) * (2000 * g₁ * s ^ 3) ^ s < 2 ^ G^[6] g :=
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hE (by norm_num) le_rfl).trans_lt Nat.lt_two_pow_self
  generalize h_c_def_2 : G^[6] g = C at hc'
  have hD {b : ℕ} (hb : g ≤ b) := iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG
    (iterate_two_step_bound hG (k := 27) (by norm_num) b) (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hg₁ le_rfl hb))
    (iterate_growth_power_bound hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hsg le_rfl hb) (iterate_two_step_bound hG (k := 2)
      (by norm_num) b)))
    (iterate_grow_fun_product_bound hG (iterate_two_step_bound hG (k := 4) (by norm_num) b)
      (iterate_upper_bound_transitivity_teichmuller_lift_construction hG h_c_def_2.ge le_rfl hb))
  refine ⟨27 * g₁ * s ^ 2 * (4 * C), 4 * C, ?_, fun l => ?_⟩
  · have hdc_2 := iterate_growth_bound_growing_function_iteration_bounds hG (hD le_rfl) (iterate_grow_fun_product_bound hG
      (iterate_two_step_bound hG (k := 4) (by norm_num) g) h_c_def_2.ge)
    exact (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hdc_2 (by norm_num) le_rfl).trans (hGG'.2 g)
  have hl : g ≤ g + l := Nat.le_add_right g l
  have hll : l ≤ G^[0] (g + l) := by simp only [Function.iterate_zero_apply]; omega
  have group_action_jet_smoothness := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hsg le_rfl hl
  have h_span_ideal := iterate_upper_bound_transitivity_teichmuller_lift_construction hG h_c_def_2.ge le_rfl hl
  have h1 := iterate_two_step_bound hG (k := 1) (by norm_num) (g + l)
  have h2 := iterate_two_step_bound hG (k := 2) (by norm_num) (g + l)
  have h_iterate_bound_36 := iterate_grow_fun_product_bound hG (iterate_two_step_bound hG (k := 4) (by norm_num) (g + l)) h_span_ideal
  have h_pow_ne_zero := iterate_growth_power_bound hG h2 hll
  have hW := iterate_growth_bound_growing_function_iteration_bounds hG (iterate_grow_fun_product_bound hG (iterate_grow_fun_product_bound hG h_pow_ne_zero group_action_jet_smoothness)
    (iterate_growth_bound_growing_function_iteration_bounds hG hll h_iterate_bound_36)) h_iterate_bound_36
  have hK := iterate_growth_max_bound hG (iterate_grow_fun_product_bound hG group_action_jet_smoothness (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG hll h_iterate_bound_36)
    h1)) (iterate_growth_max_bound hG (iterate_growth_bound_growing_function_iteration_bounds hG (hD hl) (iterate_grow_fun_product_bound hG
      (iterate_two_step_bound hG (k := 4) (by norm_num) (g + l)) hW)) (iterate_grow_fun_product_bound hG h2 h_pow_ne_zero))
  have h_iterate_bound_30 := iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG h_pow_ne_zero h1) hW) hK
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * C) + 4 * C,
    max (s * (l + 4 * C + 1))
      (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)),
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG h_iterate_bound_30 (by norm_num) le_rfl).trans (hGG'.2 _), Nat.succ_pos _,
    fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have lt_max_right := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, algebraic_closure_witness, h_alg_closure, M, hM⟩ := hU I hI (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c hc
  obtain ⟨Q, h_log_height_nonneg_2, hq_exists, hQ⟩ :=
    loc p (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜 Φ B s g₁ ρ l C M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C) : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * C + 1))
        (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_log_height_nonneg_2, membership_monotone_in_upper_bound hq_exists (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g₁ ρ M hM l (2 ^ l) (27 * g₁ * s ^ 2 * (4 * C))
    (4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, h_has_fderiv, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, membership_monotone_in_upper_bound h_has_fderiv hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := prime_not_divides_smaller_abs hi (lt_of_le_of_lt (hA i) lt_max_right)
    obtain ⟨R, h_has_fderiv, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, membership_monotone_in_upper_bound h_has_fderiv hR, hF⟩
  · obtain ⟨R, h_has_fderiv, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, membership_monotone_in_upper_bound h_has_fderiv hR, hF⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
