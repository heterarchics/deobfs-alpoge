module
public import Proofs.teichmuller_lift_construction
public import Proofs.fast_growing_iterate_bounds
public import Proofs.height_log_values
public import Proofs.pos_log_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds Height bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

namespace iterate_bound_monotonicity

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem property_monotone_in_degree_mv_poly_degree_monotonicity {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv g q)
    (hg : g ≤ g') : bounded_univariate_poly_of_mv g' q :=
  ⟨h.1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift (h.2 k) hg⟩

theorem monotone_fintype_degree_bound {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B}
    {g g' : ℕ} (h : system_size_bound g 𝓜) (hg : g ≤ g') : system_size_bound g' 𝓜 :=
  ⟨h.1.trans hg, integrality_degree_monotone_polynomial_homogenization_lift h.2.1 hg, property_monotone_in_degree_mv_poly_degree_monotonicity h.2.2.1 hg, fun f => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.2.1 f) hg,
    fun β => integrality_degree_monotone_polynomial_homogenization_lift (h.2.2.2.2 β) hg⟩

theorem upward_closed_field_jacobian_criterion_main_3 {γ ι ζ φ : Type} {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ} {g g' : ℕ} (h : is_good_parameter g 𝒜) (hg : g ≤ g') :
    is_good_parameter g' 𝒜 :=
  ⟨integrality_degree_monotone_polynomial_homogenization_lift h.1 hg, property_monotone_in_degree_mv_poly_degree_monotonicity h.2.1 hg, fun f i => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.1 f i) hg,
    fun f => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.2 f) hg⟩

variable {G : ℕ → ℕ}

theorem iterate_bound_linear_product (hG : good_function_structure_probabilistic_independence_bounds G) {g n D' φ : ℕ} (hn : n ≤ g) (hD : D' ≤ G (g + n)) (hφ : φ ≤ g) :
    D' * φ * g + 1 ≤ G^[5] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.c_plus_8_le_C h0 (hn.trans h0)
  have h2 : D' ≤ G^[2] g := hD.trans (hG.iterate_bound_apply_g h1)
  have h3 : D' * φ ≤ G^[3] g := hG.entropy_subadditive h2 (hG.up (hφ.trans h0) (by norm_num))
  have h4 : D' * φ * g ≤ G^[4] g := hG.entropy_subadditive h3 (hG.up h0 (by norm_num))
  exact hG.c_plus_8_le_C h4 (by have := hG.iterate_g_sum_bound 4 g; omega)

theorem iterate_bound_cubic (hG : good_function_structure_probabilistic_independence_bounds G) {g n k a e : ℕ} (hnk : n + k ≤ g) (ha : a ≤ G^[5] g) (he : e ≤ G (g + n + k + a)) :
    e ≤ G^[7] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.c_plus_8_le_C h0 (by omega)
  have h2 : g + n + k ≤ G^[2] g := hG.c_plus_8_le_C h1 (hG.up (show k ≤ G^[0] g by omega) (by norm_num))
  have reduction_coordinate_height_dichotomy : g + n + k + a ≤ G^[6] g := hG.c_plus_8_le_C (hG.up h2 (by norm_num)) ha
  exact he.trans (hG.iterate_bound_apply_g reduction_coordinate_height_dichotomy)

theorem iterate_bound_eighth (hG : good_function_structure_probabilistic_independence_bounds G) {g' a D' : ℕ} (ha : a ≤ G^[5] g') (hD : D' ≤ G^[2] g') :
    a * g' + D' + G g' ≤ G^[8] g' := by
  have reduction_coordinate_height_dichotomy : a * g' ≤ G^[6] g' := hG.entropy_subadditive ha (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 5 g')
  have h7 : a * g' + D' ≤ G^[7] g' := hG.c_plus_8_le_C (hG.up reduction_coordinate_height_dichotomy (by norm_num)) (hG.up hD (by norm_num))
  exact hG.c_plus_8_le_C h7 (hG.up (hG.iterate_bound_apply_g (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))

theorem iterate_bound_twelfth (hG : good_function_structure_probabilistic_independence_bounds G) {g' h e : ℕ} (hh : h ≤ G^[8] g') (he : e ≤ G^[7] g') :
    G h + 8 * (g' + e + G g' + 1) ≤ G^[12] g' := by
  have z_sub_x_ne_zero : g' + e ≤ G^[8] g' := hG.c_plus_8_le_C (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 7 g') he
  have h_sub_ne_zero : g' + e + G g' ≤ G^[9] g' :=
    hG.c_plus_8_le_C z_sub_x_ne_zero (hG.up (hG.iterate_bound_apply_g (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))
  have eval_sum_result : g' + e + G g' + 1 ≤ G^[10] g' := hG.c_plus_8_le_C h_sub_ne_zero (by have := hG.iterate_g_sum_bound 9 g'; omega)
  have hd_one_one : 8 * (g' + e + G g' + 1) ≤ G^[11] g' :=
    hG.entropy_subadditive (by have := hG.iterate_g_sum_bound 10 g'; omega) eval_sum_result
  exact hG.c_plus_8_le_C (hG.up (hG.iterate_bound_apply_g hh) (by norm_num)) hd_one_one

end iterate_bound_monotonicity

open iterate_bound_monotonicity in
theorem alias_lift_preserves_property_c : iterate_bound_monotonicity := by
  intro G G' hL family cover count product γ Φ B _ _ _ s 𝓜 I n k g C germ_weighted_count hcomp ps_val_galois hn hnk strong_kernel_prop
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨D', h_stalk_bound, hD'⟩ := family γ Φ B s 𝓜 I g germ_weighted_count hcomp ps_val_galois n hn
  set power_2 : ℕ := D' * Fintype.card Φ * g + 1 with h_power_def
  have h_power_bound_5 : power_2 ≤ G^[5] g := iterate_bound_linear_product hG (by omega) h_stalk_bound (by have := ps_val_galois.1; omega)
  obtain ⟨e, e_exists, he⟩ := hD' k power_2
  have heG : e ≤ G^[7] g := iterate_bound_cubic hG hnk h_power_bound_5 e_exists
  refine ⟨e, hL.le heG (by norm_num), fun 𝒞 l D p₀ d g' C' r hg' hC' hr log_height_upper_bound_height_bounds_and_monotonicity h_bound_57 => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hcard := ps_val_galois.1
  obtain ⟨hfin, h_factorization_9⟩ := count Φ B s g' (by omega)
  have h_subset_3 : 𝒞 ⊆ {κ : combinatorial_data_structure Φ B s | bounded_coefficient_property_teichmuller_lift_construction g' κ} := fun κ hκ => log_height_upper_bound_height_bounds_and_monotonicity κ hκ
  have h𝒞 : 𝒞.Finite := hfin.subset h_subset_3
  have : Fintype 𝒞 := h𝒞.fintype
  have h_card_le_g : Fintype.card 𝒞 ≤ G g' := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard h_subset_3 hfin).trans h_factorization_9
  have h_power_ge_one : 1 ≤ power_2 := by omega
  set g'' : ℕ := power_2 * g' + D' + G g' with h_g_double_prime
  have h_g_le_g_2 : g' ≤ g'' := (Nat.le_mul_of_pos_left g' h_power_ge_one).trans (by omega)
  have h_iterate_bound_18 : g'' ≤ G^[8] g' :=
    iterate_bound_eighth hG (h_power_bound_5.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hgg')) (h_stalk_bound.trans ((hG.iterate_bound_apply_g
      (hG.c_plus_8_le_C (show g ≤ G^[0] g from le_rfl) ((show n ≤ g by omega).trans le_rfl))).trans (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hgg')))
  have h_log_d_le_e : power_2 * l + (power_2 * D + D') + Fintype.card 𝒞 ≤ g'' := by
    have : power_2 * l + power_2 * D ≤ power_2 * g' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsize : ∀ f : 𝒞, bounded_coefficient_property_teichmuller_lift_construction g'' { f.1 with N := power_2 * f.1.N } := fun f =>
    ⟨fun i => ((log_height_upper_bound_height_bounds_and_monotonicity f.1 f.2).1 i).trans h_g_le_g_2, by
      have h1 := (log_height_upper_bound_height_bounds_and_monotonicity f.1 f.2).2
      show f.1.ε + power_2 * f.1.N ≤ g''
      have h2 : f.1.ε + power_2 * f.1.N ≤ power_2 * g' := by nlinarith
      omega⟩
  obtain ⟨𝒜, cover_result, jacobian_nondegenerate, height_with_unity_prepended, h_bound_34⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := power_2 * f.1.N }) (power_2 * l)
    (power_2 * D + D') g'' (monotone_fintype_degree_bound ps_val_galois (hgg'.trans h_g_le_g_2)) h_log_d_le_e hsize
  have has_fderiv_series : 𝒜.decomposition_existence_witt_vector_valuation_filtration_2 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, prod_monic, h_q0_bound, hR₀⟩ := h_bound_57 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, total_coeff_degree, scaled_eval_bound_2, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ prod_monic h_q0_bound
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧
        combinatorial_data_structure.monic_homogeneous_degree_condition 𝓜 { f.1 with N := power_2 * f.1.N } (power_2 * l) (power_2 * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_radius_bound, hr0_property⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_radius_bound hr0_property
    choose R r_expression h_mem_span_4 using hR
    refine ⟨m, Q, A, R, h, hh, total_coeff_degree, scaled_eval_bound_2, fun i => ⟨ball_radius_monotone (hA i).1 ?_, fun f => ⟨ball_radius_monotone (r_expression i f) ?_,
      height_with_unity_prepended p n c f (Q i) (R i f) (h_mem_span_4 i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  set seq_E2_toM : ℕ := G g'' + 8 * (g' + e + G g' + 1) with h_seq_e2_def
  have h_iterate_twelfth_bound : seq_E2_toM ≤ G^[12] g' := iterate_bound_twelfth hG h_iterate_bound_18 (heG.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hgg'))
  have g_le_seq : g' ≤ seq_E2_toM := by omega
  have hsum : n + max e p₀ + e + d + Fintype.card γ + Fintype.card (Fin s) + Fintype.card Bool +
      Fintype.card (tower_data_probabilistic_independence_bounds Φ s) + Fintype.card 𝒞 ≤ seq_E2_toM := by
    have hmax : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    omega
  have hr0 : 0 < r := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h0)
    linarith
  have h_intro_5 : max (max C C') 0 ≤ (seq_E2_toM : ℝ) := by
    have h1 : (g : ℝ) ≤ seq_E2_toM := Nat.cast_le.2 (hgg'.trans g_le_seq)
    have h2 : (g' : ℝ) ≤ seq_E2_toM := Nat.cast_le.2 g_le_seq
    exact max_le (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have h_aeval_in_p : 1 ≤ (seq_E2_toM : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 g_le_seq) hr0.le)
  obtain ⟨ρ, rho_lower_bound, h_product_result⟩ := product γ (Fin s) Bool (tower_data_probabilistic_independence_bounds Φ s) 𝒞 𝒜 I n (max e p₀) e d seq_E2_toM 1 (max (max C C') 0) r
    trivial hn (jacobian_nondegenerate I germ_weighted_count) has_fderiv_series hsum (upward_closed_field_jacobian_criterion_main_3 cover_result (by omega)) (by rw [mul_one]; exact_mod_cast
      (show 1 ≤ seq_E2_toM by omega)) h_intro_5 h_aeval_in_p
  have hρ : 0 < ρ := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G seq_E2_toM) : (0 : ℝ) ≤ G seq_E2_toM) (not_lt.1 h0)
    linarith
  have hGG' : (G seq_E2_toM : ℝ) ≤ G' g' := Nat.cast_le.2 (hL.le (hG.iterate_bound_apply_g h_iterate_twelfth_bound) (by norm_num))
  refine ⟨ρ, rho_lower_bound.trans (mul_le_mul_of_nonneg_right hGG' hρ.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg h_threshold_pos boolean_component_weight hu hdl hW slope_eq_lambda ha hb horder
  have left_kernel_of_one_minus_eps : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have moller_character_formula : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := germ_weighted_count F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW slope_eq_lambda
  have cons_le_sum_pairs : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_defect_nonzero : ∀ (κ : combinatorial_data_structure Φ B s) (l₀ D₀ : ℕ), κ.power_param 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (cons_le_sum_pairs _)) (pow_ne_zero _ (cons_le_sum_pairs _))) (Units.ne_zero _)
  obtain ⟨hD0, h_w_nonneg, hz, hβ⟩ := h_bound_34 F c t ϑ v u hdl hW slope_eq_lambda
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx left_kernel_of_one_minus_eps
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have h_sum_elim_eq : (fun f : 𝒞 => poly_eval_via_split_hom c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      ring_hom_from_pq c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.power_param 𝓜 l D v u ^ power_2 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [combinatorial_data_structure.power_param, Units.val_pow_eq_pow_val]
    ring
  have neg_inner_in_o := height_mul_additivity (fun f : 𝒞 => f.1.power_param 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_defect_nonzero _ _ _) (fun f => cons_le_sum_pairs _) power_2 D' a' b'
  have hS : logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => f.1.power_param 𝓜 l D v u) a' b' =
      logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := height_upper_bound_height_bound_assembly height_bound_by_places_height_bound_assembly_3 v cons_le_sum_pairs (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := boolean_component_weight g
      rw [diophantine_approximation_height_bounds.ht, hd, div_le_iff₀ moller_character_formula] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) left_kernel_of_one_minus_eps
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 moller_character_formula.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_submodule_pow_le : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ power_2 := by
    have h1 : max C 0 ≤ (g : ℝ) := max_le strong_kernel_prop (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * Fintype.card Φ * max C 0 ≤ D' * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [h_power_def]
    push_cast
    linarith
  have add_order_eq_n : 1 * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => poly_eval_via_split_hom c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      ring_hom_from_pq c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_sum_elim_eq, neg_inner_in_o, hS]
    have nonneg_product_2 : 0 ≤ (d : ℝ) * J := mul_nonneg moller_character_formula.le left_kernel_of_one_minus_eps
    have h1 : (power_2 : ℝ) * (d * J) ≤ power_2 * logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ power_2 * (d * J) :=
      mul_le_mul_of_nonneg_right h_submodule_pow_le nonneg_product_2
    have hdn : 0 < d := by exact_mod_cast moller_character_formula
    have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left left_kernel_of_one_minus_eps moller_column_decomposition
    linarith
  exact h_product_result F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← bounded_integral_power_and_root i]
        exact (boolean_component_weight _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (h_threshold_pos.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_w_nonneg
    (fun f h0 => h_defect_nonzero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) add_order_eq_n

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
