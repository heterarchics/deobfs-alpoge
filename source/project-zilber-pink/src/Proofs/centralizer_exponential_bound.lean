import Proofs.block_matrix_factorization
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G

theorem commutes_with_span {𝔥 : Lie g} {x : matrix_over g ℚ} (h : ∀ A ∈ 𝔥, A * x = x * A) {Y : matrix_over g ℝ} (hY : Y ∈ real_span_lie 𝔥) :
    Y * map_to_real_x x = map_to_real_x x * Y :=
  sub_eq_zero.1 (linear_map_preserves_extension (U := 𝔥.toSubmodule) (LinearMap.mulRight ℝ (map_to_real_x x) - LinearMap.mulLeft ℝ (map_to_real_x x)) ⊥
    (fun A hA => sub_eq_zero.2 ((rat_det_mul A x).symm.trans ((congrArg map_to_real_x (h A hA)).trans (rat_det_mul x A)))) Y hY)

theorem matrix_entry_bound_diophantine_bounded_span {m n : Type} {q N : ℕ} {z : Matrix m n ℤ} (hq : 0 < q) (h : ∀ i j, |z i j| ≤ N) {X : ℝ} (hX : (N : ℝ) ≤ X) :
    shift_le_out (X ^ 1) (le_pow_base_bound (scale_integer_matrix q z)) := fun i j => by
  have e : le_pow_base_bound (scale_integer_matrix q z) i j = (z i j : ℂ) / q := by simp [le_pow_base_bound, scale_integer_matrix, div_eq_inv_mul]
  rw [e, norm_div, Complex.norm_intCast, Complex.norm_natCast, pow_one]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (le_trans ?_ hX)
  exact_mod_cast h i j

theorem embed_inr_to_complex (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (adm : membership_characterization_diophantine_bounded_span) (finsupp_of_tuple : property_with_bound) (matrix_entry_bound_bounded_approximation_properties_2_3 : projection_bound_statement_diophantine_bounded_span) : main_rank_bound := by
  intro g r
  obtain ⟨e₁, h₁⟩ := matrix_entry_bound_bounded_approximation_properties_2_3 g r
  obtain ⟨e₂, h₂⟩ := finsupp_of_tuple (fin_g_coproduct g) (Fin r)
  obtain ⟨e₃, h₃⟩ := finsupp_of_tuple (Fin r) (Fin r)
  obtain ⟨e₄, h₄⟩ := exists_nat_ceil_dominates_power (Fintype.card (fin_g_coproduct g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, ?_⟩
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, h_rat_between, hs₀, boolean_component_weight, hs, ht, hj, -, sU, conjugation_linear_map_matrix_conjugation_and_sylvester_2⟩ h0 hγ ⟨⟨hT₁, -, j_invariant_shifted_product, -⟩, adic_complete_add_hom_zero⟩ hA hcomm hε P_holds_for_algebra_map
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h₁ 𝔥 U _ B hB hA j_invariant_shifted_product ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have shift_two : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have c0_prime_bound := up e₁ (by omega)
  have n0_times_c0_cubed_bound := (shift_two e₂).trans (up _ (by omega))
  have delta_le_v0_times_two_pow_T := (shift_two e₃).trans (up _ (by omega))
  have n_is_positive_choice_cardinality_bounds := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at P_holds_for_algebra_map
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at n_is_positive_choice_cardinality_bounds
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds P_holds_for_algebra_map
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (fin_g_coproduct g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) n_is_positive_choice_cardinality_bounds
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) n_is_positive_choice_cardinality_bounds
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast h_rat_between) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((double_pow_le_next_pow_diophantine_bounded_span hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (scale_integer_matrix q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : galois_sum_bound_prop B T) => height_bound_matrix_operations hX hg hr (P := fun j k => le_pow_base_bound (P j k)) (T := T)
    (fun j k a b => by
      have : ‖le_pow_base_bound (P j k) a b‖ = ‖P j k a b‖ := by simp [le_pow_base_bound, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((two_pow_le_ack_three j k).1 a b).trans c0_prime_bound)
    (matrix_entry_bound_diophantine_bounded_span hq boolean_component_weight (hN.trans x1)) (matrix_entry_bound_diophantine_bounded_span hq hs (hN.trans x1)) (bound_mono_real hT.2.1 (by rwa [pow_one]))
  have hem := polynomial_maps_are_polynomials (fun j k => le_pow_base_bound (P j k)) (le_pow_base_bound (scale_integer_matrix q v₀)) (le_pow_base_bound (scale_integer_matrix q s₀))
  have hI : monotone_predicate_le ((q : ℚ) • scale_integer_matrix q v₀) := by
    rw [scale_integer_matrix, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact monotone_predicate_le.map v₀
  generalize scale_integer_matrix q v₀ = b₀ at ad hfb hem hI
  generalize scale_integer_matrix q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ extended_siegel_domain g r) (h : matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T)) =>
    to_transfer_data l1 ad_J_is_idempotent_cubed hT P (fun j k => commutes_with_span (two_pow_le_ack_three j k).2 h.2.2) (le_pow_base_bound b₀) (le_pow_base_bound c₀)
  have val_in_ring_of_int : ∀ x, bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) (le_pow_base_bound x) = le_pow_base_bound (cauchy_approximation P x) := fun x => (vec_mat_map_ring_hom (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U, bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) y = y := fun y hy => sub_eq_zero.1
    (linear_map_preserves_extension (bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((val_in_ring_of_int x).trans (congrArg le_pow_base_bound (p2 x hx)))) y hy)
  have exists_subalgebra_with_measure_equality : ∀ y, bilinear_form_from_matrix_linear_map (fun j k => le_pow_base_bound (P j k)) y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U := fun y =>
    linear_map_preserves_extension _ _ (fun x _ => (val_in_ring_of_int x).symm ▸ map_mem_extension ℂ (p1 x)) y (all_complex_matrices_in_full_scalar_extension y)
  have matrix_map_subtype : ∀ v : theta_series_lie_algebra.is_product_function g r ℝ, real_cast_bound_at_level (v - map_to_real_x b₀) = real_cast_bound_at_level v - le_pow_base_bound b₀ := fun v => by rw [map_sub_distributive, complexify_rational_matrix]
  have cS : ∀ (c : neighborhood_structure r ℚ) (b : theta_series_lie_algebra.is_product_function g r ℚ) (v : theta_series_lie_algebra.is_product_function g r ℝ),
      real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) v) = le_pow_base_bound c + (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (le_pow_base_bound b) (real_cast_bound_at_level v) := fun c b v => by
    rw [combined_condition_additive, projection_equivariant, complexify_rational_matrix, ← complexify_rational_matrix b, show real_cast_bound_at_level (make_tuple (map_to_real_x b) v) = make_tuple (real_cast_bound_at_level (map_to_real_x b)) (real_cast_bound_at_level v) from symplectic_pairing_map_ring_hom ofRealHom _ _]
    push_cast
    rfl
  have cross_coefficient_transfer_main_result : ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔮 T → solve_linear_system (fun j k => le_pow_base_bound (P j k)) (le_pow_base_bound b₀) T = 0 ∧
      zmod_two (fun j k => le_pow_base_bound (P j k)) (le_pow_base_bound b₀) (le_pow_base_bound c₀) T ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have a_le_t_minus_invR_times_J_with_Q := real_to_complex_preserves_scalar_extension a2
    rw [matrix_map_subtype] at a_le_t_minus_invR_times_J_with_Q
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ a_le_t_minus_invR_times_J_with_Q)
    exact ⟨by rw [g1, fix _ a_le_t_minus_invR_times_J_with_Q, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (determinant_pair_in_span ht.2.2.2 a_le_t_minus_invR_times_J_with_Q (exists_subalgebra_with_measure_equality f)))⟩
  obtain ⟨hPQ, γ₀, b, c, bdd_above_cond, eγ⟩ := (double_poly_map g r).2.2.1 γ hγ
  have exists_integer_valued_element_sharing_kernel := ((choice_q_H_pi_bound g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((double_poly_map g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have g_inverse_lipschitz := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at g_inverse_lipschitz
    rwa [g_inverse_lipschitz]
  have hb := monotone_predicate_le.map b
  have h_is_integral_20 := monotone_predicate_le.map c
  have h_intro_var_62 : monotone_predicate_le (omega_is_good γ₀.1) := monotone_predicate_le.map γ₀.1
  rw [← bdd_above_cond] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ h_is_integral_20 hcs
  generalize omega_is_good γ₀.1 = γ₁ at eγ exists_integer_valued_element_sharing_kernel h_intro_var_62 hcomm
  obtain ⟨z0, span_inclusion, -⟩ := (ad_J_is_idempotent_cubed g r).1 T₀ h0.1
  have e1 := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T₀) h0.1.2 (abs_ev T₀) _ span_inclusion).2.2.2.2 γ₁ exists_integer_valued_element_sharing_kernel b₁ _ hcs
  rw [z0, ← eγ, ← (choice_q_H_pi_bound (g + r)).1] at e1
  have hsy : (at_5 T₀ + real_cast_bound_at_level (map_to_real_x ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b₁) (toR γ₁ * abs_ev T₀))).IsSymm := by
    refine span_inclusion.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, make_tuple, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, twisted_eval_hom, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ (((choice_q_H_pi_bound g).2.2.2 γ₁ exists_integer_valued_element_sharing_kernel).2 (delta_i T₀) h0.1.2).1 (toR γ₁ * abs_ev T₀ + map_to_real_x b₁) _ hsy
  rw [← e1] at ev twisted_eval_hom
  generalize multiplicative_action_instance γ.1 T₀ = T₁ at ev twisted_eval_hom hT₁ j_invariant_shifted_product adic_complete_add_hom_zero hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : map_to_real_x γ₁ * (abs_ev T₀ - map_to_real_x b₀) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := by
    refine linear_map_preserves_extension ⟨⟨fun y => map_to_real_x γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = cauchy_approximation P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [cauchy_approximation, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (two_pow_le_ack_three _ _).2]
    change map_to_real_x γ₁ * map_to_real_x x ∈ _
    rw [← rat_det_mul, this]
    exact map_mem_extension ℝ (p1 _)
  have hv1 : abs_ev T₁ - map_to_real_x b₀ = map_to_real_x γ₁ * (abs_ev T₀ - map_to_real_x b₀) + map_to_real_x (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, map_sub_is_sub, map_add_is_add, rat_det_mul, Matrix.mul_sub]
    change map_to_real_x γ₁ * abs_ev T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, h_one_le_l_2, order_preserved, hp_result⟩ := (h₂ N).2 U _ sU hn
    have d := det_lower_bound_via_denominator l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((h_intro_var_62.mul hI).add (hb.smul q)).sub_2 hI) order_preserved
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← matrix_map_subtype, hv1, combined_condition_additive, map_add, fix _ (real_to_complex_preserves_scalar_extension hu), complexify_rational_matrix, val_in_ring_of_int, add_sub_add_left_eq_sub, ← content_sub, ← complexify_rational_matrix] at g1
    have s1 := height_bound_commuting_element ad_J_is_idempotent_cubed (τ := delta_i T₁) hT₁.2 (map_to_real_x (b' - cauchy_approximation P b')) hX hg' (by positivity) (bound_mono_real j_invariant_shifted_product x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ adic_complete_add_hom_zero _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(cross_coefficient_transfer_main_result T hT).1]; rfl
    have s2 := det_upper_bound_via_entry_bound hX (by positivity) hg hr (bound_mono_real h_one_le_l_2 n0_times_c0_cubed_bound) s1
    rw [complexify_rational_matrix, content_sub, map_sub, integer_matrix_linear_form_rational_eval l (cauchy_approximation P b'), hp_result _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have global_presentation_existence_conjecture_trivial : abs_ev T₁ - map_to_real_x b₀ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := hv1 ▸ add_mem hu (map_mem_extension ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, global_presentation_existence_conjecture_trivial, ?_⟩
  have a_le_t_minus_invR_times_J_with_Q := real_to_complex_preserves_scalar_extension global_presentation_existence_conjecture_trivial
  have ackermann_bound_by_A := determinant_pair_in_span ht.2.2.2 (p := le_pow_base_bound (γ₁ * b₀ + b₁ - b₀)) (map_mem_extension ℂ hb') (real_to_complex_preserves_scalar_extension hu)
  rw [matrix_map_subtype] at a_le_t_minus_invR_times_J_with_Q
  obtain ⟨f, hf⟩ := g2 (fix _ a_le_t_minus_invR_times_J_with_Q)
  rw [cS] at a3 twisted_eval_hom ⊢
  have left_kernel_of_one_minus_eps : (le_pow_base_bound γ₁)ᵀ * J (Fin g) ℂ * le_pow_base_bound γ₁ = J (Fin g) ℂ := by
    have := congrArg le_pow_base_bound (SymplecticGroup.mem_iff'.1 exists_integer_valued_element_sharing_kernel)
    rwa [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, show le_pow_base_bound (J (Fin g) ℚ) = J (Fin g) ℂ from map_j_ideal (Rat.castHom ℂ)] at this
  have countable_alg_closed : ∀ p p' : theta_series_lie_algebra.is_product_function g r ℚ, le_pow_base_bound (bilinear_form_from_column ℚ p p') = bilinear_form_from_column ℂ (le_pow_base_bound p) (le_pow_base_bound p') := symplectic_pairing_map_ring_hom (Rat.castHom ℂ)
  have key : at_5 T₁ - (le_pow_base_bound c₀ + (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (le_pow_base_bound b₀) (real_cast_bound_at_level (abs_ev T₁))) =
      at_5 T₀ - (le_pow_base_bound c₀ + (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (le_pow_base_bound b₀) (real_cast_bound_at_level (abs_ev T₀))) +
      (2 : ℂ)⁻¹ • bilinear_form_from_column ℂ (le_pow_base_bound (γ₁ * b₀ + b₁ - b₀)) (real_cast_bound_at_level (map_to_real_x γ₁ * (abs_ev T₀ - map_to_real_x b₀))) +
      le_pow_base_bound ((2 : ℚ)⁻¹ • (c₁ + bilinear_form_from_column ℚ b₁ (γ₁ * b₀) - bilinear_form_from_column ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [twisted_eval_hom, ev, show toR γ₁ = map_to_real_x γ₁ from rfl]
    simp only [combined_condition_additive, complexify_preserves_matrix_mul, map_sub_distributive, complexify_rational_matrix, map_q_matrix_add, content_sub, mul_integral_extension_automorphism_4, map_q_matrix_smul, countable_alg_closed, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, antisymmetry_scalar left_kernel_of_one_minus_eps, bracket_self_zero_bounded_integer_lifts_and_rational_submodules, Rat.cast_inv, Rat.cast_ofNat]
    module
  have iterate_ack_four_le_ack_six := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ ackermann_bound_by_A)
  rw [key] at hf ⊢
  refine add_mem iterate_ack_four_le_ack_six (map_mem_extension ℂ ?_)
  by_contra hn
  obtain ⟨l, h_one_le_l_2, order_preserved, hp_result⟩ := (h₃ N).2 L _ conjugation_linear_map_matrix_conjugation_and_sylvester_2 hn
  have d := det_lower_bound_via_denominator l _ (2 * (q * q)) (by positivity) (by
    have := (((h_is_integral_20.smul q).smul q).add ((symplectic_pairing_integral_vectors hb (h_intro_var_62.mul hI)).smul q)).sub_2 (symplectic_pairing_integral_vectors hI ((h_intro_var_62.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) order_preserved
  have s2 := adic_complete_add_hom_zero _ (X ^ 3 * X ^ 14) (hem.2.probability_x l)
    (fun T hT => det_upper_bound_via_entry_bound hX (by positivity) hr hr (bound_mono_real h_one_le_l_2 delta_le_v0_times_two_pow_T) (hfb T hT).2) fun T hT => vanishing_on_scalar_extension hp_result _ (cross_coefficient_transfer_main_result T hT).2
  rw [hf, map_sub, map_add, vanishing_on_scalar_extension hp_result _ iterate_ack_four_le_ack_six, vanishing_on_scalar_extension hp_result _ (Submodule.smul_mem _ _ (determinant_pair_in_span ht.2.2.2 a_le_t_minus_invR_times_J_with_Q (exists_subalgebra_with_measure_equality f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
