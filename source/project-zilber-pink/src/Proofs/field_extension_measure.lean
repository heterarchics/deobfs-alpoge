import Proofs.rational_matrix_clearable
import Proofs.theta_series_quadratic_forms_3
import Proofs.weighted_valuation_heights

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.homogeneous_limit_heights
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.derivation_eval_structure
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure main_conjugation_result Le scale_integer_matrix Q_a_le_J)
open theta_series_lie_algebra.B (weighted_matrix_sum monomial_to_poly indicator_index construct_H_from_e int_to_real_matrix_map)

variable {g r M : ℕ}

theorem exists_field_extension_for_power (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] {n : ℕ} (n0 : 0 < n) {x : ℂ} (h : x ^ n ∈ k) : ∃ K : vector_field_and_frame_conditions,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * n ∧ x ∈ K := by
  have hp := Polynomial.monic_X_pow_sub_C (⟨_, h⟩ : k) n0.ne'
  have hr : Polynomial.aeval x (Polynomial.X ^ n - Polynomial.C (⟨_, h⟩ : k)) = 0 := by simp
  have hi : IsIntegral k x := ⟨_, hp, hr⟩
  haveI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin k {x}).restrictScalars ℚ,
    Module.Finite.trans (R := ℚ) k (IntermediateField.adjoin k {x}),
    fun y hy => (IntermediateField.adjoin k {x}).algebraMap_mem ⟨y, hy⟩,
    (Module.finrank_mul_finrank ℚ k (IntermediateField.adjoin k {x})).ge.trans (Nat.mul_le_mul_left _ ?_),
    IntermediateField.mem_adjoin_simple_self k x⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_natDegree (minpoly.min k x hp hr)).trans Polynomial.natDegree_X_pow_sub_C.le

theorem error_bound_for_injective_evaluation {ι : Type} (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (γ : ι → ℂ) (N : ℕ)
    (h : ∀ i (K : vector_field_and_frame_conditions), FiniteDimensional ℚ K → k ≤ K → ∃ K' : vector_field_and_frame_conditions, FiniteDimensional ℚ K' ∧ K ≤ K' ∧
      Module.finrank ℚ K' ≤ Module.finrank ℚ K * N ∧ γ i ∈ K') (s : Finset ι) : ∃ K : vector_field_and_frame_conditions, FiniteDimensional ℚ K ∧
      k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * N ^ s.card ∧ ∀ i ∈ s, γ i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, f, l, d, m⟩ := ih
    obtain ⟨K', f', l', d', m'⟩ := h a K f l
    refine ⟨K', f', l.trans l', ?_, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ m') fun h => l' (m i h)⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact d'.trans (Nat.mul_le_mul_right _ d)

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem tag_submodule_bounded_by_filtration (h1 : main_conjugation_result) {x : κ → ℂ} {y : κ' → ℂ} (hy : polynomial_data_structure y) (x0 : x ≠ 0) {s : ℂ} (s0 : s ≠ 0)
    (h : ∀ i, ∃ j, s * x i = y j) : polynomial_data_structure x ∧ minimal_height_height_bounds_and_theta_series_approximation x ≤ minimal_height_height_bounds_and_theta_series_approximation y := by
  have l : Le 0 (s • x) y := fun Γ _ ν t _ => by
    rw [pow_zero, one_mul]
    exact Finset.sup_le fun i _ => by
      obtain ⟨j, e⟩ := h i
      rw [Pi.smul_apply, smul_eq_mul, e]
      exact Finset.le_sup (f := fun j => ν (y j)) (Finset.mem_univ j)
  obtain ⟨a, b⟩ := (h1.1 _ _ _ _ _ l).2 hy (smul_ne_zero s0 x0)
  have c := (h1.2.1 _ _ a).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at c
  exact ⟨c.1, by rw [c.2]; simpa using b⟩

theorem secondary_result (h0 : quotient_ker_one_minus_sigma_mod_range) {k : vector_field_and_frame_conditions} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : triangular_group_structure k x) (x0 : x ≠ 0) : polynomial_data_structure x :=
  (h0.1 κ x).2.1.2 ⟨x0, fun i j => (IsAlgebraic.of_finite ℚ (⟨_, h i j⟩ : k)).algHom k.val⟩

theorem measure_nonneg_field_extensions_and_dependence_measures (h0 : quotient_ker_one_minus_sigma_mod_range) {x : κ → ℂ} (h : polynomial_data_structure x) : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation x :=
  let ⟨t, ht⟩ := h; ((h0.1 κ x).1 t ht).1 ▸ ((h0.1 κ x).1 t ht).2

theorem twisted_gl_map (h1 : main_conjugation_result) {ι : Type} {x : κ → ℂ} (hx : polynomial_data_structure x) (x0 : x ≠ 0) {γ : ι → ℂ} {H : ℝ}
    (hγ : ∀ p, polynomial_data_structure ![1, γ p] ∧ minimal_height_height_bounds_and_theta_series_approximation ![1, γ p] ≤ H) {e : ι → κ → ℂ} (e0 : ∀ p i, e p i ≠ 0)
    (he : ∀ p i, ∃ b, e p i = ![1, γ p] b) (s : Finset ι) :
    polynomial_data_structure (fun i => x i * ∏ p ∈ s, e p i) ∧ minimal_height_height_bounds_and_theta_series_approximation (fun i => x i * ∏ p ∈ s, e p i) ≤ minimal_height_height_bounds_and_theta_series_approximation x + s.card * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    obtain ⟨i₀, h0⟩ := Function.ne_iff.1 x0
    obtain ⟨p1, p2⟩ := h1.2.2 _ _ _ _ ih.1 (hγ a).1
    obtain ⟨q_bracket_bound, pm_identity⟩ := tag_submodule_bounded_by_filtration h1 (x := fun i => x i * ∏ p ∈ insert a s, e p i) p1 (Function.ne_iff.2
      ⟨i₀, mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun p _ => e0 p i₀)⟩) one_ne_zero fun i => by
        obtain ⟨b, hb⟩ := he a i
        exact ⟨(i, b), by rw [one_mul, Finset.prod_insert ha, hb, mul_comm (![1, γ a] b), mul_assoc]⟩
    refine ⟨q_bracket_bound, pm_identity.trans ?_⟩
    rw [p2, Finset.card_insert_of_notMem ha]
    push_cast
    linarith [ih.2, (hγ a).2]

end

theorem shift (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm) :
    T + corner_pair g S ∈ extended_siegel_domain g r ∧ delta_i (T + corner_pair g S) = delta_i T ∧ abs_ev (T + corner_pair g S) = abs_ev T ∧
      at_5 (T + corner_pair g S) = at_5 T + S ∧ ∀ k : coefficient_sum_type g r M, co M (T + corner_pair g S) k = co M T k * ex (weighted_matrix_sum S k.1 / 2) := by
  obtain ⟨-, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T) _ (a2.add hS)
  rw [a_le_t_minus_invR_times_J_with_Q]
  refine ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, fun ⟨o, c⟩ => ?_⟩
  rw [B.coefficient_formula_theta_series_quadratic_forms bound_iterated, B.coefficient_formula_theta_series_quadratic_forms hT, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, B.quadratic_form_additive_theta_series_quadratic_forms, add_div, B.exp_addition_formula, mul_assoc]

theorem exists_symmetric_set_with_given_coefficients (t : optional_ordered_pair r → ℂ) (h : t none = 0) : ∃ S : triplet_structure r, S.IsSymm ∧ ∀ o, weighted_matrix_sum S o = t o := by
  obtain ⟨S, s1, s2, cancellation_mod_three⟩ : ∃ S : triplet_structure r, S.IsSymm ∧ (∀ i, S i i = t (B.digit_weighted_with_piecewise_gamma i)) ∧ ∀ i j (h : i < j),
      S i j = (t (some ⟨(i, j), h.le⟩) - (t (B.digit_weighted_with_piecewise_gamma i) + t (B.digit_weighted_with_piecewise_gamma j))) / 2 := by
    refine ⟨Matrix.of fun i j => if i = j then t (B.digit_weighted_with_piecewise_gamma i) else
      (t (some ⟨(min i j, max i j), min_le_max⟩) - (t (B.digit_weighted_with_piecewise_gamma i) + t (B.digit_weighted_with_piecewise_gamma j))) / 2, IsSymm.ext fun i j => ?_,
      fun i => if_pos rfl, fun i j h => ?_⟩
    · by_cases e : i = j
      · rw [e]
      · simp only [Matrix.of_apply, if_neg e, if_neg (Ne.symm e), min_comm j i, max_comm j i, add_comm (t (B.digit_weighted_with_piecewise_gamma j))]
    · simp only [Matrix.of_apply, if_neg h.ne, min_eq_left h.le, max_eq_right h.le]
  refine ⟨S, s1, ?_⟩
  rintro (_ | ⟨⟨i, j⟩, h'⟩)
  · simp [weighted_matrix_sum, h, dotProduct, construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index]
  rcases h'.eq_or_lt with e | e
  · obtain rfl : i = j := e
    exact Eq.trans (by simp [weighted_matrix_sum, show construct_H_from_e (monomial_to_poly (some ⟨(i, i), h'⟩)) = _ from B.retraction_of_embed_std_basis i]) (s2 i)
  · have e' : i < j := e
    have : construct_H_from_e (monomial_to_poly (some ⟨(i, j), h'⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index, a, e'.ne]
      · by_cases b : k = j
        · simp [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index, b, e'.ne']
        · simp [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index, a, b]
    have h2 : weighted_matrix_sum S (some ⟨(i, j), h'⟩) = S i i + S j i + (S i j + S j j) := by simp [weighted_matrix_sum, this, mulVec_add, add_dotProduct]
    rw [h2, s1.apply i j, s2, s2, cancellation_mod_three i j e']
    ring

theorem prop_ext_implies_main_result_field_extensions_and_dependence_measures : ext_implies_uniform_exponent_chain := by
  intro X h0 h1 weight_equiv_negation hds beta g₁
  obtain ⟨M₀, p0, hb⟩ := beta g₁
  refine ⟨2 * M₀, by omega, fun M hM hd g₀ r => ?_⟩
  obtain ⟨c₂, hb⟩ := hb M hM ((dvd_mul_left _ _).trans hd) r
  obtain ⟨c₁, ho⟩ := weight_equiv_negation r
  have ad_J_is_idempotent_cubed := X.weight_div_mul_left.2.2.1
  have kernel_nonzero : ∀ {g : ℕ}, ∀ T ∈ extended_siegel_domain g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (delta_i T) hT.2).1 (abs_ev T *ᵥ monomial_to_poly o))
    exact ⟨i, by rw [B.coefficient_formula_theta_series_quadratic_forms hT]; exact mul_ne_zero hi (B.complex_exp_ne_zero_torus_fourier_theta_series _)⟩
  have quadratic_form_real_part_nonnegativity : ∀ {g : ℕ}, ∀ T ∈ extended_siegel_domain g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := kernel_nonzero T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, idempotent_commutes_with_a⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (coefficient_sum_type g₁ r M) * Fintype.card (coefficient_sum_type (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ ⟨⟨_, h_convex_comb_2, trans_basis_subset, tb⟩, _, sU, conjugation_linear_map_matrix_conjugation_and_sylvester_2⟩ ad boolean_component_weight => ?_⟩
  choose c hc using kernel_nonzero T₁ t₁
  obtain ⟨S₁, cross_term_hyp_2, q₁⟩ := exists_symmetric_set_with_given_coefficients (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) ad_J_is_idempotent_cubed t₀ cross_term_hyp_2.neg
  obtain ⟨u₁, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := shift (M := M) ad_J_is_idempotent_cubed t₁ cross_term_hyp_2
  have int_weight_to_lie := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ cross_term_hyp_2.neg
  rw [neg_neg] at int_weight_to_lie
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [int_weight_to_lie] at hz
  have hη : ∀ o, co M (T₁ + corner_pair g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [h_snd_bound, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← double_submodule_via_product] at ad
  rw [← triple_product_of_t_minus_one_is_zero] at boolean_component_weight
  have eta_pos := hc none
  clear double_submodule_via_product triple_product_of_t_minus_one_is_zero h_snd_bound q₁ int_weight_to_lie hc
  generalize co M T₁ (none, c none) = η at hη eta_pos
  generalize T₁ + corner_pair g₁ S₁ = T at u₁ u4 hz hη ad boolean_component_weight
  have hj : ∀ o x y, ∃ j, co M (T₀ + corner_pair g₀ (-S₁)) (o, x) * co M T (o, y) = co M (combine_tori T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + corner_pair g₀ (-S₁)) i = co M (combine_tori T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = scaling_factor_existence (co M (combine_tori T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := kernel_nonzero _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [scaling_factor_existence, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := secondary_result h0 pair_four_eq_neg_2 (quadratic_form_real_part_nonnegativity _ matrix_right_inverse)
  have z0 := measure_nonneg_field_extensions_and_dependence_measures h0 az
  obtain ⟨embed_single_coord, one_point_to_k⟩ := tag_submodule_bounded_by_filtration h1 az (quadratic_form_real_part_nonnegativity _ u₀) eta_pos hx
  obtain ⟨ar, pr⟩ := theta_series_lie_algebra.lie_algebra_height_and_submodule.I.transform_preserves_nonvanishing_and_bounds_height h1 az z0
  obtain ⟨ay, one_point_to_pair_snd⟩ := tag_submodule_bounded_by_filtration h1 ar (quadratic_form_real_part_nonnegativity _ u₁) (inv_ne_zero eta_pos) hy
  obtain ⟨local_trivialization, h_annihilator_2⟩ := theta_series_lie_algebra.lie_algebra_height_and_submodule.I.transform_preserves_nonvanishing_and_bounds_height h1 ay (measure_nonneg_field_extensions_and_dependence_measures h0 ay)
  have submatrix_reindex : triangular_group_structure k (co M (T₀ + corner_pair g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ eta_pos, e, e']; exact pair_four_eq_neg_2 j j'
  have ry : triangular_group_structure k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero eta_pos), e, e']; exact div_mem (pair_four_eq_neg_2 _ _) (pair_four_eq_neg_2 _ _)
  obtain ⟨D, χ, zero_pos_def, D1, hχ, hL⟩ := ho L Y h_convex_comb_2 conjugation_linear_map_matrix_conjugation_and_sylvester_2
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 zero_pos_def.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : triplet_structure r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * at_5 T).trace := ⟨_, rfl⟩
  have s2_is_symm : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have ax_schining_main : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [idempotent_commutes_with_a, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) ax_schining_main
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have f_i_nonzero : map_to_real_x (scale_integer_matrix 1 (0 : theta_series_lie_algebra.is_product_function g₁ r ℤ)) = 0 := by ext i j; simp [map_to_real_x, scale_integer_matrix]
  have step : ∀ (p : Fin r × Fin r) (K : vector_field_and_frame_conditions), FiniteDimensional ℚ K → k ≤ K → ∃ K' : vector_field_and_frame_conditions, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      polynomial_data_structure ![1, ex (S₂ p.1 p.2 / 2)] ∧ minimal_height_height_bounds_and_theta_series_approximation ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) + 1) := by
    intro p K vanishing_set_function_family def_index_map
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, vanishing_set_function_family, def_index_map unit_shift_lemma, fun i j => def_index_map (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos ax_schining_main))
      (sU.trans (Submodule.span_mono fun w ⟨w_of_EE_identity, Z, w_of_WEx_identity, W_cubed_zero⟩ => ⟨w_of_EE_identity, Z, fun i j => (w_of_WEx_identity i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), W_cubed_zero⟩))
      (fun w hw => by
        have := ad.2.2
        generalize cast_to_complex (delta_i T) = to_real_block_matrix at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, trans_basis_subset b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [f_i_nonzero, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have twisted_eval_hom : Q_a_le_J T (scale_integer_matrix 1 0) = at_5 T := by
      rw [Q_a_le_J, f_i_nonzero]; ext i j; simp [make_tuple, real_cast_bound_at_level]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * Q_a_le_J T (scale_integer_matrix 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.exp_power_rule, twisted_eval_hom, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have triangular_action_conditions : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := exists_field_extension_for_power K₁ triangular_action_conditions m₁
    have h_downward : polynomial_data_structure ![1, ex (S₂ p.1 p.2 / 2)] := secondary_result h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, h_downward, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ h_downward).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (measure_nonneg_field_extensions_and_dependence_measures h0 h_downward) (Nat.one_le_cast.2 triangular_action_conditions)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [measure_nonneg_field_extensions_and_dependence_measures h0 local_trivialization]))))
  obtain ⟨K, vanishing_set_function_family, def_index_map, iterated_shift_composition, lift_affine_point⟩ := error_bound_for_injective_evaluation k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → coefficient_sum_type g₀ r M → ℂ := fun p i => ex (construct_H_from_e (monomial_to_poly i.1) p.1 * (S₂ p.1 p.2 * construct_H_from_e (monomial_to_poly i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, construct_H_from_e (monomial_to_poly i.1) j = 0 ∨ construct_H_from_e (monomial_to_poly i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index]
      · simp only [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.complex_exponential_at_zero_equals_one]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.complex_exponential_at_zero_equals_one]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, height_one_spectrum_at_five⟩ := shift (M := M) ad_J_is_idempotent_cubed t₀ (cross_term_hyp_2.neg.add s2_is_symm)
  have embed_torsion : co M (T₀ + corner_pair g₀ (-S₁ + S₂)) = fun i => co M (T₀ + corner_pair g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [height_one_spectrum_at_five, (shift ad_J_is_idempotent_cubed t₀ cross_term_hyp_2.neg).2.2.2.2, B.quadratic_form_additive_theta_series_quadratic_forms, add_div, B.exp_addition_formula, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, weighted_matrix_sum, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have cr_applied : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, cross_term_hyp_2.neg.add s2_is_symm, ?_, def_index_map, iterated_shift_composition.trans ?_, ⟨v₀, vanishing_set_function_family, def_index_map unit_shift_lemma, fun i j => ?_⟩, ?_⟩
  · have := (extend_scalars_submodule_theta_series_lie_algebra ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (at_5 T) ((ad_J_is_idempotent_cubed g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [cr_applied, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ax_schining_main (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, lift_affine_point p hp]
    rw [embed_torsion, mul_div_mul_comm]
    exact mul_mem (def_index_map (submatrix_reindex i j)) (div_mem (m i) (m j))
  · rw [embed_torsion]
    refine (twisted_gl_map h1 embed_single_coord (quadratic_form_real_part_nonnegativity _ u₀) (fun p => (step p k matrix_left_inverse le_rfl).elim fun _ h => h.2) (fun _ _ => B.complex_exp_ne_zero_torus_fourier_theta_series _) he
      Finset.univ).2.trans ?_
    have w_of_EE_identity : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have w_of_WEx_identity : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have W_cubed_zero := one_le_pow₀ (n := a) w_of_EE_identity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right w_of_WEx_identity (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ w_of_EE_identity (Nat.le_add_left _ _)))) (by linarith))
    have W_Ex_zero_if_EE_eigen := h_annihilator_2.trans (mul_le_mul_of_nonneg_left (one_point_to_pair_snd.trans pr) (Nat.cast_nonneg _))
    rw [cr_applied, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at W_Ex_zero_if_EE_eigen
    generalize Fintype.card (coefficient_sum_type g₁ r M) * Fintype.card (coefficient_sum_type (g₀ + g₁) r M) = q at W_Ex_zero_if_EE_eigen ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at W_cubed_zero ⊢
    have h_val_eq_max : minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) + 1 ≤ ((q : ℝ) + 1) * (minimal_height_height_bounds_and_theta_series_approximation (co M (combine_tori T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h_val_eq_max (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans W_cubed_zero)),
      mul_le_mul_of_nonneg_right W_cubed_zero z0]

end theta_series_lie_algebra.homogeneous_limit_heights
