import Proofs.witt_vector_filtration_4
import Proofs.poly_specialize_rename
import Proofs.witt_vector_filtration_norm

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
  bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.number_field_p_adic_transfer (specialize unit_criterion_prop independent_pair_structure non_indep_bounded_is_small)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent height_growth_bound_algebraic_independence_bounding)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

private theorem height_nonneg_witt_vector_valuation_filtration_3_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_bound_by_max_witt_vector_valuation_filtration_3_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : normalized_norm x ≤
    log_house x := by
  have h := ((bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normalized_norm
  rw [div_le_iff₀ hd]
  linarith

private theorem eval_rename_commutes_witt_vector_valuation_filtration_3 {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ)
    (P : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) :
    eval_split_vars_hom c x (rename (variable_reindexing_map j) P) = eval_split_vars_hom c
        (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [eval_split_vars_hom, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl

theorem main_param_estimation (lift_scale_factor : height_bound_monotonicity_number_field_height_approximation) (denominator : den_clearing_bound)
    (f_is_additive : algebraic_independence_bounding.polynomial_l1_norm_height)
    {index_type_b_index_type_construction quasi_regular_sequence type_g : ℕ → ℕ} (input : multi_family_witt_condition index_type_b_index_type_construction) (formula : number_field_reduction quasi_regular_sequence)
    (merge : equal_sums_powers_main.main_height_bound_proposition type_g)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
        [Fintype κ]
    [Nonempty μ] (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) (n k len h_nat_sum_eq g₀ defect_function half_deriv_weierstrass_p_weierstrass_curve_parametrization B B' H : ℕ) (P : ℝ) (flat_case_split : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (num : μ → non_indep_bounded_is_small ζ φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.witt_vector_condition_witt_vector_construction p n k len flat_case_split c)
    (hpres : ∀ j, unit_criterion_prop (𝒜.build_witt_vector_data j) (n * k) 0 (den j) (cof j) (num j))
    (h_one_le_rho : ∀ (R : Type) [CommRing R] (c' : Option γ → R)
        (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
          (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, eval_split_vars_hom c' x (ρ' i) = (c' none * x (.inl none)) ^ h_nat_sum_eq * eval_split_vars_hom c t (𝒜.ρ i))
    (h_sum_bound_7 : n + k + card φ + card μ ≤ h_nat_sum_eq) (h_size_parameter : 𝒜.size_parameter_class h_nat_sum_eq)
    (h_bounded_height_2 : ∀ j, main_estimates_and_descent h_nat_sum_eq (den j) ∧ main_estimates_and_descent h_nat_sum_eq (cof j) ∧ ∀ l, main_estimates_and_descent h_nat_sum_eq (num j l))
    (coeff_zero_ne : index_type_b_index_type_construction h_nat_sum_eq ≤ defect_function)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card
        (μ × non_indep_bounded_is_small ζ φ) + card κ ≤ half_deriv_weierstrass_p_weierstrass_curve_parametrization)
    (hyg : half_deriv_weierstrass_p_weierstrass_curve_parametrization ≤ defect_function) (hden : main_estimates_and_descent defect_function (∏ j, rename (variable_reindexing_map j) (den j)))
    (hnum : ∀ l : μ × non_indep_bounded_is_small ζ φ, main_estimates_and_descent defect_function
      (rename (variable_reindexing_map l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (variable_reindexing_map j) (den j)))
    (num_den_bound : ∀ i, main_estimates_and_descent defect_function (ρ' i)) (hB : quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * type_g g₀ + 4 ≤ defect_function)
    (algebra_map_mem : k < defect_function) (h_gamma_in_lattice : card γ + 2 ≤ defect_function) (h_intro_14 : card ι * k + 2 ≤ defect_function) (hBB' : B ≤ B')
    (hP : 3 * ((defect_function : ℝ) + 2) ^ B ≤ P)
    (h_log_height_sum : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → eval_split_vars_hom c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (eval_split_vars_hom c t (𝒜.z j f i) / eval_split_vars_hom c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (eval_split_vars_hom c t (𝒜.β j f) / eval_split_vars_hom c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
        (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (field_jacobian_criterion_main.conductor_sum c + height_bound_function_number_field_height_approximation B' F) ≤ J →
          (∀ l, ht (t l) ≤ k * J) →
      eval_split_vars_hom c t 𝒜.D ≠ 0 → (∀ j f, eval_split_vars_hom c t (𝒜.β j f) ≠ 0) → (∀ i, eval_split_vars_hom c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (eval_split_vars_hom c t (𝒜.z j (a j w) i) / eval_split_vars_hom c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (eval_split_vars_hom c t (𝒜.z j (b j w) i) / eval_split_vars_hom c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        log_absolute_value_diophantine_approximation_framework_2 (fun f => eval_split_vars_hom c t (𝒜.β (flat_case_split i) f) / eval_split_vars_hom c t 𝒜.D) (a (flat_case_split i))
            (b (flat_case_split i)) := by
  classical
  subst hB
  obtain ⟨N, three_n_le_gn, h_sum_pow_bound⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b left_kernel_of_one_minus_eps h_norm_sq_nonneg hD hβ hρ hinf hfin horder
  have house := bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3
  have log_house_nonneg : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ height_bound_function_number_field_height_approximation B' F := ((lift_scale_factor F).2 B').1
  have hfE : height_offset F ≤ height_bound_function_number_field_height_approximation B' F := by
    rw [← (lift_scale_factor F).1]; exact ((lift_scale_factor F).2 1).2.2 _ (hB1.trans hBB')
  have h_height_bound_6 : 1 ≤ height_offset F := by rw [← (lift_scale_factor F).1]; exact ((lift_scale_factor F).2 1).1
  have hsB : height_bound_function_number_field_height_approximation (quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) F ≤ height_bound_function_number_field_height_approximation B' F := ((lift_scale_factor F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((defect_function : ℝ) + 2) ^ quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization := ⟨_, rfl⟩
  have h_comp_ne_zero : (0 : ℝ) ≤ defect_function := Nat.cast_nonneg defect_function
  have term_wnihek : (defect_function : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have h_log_height_nonneg_2 : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ defect_function := by
    have : 4 * N + 4 ≤ defect_function := by omega
    exact_mod_cast this
  have sum_abs_nonneg : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => height_nonneg_witt_vector_valuation_filtration_3_3 _
  have term_rsxenr : field_jacobian_criterion_main.conductor_sum c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (field_jacobian_criterion_main.conductor_sum c + height_bound_function_number_field_height_approximation B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) left_kernel_of_one_minus_eps
  have hQs : 2 * height_bound_function_number_field_height_approximation B' F ≤ Q * height_bound_function_number_field_height_approximation B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have log_height_bound_4 : 2 * field_jacobian_criterion_main.conductor_sum c ≤ Q * field_jacobian_criterion_main.conductor_sum c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have height_bound_le_j : height_offset F ≤ J := by linarith
  have h_sum_ne_zero : Q * (∑ x, ht (c x) + 2 * height_offset F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * field_jacobian_criterion_main.conductor_sum c :=
      mul_le_mul_of_nonneg_left (by linarith) h_log_height_nonneg_2.le
    have h2 : Q * height_offset F ≤ Q * height_bound_function_number_field_height_approximation B' F := mul_le_mul_of_nonneg_left hfE h_log_height_nonneg_2.le
    linarith
  have h_height_bound_le_2 : Q * height_bound_function_number_field_height_approximation (quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) F ≤ J := by
    have h1 : Q * height_bound_function_number_field_height_approximation (quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) F ≤ Q * height_bound_function_number_field_height_approximation B' F := mul_le_mul_of_nonneg_left hsB h_log_height_nonneg_2.le
    linarith
  have log_height_division_bound : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' h_log_height_nonneg_2]; exact h
  have h_rho_lower_bound : ∑ x, ht (c x) + 2 * height_offset F ≤ 1 / Q * J := log_height_division_bound _ h_sum_ne_zero
  have h_extra_3 : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => height_nonneg_witt_vector_valuation_filtration_3_3 (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * height_offset F ≤ defect_function * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ h_log_height_nonneg_2]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) j_squared_eq_neg_one.le
      linarith
    have h2 : 1 * J ≤ defect_function * J := mul_le_mul_of_nonneg_right (by linarith) j_squared_eq_neg_one.le
    linarith
  have h12 : 12 * (N * height_offset F) ≤ J := by
    have h1 : 4 * (N : ℝ) * height_offset F ≤ Q * height_offset F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * height_offset F ≤ Q * height_bound_function_number_field_height_approximation B' F := mul_le_mul_of_nonneg_left hfE h_log_height_nonneg_2.le
    linarith
  have abs_norm_pos : (N : ℝ) * J ≤ defect_function * J := mul_le_mul_of_nonneg_right (by linarith) j_squared_eq_neg_one.le
  have gj_nonneg : 1 / (defect_function : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) j_squared_eq_neg_one.le
  obtain ⟨int_matrix_to_complex_matrix, point_y_coordinate, h_witness_32, denominator_property, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, opaque_satisfies_relation_at_tau, h_degree_bound, denom_transfer, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F ι Finset.univ t
  have h_teichmuller_zero : ∑ l ∈ Finset.univ, ht (t l) + 2 * height_offset F ≤ defect_function * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => h_norm_sq_nonneg l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_card_bound_11 : (card ι : ℝ) * k + 2 ≤ defect_function := by exact_mod_cast h_intro_14
    have h1 := mul_le_mul_of_nonneg_right h_card_bound_11 j_squared_eq_neg_one.le
    linarith
  obtain ⟨hz, quot_bound⟩ := h_log_height_sum F J c t hJ1 h_extra_3 h_norm_sq_nonneg hD
  have hm := fun j : μ => h_sum_pow_bound F J (fun f i => eval_split_vars_hom c t (𝒜.z j f i) / eval_split_vars_hom c t 𝒜.D)
    (fun f => eval_split_vars_hom c t (𝒜.β j f) / eval_split_vars_hom c t 𝒜.D) (a j) (b j) height_bound_le_j (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, quot_bound j f⟩) (hfin j) (hinf j)
  choose nn ww indexed_scalar_family gg lie_ideal_dimension_bounds symplectic_family_condition symplectic_cond choose_symplectic lie_ideal_dim_bound h_m_le_j using hm
  have h_nonneg : ∀ j, 0 ≤ choose_symplectic j ∧ 0 ≤ lie_ideal_dim_bound j := fun j => by
    obtain ⟨norm_sq_bound, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := h_m_le_j j
    obtain ⟨pair_zero_eq_encode_decode_state, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(log_house_nonneg _).trans (norm_sq_bound pair_zero_eq_encode_decode_state true).2.1, (log_house_nonneg _).trans (hyg pair_zero_eq_encode_decode_state).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim int_matrix_to_complex_matrix point_y_coordinate
  let off_diagonal_block : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt opaque_satisfies_relation_at_tau)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then indexed_scalar_family q.1 r.1 else if r.2 =
            3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then lie_ideal_dimension_bounds q.1 else symplectic_family_condition q.1) q.2))
    (fun l => l.2.elim (symplectic_cond l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (defect_function : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then lie_ideal_dim_bound q.1 / J else if r.2 = 3 then (defect_function : ℝ) else choose_symplectic q.1 / J)
        (fun r => if r = 0 then (defect_function : ℝ) else log_house (symplectic_family_condition q.1) / J) q.2))
    (fun l => l.2.elim (defect_function : ℝ) fun _ => choose_symplectic l.1 / J)
  let xj : μ → independent_pair_structure ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => off_diagonal_block (.inl (.inl o))) fun v => off_diagonal_block (.inl (.inr (j, v)))
  have v_le_bound_expr : ∀ j P, eval_split_vars_hom cs (off_diagonal_block ∘ Sum.inl) (rename (variable_reindexing_map j) P) = eval_split_vars_hom cs (xj j) P :=
    fun j P => eval_rename_commutes_witt_vector_valuation_filtration_3 cs _ j P
  have weighted_monomial_function : ∀ j, eval_split_vars_hom cs (xj j) (den j) ≠ 0 ∧
      ∀ o, eval_split_vars_hom cs (xj j) (den j) * off_diagonal_block (.inr (j, o)) = eval_split_vars_hom cs (xj j) (num j o) := by
    intro j
    obtain ⟨norm_sq_bound, hyg, h_7, fiber_product, h_bound_16, obtain_witness_2, omega1_relation, h_last_3, obtain_component_2, hS0, fiber_product_construction, hnorm⟩ := h_m_le_j j
    have hxd : ∀ f s, xj j (independent_pair_structure.pair_with_bool f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = indexed_scalar_family j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).1)
      (by simp [poly_eval_via_split_hom, multivariate_polynomial_data_witt_vector_valuation_filtration_3.build_witt_vector_data])
    simp only [multivariate_polynomial_data_witt_vector_valuation_filtration_3.build_witt_vector_data, poly_eval_via_split_hom, Polynomial.eval₂_C] at hP
    obtain ⟨h_first_component_2, -, h_p_witness⟩ := hP
    have h_tau := fun r s => bounded_height_framework.V.number_field_p_adic_transfer.finsupp_weight_filtration.product_sum_identity_with_invariants (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (eval_split_vars_hom c t 𝒜.D) (fun f => eval_split_vars_hom c t (𝒜.β j f)) hD
          (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (independent_pair_structure.pair_with_bool f true)) ^ (n * k) /
          (eval_split_vars_hom c t (𝒜.β j f) / eval_split_vars_hom c t 𝒜.D) =
        ∑ f, (indexed_scalar_family j f : F) * nn j f true ^ (n * k) / (eval_split_vars_hom c t (𝒜.β j f) / eval_split_vars_hom c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have det_diophantine : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (independent_pair_structure.pair_with_bool f false)) ^ (n * k) /
          (eval_split_vars_hom c t (𝒜.β j f) / eval_split_vars_hom c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (eval_split_vars_hom c t (𝒜.β j f) / eval_split_vars_hom c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have H_product_rule : ∏ f, eval_split_vars_hom c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (eval_split_vars_hom (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine h_first_component_2.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f =>
          isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_witness_32)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_degree_bound)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_16)
        · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
      · rw [h_tau, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
    have hden : algebraMap (𝓞 F) F (eval_split_vars_hom cs (xj j) (den j)) =
        eval_split_vars_hom (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))
            (den j) :=
      bounded_height_framework.V.number_field_p_adic_transfer.finsupp_weight_filtration.algebra_map_commutes_with_evaluation_height_multivariate_poly_evaluation_bounds _ _ _
    have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (off_diagonal_block (.inr (j, l))))).mpr
        ⟨fun f s i => by
        change eval_split_vars_hom c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (eval_split_vars_hom c t (𝒜.z j f i) / eval_split_vars_hom c t 𝒜.D) := ((norm_sq_bound f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [h_tau, h_tau, hS, det_diophantine]
        change algebraMap (𝓞 F) F (symplectic_family_condition j) * _ =
          algebraMap (𝓞 F) F (lie_ideal_dimension_bounds j) * (_ + algebraMap (𝓞 F) F (symplectic_cond j) * _)
        linear_combination (∏ f, eval_split_vars_hom c t (𝒜.β j f)) * fiber_product_construction⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, bounded_height_framework.V.number_field_p_adic_transfer.finsupp_weight_filtration.algebra_map_commutes_with_evaluation_height_multivariate_poly_evaluation_bounds]
    exact hrel o
  have existence_special_eigenvector : solution_structure_number_field_height_approximation (∏ j, rename (variable_reindexing_map j) (den j))
      (fun l : μ × non_indep_bounded_is_small ζ φ => rename (variable_reindexing_map l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (variable_reindexing_map j) (den j)) defect_function (quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) (1 / ((defect_function : ℝ) + 2) ^ quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) J cs off_diagonal_block τ int_matrix_to_complex_matrix := by
    rw [← hQ]
    refine ⟨log_height_division_bound _ h_height_bound_le_2, ?_, ?_, ?_, ?_, ⟨h_witness_32, (height_bound_by_max_witt_vector_valuation_filtration_3_3 int_matrix_to_complex_matrix).trans (denominator_property.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact denominator_property.trans h_rho_lower_bound
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_rho_lower_bound
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨denom_transfer.trans h_teichmuller_zero, le_rfl⟩
        | some l => exact ⟨(specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).2.trans h_teichmuller_zero, le_rfl⟩
      · obtain ⟨norm_sq_bound, hyg, h_7, fiber_product, -⟩ := h_m_le_j j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change log_house (nn j f false) ≤ choose_symplectic j / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f false).2.1
          · change choose_symplectic j / J ≤ defect_function
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans abs_norm_pos
        · refine ⟨?_, ?_⟩
          · change log_house (nn j f true) ≤ choose_symplectic j / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f true).2.1
          · change choose_symplectic j / J ≤ defect_function
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans abs_norm_pos
        · refine ⟨?_, ?_⟩
          · change log_house (indexed_scalar_family j f) ≤ lie_ideal_dim_bound j / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · change lie_ideal_dim_bound j / J ≤ defect_function
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans abs_norm_pos
        · refine ⟨?_, le_rfl⟩
          change log_house (gg j f) ≤ defect_function * J
          exact (hyg f).2.trans abs_norm_pos
      · obtain ⟨-, -, -, -, -, obtain_witness_2, -, h_last_3, -⟩ := h_m_le_j j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change log_house (lie_ideal_dimension_bounds j) ≤ defect_function * J
          exact obtain_witness_2.trans abs_norm_pos
        · refine ⟨?_, ?_⟩
          · change log_house (symplectic_family_condition j) ≤ log_house (symplectic_family_condition j) / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · change log_house (symplectic_family_condition j) / J ≤ defect_function
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_3.trans (mul_le_mul_of_nonneg_left height_bound_le_j (Nat.cast_nonneg N))).trans abs_norm_pos
      · obtain ⟨norm_sq_bound, -, h_7, -, -, -, -, -, obtain_component_2, -⟩ := h_m_le_j j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house (symplectic_cond j) ≤ defect_function * J
          exact obtain_component_2.trans abs_norm_pos
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change log_house (ww j f s i) ≤ choose_symplectic j / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound f s).2.2 i).2
          · change choose_symplectic j / J ≤ defect_function
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans abs_norm_pos
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [v_le_bound_expr]; exact (weighted_monomial_function j).1
    · rintro ⟨j, o⟩
      change eval_split_vars_hom cs (off_diagonal_block ∘ Sum.inl) (∏ j, rename (variable_reindexing_map j) (den j)) * off_diagonal_block (.inr (j, o)) =
        eval_split_vars_hom cs (off_diagonal_block ∘ Sum.inl) (rename (variable_reindexing_map j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (variable_reindexing_map j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [v_le_bound_expr]
      rw [mul_right_comm, (weighted_monomial_function j).2 o]
  have h_degree_bound_4 : ∀ i, eval_split_vars_hom cs (off_diagonal_block ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := h_one_le_rho F (fun g => algebraMap (𝓞 F) F (cs g))
        (fun l => algebraMap (𝓞 F) F ((off_diagonal_block ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_n l (Finset.mem_univ _)).1) i
    rw [bounded_height_framework.V.number_field_p_adic_transfer.finsupp_weight_filtration.algebra_map_commutes_with_evaluation_height_multivariate_poly_evaluation_bounds, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ log_house (symplectic_family_condition (flat_case_split i)) / J + lie_ideal_dim_bound (flat_case_split i) / J + ((n * k : ℕ) : ℝ) *
      (choose_symplectic (flat_case_split i) / J) ∧
      (log_house (symplectic_family_condition (flat_case_split i)) / J + lie_ideal_dim_bound (flat_case_split i) / J + ((n * k : ℕ) : ℝ) * (choose_symplectic (flat_case_split i) / J) + 1 / defect_function) * J ≤
        normalized_norm (off_diagonal_block (.inl (.inr (flat_case_split i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, h_last_3, -, -, -, hnorm⟩ := h_m_le_j (flat_case_split i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (log_house_nonneg _) j_squared_eq_neg_one.le) (div_nonneg (h_nonneg _).2 j_squared_eq_neg_one.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (h_nonneg _).1 j_squared_eq_neg_one.le)), ?_⟩
    change _ ≤ normalized_norm (lie_ideal_dimension_bounds (flat_case_split i))
    have specialized_chart_implication : J ≤ log_absolute_value_diophantine_approximation_framework_2 (fun f => eval_split_vars_hom c t (𝒜.β (flat_case_split i) f) / eval_split_vars_hom c t 𝒜.D) (a (flat_case_split i))
        (b (flat_case_split i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ moller_character_formula]; linarith only [horder i hi]
    have expand : (log_house (symplectic_family_condition (flat_case_split i)) / J + lie_ideal_dim_bound (flat_case_split i) / J + ((n * k : ℕ) : ℝ) *
        (choose_symplectic (flat_case_split i) / J) + 1 / defect_function) * J =
        log_house (symplectic_family_condition (flat_case_split i)) + lie_ideal_dim_bound (flat_case_split i) + ((n * k : ℕ) : ℝ) * choose_symplectic (flat_case_split i) + 1 / defect_function * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ j_squared_eq_neg_one.ne', div_mul_cancel₀ _ j_squared_eq_neg_one.ne',
          mul_assoc,
        div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
    refine expand.trans_le ?_
    have h1 : lie_ideal_dim_bound (flat_case_split i) + ((n * k : ℕ) : ℝ) * choose_symplectic (flat_case_split i) + J - N * height_offset F ≤
        normalized_norm (lie_ideal_dimension_bounds (flat_case_split i)) := by
      linarith only [hnorm, specialized_chart_implication]
    linarith only [h1, h_last_3, h12, gj_nonneg, j_squared_eq_neg_one]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × non_indep_bounded_is_small ζ φ) κ _ _ ρ'
    (fun a => .inr (flat_case_split a, .inr 0)) n len half_deriv_weierstrass_p_weierstrass_curve_parametrization defect_function hn hyL hyg hden hnum num_den_bound F J
    (fun a => log_house (symplectic_family_condition (flat_case_split a)) / J + lie_ideal_dim_bound (flat_case_split a) / J + ((n * k : ℕ) : ℝ) * (choose_symplectic (flat_case_split a) / J)) cs off_diagonal_block
        τ int_matrix_to_complex_matrix existence_special_eigenvector
    h_degree_bound_4 hγ ?_
  intro p _ s hp hsN
  have hu : s int_matrix_to_complex_matrix * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have s_comp_c_eq : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
    change s (point_y_coordinate g) = s int_matrix_to_complex_matrix * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len h_nat_sum_eq flat_case_split den cof num ρ' hn hpres h_sum_bound_7 h_size_parameter h_bounded_height_2 h_one_le_rho p
      (s ∘ cs) _ s_comp_c_eq
    (hchain p (algebra_map_mem.trans hp) _) τ (fun j => choose_symplectic j / J) (fun j => lie_ideal_dim_bound j / J)
    (fun j => ⟨div_nonneg (h_nonneg j).1 j_squared_eq_neg_one.le, fun f =>
        ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    defect_function coeff_zero_ne

end bounded_height_framework.witt_vector_valuation_filtration
