import Proofs.component_growth_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure definability_matrix_transfer
open scheme_height_bounds.binary_tree (top_determinant_sup height_bound_valuation_norm_height_bounds column_update_ratio)

namespace kappa_bounds_and_preservation

section

variable {g J : ℕ} (κ : has_int_sieve_bilinear_intersection_axioms_2 g J)

theorem kappa_m_positive_kappa_component_bounds (j : ℕ) : 0 < κ.m j := by
  unfold has_int_sieve_bilinear_intersection_axioms_2.m
  split_ifs <;> omega

theorem kappa_m_bounded (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold has_int_sieve_bilinear_intersection_axioms_2.m
  split_ifs with h
  · exact (κ.2.1 ⟨j, h⟩).2
  · omega

theorem kappa_alpha_in_unit_interval : 0 ≤ κ.α ∧ κ.α ≤ 1 := by
  refine ⟨by unfold has_int_sieve_bilinear_intersection_axioms_2.α; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.lt_succ_iff.1 κ.2.2.2

theorem kappa_alpha_times_J_plus_one_integrality : ((J + 1 : ℕ) : ℝ) * κ.α = (((κ.2.2 : ℕ) : ℤ) : ℝ) := by
  unfold has_int_sieve_bilinear_intersection_axioms_2.α
  push_cast
  field_simp

theorem kappa_z_bound : |3 * κ.z| ≤ ((3 * dim g 2 : ℕ) : ℝ) := by
  obtain ⟨h0, h1⟩ := kappa_alpha_in_unit_interval κ
  have h2 : 0 ≤ ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) := by positivity
  have h3 : ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) ≤ (dim g 2 : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => div_le_one_of_le₀ ?_ (by positivity)).trans ?_
    · exact_mod_cast kappa_m_positive_kappa_component_bounds κ i
    · rw [Finset.card_range, nsmul_one]
      exact_mod_cast Nat.lt_succ_iff.1 κ.1.2
  have h4 : κ.α ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [Nat.cast_mul 3, has_int_sieve_bilinear_intersection_axioms_2.z, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h2 h4).trans h3) (by positivity)

theorem kappa_z_rational_integrality : ∃ a : ℤ, (((J + 1) ^ 2 * (J + 1).factorial : ℕ) : ℝ) * (3 * κ.z) = a := by
  choose c hc using fun i => Nat.dvd_factorial (kappa_m_positive_kappa_component_bounds κ i) (kappa_m_bounded κ i)
  refine ⟨3 * (κ.2.2 : ℕ) ^ 2 * ∑ i ∈ Finset.range κ.ν, c i, ?_⟩
  have h : ((J + 1).factorial : ℝ) * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) = ∑ i ∈ Finset.range κ.ν, (c i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (κ.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (kappa_m_positive_kappa_component_bounds κ i).ne'
    rw [hc i]
    push_cast
    field_simp
  have h' := kappa_alpha_times_J_plus_one_integrality κ
  push_cast at h' ⊢
  rw [← h, ← h', has_int_sieve_bilinear_intersection_axioms_2.z]
  ring

end

variable {P : Type} [has_nat_size P] {V : P → Type} (al : measurable_function_class) (deg_lex_monomial_order : ratio_suprema_closure) (tr : log_ratio_closure) (mm : matrix_weighted_sum_identity) (equiv_gamma_in_lie_algebra : basis_vector_weighted_sum_property_transcendence_main_implications)
  {S : P → hyperbolic_graph_data}

include al mm equiv_gamma_in_lie_algebra in
theorem matrix_linear_map_preservation {r s M w : P → ℕ} (hr : admissible_growth r) (hs : admissible_growth s) (hM : admissible_growth M) (hw : admissible_growth w)
    (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) :
    (grid_index_type V fun π τ => top_determinant_sup τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π))) ∧
      grid_index_type V fun π τ => height_bound_valuation_norm_height_bounds τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) :=
  (mm P V _ r (fun π τ => (A π).map τ.φ) (fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) hr
    (uniform_measure_bound.fin hM) (fun _ _ ρ _ j => al.atom fun π => A (ρ π) (j π).1 (j π).2) fun _ _ ρ hρ j =>
      equiv_gamma_in_lie_algebra _ _ _ _ (fun π => w (ρ π)) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (hw.comp hρ)).imp_right
    And.left

include tr in
theorem integer_scalar_multiplication_preserves_property {f} {c : P → ℝ} (hf : is_log_ratio_of_suprema V f) (hc : admissible_growth c) (h : ∀ π, ∃ a : ℤ, c π = a) :
    is_log_ratio_of_suprema V fun π τ => c π * f π τ :=
  tr.smul (fun _ => 1) hf hc (.const 1) fun π => ⟨one_ne_zero, by simpa using h π⟩

include tr in
theorem genus_scaled_preserves_property {f} (hS : admissible_growth S) (hf : is_log_ratio_of_suprema V f) : is_log_ratio_of_suprema V fun π τ => (2 * (S π).g - 2) * f π τ :=
  integer_scalar_multiplication_preserves_property tr hf (((admissible_growth.const 2).real_mul (g_component hS).nat_coe_real).real_sub (.const 2)) fun π => ⟨2 * (S π).g - 2, by simp⟩

variable (z : ∀ π, solution_data_main_conjecture_and_valuation_frame (V π) (S π)) (hS : admissible_growth S)

include al deg_lex_monomial_order tr hS

theorem bilinear_form_preservation {n : P → ℕ} (hn : admissible_growth n) :
    is_log_ratio_of_suprema V fun π τ => sup_det_log_bound τ.v ((z π).map τ.φ).b ((z π).map τ.φ).u (n π) := by
  refine tr.log (deg_lex_monomial_order.many (I := fun π => Fin (n π + 1))
    (f := fun π τ q => ⨆ σ : (Fin q → Fin (S π).r) × (Fin q → Fin (S π).s × Fin (S π).s),
      τ.v (Matrix.of fun i j => conditional_on_K_parameters ((z π).map τ.φ).b (((z π).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (uniform_measure_bound.fin (hn.add (.const 1))) fun _ _ ρ hρ q => ?_).1
  have hq : admissible_growth fun π => (q π : ℕ) := (hn.comp hρ).weight_dominate fun π => Nat.lt_succ_iff.1 (q π).2
  have fs := uniform_measure_bound.fin ((s_component hS).comp hρ)
  refine (deg_lex_monomial_order.many (I := fun π => (Fin (q π) → Fin (S (ρ π)).r) × (Fin (q π) → Fin (S (ρ π)).s × Fin (S (ρ π)).s))
    (f := fun π τ σ =>
      τ.v (Matrix.of fun i j => conditional_on_K_parameters ((z (ρ π)).map τ.φ).b (((z (ρ π)).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (((uniform_measure_bound.fin hq).measurable_fun_imp (uniform_measure_bound.fin ((r_component hS).comp hρ))).finprod_2 ((uniform_measure_bound.fin hq).measurable_fun_imp (fs.finprod_2 fs)))
    fun _ _ ρ' h_one_le_rho σ => deg_lex_monomial_order.atom (al.det (hq.comp h_one_le_rho) fun _ _ t_aux _ j => ?_)).1
  simp only [Matrix.of_apply, conditional_on_K_parameters, solution_data_main_conjecture_and_valuation_frame.map]
  exact al.div (al.sub (al.atom _) (al.atom _)) (al.sub (al.atom _) (al.atom _))

include mm equiv_gamma_in_lie_algebra

theorem witt_vector_preservation {J : P → ℕ} (left_kernel_of_one_minus_eps : admissible_growth J) (x : ∀ π, Fin (S π).g × has_int_sieve_bilinear_intersection_axioms_2 (S π).g (J π)) :
    is_log_ratio_of_suprema V fun π τ => ((z π).map τ.φ).complexity_expression_complexity_and_height_bounds_3 (J π) τ.v (x π) := by
  have h1 := bilinear_form_preservation al deg_lex_monomial_order tr z hS (admissible_growth.const 1)
  have h2 := bilinear_form_preservation al deg_lex_monomial_order tr z hS (r_component hS)
  have analytic_function_properties := left_kernel_of_one_minus_eps.add (admissible_growth.const 1)
  have d {w : P → ℕ} (hw : admissible_growth w) (A) :=
    (matrix_linear_map_preservation al mm equiv_gamma_in_lie_algebra (dim_g_of_bounded_weight_is_bounded hS hw) (s_component hS) (M_component hS) hw A (fun π => (z π).b) fun π => (z π).ξ).2
  have c1 := basic_2 al deg_lex_monomial_order tr mm (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS
  have c2 : is_log_ratio_of_suprema V fun π τ => (((z π).c (x π).1).map τ.φ).delta τ.v (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ) :=
    tr.log (deg_lex_monomial_order.mul (deg_lex_monomial_order.mul (deg_lex_monomial_order.mul (deg_lex_monomial_order.mul (d (.const 2) fun π => ((z π).c (x π).1).A)
      (d (n0_component hS) fun π => ((z π).c (x π).1).B)) (d (n1_component hS) fun π => ((z π).c (x π).1).C))
      (d (two_n0_plus_n1_minus_one_bounded hS) fun π => ((z π).c (x π).1).D)) (d (two_n0_plus_n1_plus_one_bounded hS) fun π => ((z π).c (x π).1).E))
  have matrix_divisibility_implies_subspace_preservation : is_log_ratio_of_suprema V fun π τ => power_ring_hom τ.v (((z π).c (x π).1).map τ.φ).q :=
    tr.max tr.zero (tr.neg (tr.log (deg_lex_monomial_order.atom (al.atom fun π => ((z π).c (x π).1).q))))
  have four_element_fin_vector := tr.smul (c := fun π => (x π).2.α) _ matrix_divisibility_implies_subspace_preservation ((admissible_growth.const 1).of_abs_le_dominated fun π =>
    abs_le.2 ⟨by linarith [(kappa_alpha_in_unit_interval (x π).2).1], (kappa_alpha_in_unit_interval _).2⟩) analytic_function_properties fun π => ⟨by omega, _, kappa_alpha_times_J_plus_one_integrality _⟩
  have shifted_cl_index := tr.smul (c := fun π => 3 * (x π).2.z) _ matrix_divisibility_implies_subspace_preservation
    (((admissible_growth.const 3).mul (dim_g_of_bounded_weight_is_bounded hS (.const 2))).nat_coe_real.of_abs_le_dominated fun π => kappa_z_bound _)
    ((analytic_function_properties.pow (.const 2)).mul analytic_function_properties.nat_factorial) fun π => ⟨by positivity, kappa_z_rational_integrality _⟩
  have main_result_280 := with_bounded_m al deg_lex_monomial_order tr (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS (fun π => (x π).2.m) analytic_function_properties
    fun π => kappa_m_bounded _
  exact tr.add (tr.add (genus_scaled_preserves_property tr hS (tr.sub (tr.add (tr.max c1 (tr.sub h1 four_element_fin_vector)) h2) h1)) shifted_cl_index)
    (integer_scalar_multiplication_preserves_property tr (tr.add c2 main_result_280) (A_component hS).nat_coe_real fun π => ⟨(S π).A, by simp⟩)

theorem witt_map_preservation {J : P → ℕ} (left_kernel_of_one_minus_eps : admissible_growth J) : is_log_ratio_of_suprema V fun π τ => ((z π).map τ.φ).minimum_complexity_bound (J π) τ.v :=
  have d := dim_g_of_bounded_weight_is_bounded hS (admissible_growth.const 2)
  tr.min (genus_scaled_preserves_property tr hS (bilinear_form_preservation al deg_lex_monomial_order tr z hS (r_component hS)))
    (tr.inf (f := fun π τ x => ((z π).map τ.φ).complexity_expression_complexity_and_height_bounds_3 (J π) τ.v x)
      ((uniform_measure_bound.fin (g_component hS)).finprod_2 ((uniform_measure_bound.fin (d.add (.const 1))).finprod_2
        (((uniform_measure_bound.fin d).measurable_fun_imp (uniform_measure_bound.fin (left_kernel_of_one_minus_eps.add (.const 1)))).finprod_2 (uniform_measure_bound.fin (left_kernel_of_one_minus_eps.add (.const 2))))))
      fun _ _ ρ hρ x => witt_vector_preservation al deg_lex_monomial_order tr mm equiv_gamma_in_lie_algebra (fun π => z (ρ π)) (hS.comp hρ) (left_kernel_of_one_minus_eps.comp hρ) x)

end kappa_bounds_and_preservation

open kappa_bounds_and_preservation in
theorem derivation_of : mapped_vector_sum_from_valuations := fun al deg_lex_monomial_order tr mm equiv_gamma_in_lie_algebra _ _ _ S z _ hS left_kernel_of_one_minus_eps =>
  tr.sub (tr.add
    (integer_scalar_multiplication_preserves_property tr (c := fun π => (S π).m * ((S π).m - 1) / 2) (witt_map_preservation al deg_lex_monomial_order tr mm equiv_gamma_in_lie_algebra z hS left_kernel_of_one_minus_eps)
      (((witt_vector_twist hS).nat_coe_real.real_mul ((witt_vector_twist hS).nat_coe_real.real_sub (.const 1))).div_const_of_bounded 2)
      fun π => ⟨(S π).m.choose 2, by simp [Nat.cast_choose_two]⟩)
    (tr.log (matrix_linear_map_preservation al mm equiv_gamma_in_lie_algebra (dim_g_of_bounded_weight_is_bounded hS (witt_vector_twist hS)) (s_component hS) (m_prime_is_bounded hS) (witt_vector_twist hS) (fun π => (z π).V) (fun π => (z π).b)
      fun π => (z π).index_map_2).1))
    (tr.log (matrix_linear_map_preservation al mm equiv_gamma_in_lie_algebra (g_component hS) (s_component hS) (m_one_is_bounded hS) (.const 1) (fun π => (z π).V₁) (fun π => (z π).b)
      fun π => (z π).ξ₁).1)

end bounded_height_framework.algebraic_independence_bounding
