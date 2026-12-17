module
public import Proofs.teichmuller_lift_construction
public import Proofs.fast_growing_iterate_bounds
public import Proofs.witt_vector_ring_hom_2
public import Proofs.witt_valuation_filtration
public import Proofs.hasse_deriv_coeff_formula
public import Proofs.hensel_lift_witt_vectors

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

private theorem trace_growth_property (G : ℕ → ℕ) (trace : polynomial_annihilation_bound G)
    (lifted_polynomial : ranked_field_data) : ideal_membership_transfer_teichmuller_lift_construction fun b => G (b + 1) + b + 1 := by
  have f_is_additive := bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.witt_vector_ideal_instance
  have expansion := bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.shifted_set_boundary_bound_sign_decomposition_obstruction
  have witt_vector_root_existence_witt_vector_valuation_filtration_2_3 := bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.witt_vector_root_existence_witt_vector_valuation_filtration_2_3
  intro N M n k hn
  obtain ⟨E, k₁, desc_factor, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), ?_, hE, le_max_left _ _, ?_⟩
  · have e : N + M + n + (k + 1) = N + M + n + k + 1 := by omega
    rw [e] at desc_factor
    have hmax : max k (k₁ + 1) ≤ k + k₁ + 1 := max_le (by omega) (by omega)
    show E + max k (k₁ + 1) ≤ G (N + M + n + k + 1) + (N + M + n + k) + 1
    omega
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM cylinder_indicator hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine lifted_polynomial γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β combined_structural_conditions_analytic_coordinate_subalgebra c' hinj hD h_combined_conditions hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective p
  have hunit : IsUnit (ring_hom_from_pq c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_dual_deriv_2, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨h_lattice_mem, h_hf, h_factorization_4⟩ := hf f
  obtain ⟨h_analytic_coord_2, h_structural, h_analytic_coord, obtained_fourth⟩ := h_factorization_4 combined_structural_conditions_analytic_coordinate_subalgebra h_combined_conditions
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : tree_truncation_data p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := ring_hom_from_pq c' x' with hχ
  set ϑ := x (.inr none) with h_threshold_pos
  have h_pos_zero_two : cc.comp χ = ring_hom_from_pq (cc ∘ c') (cc ∘ x') := aeval_ring_hom_comp_witt_vector_irreducible_factorization_3 cc c' x'
  have hc0 : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I (cc ∘ c') :=
    ideal_maps_to_under_ring_hom (cc.comp (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_dual_deriv_2.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_pos_zero_two, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have h_eval_ne_zero : ring_hom_from_pq (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_pos_zero_two]; exact hD0
    exact cylinder_indicator Ω (cc ∘ c') (cc ∘ x') a hc0 h_eval_ne_zero h.1 h.2
  obtain ⟨witt_vector_root_data, h_root_exist, h_witt_vector_root⟩ := witt_vector_root_existence_witt_vector_valuation_filtration_2_3 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have total_coeff_degree : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => witt_vector_root_data (finCongr total_coeff_degree.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_root_exist.trans (Fintype.prod_equiv (finCongr total_coeff_degree) _ _ fun i => rfl)
  have cc_injective : Function.Injective fun i => cc (Θ i) := h_witt_vector_root.comp (finCongr total_coeff_degree.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have eval_nonzero_2 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_pos_zero_two]
    have e1 : cc ∘ c' = algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact monic_poly_eval_nonzero p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have h_cc_nonzero : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero eval_nonzero_2 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_deg, exp_nilpotent_intertiner⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => h_cc_nonzero (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with set_eps
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => h_cc_nonzero (by rw [← hε i, map_mul, h0, zero_mul])
  have h_cc_injective : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact cc_injective (sub_right_inj.1 this)
  have hwt : ∀ i, (action_2 ε i).coeff 0 ≠ 0 := witt_coeff_zero_nonzero_injective p ε hε0 h_cc_injective
  rw [hW] at h_analytic_coord_2 h_structural h_analytic_coord
  have coeff_product_eq : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = combined_structural_conditions_analytic_coordinate_subalgebra (.inl j) := fun j =>
    (h_deg j j.2).trans (h_analytic_coord_2 j).symm
  have rep_zero_witness : (ring_hom_from_pq c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, h_intro_var_34, hR⟩ := fibre Ω x' rep_zero_witness
  set divisibility_by_linear_factor := h_dual_deriv_2.unit with h_etale_chart
  set unit_val_x := h_lattice_mem.unit with h_unit_def
  have h_witt_vector_eq : (divisibility_by_linear_factor : WittVector p Ω) = χ 𝒜.D := h_dual_deriv_2.unit_spec
  have unit_spec_eq : (unit_val_x : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_lattice_mem.unit_spec
  set is_integer_matrix_integer_matrix_properties : Fin 𝒜.W.natDegree → tree_truncation_data p ζ Ω := fun i w => ↑divisibility_by_linear_factor⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with h_is_integer_matrix
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑unit_val_x⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (is_integer_matrix_integer_matrix_properties i) with h_fn
  have bounded_integral_power_and_root : ∀ i, poly_eval_via_split_hom c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [poly_eval_via_split_hom, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_char_eval : ∀ i w, χ 𝒜.D * is_integer_matrix_integer_matrix_properties i w = poly_eval_via_split_hom c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← h_witt_vector_eq, h_is_integer_matrix]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have theta_matrix_eq : ∀ i, χ 𝒜.D * (↑divisibility_by_linear_factor⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = poly_eval_via_split_hom c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← h_witt_vector_eq, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑divisibility_by_linear_factor⁻¹ * ↑unit_val_x := by
    have := h_hf β hβ
    rw [← h_witt_vector_eq, ← unit_spec_eq] at this
    rw [← this, Units.inv_mul_cancel_left]
  have beta_ne_zero : cc β ≠ 0 := by rw [hβ']; exact ((divisibility_by_linear_factor⁻¹ * unit_val_x).isUnit.map cc).ne_zero
  have cc_eval_eq : ∀ i, cc (↑divisibility_by_linear_factor⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑divisibility_by_linear_factor⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', h_fn, Option.elim]
      calc (↑divisibility_by_linear_factor⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑divisibility_by_linear_factor⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑unit_val_x⁻¹ * ↑unit_val_x) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (witt_var_option_extend n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have weight_le_one_2 : R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (rename_preserves_witt_set p _ h_intro_var_34) (witt_variable_power_in_set p _ hn none)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have h_ev_eq_2 : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑divisibility_by_linear_factor⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R := fun i => by
    have h3 := theta_matrix_eq i
    have h2 := h_char_eval i
    have h1 := bounded_integral_power_and_root i
    exact hR (Θ i) _ (is_integer_matrix_integer_matrix_properties i) h1 h2 h3
  have hy : ∀ i, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, h_ev_eq_2 i, cc_eval_eq i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (is_integer_matrix_integer_matrix_properties i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ beta_ne_zero), mul_one]
  have h_eps_expansion : ∀ i w, ε i ^ M * Z' i w = ∑ j, combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact unit_scaled_polynomial_identity unit_val_x (ε i) _ _ _
        (exp_nilpotent_intertiner M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) h_analytic_coord
    | some w =>
      exact unit_scaled_polynomial_identity divisibility_by_linear_factor (ε i) _ _ _
        (exp_nilpotent_intertiner M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_structural w)
  have key := tr p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω combined_structural_conditions_analytic_coordinate_subalgebra ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, coeff_product_eq ⟨j, hj⟩⟩) h_eps_expansion weight_le_one_2 hy
  have hTU : cc (∑ i, action_2 ε i ^ E) * cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have h_sum_elim_eq : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => combined_structural_conditions_analytic_coordinate_subalgebra (.inl j) :=
      funext coeff_product_eq
    rw [h_sum_elim_eq, obtained_fourth, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := f_is_additive p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Base 𝒜.W.natDegree M ζ) Ω combined_structural_conditions_analytic_coordinate_subalgebra
  have hU : cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) ∈ witt_filter_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n combined_structural_conditions_analytic_coordinate_subalgebra 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := witt_power_scales_parameter f_is_additive p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n combined_structural_conditions_analytic_coordinate_subalgebra h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, prime_power_ratio_one p hn] at this
  refine ⟨cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, action_2 ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, action_2 ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, action_2 ε i ^ E) ^ p ^ (n - 1) *
            (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, action_2 ε i ^ E) * cc (combined_structural_conditions_analytic_coordinate_subalgebra (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ beta_ne_zero), mul_one]

theorem growth_main : lift_preserves_teichmuller_lift_construction_4 := by
  intro lifted_polynomial G G' hG trace N M n k hn
  obtain ⟨E, k', hb, epsilon_index⟩ := trace_growth_property G trace lifted_polynomial N M n k hn
  refine ⟨E, k', hb.trans (hG.le (i := 3) ?_ (by norm_num)), epsilon_index⟩
  set b := N + M + n + k
  have h1 : b + 1 ≤ G^[2] b := hG.1.up (i := 1) (by simpa using hG.1.lower_tail_sup b) (by norm_num)
  have h2 : G (b + 1) ≤ G^[2] b := by simpa using hG.1.iterate_bound_apply_g (i := 1) (by simpa using hG.1.lower_tail_sup b)
  have := hG.1.c_plus_8_le_C h2 h1
  simpa [Nat.add_assoc] using this

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
