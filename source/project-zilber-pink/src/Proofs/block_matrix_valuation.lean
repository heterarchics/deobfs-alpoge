import Proofs.uniform_exponent_bound_2
import Proofs.group_action_congruence
import Proofs.valuation_congruence_identities
import Proofs.valuation_comap_transfer
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}

theorem lw_implies_positive_valuation_height_approximation (h : Lw g M) : 0 < M := let ⟨_, _, h, _⟩ := h.2.1 g (.inl rfl); h.compatible_structure_canonical_family.1
theorem submatrix_of_block_matrix (j : Bool) (A B : triplet_structure (g + r)) : (combine_integrals A B).submatrix (fintype_index j) (fintype_index j) = cond j B A := by
  ext a b; cases j <;> simp [combine_integrals, fintype_index]
theorem analytic_at_matrix_entry_function (j : Bool) (v : upper_triangle_function (exists_renaming_subgroup g r)) :
    AnalyticAt ℂ (fun v : upper_triangle_function (exists_renaming_subgroup g r) => (fun a b => coordinate_growth_bound j v a b : Fin (g + r) → Fin (g + r) → ℂ)) v := by
  refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  simp only [coordinate_growth_bound, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : good_uniformization_hypotheses.finset_inr_univ (exists_renaming_subgroup g r) => ℂ) _).analyticAt v
theorem analytic_at_composed_rational_function (bound_iterated : germ_valuation_axioms) (j : Bool) {v : upper_triangle_function (exists_renaming_subgroup g r)} (h : coordinate_growth_bound j v ∈ extended_siegel_domain g r) (y : fin_g_coproduct (g + r) → ℚ) :
    AnalyticAt ℂ (fun v => filtration_matroid (coordinate_growth_bound j v) y) v :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => filtration_matroid (Matrix.of T') y)
    (f := fun v a b => coordinate_growth_bound j v a b) (((bound_iterated g r).1 _ h).2.2.1 y) (analytic_at_matrix_entry_function j v)
theorem analytic_at_coefficient_function (bound_iterated : germ_valuation_axioms) (j : Bool) {v : upper_triangle_function (exists_renaming_subgroup g r)} (h : coordinate_growth_bound j v ∈ extended_siegel_domain g r) {c₀ : separating_model_data g M}
    (h0 : theta_series_lie_algebra.co M (coordinate_growth_bound j v) (none, c₀) ≠ 0) (L : ℕ) (a : lie_algebra_basis_structure (g + r)) : AnalyticAt ℂ (fun v => units_map_matrix L c₀ (coordinate_growth_bound j v) a) v :=
  (analytic_at_composed_rational_function bound_iterated j h _).div (analytic_at_composed_rational_function bound_iterated j h _) h0
theorem sum_of_right_block_entries_bounded {L : ℕ} {a : lie_algebra_basis_structure (g + r)} (h : bounded_strip_region L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : ∀ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L := fun j => by
    have v : fin_enum_to_poly_ring o j = 0 ∨ fin_enum_to_poly_ring o j = 1 := by
      cases o with
      | none => exact .inl rfl
      | some p => simp only [fin_enum_to_poly_ring, Option.elim]; split_ifs <;> simp
    have e := h2 j
    rw [h3, abs_mul]
    rcases v with v | v <;> rw [v] at e
    · rw [show b _ = 0 by exact_mod_cast e.trans (mul_zero _)]; simp
    · rw [show b _ = μ by exact_mod_cast e.trans (mul_one _)]; norm_num; exact h1
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => this j
theorem is_predicate_monotone_in_X {F F' : Type} [Field F] [Field F'] {A : Subring F} (φ : A →+* F') {I : extended_configuration_data g r M m} {C X : ℕ}
    {ξ : Fin m → F} (hξ : ∀ i, ξ i ∈ A) {t : padic_matrix_convergence g r M} (h : Is I C X ξ t) : Is I C X (fun i => val φ (ξ i)) t := by
  have pr : ∀ (s : Finset (coefficient_sum_type g r M)) (f : coefficient_sum_type g r M → Fin m) i, ξ i * ∏ c ∈ s, ξ (f c) = 1 →
      val φ (ξ i) * ∏ c ∈ s, val φ (ξ (f c)) = 1 := fun s f i e => by
    rw [← linear_recurrence_and_polynomial_bounds.val_phi_finset_prod φ s fun c _ => hξ (f c), ← linear_recurrence_and_polynomial_bounds.val_map_mul φ (hξ _) (prod_mem fun c _ => hξ _), e, linear_recurrence_and_polynomial_bounds.val_phi_one]
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, pr _ _ _ h2, pr _ _ _ h3, by simp only [h4, linear_recurrence_and_polynomial_bounds.val_map_sub φ (hξ _) (hξ _)], fun c => by
      simp only [← linear_recurrence_and_polynomial_bounds.val_map_sub φ (hξ _) (hξ _), ← linear_recurrence_and_polynomial_bounds.val_map_mul φ (hξ _) (hξ _), h5]⟩
  · obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
    exact ⟨h1, h2, h3, by simp only [h4], fun c => by simp only [h5], fun c hc => by simp only [reduction_coordinate_height_dichotomy c hc, linear_recurrence_and_polynomial_bounds.val_phi_zero],
      fun c hc => ⟨by simp only [← linear_recurrence_and_polynomial_bounds.val_map_pow φ (hξ _), ← linear_recurrence_and_polynomial_bounds.val_map_mul φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1],
        by simp only [← linear_recurrence_and_polynomial_bounds.val_map_mul φ (hξ _) (hξ _), (h7 c hc).2, linear_recurrence_and_polynomial_bounds.val_phi_one]⟩, z_sub_x_ne_zero⟩
theorem valuation_one_on_product_factors {O : ValuationSubring ℂ} {ι : Type} {s : Finset ι} {f : ι → ℂ} {x : ℂ} (hx : O.valuation x ≤ 1)
    (hf : ∀ i, O.valuation (f i) ≤ 1) (e : x * ∏ i ∈ s, f i = 1) {i : ι} (hi : i ∈ s) : O.valuation (f i) = 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi, mul_left_comm] at e
  refine matrix_quadratic_form_bounds.number_theoretic_transfer.R.is_unit_mod_p_adic (hf i) ?_ e
  rw [map_mul, map_prod]
  exact mul_le_one' hx (Finset.prod_le_one' fun _ _ => hf _)

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : extended_configuration_data g r M m} {c₀ : separating_model_data g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {is_isomorphism_data : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))}
  {ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)} {p : TM g r n m} {C' X Z N : ℕ} {t : padic_matrix_convergence g r M} {S : Fin m → ℂ} {ev : integral_closure_with_rationals T →+* ℂ}
theorem membership_and_nonvanishing_from_structure (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (j : Bool) (hp : p ∈ 𝒮) : coordinate_growth_bound j p.2.1 ∈ extended_siegel_domain g r ∧
    theta_series_lie_algebra.co M (coordinate_growth_bound j p.2.1) (none, c₀) ≠ 0 ∧
      ∀ k, p.2.2 (cond j (I.u' k) (I.u k)) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) (coordinate_growth_bound j p.2.1) k := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -, iterate_ack_four_le_ack_six⟩ := (C.special_mu_set p hp).1
  cases j
  exacts [⟨a1, a3, fun c => (iterate_ack_four_le_ack_six c).1⟩, ⟨a2, a_le_t_minus_invR_times_J_with_Q, fun c => (iterate_ack_four_le_ack_six c).2⟩]
theorem eval_index_commute (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (weight_div_mul_left : pair_product_compatibility_axioms) (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (γ : Γ) (hp : p ∈ 𝒮) (j : Bool) :
    coordinate_growth_bound j (fiber_action_on_point γ.1 p.2).1 = multiplicative_action_instance (ρ j γ).1 (coordinate_growth_bound j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (weight_div_mul_left g r g r).2.1 _ _ ((C.matrix_map_subtype.grp γ).2.2 false) ((C.matrix_map_subtype.grp γ).2.2 true)
  have h1 := ((group_action_cocycle _ p.2.1).2 γ.1 ((C.matrix_map_subtype.block_to_move_alt.mem p hp).2 _ γ.2)).2.1
  have h2 := h _ (membership_and_nonvanishing_from_structure C false hp).1 _ (membership_and_nonvanishing_from_structure C true hp).1
  rw [← (C.matrix_map_subtype.fromBlocks_2 p hp).2, e, ← (C.matrix_map_subtype.grp γ).1, ← h1] at h2
  change (sym (extend_action γ.1 p.2.1)).submatrix _ _ = _
  rw [h2, submatrix_of_block_matrix]; cases j <;> rfl
theorem transform_mul_action (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (x a : Γ) (hp : p ∈ 𝒮) :
    fiber_action_on_point (x * a).1 p.2 = fiber_action_on_point x.1 (fiber_action_on_point a.1 p.2) :=
  Prod.ext ((((group_action_cocycle _ p.2.1).2 a.1 ((C.matrix_map_subtype.block_to_move_alt.mem p hp).2 _ a.2)).2.2.2 x.1).2) rfl
theorem leading_coeff_nonzero_valuation_equivalence_asymptotics (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (hp : p ∈ 𝒮) : p.1 none ≠ 0 := fun e =>
  (C.matrix_map_subtype.block_to_move_alt.mem p hp).1 (by simp [int_to_complex_polynomial, rename_polynomial_with_factor, e])
theorem norm_bound_four (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (j : Bool) (γ : Γ) : approx_mod_integer 4 (submatrix_top_left_sum_type (ρ j γ).1) 1 := fun a b =>
  dvd_trans (by norm_num) ((C.st j γ).2 a b)
theorem xi_in_range (D : data_bundle_almost_complex_lattice_automorphic I C' t S X Z T ξ ev N) (i : Fin m) : ξ i ∈ integral_closure_with_rationals T := mem_of_int_mul D.mod.pos (D.mod.hs i).1
theorem ideal_membership_and_aeval (D : data_bundle_almost_complex_lattice_automorphic I C' t S X Z T ξ ev N) (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (hp : p ∈ 𝒮) : Is I C' X p.2.2 t ∧
    (∀ i, p.2.2 i ∈ integral_closure_with_rationals p.1) ∧ ∀ Q : MvPolynomial (Fin m) ℤ, T 0 = ξ I.z * MvPolynomial.aeval ξ Q →
      p.1 none = p.2.2 I.z * MvPolynomial.aeval p.2.2 Q := by
  obtain ⟨-, φ, a, b⟩ := C.special_mu_set p hp
  have b' : p.2.2 = _ := funext b
  refine ⟨b' ▸ is_predicate_monotone_in_X φ (xi_in_range D) D.ty, fun i => ?_, fun Q hQ => ?_⟩
  · rw [a, b i]
    exact linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h h' => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (matrix_quadratic_form_bounds.number_theoretic_transfer.R.ring_hom_preserves_algebraic_set φ (xi_in_range D i)) O
      (fun k => by simpa only [fin_succ_equiv_apply] using h (finSuccEquiv n k)) h'
  · have := fin_succ_equiv_apply (fun i => val φ (T i)) 0
    rw [finSuccEquiv_zero, ← a] at this
    rw [this, hQ, linear_recurrence_and_polynomial_bounds.val_map_mul φ (xi_in_range D _) (linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ (xi_in_range D) Q), linear_recurrence_and_polynomial_bounds.val_phi_aeval φ (xi_in_range D), b']
theorem existence_of_exponent_bound_valuation_equivalence_asymptotics (hi : exists_uniform_exponent_bound_height_bounds_and_theta_series_approximation) (lw : Lw g M) (D : data_bundle_almost_complex_lattice_automorphic I C' t S X Z T ξ ev N) (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) : ∃ e₀ : ℕ → ℕ,
    ∀ p ∈ 𝒮, ∀ (j : Bool) (L k E : ℕ) (a : lie_algebra_basis_structure (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k →
      (t.isLeft ∨ e₀ k ≤ E) → p.1 none ^ E * units_map_matrix L c₀ (coordinate_growth_bound j p.2.1) a ∈ integral_closure_with_rationals p.1 := by
  obtain ⟨e, hi⟩ := hi
  refine ⟨fun k => X * (e * (k ^ 2 + 1)), fun p hp j L k E a hL ha hE => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 h2 => ?_⟩
  obtain ⟨ty, val_in_ring_of_int, dvd_map⟩ := ideal_membership_and_aeval D C hp
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := membership_and_nonvanishing_from_structure C j hp
  have mem : ∀ i, p.2.2 i ∈ O := fun i => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (val_in_ring_of_int i) O h1 h2
  have le : ∀ i, O.valuation (p.2.2 i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (mem i)
  have w_of_EE_identity : O.valuation (p.1 none) ≤ 1 := (O.valuation_le_one_iff _).2 (h1 _)
  have v2 : O.valuation 2 = 1 := matrix_quadratic_form_bounds.number_theoretic_transfer.R.is_unit_mod_p_adic (b := 2⁻¹) ((O.valuation_le_one_iff _).2 (by simpa using h2 2))
    ((O.valuation_le_one_iff _).2 (by simpa using h2 2⁻¹)) (by norm_num)
  have key := fun B hB hU => hi g r M c₀ lw.1 (lw_implies_positive_valuation_height_approximation lw) _ p1 O B p2 v2 hB (fun c => two_pow_le_ack_three c ▸ mem _) hU L k a hL ha
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine mul_le_one' (pow_le_one' w_of_EE_identity _) ((key 1 le_rfl ⟨U, ty.1, fun c hc => ?_⟩).trans_eq (one_pow _))
    rw [one_mul, ← two_pow_le_ack_three]
    cases j
    exacts [(valuation_one_on_product_factors (le _) (fun _ => le _) ty.2.1 hc).ge, (valuation_one_on_product_factors (le _) (fun _ => le _) ty.2.2.1 hc).ge]
  · obtain ⟨-, one_le_I_one, one_le_two_pow_nat, -, positive_definite_preserved_by, -, k_times_Co_le, ⟨U, u1, double_submodule_via_product⟩, -⟩ := ty
    obtain ⟨Q, -, hQ⟩ := D.div
    have w_is_grade_zero : 0 < O.valuation (p.1 none) ^ X := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (leading_coeff_nonzero_valuation_equivalence_asymptotics C hp))) _
    have wz : O.valuation (p.1 none) ≤ O.valuation (p.2.2 I.z) := by
      rw [dvd_map Q hQ, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.aeval_in_subfield O mem Q))
    have := key _ ((one_le_inv₀ w_is_grade_zero).2 (pow_le_one' w_of_EE_identity X)) ⟨U, u1, fun c hc => by
      have hc' := k_times_Co_le c (Finset.disjoint_left.1 double_submodule_via_product hc)
      have e1 : p.2.2 (cond j (I.u' c) (I.u c)) = p.2.2 (I.u c) := by cases j; exacts [rfl, positive_definite_preserved_by c]
      have e2 := congrArg O.valuation hc'.1
      rw [map_pow, map_mul, map_pow, matrix_quadratic_form_bounds.number_theoretic_transfer.R.is_unit_mod_p_adic (le _) (le _) hc'.2, mul_one] at e2
      rw [le_inv_mul_iff₀ w_is_grade_zero, mul_one, ← two_pow_le_ack_three, e1]
      calc _ ≤ O.valuation (p.2.2 I.z) ^ X := pow_le_pow_left' wz X
        _ ≤ O.valuation (p.2.2 I.z) ^ o c := pow_le_pow_right_of_le_one' (le _) (one_le_two_pow_nat c)
        _ ≤ _ := e2 ▸ (pow_le_pow_right_of_le_one' (le _) one_le_I_one).trans_eq (pow_one _)⟩
    refine (mul_le_mul' (pow_le_pow_right_of_le_one' w_of_EE_identity (hE.resolve_left (by simp))) this).trans_eq ?_
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ w_is_grade_zero.ne', one_pow]
end
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
