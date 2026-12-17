import Proofs.bounded_growth_height
import Proofs.ackermann_growth_bounds
import Proofs.divisor_class_nonvanishing

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
open NumberField
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m m₀ c : ℕ}
theorem diophantine_approximation_with_valuation_control (field_automorphism_transfer_instance : field_automorphism_transfer) (fr : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.valuation_injectivity_condition C ζ m₀ c) (z : is_admissible_algebraic_number C ζ) (eval_shift_hom : commutativity_under_transfer C) : ∀ (I : index_data_structure C m) x S X U N v σ₁ u₁, shift_le_x I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N v → C.is_Galois_equivariant_pair σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : AuxiliaryDataStructure C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → valuation_ring_contraction O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      symplectic_family_condition I Λ (gamma_existence_2 l v) v' X x S O true := by
  intro I x S X U N v σ₁ u₁ hat his t alg block_sign_matrix hpr m1 l Y Λ p_adic_prime_nonzero homogeneous_valuation_norm_bounds
  obtain ⟨M, M0, good_point_struct, fr⟩ := fr l Y Λ homogeneous_valuation_norm_bounds _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, gamma_existence_2 l (u₁ l) * gamma_existence_2 l v * gamma_existence_2 l (u' l), M0, good_point_struct, fun O σ unit_divisor hO iterated_f_final_property e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hat.2 true
  obtain ⟨u, mk⟩ := field_automorphism_transfer_instance D C ζ z σ I.c₀ _ a1 _ bound_iterated a2 e fun c => by rw [← a3, ← card_le_two_pow_T, f]
  obtain ⟨g', r, h⟩ := Λ.p_adic_main_theorem σ _ _ u e mk
  obtain ⟨T, q, A, -, mem_A_zero_iff, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr O unit_divisor (fun c => card_le_two_pow_T c ▸ hO _) ⟨T, q, by
      simp only [← card_le_two_pow_T]
      exact matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.valuation_product_unit _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, mem_A_zero_iff t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := real_unit_in_integral_closure (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (iterated_f_final_property _ (algebraic_integral_closure_preserved alg b) (mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have i_two_ge_one := congruence_preserves (i l p_adic_prime_nonzero)
  have inv_gamma_mul_eq_one := congruence_preserves (eval_shift_hom _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') block_sign_matrix hpr l p_adic_prime_nonzero)
  simp only [reduction_mul_multiplicative] at i_two_ge_one inv_gamma_mul_eq_one
  rw [r, mul_assoc, mul_assoc, ← inv_gamma_mul_eq_one, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (i_two_ge_one.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem height_bound_linear_form (field_automorphism_transfer_instance : field_automorphism_transfer) (fr : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.valuation_injectivity_condition C ζ m₀ c) (left_kernel_of_one_minus_eps : matrix_quadratic_form_bounds.number_theoretic_transfer.rational_point_approximation_bound) (hH : matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding) (z : is_admissible_algebraic_number C ζ) (eval_shift_hom : commutativity_under_transfer C) (e : extended_configuration_data (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : bounded_integral_element_diophantine_approximation_valuation_3 a ζ) : ∀ y (k k₁ : vector_field_and_frame_conditions) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.monotone_predicate_le k y →
    C.bounded_growth_embeddings k y η → k ≤ k₁ → ζ ∈ k₁ → unimodular_closure_property D U y → D.projection_structure_step_filtration_projection U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, bad_prime_condition ζ (proportional_entries_from (C.θ 3) c₀ y) T φ c₁ p) → compatible_subring_structure C ζ m₀ m c B η y v s := by
  have refl_conjugation_membership := diophantine_approximation_with_valuation_control (m := m) field_automorphism_transfer_instance fr z eval_shift_hom
  rintro y k k₁ _ η U N v c₀ T φ c₁ s B opaque_X_property_from_group_data hs le conditional_vector_map block_sign_matrix hpr n0 hT hB ⟨p₁, hp₁⟩ hQ
  obtain ⟨-, O₁, τ, -, -, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (ring_aut_fixes_primitive_root z f1)).1 y opaque_X_property_from_group_data.1
  obtain ⟨n1, r1⟩ := galois_vanishing_ratios.equiv_preserves_nonvanishing_and_ratio z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := number_field_embedding_pair_extension k₁ φ
  have h_mem_lattice_2 : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have h_mem_lattice_4 : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have h_pi_val_discrete : ∀ c, proportional_entries_from (C.θ 3) c₀ y c ∈ k₁ := fun c => le (opaque_X_property_from_group_data.2.2.2 c c₀)
  obtain ⟨u, u1, double_submodule_via_product⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = proportional_entries_from (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (proportional_entries_from (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, h_mem_lattice_4 _ (h_pi_val_discrete c)⟩ ⟨_, h_mem_lattice_2 _ (h_pi_val_discrete c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_cubic_result, diophantine_soln, h_eventual_log_bound, diophantine_bound, -, -, cubic_diophantine_bound_for_helper_fn⟩ := coord_change_map e c₀ true (u false c₁ - u true c₁) ⟨ζ, h_mem_lattice_2 _ conditional_vector_map⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => l_fixes_vector_c (by rw [← double_submodule_via_product, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) := by simp [double_submodule_via_product]
  have p0 : ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at bracket_mul_vec_commute_phi
  have hat : shift_le_x (branching_selector e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_cubic_result], Bool.forall_bool.2
    ⟨⟨opaque_X_property_from_group_data.1, n0, fun c => by simp only [h_eventual_log_bound, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [h_eventual_log_bound, double_submodule_via_product, r1]; rfl⟩⟩
  have his : ∀ X, Is (branching_selector e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [diophantine_soln, h_eventual_log_bound, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, h_eventual_log_bound, h_eventual_log_bound]⟩, fun c => by rw [yz, h_eventual_log_bound, h_eventual_log_bound, diophantine_bound, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have eta_pos := hs.1
  obtain ⟨t, real_commutation_property, t0, t1, t2⟩ := nonzero_element_existence hs n0
  obtain ⟨H, one_le_h, h_coeff_vanishes_3⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg eta_pos])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 eta_pos
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (main_theorem_17 _ (h_mem_lattice_2 _ (le real_commutation_property)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (main_theorem_17 _ (h_mem_lattice_4 _ (le real_commutation_property))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [double_submodule_via_product, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp iterated_f_final_property g1 g2 _ un mem max_bound_bounded_arithmetic_instances_3_2 using hQ
  have eta2_over_eta3_cubed : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← eta2_over_eta3_cubed p h b c]; exact iterated_f_final_property p h b (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic _ c) d
  have rotated_exponential : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have good_dim := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (h_pi_val_discrete c) (mem p h c)).le
    refine cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, double_submodule_via_product] using good_dim c₁) (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [double_submodule_via_product] using sub_mem (mem p h c) (good_dim c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => h_pi_val_discrete c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, double_submodule_via_product, eta2_over_eta3_cubed p h _ (h_pi_val_discrete _)] using div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 p h c) zero_le
  have wp := fun p h => (valuation_lt_one_comap_iff (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨branching_selector e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (log_height_option_bound_diophantine_approximation_valuation_3 hH (cubic_diophantine_bound_for_helper_fn (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((main_theorem_17 _ (one_mem _) one_ne_zero (one_bounded_integral_diophantine_approximation_valuation_3.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [predicate_multiplicative_over_product (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, log_height_quotient_subadditivity (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans h_coeff_vanishes_3, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, rotated_exponential p h,
      (valuation_lt_one_comap_iff _ _ _).2 (by simpa [yz, u1, double_submodule_via_product] using lt p h _ (h_pi_val_discrete c₁) (mem p h c₁))⟩, fun l Y Λ lp _ homogeneous_valuation_norm_bounds => ?_⟩⟩
  obtain ⟨M, v', M0, good_point_struct, hM⟩ := refl_conjugation_membership _ _ _ P U N v τ u₁ hat (is_property_preserved_under_ring_hom (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic _ (y' i).2) block_sign_matrix hpr m1 l Y Λ lp.pos homogeneous_valuation_norm_bounds
  refine ⟨M, v', M0, good_point_struct.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', h_sigma_mem, hσ'⟩ := left_kernel_of_one_minus_eps k' (O p) O' (σ p) e'.symm (iterated_f_final_property p h)
  have analytic_zeta_polynomial_dependence_result : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (h_mem_lattice_2 b c) (eta2_over_eta3_cubed p h b c ▸ h_mem_lattice_4 b c)).trans (eta2_over_eta3_cubed p h b c)
  exact hM O' σ' (valuation_nat_eq_one_when_coprime O' (by rw [← map_natCast (algebraMap k' ℂ), ← valuation_lt_one_comap_iff, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (rotated_exponential p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_sigma_mem ((analytic_zeta_polynomial_dependence_result _ conditional_vector_map).trans f1) fun c => by
      simp only [h_eventual_log_bound, u1, double_submodule_via_product, analytic_zeta_polynomial_dependence_result _ (h_pi_val_discrete c)]
end almost_complex_lattice_automorphic.H.U
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
open NumberField
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
theorem setup_implies_main_property : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.true_case_hypothesis_bundle := by
  intro idempotent_commutes_with_a zeta fr field_automorphism_transfer_instance left_kernel_of_one_minus_eps hH D C ζ z m₀ R cast_vec_int_to_rat index_three eval_shift_hom
  classical
  have f_preserves_bound : approximation_growth_bounds.growth_param_conditions R := cast_vec_int_to_rat.1
  have commutator_x := cast_vec_int_to_rat.2.1
  obtain ⟨a, semiconj_map, a0, ho, fx, pair_action_identity⟩ := zeta ζ R f_preserves_bound z.1 cast_vec_int_to_rat.2.2.1
  have cl := height_bound_linear_form field_automorphism_transfer_instance (fr D C ζ z m₀ R cast_vec_int_to_rat index_three) left_kernel_of_one_minus_eps hH z eval_shift_hom (Fintype.equivFin _).toEmbedding ho
  have mod_p_map : Fintype.card (extended_configuration_data (C.r 3) Empty) ≤ fast_growing_bounds_algebraic.A 3 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_bool, Fintype.card_empty]
    exact (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index f_preserves_bound).trans (idempotent_commutes_with_a 1 R f_preserves_bound (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index f_preserves_bound))
  replace semiconj_map := semiconj_map.trans (idempotent_commutes_with_a 5 R f_preserves_bound (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index f_preserves_bound))
  have u : ∀ {x}, x ≤ approximation_growth_bounds.E 2 (fast_growing_bounds_algebraic.A 3 R) → x ≤ fast_growing_bounds_algebraic.A 9 R := fun h => h.trans
    ((idempotent_commutes_with_a 2 _ (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound) (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound))).trans (fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (fast_growing_bounds_algebraic.gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))))
  replace commutator_x := (le_self_add.trans commutator_x).trans (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.bound_A_monotone 3 R)
  replace f_preserves_bound : approximation_growth_bounds.growth_param_conditions (fast_growing_bounds_algebraic.A 3 R) := fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound
  generalize fast_growing_bounds_algebraic.A 3 R = c at cl mod_p_map semiconj_map u commutator_x f_preserves_bound
  generalize Fintype.card (extended_configuration_data (C.r 3) Empty) = m at cl mod_p_map
  have pa := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.mul (.const a)
  obtain ⟨d, weighted_matrix_sum, hd⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (C.r 3)).mul ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  replace weighted_matrix_sum : d + c ≤ m * ((C.r 3 + 6) * (a + 1)) + 3 * a + 2 * C.r 3 + 2 ^ C.r 3 + 9 + c := by
    generalize m * ((C.r 3 + 6) * (a + 1)) = u1 at weighted_matrix_sum ⊢
    generalize 2 ^ C.r 3 = double_submodule_via_product at weighted_matrix_sum ⊢
    omega
  refine ⟨m, d + c, u (approximation_growth_bounds.le_R_implies_le_E 2 mod_p_map), u (approximation_growth_bounds.up (weighted_matrix_sum.trans (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index f_preserves_bound))), fun y k η U N P v 𝒬 opaque_X_property_from_group_data hs block_sign_matrix hpr lie_adjoint_and_bilinear_forms hk hQ => ?_⟩
  clear weighted_matrix_sum mod_p_map semiconj_map commutator_x index_three u
  have := opaque_X_property_from_group_data.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, conditional_vector_map, r⟩ := pair_action_identity k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P lie_adjoint_and_bilinear_forms).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (main_conjunction_structure.inst_or (W := compatible_subring_structure C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => sum_log_primes_bound_diophantine_approximation_valuation_3_2 a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => main_conjunction_structure.covers_log_bound_uniform_additive
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        bad_prime_condition ζ (proportional_entries_from (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .one_2
      (cl y k k₁ η U N v _ _ _ _ t B opaque_X_property_from_group_data hs le conditional_vector_map block_sign_matrix hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := compatible_subring_structure C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, option_condition, g⟩ := hQ p (h p b).1
    obtain ⟨σ, iterated_f_final_property, x, bounded_eigenvector_unit_properties, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := p_adic_lift_bound C opaque_X_property_from_group_data.1 O
    have f := fx O σ (valuation_nat_eq_one_when_coprime O vp pp (h p b).2) iterated_f_final_property
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact option_condition.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun c => O.valuation (proportional_entries_from (C.θ 3) c₀ y c - σ (proportional_entries_from (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, iterated_f_final_property, f, fun _ => rfl, fun e => mv ?_, un, mem, max_bound_bounded_arithmetic_instances_3_2⟩
    have q : ∀ c, σ (proportional_entries_from (C.θ 3) c₀ y c) = proportional_entries_from (C.θ 3) c₀ y c := fun c => by
      have := max_bound_bounded_arithmetic_instances_3_2 c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : vector_field_and_frame_conditions := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨opaque_X_property_from_group_data.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨opaque_X_property_from_group_data.2.2.1, ring_aut_fixes_primitive_root z f⟩, fun i j => ⟨opaque_X_property_from_group_data.2.2.2 i j, ?_⟩⟩ bounded_eigenvector_unit_properties).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith
end almost_complex_lattice_automorphic.H.U
