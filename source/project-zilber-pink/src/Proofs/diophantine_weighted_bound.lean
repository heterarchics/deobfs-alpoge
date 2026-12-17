import Proofs.diophantine_lift_statement
import Proofs.valuation_separation_approximation
import Proofs.bounded_growth_height

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U.structure_jordan_hom_data
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (valuation_ring_contraction)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (ht p_adic_condition)
open automorphic_transfer_framework.R (transcendental_witness)
open NumberField almost_complex_lattice_automorphic.H.countability_and_automorphisms Height Module
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m m₀ c : ℕ}
theorem diophantine_approximation_with_valuation_control (field_automorphism_transfer_instance : field_automorphism_transfer) (fr : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.valuation_injectivity_condition C ζ m₀ c) (z : is_admissible_algebraic_number C ζ) : ∀ (I : index_data_structure C m) x S X σ₁ u₁, shift_le_x I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → C.is_Galois_equivariant_pair σ₁ (x false) (x true) u₁ → ∀ l Y (Λ : AuxiliaryDataStructure C ζ m₀ l Y), 0 < l → 2 ≤ Y →
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ v, automorphic_transfer_framework.finite_type_cartan_matrix C (x false) v → ∃ v', ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → valuation_ring_contraction O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      symplectic_family_condition I Λ (gamma_existence_2 l v) v' X x S O true := by
  intro I x S X σ₁ u₁ hat his t alg m1 l Y Λ p_adic_prime_nonzero homogeneous_valuation_norm_bounds
  obtain ⟨M, M0, good_point_struct, fr⟩ := fr l Y Λ homogeneous_valuation_norm_bounds _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, M0, good_point_struct, fun v eval_shift_hom => ⟨gamma_existence_2 l (u₁ l) * gamma_existence_2 l v * gamma_existence_2 l (u' l), fun O σ unit_divisor hO iterated_f_final_property e f g rel => ?_⟩⟩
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
  have inv_gamma_mul_eq_one := congruence_preserves (eval_shift_hom _ _ (C.mul _ _ _ _ _ _ _ mk m') l p_adic_prime_nonzero)
  simp only [reduction_mul_multiplicative] at i_two_ge_one inv_gamma_mul_eq_one
  rw [r, mul_assoc, mul_assoc, ← inv_gamma_mul_eq_one, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (i_two_ge_one.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem height_bound_linear_form (field_automorphism_transfer_instance : field_automorphism_transfer) (fr : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.valuation_injectivity_condition C ζ m₀ c) (left_kernel_of_one_minus_eps : matrix_quadratic_form_bounds.number_theoretic_transfer.rational_point_approximation_bound) (z : is_admissible_algebraic_number C ζ) (e : extended_configuration_data (C.r 3) Empty ↪ Fin m) {a : ℕ} (ho : bounded_integral_element_diophantine_approximation_valuation_3 a ζ) :
    ∀ y x' (k k' : vector_field_and_frame_conditions) [NumberField k'] (η : ℝ) c₀ T c₁ (s : transcendental_witness) (B : ℕ), C.monotone_predicate_le k y → C.monotone_predicate_le k x' → 0 ≤ η →
    (∀ c (σ : ℂ ≃+* ℂ), height_bound_condition_valuation_equivalence_asymptotics η (σ (proportional_entries_from (C.θ 3) c₀ y c))) → k ≤ k' → ζ ∈ k' → finrank ℚ k' ≤ B * finrank ℚ k → C.θ 3 y c₀ ≠ 0 →
    T ∈ C.𝒯 3 → m * ((C.r 3 + 6) * (a + 1)) ≤ B → (∃ O, s O) →
    (∀ O, s O → bad_prime_condition ζ (proportional_entries_from (C.θ 3) c₀ y) (proportional_entries_from (C.θ 3) c₀ x') T c₁ O) → compatible_subring_structure C ζ m₀ m c B η k y s := by
  have refl_conjugation_membership := diophantine_approximation_with_valuation_control (m := m) field_automorphism_transfer_instance fr z
  rintro y x' k k' _ η c₀ T c₁ s B opaque_X_property_from_group_data torsion_pow_bound eta_pos hs le conditional_vector_map rk n0 hT hB ⟨O₁, hp₁⟩ hQ
  obtain ⟨τ, -, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, -⟩ := hQ O₁ hp₁
  obtain ⟨u₁, m1⟩ := field_automorphism_transfer_instance D C ζ z τ c₀ y opaque_X_property_from_group_data.1 x' torsion_pow_bound.1 n0 f1 f2
  have h_pi_val_discrete : ∀ c, proportional_entries_from (C.θ 3) c₀ y c ∈ k' := fun c => le (opaque_X_property_from_group_data.2.2.2 c c₀)
  have h_embedding_3 : ∀ c, proportional_entries_from (C.θ 3) c₀ x' c ∈ k' := fun c => le (torsion_pow_bound.2.2.2 c c₀)
  obtain ⟨u, u1, double_submodule_via_product⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = proportional_entries_from (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = proportional_entries_from (C.θ 3) c₀ x' c := ⟨fun j c => cond j ⟨_, h_embedding_3 c⟩ ⟨_, h_pi_val_discrete c⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_cubic_result, diophantine_soln, h_eventual_log_bound, diophantine_bound, -, -, cubic_diophantine_bound_for_helper_fn⟩ := coord_change_map e c₀ true (u false c₁ - u true c₁) ⟨ζ, conditional_vector_map⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => l_fixes_vector_c (by rw [← double_submodule_via_product, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (proportional_entries_from (C.θ 3) c₀ y c) = proportional_entries_from (C.θ 3) c₀ x' c) →
      ((∏ c ∈ T, u true c : k') : ℂ) = σ (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) := fun σ h => by simp [double_submodule_via_product, h]
  have p0 : ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at bracket_mul_vec_commute_phi
  have hat : shift_le_x (branching_selector e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_cubic_result], Bool.forall_bool.2
    ⟨⟨opaque_X_property_from_group_data.1, n0, fun c => by simp only [h_eventual_log_bound, u1]; rfl⟩, torsion_pow_bound.1, (galois_vanishing_ratios.equiv_preserves_nonvanishing_and_ratio z f1 m1 c₀).1.1 n0, fun c => by simp only [h_eventual_log_bound, double_submodule_via_product]; rfl⟩⟩
  have his : ∀ X, Is (branching_selector e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [diophantine_soln, h_eventual_log_bound, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 ((p2 τ f2).symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, h_eventual_log_bound, h_eventual_log_bound]⟩, fun c => by rw [yz, h_eventual_log_bound, h_eventual_log_bound, diophantine_bound, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (finrank ℚ k')
  obtain ⟨H, one_le_h, h_coeff_vanishes_3⟩ : ∃ H : ℝ, finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ finrank ℚ k' * (B * (η + 1)) :=
    ⟨finrank ℚ k' * ((a + 1) * (η + 1)), mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a.cast_nonneg eta_pos]) d0, by
      have : ((m * ((C.r 3 + 6) * (a + 1)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 hB
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) d0)
      push_cast; ring⟩
  have d1 := mul_nonneg d0 eta_pos
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, logHeight₁ (u j c) ≤ H := Bool.forall_bool.2 ⟨fun c => (hs c (.refl ℂ) k' _ (u1 c)).trans (by linarith),
    fun c => (hs c τ k' _ ((double_submodule_via_product c).trans (f2 c).symm)).trans (by linarith)⟩
  have hd : ∀ c, logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := bound_add_diophantine_approximation_bounds_7 (H := H) (by linarith) (u false c) (-u true c)
    rw [logHeight₁_neg, ← sub_eq_add_neg] at a
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose σ iterated_f_final_property g1 g2 _ un mem max_bound_bounded_arithmetic_instances_3_2 using hQ
  have lt : ∀ (O : ValuationSubring ℂ) h, ∀ b ∈ k', b ∈ O → O.valuation (b - σ O h b) < 1 := fun O h b c d => by
    rw [Valuation.map_sub_swap]; exact iterated_f_final_property O h b (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic _ c) d
  have valuation_lt_of_unit_mul : ∀ O, s O → ∀ c, O.valuation (proportional_entries_from (C.θ 3) c₀ y c - proportional_entries_from (C.θ 3) c₀ x' c) < 1 := fun O h c =>
    g2 O h c ▸ lt O h _ (h_pi_val_discrete c) (mem O h c)
  have rotated_exponential : ∀ O, s O → ∀ i, (y' i : ℂ) ∈ O := fun O h => by
    have good_dim := fun c => (O.valuation_le_one_iff _).1 (valuation_lt_of_unit_mul O h c).le
    refine cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ O) (zero_mem _) (by simpa [u1, double_submodule_via_product] using good_dim c₁) (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem O h c, fun c => by simpa [double_submodule_via_product] using sub_mem (mem O h c) (good_dim c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt O h _ (prod_mem fun c _ => h_pi_val_discrete c) (prod_mem (t := T) fun c _ => mem O h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un O h, inv_one]
      · rw [p2 _ (g2 O h), ← sub_sub_cancel (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) (σ O h _),
          Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un O h).symm), un O h, inv_one]
    · simpa [u1, double_submodule_via_product] using div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 O h c) zero_le
  refine ⟨branching_selector e c₀ true, (cond · x' y), k', ‹_›, y', le, rfl, hat, by rwa [yz], rk, weight_entry_bound (cubic_diophantine_bound_for_helper_fn (logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((main_theorem_17 _ (one_mem _) one_ne_zero (one_bounded_integral_diophantine_approximation_valuation_3.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [logHeight₁_inv]; linarith [predicate_multiplicative_over_product (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, log_height_quotient_subadditivity (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [logHeight₁_zero]; linarith) (·.elim)) h_coeff_vanishes_3, fun P _ => ⟨his P, fun O h => ⟨rotated_exponential O h,
      by simpa [yz, u1, double_submodule_via_product] using valuation_lt_of_unit_mul O h c₁⟩, fun l Y Λ lp _ homogeneous_valuation_norm_bounds => ?_⟩⟩
  obtain ⟨M, M0, good_point_struct, hM⟩ := refl_conjugation_membership _ _ _ P τ u₁ hat (is_property_preserved_under_ring_hom (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic _ (y' i).2) m1 l Y Λ lp.pos homogeneous_valuation_norm_bounds
  refine ⟨M, M0, good_point_struct.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)),
    fun v eval_shift_hom => (hM v eval_shift_hom).imp fun v' hM O O' h _ n e' => ?_⟩
  obtain ⟨σ', h_sigma_mem, hσ'⟩ := left_kernel_of_one_minus_eps k' O O' (σ O h) e'.symm (iterated_f_final_property O h)
  exact hM O' σ' (orbit_embedding e' n) (fun i => (e'.ge (rotated_exponential O h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_sigma_mem
    ((hσ' _ conditional_vector_map ((g1 O h).symm ▸ conditional_vector_map)).trans (g1 O h)) fun c => by
      simp only [h_eventual_log_bound, u1, double_submodule_via_product, hσ' _ (h_pi_val_discrete c) ((g2 O h c).symm ▸ h_embedding_3 c), g2 O h c]
theorem setup_implies_main_property (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) (zeta : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.integral_element_bound_bounded_growth_height_transcendence) (fr : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.h_injectivity_bound) (field_automorphism_transfer_instance : field_automorphism_transfer) (left_kernel_of_one_minus_eps : matrix_quadratic_form_bounds.number_theoretic_transfer.rational_point_approximation_bound) : diophantine_approximation_bounds_7.R.main_spec_uniqueness true := by
  intro D C ζ z m₀ R cast_vec_int_to_rat index_three
  have idempotent_commutes_with_a := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.idempotent_commutes_with_a
  classical
  have f_preserves_bound : approximation_growth_bounds.growth_param_conditions R := cast_vec_int_to_rat.1
  have commutator_x := cast_vec_int_to_rat.2.1
  obtain ⟨a, semiconj_map, a0, ho, fx, pair_action_identity⟩ := zeta ζ R f_preserves_bound z.1 cast_vec_int_to_rat.2.2.1
  have cl := height_bound_linear_form field_automorphism_transfer_instance (fr D C ζ z m₀ R cast_vec_int_to_rat index_three) left_kernel_of_one_minus_eps z (Fintype.equivFin _).toEmbedding ho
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
  obtain ⟨d, weighted_matrix_sum, hd⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const (m * ((C.r 3 + 6) * (a + 1)) + C.r 3 * (2 ^ C.r 3 * C.r 3) + a)
  refine ⟨m, d + c, u (approximation_growth_bounds.le_R_implies_le_E 2 mod_p_map), u (approximation_growth_bounds.up (by rw [weighted_matrix_sum]; exact fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index f_preserves_bound : _ ≤ approximation_growth_bounds.E 1 c)), fun y y' k _ ξ P pt torsion_pow_bound lie_adjoint_and_bilinear_forms => ?_⟩
  clear weighted_matrix_sum mod_p_map semiconj_map commutator_x index_three u
  obtain ⟨k₁, _, le, conditional_vector_map, r⟩ := pair_action_identity k
  replace hd := (hd P lie_adjoint_and_bilinear_forms).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have eta_pos := ht_nonneg_valuation_height_diophantine_approximation ξ
  have key : main_conjunction_structure k (compatible_subring_structure C ζ m₀ m (d + c) B (ht ξ) k y) B (ht ξ / P + B) fun O => ¬ diophantine_triple_conditions C y O ∧
      theta_series_lie_algebra.height_bounds_and_theta_series_approximation.inner_derivation_mod (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.scaling_factor_existence (C.θ 3 y)) (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.scaling_factor_existence (C.θ 3 y')) O ∧ y' ∉ jet_universe_contains_special_set (D.tag_of 3) {y} := by
    refine (main_conjunction_structure.inst_or (W := compatible_subring_structure C ζ m₀ m c B (ht ξ) k y) wt (weight_principal_divisor wt a0) (main_conjunction_structure.add_union_x wt
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × Fin (C.r 3)) (fun i O => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        bad_prime_condition ζ (proportional_entries_from (C.θ 3) i.1 y) (proportional_entries_from (C.θ 3) i.1 y') i.2.1 i.2.2 O) le_rfl (fun O _ b => ?_) fun i ⟨O, b⟩ => .one_2 wt
      (cl y y' k k₁ _ _ _ _ _ B pt.1 torsion_pow_bound eta_pos (algebraic_independence_under_automorphism h0 pt _) le conditional_vector_map (r.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)))
        b.1 b.2.1 (by omega) ⟨O, b⟩ fun O b => b.2.2))).mono (fun s h => h.mono eta_pos le_rfl (Nat.le_add_left _ _)) ?_ ?_
    · obtain ⟨⟨option_condition, ⟨σ, iterated_f_final_property, mv⟩, no⟩, va⟩ := b
      obtain ⟨c₀, n0, mem⟩ := p_adic_lift_bound C pt.1.1 O
      obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) = 1 := by
        by_contra! q
        exact option_condition ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩
      have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
      obtain ⟨c₁, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun c => O.valuation (proportional_entries_from (C.θ 3) c₀ y c - proportional_entries_from (C.θ 3) c₀ y' c)
      refine ⟨(c₀, T, c₁), n0, hT, σ, iterated_f_final_property, fx O σ (lift_mul_invariance va) iterated_f_final_property, fun c => (congrFun mv (c, c₀)).symm, fun e => no ?_, un, mem, max_bound_bounded_arithmetic_instances_3_2⟩
      have q : ∀ c, C.θ 3 y c / C.θ 3 y c₀ = C.θ 3 y' c / C.θ 3 y' c₀ := fun c => by
        have := max_bound_bounded_arithmetic_instances_3_2 c
        rwa [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      have n1 : C.θ 3 y' c₀ ≠ 0 := fun h => one_ne_zero ((div_self n0).symm.trans ((q c₀).trans (by rw [h, div_zero])))
      obtain ⟨γ, g, h⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y pt.1.1 y' torsion_pow_bound.1).1 ⟨C.θ 3 y' c₀ / C.θ 3 y c₀, div_ne_zero n1 n0,
        funext fun c => by rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, q c, div_mul_cancel₀ _ n1]⟩
      exact ⟨γ, g, y, rfl, h⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, mul_one]
      omega
    · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
      have := div_nonneg eta_pos P.cast_nonneg
      linarith
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := key
  exact ⟨F, f1, wt_monotone f2 (fun O b => ⟨⟨fun q => b.1.1 q rfl, b.2.1 rfl⟩, b.2.2⟩) le_rfl, l_fixes_vector_c⟩
end almost_complex_lattice_automorphic.H.U.structure_jordan_hom_data
