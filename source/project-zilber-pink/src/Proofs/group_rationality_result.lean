import Proofs.matrix_entrywise_norm_bound
import Proofs.bounded_field_degree_2
import Proofs.commutator_conjugation_properties
import Proofs.tower_approximation_condition
import Proofs.p_adic_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : sq_matrix n F}
end
section
variable {p n : ℕ}
variable {D : data_bundle_almost_complex_lattice_automorphic} [Fact p.Prime]
end
theorem group_reduction_rationality_implies_main (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (property_downward : condition_level_10_p_adic_valuation_galois_2) (red : equivalence_relation_and_approximation) (rat : galois_module_property) (adic_cover_finite_subcover : property_p13_commutor) : integrality_property_p_adic_valuation_galois_2 := fun D C g ite_choice => by
  obtain ⟨c1, h1, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, property_downward⟩ := property_downward D C g ite_choice
  obtain ⟨abs_le_one_cases, -, red⟩ := red D C g ite_choice
  obtain ⟨main_result_step_three, -, rat⟩ := rat D C g ite_choice
  obtain ⟨linear_bound_coefficient, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun subgroup_finiteness_property_base => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace property_downward := fun a h => lie_condition_preserved_under_eval ((property_downward p e eg (by omega)).2 a h).1 q
  have two_pow_le_ack_three : 3 < p := by omega
  have gamma_inv_map := bs.2.2.2.1
  have u : (transpose_relation D.L ℚ).det ≠ 0 := L.M_nonsingular D.mem
  obtain ⟨s, z, h, delta_x_expansion_sum, delta_eq_difference, coordinate_cell, e1, matrix_right_inverse, matrix_left_inverse, h_main_implication, commutator_prop_imp, -⟩ := lie_element_decomposition u (property_downward γ gamma_inv_map.1)
  obtain ⟨τ, sc_inv_lam_pow_le_one, h_tau_pow, tau_exists⟩ := tau q h delta_x_expansion_sum
  obtain ⟨i_two_ge_one, h_inverse_units⟩ := K.inverse_in_units_set two_pow_le_ack_three (sub sc_inv_lam_pow_le_one)
  have inv_gamma_mul_eq_one : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from i_two_ge_one.trans (mul_eq_one_comm.1 i_two_ge_one).symm).mul_pow, i_two_ge_one, one_pow]
  have iterate_three_eq_compose : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.right_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1).trans (K.left_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1).symm).mul_pow, K.right_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1, one_pow]
  obtain ⟨l, p_adic_prime_nonzero, l1, scalar_multiple⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ ev_injective_second q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      tau_exists z 2 (by exact_mod_cast delta_eq_difference)⟩
  have h_eigenvalue_action_2 : ∀ j : ℕ, ev_injective_second q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, scalar_multiple, mulVec_smul, ih, smul_smul, pow_succ']
  have commute_ev_injective : Commute (ev_injective_second q τ) s := ad_eigenvalue_determines_matrix delta_x_expansion_sum fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← matrix_right_inverse.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ev_injective_second q τ *ᵥ x = _ from tau_exists x i a, show ev_injective_second q τ *ᵥ s *ᵥ x = _ from tau_exists _ i this,
      mulVec_smul]
  have span_of_bilinear_pair : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (coordinate_cell.smul t) (coordinate_cell.smul t')]
  have span_of_pair : ∀ k : ℕ, ev_injective_second q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (algebraic_group_decomposition.to_real_block_matrix.commute_exp matrix_left_inverse).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← span_of_bilinear_pair, one_smul]
  have normalized_projection_continuity : ∀ j k : ℕ, ev_injective_second q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = ev_injective_second q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : ev_injective_second q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * ev_injective_second q (τ ^ j) :=
      unipotent_submonoid_and_eigenvector_separation.aeval_intertwining (by rw [Matrix.mul_smul, (property_downward _ (mem_set_pow_closed (sub sc_inv_lam_pow_le_one) j)).2, h_eigenvalue_action_2, L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (coordinate_cell.smul _) (coordinate_cell.smul _)
    rw [map_mul, map_mul, span_of_pair, ← Matrix.mul_assoc, show ev_injective_second q (τ ^ j) * s ^ k = s ^ k * ev_injective_second q (τ ^ j) from
      map_pow (ev_injective_second q) τ j ▸ (commute_ev_injective.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, inv_gamma_mul_eq_one,
      map_one, Matrix.mul_one, Matrix.mul_assoc, span_of_bilinear_pair, add_sub_cancel]
  obtain ⟨r, height_zero_real, hr⟩ := heat_kernel_bound coordinate_cell
  obtain ⟨m, hm⟩ := small q.1.1 r
  have bounded_of_succ : ∀ j k : ℕ, unit_norm_condition_p_adic_valuation_galois_2 (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (matrix_conjugate (inv_gamma_mul_eq_one j) (mul_eq_one_comm.1 (inv_gamma_mul_eq_one j))) _ _).symm.trans (by rw [iterate_three_eq_compose, map_one])
    refine integral_matrix_criterion (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have bound_iterated := matrix_eval_iff_entrywise_bound.1 ((modular_set_implies_condition gamma_inv_map q').1.pow k)
    have k_leq_R_bound := matrix_eval_iff_entrywise_bound.1 ((modular_set_implies_condition gamma_inv_map q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (norm_sub_le_max _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (nat_le_pow_T _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (nat_le_pow_T _ k))
      have g_inverse_lipschitz := congrArg (ev_injective_second q') e2
      rw [map_mul, map_one, normalized_projection_continuity] at g_inverse_lipschitz
      rw [normalized_projection_continuity, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * ev_injective_second q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ev_injective_second q' _), ← map_mul, mul_eq_one_comm.1 (iterate_three_eq_compose k), map_one, Matrix.one_mul, span_of_bilinear_pair,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) g_inverse_lipschitz]
      exact ⟨fun a b => ((bound_iterated.mul (hr _ t1) one_pos.le height_zero_real).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul k_leq_R_bound height_zero_real one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : ev_injective_second q' τ = 1 := h_tau_pow q' a
      have t2 : ev_injective_second q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (ev_injective_second q' _), ← t1, ← map_mul, i_two_ge_one, map_one, t1]
      simp only [map_mul, map_pow (ev_injective_second q') τ, map_pow (ev_injective_second q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨nat_smul_preserves_entrywise_bound_one bound_iterated _, nat_smul_preserves_entrywise_bound_one k_leq_R_bound _⟩
  obtain ⟨B, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, h_kappa_witness, h_eta_ne_one, choose_property_2, -⟩ := adic_cover_finite_subcover γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.abs_le_one_cases two_pow_le_ack_three⟩ (by simp) (K.special_set_subset_of_target K.zero_set_in_family) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [one_p_adic_valuation_galois_2_2]; exact ((red p e eg (by omega)).1 P bs.integral_at_top).1, mem_set_pow_closed h_inverse_units i, fun k => by rw [inv_eq_left_inv (inv_gamma_mul_eq_one i)]; exact bounded_of_succ i k,
      by rw [inv_eq_left_inv (inv_gamma_mul_eq_one i), Matrix.mul_one, inv_gamma_mul_eq_one]; exact element_integrality_from_set two_pow_le_ack_three K.one_in_modular_set⟩
  have f := congrArg (fun x => ‖ev_injective_second q (τ ^ i) *ᵥ x‖) (commuting_ad_eigenvalue_action u (property_downward _ (sub h_eta_ne_one)) (commutator_prop_imp _ (Commute.map choose_property_2 (ev_injective_second q))))
  simp only [inv_eq_left_inv (inv_gamma_mul_eq_one j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_gamma_mul_eq_one, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    matrix_entrywise_norm_bound_p_adic_valuation_galois_2.lift_map_ring_equiv_compat (matrix_eval_iff_entrywise_bound.1 (modular_set_implies_condition h_kappa_witness q).1) (matrix_eval_iff_entrywise_bound.1 (modular_set_implies_condition h_kappa_witness q).2) (by rw [← map_mul, K.left_inverse_in_units_set two_pow_le_ack_three h_kappa_witness.1, map_one]), h_eigenvalue_action_2, h_eigenvalue_action_2, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 p_adic_prime_nonzero) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt h_main_implication subgroup_finiteness_property_base)) f)).symm
section
variable {p : ℕ} {e : Loc p} {b h : sq_matrix e.s.N e.K}
end
theorem parametrized_group_result (para : tower_approximation_condition) (height_bound_from_derivations_weight_support_and_adic_conditions : tower_condition_level_35) (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (red : equivalence_relation_and_approximation) (coherence_axiom_holds : strong_equivalence_and_integral_property) (property_one_from_group_and_function : frobenius_power_compatibility) (rat : galois_module_property) (adic_cover_finite_subcover : commutator_finding_property) : integrality_of_b_and_j :=
    fun D C g ite_choice => by
  obtain ⟨c0, -, para⟩ := para g.toapprox_condition_A
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, red⟩ := red D C g ite_choice
  obtain ⟨abs_le_one_cases, -, coherence_axiom_holds⟩ := coherence_axiom_holds D C g ite_choice
  obtain ⟨main_result_step_three, -, property_one_from_group_and_function⟩ := property_one_from_group_and_function D C g ite_choice
  obtain ⟨linear_bound_coefficient, -, rat⟩ := rat D C g ite_choice
  obtain ⟨main_result_final, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g ite_choice
  obtain ⟨main_classification_result, -, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions D C g ite_choice
  refine ⟨c0 + c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, bounded_of_succ, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, shift_two⟩ := coherence_axiom_holds p e eg (by omega)
  obtain ⟨Y, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace property_one_from_group_and_function := property_one_from_group_and_function p e eg (by omega) 1
  rw [pow_one, pow_one] at property_one_from_group_and_function
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, gamma_inv_map, matrix_conjugate, wn⟩ := bs
  have two_pow_le_ack_three : 3 < p := by omega
  have σ := e.hH.1
  have hγ := approximation_subgroup_membership_from_level3 (e := e) gamma_inv_map
  have witt_trunc_lift : ∀ {P Q : triplet_structure e}, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : triplet_structure e}, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q T → approx_pair_polynomial_approximation_bounds_2 P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : triplet_structure e} {η}, η ∈ e.good_p_adic_elements → approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 (P.mul_preservation η) (Q.mul_preservation η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : triplet_structure e} g, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, good_tuple_structure_polynomial_representation_and_determinant_solvers P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → separable_element x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [one_p_adic_valuation_galois_2_2, one_p_adic_valuation_galois_2_3]; exact (shift_two _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨E_ring_hom_W_to_O, w_2, symplectic_block_from_XZ, -⟩ := (rat η j s).2 k
  have cast_to_complex : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have pair_set_bounded_dependence_structure := cast_to_complex b (.refl b) symplectic_block_from_XZ.symm
  by_contra subgroup_finiteness_property_base
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A eg) (by omega) x b j (hx.elim (· ▸ (element_in_G_and_condition wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ w_2)) σb w_2 pair_set_bounded_dependence_structure (cast_to_complex j symplectic_block_from_XZ (.refl j)) (element_in_G_and_condition wn).2 E_ring_hom_W_to_O subgroup_finiteness_property_base
  choose N hN using fun i => exists_galois_power (h₀⁻¹ * h i)
  choose Q y using fun i => height_bound_from_derivations_weight_support_and_adic_conditions.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' map_int_poly_to_rat s1 using fun i => height_bound_from_derivations_weight_support_and_adic_conditions.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' int_to_rat_coe using fun i => (map_int_poly_to_rat i).2.elim fun _ a => a.elim fun _ a => (property_one_from_group_and_function (Q i)).1 _ _ _ a.1
  have fx : ∀ i, approx_pair_polynomial_approximation_bounds_2 (Q' i) ((Q i).mul_preservation γ) := fun i => height_bound_from_derivations_weight_support_and_adic_conditions.uniq _ _ _ _ _ _ _ (height_bound_from_derivations_weight_support_and_adic_conditions.matrix_conjugate _ _ _ _ _ _ (y i) matrix_conjugate (int_to_rat_coe i))
    (height_bound_from_derivations_weight_support_and_adic_conditions.hk _ _ _ _ γ hγ (y i)) (hk hγ (shift_two _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, approx_pair_polynomial_approximation_bounds_2 ((Q i).mul_preservation η) ((Q i).apply_group_element_at_index j) := fun i => height_bound_from_derivations_weight_support_and_adic_conditions.uniq _ _ _ _ _ _ _ (height_bound_from_derivations_weight_support_and_adic_conditions.hk _ _ _ _ η s.1 (y i))
    (height_bound_from_derivations_weight_support_and_adic_conditions.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have frobenius_lift_degree_bound_result : ∀ i, normalized_ratio_power (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := int_to_rat_coe i
    exact ⟨gamma_inv_map.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (bounded_of_succ η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, h_kappa_witness, witness_b, h_gamma_le_mul, nu_bound_le⟩ := adic_cover_finite_subcover p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ main_result_final + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.abs_le_one_cases two_pow_le_ack_three⟩ (by simp) (sub s.1) fun i _ => ⟨frobenius_lift_degree_bound_result i, ((r2 _ _).2 ((st i).1.param_matrix (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact element_integrality_from_set two_pow_le_ack_three gamma_inv_map,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : sq_matrix D.n (contraction_like_map p))⁻¹ = κ at h_kappa_witness witness_b h_gamma_le_mul nu_bound_le
  have ex : ∀ a ∈ e.good_p_adic_elements, approximable_by_witness ((Q i).mul_preservation a) (Q i') → ∃! g, g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ approx_pair_polynomial_approximation_bounds_2 ((Q i).mul_preservation a) ((Q i').apply_group_element_at_index g) := fun a m r =>
    let ⟨_, m', _⟩ := (shift_two _ _ _ (map_int_poly_to_rat i)).2.2.1 a m
    ((shift_two _ _ _ m').2.2.2.2.1 _ _ _ (map_int_poly_to_rat i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, eta2_over_eta3_cubed⟩ := ex κ h_kappa_witness nu_bound_le
  obtain ⟨h3, ad_J_is_idempotent_cubed, cancellation_mod_three⟩ := (shift_two _ _ _ (map_int_poly_to_rat i)).2.2.1 κ h_kappa_witness
  obtain ⟨e1, existence_bound_nat_param⟩ := ((shift_two _ _ _ ad_J_is_idempotent_cubed).2.2.2.2.1 _ _ _ ((shift_two _ _ _ (map_int_poly_to_rat i')).2.2.2.1 g g1)).1 g2
  have G_set_map_sigma_closed : g.map e.σ = g := by
    have a := (((property_one_from_group_and_function _).2 _ (((property_one_from_group_and_function _).2 _ (int_to_rat_coe i)).2.1 κ h_kappa_witness)).1 _ _ (((property_one_from_group_and_function _).2 _ (int_to_rat_coe i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (witt_trunc_lift (hk h_kappa_witness (fx i))) a) (fr _ (fx i')))
    rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_5, ← Matrix.mul_assoc, ← witness_b, Matrix.mul_assoc, K.right_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1, Matrix.mul_one,
      show (((Q i').mul_preservation γ).apply_group_element_at_index _).mul_preservation γ⁻¹ = (((Q i').mul_preservation γ).mul_preservation γ⁻¹).apply_group_element_at_index _ from rfl, mul_p_adic_valuation_galois_2_5, K.right_inverse_in_units_set two_pow_le_ack_three gamma_inv_map.1, one_p_adic_valuation_galois_2_2] at a'
    exact eta2_over_eta3_cubed _ ⟨map_preserves_group_membership two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk h_kappa_witness (st i)) (fr j g2)
    rw [mul_p_adic_valuation_galois_2_5, mul_p_adic_valuation_galois_2_6] at a a'
    rw [← h_gamma_le_mul] at a'
    exact (ex _ ((gi.2 _ h_kappa_witness).2.2 _ s.1) (a.1.param_matrix (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have H_satisfies_conditions := cast_to_complex g (((congrArg (· * g) e1).trans (by rw [G_set_map_sigma_closed, Matrix.mul_assoc, (inverse_in_group σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (element_in_G_and_condition wn).1 N
  have iterated_ack_right_bound := ((((s1 i).trans cancellation_mod_three).trans existence_bound_nat_param).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [galois_action_pow_mul σb (hh i).1, galois_action_pow_mul σb (hh i').1, ← Matrix.mul_assoc, (inverse_in_group σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at iterated_ack_right_bound
  have t1 := mul_mem (inverse_in_group σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, G_set_map_sigma_closed, map_pow_eq_pow_p_adic_valuation_galois_2_2 σb, map_inv_eq_inv (g_set_elements_are_units σ (bN _)) (map_pow_eq_pow_p_adic_valuation_galois_2_2 σb _)]
  have sum_bounded_by_next_growth := (phi_galois_inverse (g_set_elements_are_units σ (bN (N i))) (pair_set_bounded_dependence_structure.pow_left _)).mul_left (H_satisfies_conditions.mul_left (pair_set_bounded_dependence_structure.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 sum_bounded_by_next_growth iterated_ack_right_bound
  · have := (iterated_ack_right_bound.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (inverse_in_group σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (inverse_in_group σ t1).1 (map_inv_eq_inv (g_set_elements_are_units σ t1) t2) (phi_galois_inverse (g_set_elements_are_units σ t1) sum_bounded_by_next_growth) this
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
