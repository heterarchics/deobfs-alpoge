import Proofs.symplectic_psd_shift
import Proofs.matrix_poly_degree
import Proofs.lie_subalgebra_bounds_2

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem trace_preserving_element_exists (h3 : pade_approximation_main) (eta2_over_eta3_cubed : automorphism_inverse_symplectic_matrix_quadratic_form_bounds) (kappa_injective : bilinear_form_shift_operator.kernel_sub) {σ} {τ₁ τ₁' : triplet_structure g} {v} (m₁ : is_Galois_equivariant_pair σ τ₁ τ₁' v) {t : matrix_over g ℤ}
    (p : root_data_structure ⊤ t τ₁) (hs : anti_commutes_with_J t) : ∃ t', anti_commutes_with_J t' ∧ root_data_structure ⊤ t' τ₁' ∧ (t' * t').trace = (t * t).trace := by
  obtain ⟨v', -, boolean_component_weight⟩ := (eta2_over_eta3_cubed g σ τ₁ τ₁' v m₁).1
  obtain ⟨t', -, main_result_final⟩ := opaque_ext_implies_bound eta2_over_eta3_cubed m₁ (p.2 _ p.1 rfl)
  have i_two_ge_one : ∀ N, 0 < N → truncated_composition_in_kernel N (v' N) * truncated_composition_in_kernel N (v N) = 1 := fun N hN => by
    rw [← map_mul, equiv_mod_iff_map_eq.1 (boolean_component_weight N hN), map_one]
  have inv_gamma_mul_eq_one := fun N hN => mul_eq_one_comm.1 (i_two_ge_one N hN)
  have main_classification_result := fun N hN => equiv_mod_iff_map_eq.1 (main_result_final N hN)
  simp only [map_mul] at main_classification_result
  have main_result_step_three : perm_agreeing_below v' (approx_star ⊤) (approx_star ⊤) := fun N hN A _ => ⟨v' N * A * v N, trivial, equiv_mod_iff_map_eq.2 (by
    simp only [map_mul, mul_assoc, inv_gamma_mul_eq_one N hN, mul_one])⟩
  refine ⟨t', Matrix.ext fun i j => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (?_ : ((Int.natAbs _).succ : ℤ) ∣ _)
    (Nat.lt_succ_self _), ⟨trivial,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (approx_trace_zero (boolean_component_weight _ (Nat.succ_pos _))
      (main_result_final _ (Nat.succ_pos _)) (equiv_mod_iff_map_eq.2 ?_)) (Nat.lt_succ_self _))⟩
  · generalize Int.natAbs _ = n
    obtain ⟨k, -, hk⟩ := m₁.mul _ n.succ_pos
    have tr : ∀ A : matrix_over g ℤ, truncated_composition_in_kernel n.succ Aᵀ = (truncated_composition_in_kernel n.succ A)ᵀ := fun _ => rfl
    have ring_int_embedding := congrArg (truncated_composition_in_kernel n.succ) hs
    have delta_eq_difference := inv_gamma_mul_eq_one _ n.succ_pos
    have h_main_implication := main_classification_result _ n.succ_pos
    have commutator_prop_imp := congrArg transpose delta_eq_difference
    have h_exponential_bound := congrArg transpose h_main_implication
    rw [← sub_zero (_ + _)]
    refine equiv_mod_iff_map_eq.2 ?_ i j
    simp only [equiv_mod_iff_map_eq, map_mul, map_add, map_zsmul, map_zero, tr, transpose_mul, transpose_one] at hk ring_int_embedding commutator_prop_imp h_exponential_bound ⊢
    generalize truncated_composition_in_kernel _ (v _) = a, truncated_composition_in_kernel _ (v' _) = a', truncated_composition_in_kernel _ t = s, truncated_composition_in_kernel _ t' = s', truncated_composition_in_kernel _ (J _ ℤ) = w at *
    have : aᵀ * (s'ᵀ * w + w * s') * a = 0 := by
      rw [mul_add, add_mul, ← mul_assoc, ← h_exponential_bound, ← mul_assoc, mul_assoc _ s', ← h_main_implication, ← mul_assoc, hk, mul_assoc sᵀ,
        mul_assoc sᵀ, hk, mul_smul_comm, smul_mul_assoc, ← smul_add, ring_int_embedding, smul_zero]
    rw [← mul_one (_ + _), ← one_mul (_ + _), ← delta_eq_difference]
    nth_rw 1 [delta_eq_difference, ← commutator_prop_imp]
    rw [← mul_assoc, mul_assoc a'ᵀ, mul_assoc a'ᵀ, this, mul_zero, zero_mul]
  · obtain ⟨c, A', hc, e1⟩ := scaling A
    refine ((centralizer_submodule_lie_lattice_entry_bounds τ₁').smul_mem_iff hc).1 (e1 ▸ (kappa_injective (fin_g_coproduct g)).2 (centralizer_submodule_lie_lattice_entry_bounds τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := Z_satisfies_relation h3 kappa_injective ⊤ t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := main_result_step_three _ hp A' trivial
    obtain ⟨A₀, n1, shift_two, degree_triple⟩ := H N B hB (by
      have g_inverse_lipschitz := congrArg (truncated_composition_in_kernel (e * N)) (intEmbed_injective (A := A' * t') (B := t' * A') (by
        rw [int_to_rat_mul, int_to_rat_mul, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have delta_x_expansion_sum := i_two_ge_one _ hp
      have delta_eq_difference := inv_gamma_mul_eq_one _ hp
      have h_main_implication := main_classification_result _ hp
      simp only [equiv_mod_iff_map_eq, map_mul] at e2 g_inverse_lipschitz ⊢
      generalize truncated_composition_in_kernel (e * N) (v _) = a, truncated_composition_in_kernel (e * N) (v' _) = a', truncated_composition_in_kernel (e * N) t = s, truncated_composition_in_kernel (e * N) t' = s',
        truncated_composition_in_kernel (e * N) B = b, truncated_composition_in_kernel (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, delta_x_expansion_sum, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← h_main_implication, ← mul_assoc, delta_x_expansion_sum, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * delta_eq_difference * b' - b' * delta_eq_difference * s' - g_inverse_lipschitz) * a)
    obtain ⟨ψ, q_bracket_bound, pm_identity⟩ := opaque_ext_implies_bound eta2_over_eta3_cubed m₁ (p.2 _ n1 (by rw [← int_to_rat_mul, shift_two, int_to_rat_mul]))
    refine ⟨ψ, q_bracket_bound, equiv_mod_iff_map_eq.2 ?_⟩
    have f1 := divisibility_scale_down e2
    have f2 := divisibility_scale_down (pm_identity _ hp)
    have l_fixes_vector_c := divisibility_scale_down (boolean_component_weight _ hp)
    simp only [equiv_mod_iff_map_eq, map_mul, map_one] at f1 f2 l_fixes_vector_c degree_triple
    rw [← one_mul (truncated_composition_in_kernel N A'), ← mul_eq_one_comm.1 l_fixes_vector_c, mul_assoc, f1, degree_triple, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 l_fixes_vector_c, mul_one]
  · rw [map_mul, map_mul, ← mul_one (truncated_composition_in_kernel _ t'), ← inv_gamma_mul_eq_one _ (Nat.succ_pos _), ← mul_assoc (truncated_composition_in_kernel _ t'),
      ← main_classification_result _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, i_two_ge_one _ (Nat.succ_pos _), one_mul]

theorem coprime_iff_coprime_of_map {t : matrix_over g ℤ} : anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds t) ↔ anti_commutes_with_J t := by
  rw [anti_commutes_with_J, anti_commutes_with_J, ← toR_map_jordan_block, ← intEmbed_symplectic_form, toR_jacobian_eq, show (int_matrix_to_real_matrix_quadratic_form_bounds t)ᵀ = int_matrix_to_real_matrix_quadratic_form_bounds tᵀ from rfl, ← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds, ← Matrix.ext_iff,
    ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]; norm_cast

theorem trace_of_squared_matrix_eq (A : matrix_over g ℤ) : (int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds A).trace = (A * A).trace := by
  rw [← determinant_mul_lie_lattice_entry_bounds, ← toR_jacobian_eq, toR_preserves_trace, int_to_rat_trace_commutes, Rat.cast_intCast]

def row_update_single (t : matrix_over g ℚ) : Lie g := { Submodule.span ℚ {t} with
  lie_mem' := fun hx hy => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp }

theorem bounded_entries_implies_lattice_bound {t : matrix_over g ℤ} {X : ℝ} (h : ∀ i j, |(t i j : ℝ)| ≤ X) : bilinear_form_shift_operator.choice_admissibility (approx_star (row_update_single (omega_is_good t))) X :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, t, rfl, h⟩)

theorem off_diagonal_entry_bound (h1 : inverse_sq_list) {W : matrix_over g ℝ} {τ : triplet_structure g} (s : anti_commutes_with_J W) (f : commuting_pair_with_t W τ) {D b : ℝ} (hD : 1 ≤ D) {i j : fin_g_coproduct g}
    (matrix_right_inverse : ((D • single j i 1 - W) * cast_to_complex τ).trace = 0) (unit_shift_lemma : ∀ a c, |W a c| ≤ b) :
    |cast_to_complex τ i j| ≤ Fintype.card (fin_g_coproduct g) + Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * (b * b)) := by
  have matrix_left_inverse := iterate_subset_prev h1 s f
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, trace_single_mul, one_smul, smul_eq_mul, trace_mul_comm,
    sub_eq_zero] at matrix_right_inverse
  rw [← matrix_right_inverse, abs_mul, abs_of_pos (one_pos.trans_le hD)] at matrix_left_inverse
  have pair_four_eq_neg_2 : |(W * W).trace| ≤ Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * (b * b)) :=
    (Finset.abs_sum_le_sum_abs (fun a => (W * W) a a) Finset.univ).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      good_triples_height.ideal_saturation_main_theorems.product_of_powers_of_two_bound unit_shift_lemma unit_shift_lemma a a).trans_eq (nsmul_eq_mul _ _))
  linarith [le_mul_of_one_le_left (abs_nonneg (cast_to_complex τ i j)) hD, neg_abs_le (W * W).trace, abs_nonneg (cast_to_complex τ i j)]

theorem log_power_inequality_lie_lattice_entry_bounds {R d N : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R) (h : d ≤ approximation_growth_bounds.E 9 R) (h' : (N : ℝ) ≤ approximation_growth_bounds.E 16 R) :
    (d * Real.log (3 * N) + 2 : ℝ) ^ R ≤ approximation_growth_bounds.E 17 R := by
  refine le_trans (b := (d * (3 * N) + 2 : ℝ) ^ R) ?_
    (approximation_growth_bounds.ninety_nine_le_E_succ (k := 16) hR (by have := approximation_growth_bounds.E_geq_R_monotone_lower_bound 16 R; have := approximation_growth_bounds.up (k := 16) h; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  clear h h'
  have := Real.log_natCast_nonneg (3 * N)
  push_cast at this
  gcongr
  exact Real.log_le_self (by positivity)

variable (f : Frame)
include f

theorem main_approximation_step {M R : ℕ} (G : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R) : ∀ t : matrix_over g ℤ, ∀ τ ∈ symm_implies g, anti_commutes_with_J t → root_data_structure ⊤ t τ → |(t * t).trace| ≤ R → ∃ (γ : multiplicative_submultiplicative g) (t' : matrix_over g ℤ),
      hermite_reduction_conditions (1 / N.truncated_composition_in_kernel g) (multiplicative_action_instance γ.1 τ) ∧ anti_commutes_with_J t' ∧ root_data_structure ⊤ t' (multiplicative_action_instance γ.1 τ) ∧ ∀ i j, |(t' i j : ℝ)| ≤ approximation_growth_bounds.E 8 R := by
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties G
  obtain ⟨c, -, -, e_map_i_idempotent, c0, hcR, B, red, -⟩ := approximation_growth_bounds.graph_spectral_bound G
  obtain ⟨c', h_beta_le_iterate, c1, existence_bound_nat_param⟩ := transform_inverse_bound_unconditional g c c0 R hR hκ hcR
  obtain ⟨C, beta_plus_one_le_iter, iterated_ack_right_bound⟩ := matrix_entry_bound_single (κ := fin_g_coproduct g) c1 (hR.E 2) (approximation_growth_bounds.up (approximation_growth_bounds.card_sigma_le_bound hR hκ)) h_beta_le_iterate
  rw [approximation_growth_bounds.E_add_cancel] at beta_plus_one_le_iter
  rw [← e_map_i_idempotent]
  · skip
    intro t τ h hs p hY
    obtain ⟨γ, r⟩ := red τ h
    have p' := conjugation_preserves_property_lie_lattice_entry_bounds f.hL2 (γ := γ) (coset_elem := ⊤) (fun _ => Iff.rfl) h p
    have s' : anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * t * γ⁻¹.1)) := by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds]; exact conjugation_preserves_predicate γ (coprime_iff_coprime_of_map.2 hs)
    refine ⟨γ, _, r, coprime_iff_coprime_of_map.1 s', p', fun i j => (iterated_ack_right_bound _ _ _ (-1) (R + 1) (existence_bound_nat_param _ r).1 (by positivity) ?_ ?_ i j).trans
      (approximation_growth_bounds.approx_mul_leq_E_succ (k := 7) hR (approximation_growth_bounds.le_E_up_real beta_plus_one_le_iter) (by positivity) (by have := approximation_growth_bounds.E_geq_R_monotone_lower_bound 7 R; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))⟩
    · have := p'.2 _ trivial rfl
      rw [toR_jacobian_eq] at this
      rw [anti_commutes_with_J] at s'
      rw [neg_j_times_tau, neg_one_smul]
      linear_combination (norm := noncomm_ring) -s' * cast_to_complex (multiplicative_action_instance γ.1 τ) - J (Fin g) ℝ * this
    · rw [trace_of_squared_matrix_eq, mul_assoc, ← mul_assoc γ⁻¹.1, ← mul_assoc γ⁻¹.1, approx_mul_inv, one_mul, ← mul_assoc, trace_mul_comm,
        ← mul_assoc, ← mul_assoc, approx_mul_inv, one_mul]
      exact_mod_cast (by have := abs_le.1 hY; omega)

theorem existence_of_small_rank_module {M R : ℕ} (G : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R) {t : matrix_over g ℤ} {τ : triplet_structure g} (h : τ ∈ symm_implies g)
    (hs : anti_commutes_with_J t) (p : root_data_structure ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, monotone_predicate_le M k τ ∧ Module.finrank ℚ k ≤ approximation_growth_bounds.E 9 R := by
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties G
  obtain ⟨c, -, -, -, c0, hcR, B, red, -⟩ := approximation_growth_bounds.graph_spectral_bound G
  have hM := G.compatible_structure_canonical_family.1
  have d1 := recursive_finset.standard_rational_eval f.complexification_tensor_lift_2 f.base_exists_all_c (recursive_finset.hD1 f.complexification_tensor_lift_2)
  have existence_bound_lie_auxiliary := lie_algebra_growth_bound_from_invariant_and_analytic f.gram_det (analytic_bound_hypothesis_convergence f.complexification_tensor_lift_2 f.gram_det)
  have mv := main_approximation_step f G
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f (approximation_growth_bounds.E 8 R) (fun (d : fin_g_coproduct g × fin_g_coproduct g → ℤ) (q : triplet_structure g) =>
    q ∈ symm_implies g ∧ root_data_structure ⊤ (of fun i j => d (i, j)) q) fun d p q a b => by
      obtain ⟨𝔷, integer_matrix_one, total_scale⟩ := (f.analytic_coord_subalg g).2.2.2.1 {omega_is_good (of fun i j => d (i, j))}
      exact tau_uniqueness_by_commutation f.complexification_tensor_lift_2 b.1 a.1 (commutes_with_span (fun A hA => b.2.2 A trivial ((integer_matrix_one A).1 hA _ rfl))
        ((total_scale _).2 fun B hB => hB ▸ a.2.2 _ trivial rfl))
  obtain ⟨C₄, eval_rename_sum_exists, opaque_implication_3⟩ := conclusion_lie_lattice_entry_bounds_3 f.hL2 d1 (recursive_finset.spectrum_map_composition recursive_finset.spectrum_map_comp_3) g M c _ B hM R hR G.le.1 G.le.2
  have z := primitive_root_exp_one_over_8M2 hM
  have gamma_in_level3_implies : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
  obtain ⟨k, i_two_ge_one, inv_gamma_mul_eq_one⟩ := opaque_implication_3 τ _ S (IntermediateField.adjoin.finiteDimensional gamma_in_level3_implies)
    (IntermediateField.mem_adjoin_simple_self _ _) fun σ _ => by
      obtain ⟨τ', u, m, -⟩ := G.p_adic_main_theorem σ τ h
      obtain ⟨t', a1, a2, a3⟩ := trace_preserving_element_exists f.pade_approx_main f.symplectic_inverse (recursive_finset.hK0 recursive_finset.hR1) m p hs
      obtain ⟨γ, t'', r, -, bound_iterated, k_leq_R_bound⟩ := mv t' τ' m.tgt a1 a2 (a3 ▸ hY)
      exact ⟨τ', u, γ, m, extended_structure_polynomial_ring_hom_triangulation (fun q => t'' q.1 q.2) _ (fun q => k_leq_R_bound _ _) ⟨r.1, bound_iterated⟩⟩
  rw [IntermediateField.adjoin.finrank gamma_in_level3_implies, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity),
    Polynomial.natDegree_cyclotomic] at inv_gamma_mul_eq_one
  replace inv_gamma_mul_eq_one := (inv_gamma_mul_eq_one.trans (Nat.mul_le_mul (Nat.totient_le _) (Nat.mul_le_mul_left _ S1))).trans (approximation_growth_bounds.approximate_function (k := 8) hR (by
    have := le_refl (approximation_growth_bounds.E 8 R); have := approximation_growth_bounds.le_R_implies_le_E 8 G.le.1; have := approximation_growth_bounds.up (k := 8) eval_rename_sum_exists; have := approximation_growth_bounds.up (k := 8) (approximation_growth_bounds.card_sigma_product_le_bound hR hκ); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  exact ⟨k, i_two_ge_one, inv_gamma_mul_eq_one⟩

theorem existence_of_bounded_module {M R : ℕ} (G : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R) (H : approximation_growth_bounds.alternative_bound_or_subalgebra g M R) {t : matrix_over g ℤ} {τ : triplet_structure g} (h : τ ∈ symm_implies g)
    (hs : anti_commutes_with_J t) (p : root_data_structure ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, monotone_predicate_le M k τ ∧ Module.finrank ℚ k ≤ approximation_growth_bounds.E 9 R ∧ bounded_growth_embeddings M k τ (approximation_growth_bounds.E 17 R) := by
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties G
  obtain ⟨c, -, -, e_map_i_idempotent, c0, hcR, B, red, -⟩ := approximation_growth_bounds.graph_spectral_bound G
  have hM := G.compatible_structure_canonical_family.1
  have d1 := recursive_finset.standard_rational_eval f.complexification_tensor_lift_2 f.base_exists_all_c (recursive_finset.hD1 f.complexification_tensor_lift_2)
  have existence_bound_lie_auxiliary := lie_algebra_growth_bound_from_invariant_and_analytic f.gram_det (analytic_bound_hypothesis_convergence f.complexification_tensor_lift_2 f.gram_det)
  have mv := main_approximation_step f G
  rw [← e_map_i_idempotent] at mv
  obtain ⟨k, i_two_ge_one, inv_gamma_mul_eq_one⟩ := existence_of_small_rank_module f G h hs p hY
  refine ⟨k, i_two_ge_one, inv_gamma_mul_eq_one, ?_⟩
  obtain ⟨γ, t', r, index_three, bound_iterated, k_leq_R_bound⟩ := mv t τ h hs p hY
  obtain ⟨κ, h_a_le_t, lie_coeff_bound⟩ := existence_bound_lie_auxiliary g c c0 R hR hκ hcR
  obtain ⟨a, k_le_bound, cn⟩ := lie_algebra_centralizer_polynomial_bound f.complexification_tensor_lift_2 f.pade_approx_main f.analytic_coord_subalg d1 submodule_operations_diophantine_bound_gaussian_sum_period_domain existence_bound_lie_auxiliary c0 hR hκ hcR
  have m0 : omega_is_good t' ∈ row_update_single (omega_is_good t') := Submodule.mem_span_singleton_self _
  have sq : anti_commutes_with_J (omega_is_good t') := by
    have := congrArg omega_is_good index_three
    rwa [int_to_rat_add, int_to_rat_mul, int_to_rat_mul, intEmbed_symplectic_form, show omega_is_good 0 = 0 from Matrix.map_zero _ Int.cast_zero] at this
  have n0 : compatible_tau_lie (row_update_single (omega_is_good t')) (multiplicative_action_instance γ.1 τ) := ⟨r.1, fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [anti_commutes_with_J, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ = _ from sq, smul_zero],
    fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [bound_iterated.2 _ trivial (by simp), sub_self]; exact zero_mem _⟩
  obtain ⟨X, x1, c0_prime_bound⟩ := (lie_coeff_bound _ _ n0).2 _ (Nat.cast_nonneg _) (bounded_entries_implies_lattice_bound k_leq_R_bound)
  obtain ⟨𝔶, D, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := cn _ _ X _ le_rfl r n0 x1
  obtain ⟨𝔷, N, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound⟩ := cn _ _ D _ le_rfl r one_le_y_x def_delta_weighted_term
  have q := ((f.pade_approx_main g).2.2 𝔶).2.1
  have ad_orthogonality : ∀ A ∈ 𝔷, ∀ B ∈ 𝔷, A * B = B * A := fun A hA => total_scale A ((q A).1 (h_zero_set_cover _ (h_element_is_nilpotent integer_matrix_one.2.1 (toR_mem_span_toR hA)) fun B hB => by
    rw [← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, total_scale B ((q B).1 (h_zero_set_cover _ (h_element_is_nilpotent n0.2.1 (toR_mem_span_toR hB)) fun B' hB' => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hB'
      rw [← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a])) A hA]))
  have ad := power_p_minus_one_in_closure _ ((f.complexification_tensor_lift_2 g).1 _ r.1).2.1 fun A hA => bound_iterated.2 A trivial (y2 _ m0 A hA).symm
  have analytic_zeta_polynomial_dependence_result := recursive_finset.h_implication_3 f.hL2 f.axiom_equivariance_3 g
  have iterate_three_eq_compose := ((analytic_zeta_polynomial_dependence_result γ τ).2 M c _ k B hM i_two_ge_one).1
  replace c0_prime_bound := c0_prime_bound.trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 13) hR (by have := approximation_growth_bounds.up (k := 13) (le_refl (approximation_growth_bounds.E 8 R)); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  replace h_self_of_nhds_2 := h_self_of_nhds_2.trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 14) hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  replace convexity_bound := convexity_bound.trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 15) hR (by have := approximation_growth_bounds.up (k := 15) k_le_bound; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  obtain ⟨eta_pos, s, s0, hs⟩ | ⟨𝔫, -, n1, shift_two, degree_triple, -⟩ := H _ k N iterate_three_eq_compose ⟨𝔷, ⟨⟨r.1, integer_matrix_one.2.1, ad⟩, fun A hA B hB => by
    rw [ad_orthogonality A hA B hB, sub_self]; exact zero_mem _⟩, four_vector_interleave⟩
  · refine action_inv_right f.hL2 γ h ▸ ((analytic_zeta_polynomial_dependence_result γ⁻¹ _).2 M c _ k B hM iterate_three_eq_compose).2 _ ⟨Nat.cast_nonneg _, s, s0, fun i =>
      ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 (log_power_inequality_lie_lattice_entry_bounds hR inv_gamma_mul_eq_one convexity_bound))⟩⟩
  · have := degree_triple.trans (((f.analytic_coord_subalg g).2.2.2.2 _ r.1).2 𝔷 ad)
    refine absurd (le_bot_iff.1 fun A hA => (Submodule.span_le (p := ⊥)).2 ?_ (shift_two hA)) n1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_eq_zero.2 (ad_orthogonality x (this hx) y (this hy))

theorem commuting_matrix_entry_bound_lie_lattice_entry_bounds {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔩 : Lie g} {τ : triplet_structure g}
    (a3 : good_sequence_properties 𝔩 τ) (r' : hermite_reduction_conditions c τ) {D : ℕ} (e : valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔩) D) (e' : (D : ℝ) ≤ approximation_growth_bounds.E 17 R)
    (p' : ∀ A ∈ 𝔩, cast_to_complex τ * toR A = toR A * cast_to_complex τ) (i j) : |cast_to_complex τ i j| ≤ approximation_growth_bounds.E 21 R := by
  obtain ⟨u, u1, double_submodule_via_product⟩ := analytic_bound_hypothesis_convergence f.complexification_tensor_lift_2 f.gram_det g c R hR hκ c0 hcR 𝔩 _ D r' ((f.lie_decomp g _).2.1 _ a3).1 e
  obtain ⟨triple_product_of_t_minus_one_is_zero, u4⟩ := double_submodule_via_product (single j i 1)
  have matrix_right_inverse := trace_zero_in_span_toR (Z := toR _) (fun A hA => by rw [← toR_preserves_matrix_mul, toR_preserves_trace, u4 A hA, Rat.cast_zero]) a3.2.2
  have unit_shift_lemma : ∀ a b, |toR (omega_is_good (primrec_fst_of_tuple u (single j i 1))) a b| ≤ approximation_growth_bounds.E 12 R * D ^ 2 := fun a b => by
    rw [toR_jacobian_eq, int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.map_apply]; rw [show primrec_fst_of_tuple u (single j i 1) a b = _ from linear_map_on_single_entry u (a, b) (j, i)]; exact u1 _ _
  rw [toR_preserves_matrix_sub, toR_map_smul, Rat.cast_natCast, show toR (omega_is_good (single j i 1)) = single j i 1 by
    ext; simp only [toR, omega_is_good, Matrix.map_apply, single, of_apply]; split_ifs <;> simp] at matrix_right_inverse
  refine (off_diagonal_entry_bound f.complexification_tensor_lift_2 (h_element_is_nilpotent a3.2.1 (toR_mem_span_toR triple_product_of_t_minus_one_is_zero)) ⟨r'.1, p' _ triple_product_of_t_minus_one_is_zero⟩
    (Nat.one_le_cast.2 e.1) matrix_right_inverse unit_shift_lemma).trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 20) hR ?_)
  replace e' := approximation_growth_bounds.le_E_up_real (k := 20) e'
  have eval_rename_sum_exists := approximation_growth_bounds.up (k := 20) (le_refl (approximation_growth_bounds.E 12 R))
  have io := approximation_growth_bounds.up (k := 20) (approximation_growth_bounds.card_sigma_le_bound hR hκ)
  clear * - e' eval_rename_sum_exists io
  generalize approximation_growth_bounds.E 12 R = x, approximation_growth_bounds.E 20 R = y, Fintype.card (fin_g_coproduct g) = z at *
  repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound

theorem lift_to_extended_index {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : approximation_growth_bounds.growth_param_conditions R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔥 : Lie g} {τ : triplet_structure g}
    (h : good_sequence_properties 𝔥 τ) (r : hermite_reduction_conditions c τ) (submatrix_2 : bilinear_form_shift_operator.choice_admissibility (approx_star 𝔥) R) : ∃ τ₁, good_sequence_properties 𝔥 τ₁ ∧ ∀ γ : multiplicative_submultiplicative g,
      hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ₁) → ∀ i j, |cast_to_complex (multiplicative_action_instance γ.1 τ₁) i j| ≤ approximation_growth_bounds.E 21 R := by
  have phi_one_is_lift := analytic_bound_hypothesis_convergence f.complexification_tensor_lift_2 f.gram_det g c R hR hκ c0 hcR
  obtain ⟨κ, h_beta_le_iterate, existence_bound_lie_auxiliary⟩ := lie_algebra_growth_bound_from_invariant_and_analytic f.gram_det (analytic_bound_hypothesis_convergence f.complexification_tensor_lift_2 f.gram_det) g c c0 R hR hκ hcR
  obtain ⟨b, beta_plus_one_le_iter, Z⟩ := submodule_operations_diophantine_bound_gaussian_sum_period_domain (fin_g_coproduct g) _ (hR.E 1) (approximation_growth_bounds.card_sigma_le_bound hR hκ)
  rw [approximation_growth_bounds.E_add_cancel] at beta_plus_one_le_iter
  have eval_rename_sum_exists := le_refl (approximation_growth_bounds.E 12 R)
  have n := ((f.lie_decomp g τ).2.1 𝔥 h).1
  obtain ⟨N, d, d'⟩ := (existence_bound_lie_auxiliary 𝔥 τ n).2 _ (Nat.cast_nonneg _) submatrix_2
  replace d' := d'.trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 13) hR (by have := approximation_growth_bounds.E_geq_R_monotone_lower_bound 13 R; clear * - this h_beta_le_iterate; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  obtain ⟨v, v1, v2⟩ := phi_one_is_lift 𝔥 τ N r n d
  obtain ⟨τ₁, w, p⟩ := sum_deriv_f_eval f.complexification_tensor_lift_2 f.pade_approx_main f.gram_det f.block_decomp_2 f.intertwining_data f.saturation_subalgebra_3 f.galois_gl_finite_fiber_4 g 𝔥 τ N _ n d.1 (v2 _).1 (v2 _).2
  have ht : ∀ i j, |((primrec_fst_of_tuple v (J (Fin g) ℤ) i j : ℤ) : ℝ)| ≤ approximation_growth_bounds.E 15 R := fun i j => by
    rw [primrec_fst_of_tuple, of_apply, Int.cast_sum]
    simp only [Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (approximation_growth_bounds.E 12 R * N ^ 2 : ℝ) fun q _ =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (v1 (i, j) q))).trans ?_)
    · obtain ⟨i | i, j | j⟩ := q <;> simp [J, one_apply] <;> split_ifs <;> simp
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact approximation_growth_bounds.ninety_nine_le_E_succ (k := 14) hR (by clear * - d' eval_rename_sum_exists hR hκ; have := approximation_growth_bounds.up (k := 14) eval_rename_sum_exists; have := approximation_growth_bounds.up (k := 14) (approximation_growth_bounds.card_sigma_product_le_bound hR hκ); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
  generalize primrec_fst_of_tuple v (J (Fin g) ℤ) = t at p ht
  obtain ⟨𝔷, integer_matrix_one, total_scale⟩ := (f.analytic_coord_subalg g).2.2.2.1 (approx_star (row_update_single (omega_is_good t)))
  have m0 : omega_is_good t ∈ row_update_single (omega_is_good t) := Submodule.mem_span_singleton_self _
  have a1 : cast_to_complex τ₁ ∈ real_span_lie 𝔥 := sub_add_cancel (cast_to_complex τ₁) (cast_to_complex τ) ▸ add_mem w.2 h.2.2
  have a2 : good_sequence_properties (𝔥 ⊓ 𝔷) τ₁ := ⟨w.1, fun A hA => h.2.1 A hA.1, (real_span_inf f.analytic_coord_subalg _ _).ge ⟨a1, (total_scale _).2 fun B hB => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
    exact p.2 _ (𝔥.smul_mem a p.1) (by simp)⟩⟩
  have s1 : bilinear_form_shift_operator.choice_admissibility (approx_star 𝔷) ((approximation_growth_bounds.E 15 R + 2) ^ b) := by
    convert ((Z _ (Nat.cast_nonneg (approximation_growth_bounds.E 15 R))).2.2 (row_update_single (omega_is_good t)).toSubmodule ⊥ (bounded_entries_implies_lattice_bound ht)
      fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (integer_matrix_one A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have s2 : (approximation_growth_bounds.E 15 R + 2 : ℝ) ^ b ≤ approximation_growth_bounds.E 16 R :=
    approximation_growth_bounds.ninety_nine_le_E_succ (k := 15) hR (by clear * - beta_plus_one_le_iter; have := le_refl (approximation_growth_bounds.E 15 R); have := approximation_growth_bounds.up (k := 15) beta_plus_one_le_iter; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
  have cancellation_mod_three := ((Z _ (Nat.cast_nonneg (approximation_growth_bounds.E 16 R))).2.2 𝔥.toSubmodule 𝔷.toSubmodule
    ((Z _ R.cast_nonneg).1 _ _ (Nat.cast_le.2 (approximation_growth_bounds.E_geq_R_monotone_lower_bound 16 R)) submatrix_2)
    ((Z _ (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _)).1 _ _ s2 s1)).2.1
  obtain ⟨D, e, e'⟩ := (existence_bound_lie_auxiliary _ τ₁ ((f.lie_decomp g τ₁).2.1 _ a2).1).2 _
    (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _) cancellation_mod_three
  replace e' := e'.trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 16) hR (by clear * - h_beta_le_iterate beta_plus_one_le_iter; have := le_refl (approximation_growth_bounds.E 16 R); have := approximation_growth_bounds.up (k := 16) h_beta_le_iterate; have := approximation_growth_bounds.up (k := 16) beta_plus_one_le_iter; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  refine ⟨τ₁, ⟨w.1, h.2.1, a1⟩, fun γ r' i j => ?_⟩
  obtain ⟨bound_iterated, -, k_leq_R_bound⟩ := f.axiom_equivariance_3 g _ ((f.hL2 g).2.1 γ).1
  obtain ⟨𝔩, matrix_conjugate⟩ := bound_iterated (𝔥 ⊓ 𝔷)
  have a3 := ((k_leq_R_bound _ _ matrix_conjugate).2.2 τ₁ w.1).2.2.1 a2
  rw [← (f.hL2 g).1] at a3
  have z0 : omega_is_good (0 : matrix_over g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have p' := (conjugation_preserves_property_lie_lattice_entry_bounds f.hL2 matrix_conjugate (t := 0) w.1 ⟨z0 ▸ zero_mem _, fun A hA _ => p.2 A hA.1 ((integer_matrix_one A).1 hA.2 _ m0)⟩).2
  exact commuting_matrix_entry_bound_lie_lattice_entry_bounds f c0 hR hκ hcR a3 r' ((k_leq_R_bound _ _ matrix_conjugate).2.1 γ rfl D e) e' (fun A hA => p' A hA (by
    rw [mul_zero, zero_mul, z0, mul_zero, zero_mul])) i j

end matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
