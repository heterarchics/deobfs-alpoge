import Proofs.galois_vanishing_transfer
import Proofs.integer_rational_matrix
import Proofs.congruence_subgroup_action
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open frobenius_lift_framework (is_clearable_by_scaling Eqv OpSubgroupStructure)
open W (integrality_conditions_main)
open almost_complex_lattice_automorphic.transfer_structure_congruence (relation_M_transitive relation_M_symmetric approx_cong_of_dvd commutativity_of_invertible_product congruent_mod_N_iff_map_zmod)
variable {D : data_bundle_almost_complex_lattice_automorphic} {n p E N q : ℕ} {g : sq_matrix D.n ℚ} {A S : sq_matrix n ℚ}

theorem homomorphism_yields_map (h : D.Hom D g) (d : g.det ≠ 0) : D.matroid_isomorphism D g := equiv_bounded_iff d.isUnit h.1 h.2
theorem membership_char_q_scaled : is_clearable_by_scaling q A ↔ 0 < q ∧ A.det ≠ 0 ∧ q • A ∈ matrix_Z_def n ∧ q • A⁻¹ ∈ matrix_Z_def n := by
  simp only [is_clearable_by_scaling, Nat.cast_smul_eq_nsmul]
  exact and_congr_right' (and_congr_right' ⟨fun ⟨a, b, x, y⟩ => ⟨⟨a, x⟩, b, y⟩, fun ⟨⟨a, x⟩, b, y⟩ => ⟨a, b, x, y⟩⟩)
theorem equiv_power_char : Eqv p N A 1 ↔ ∃ j : ℕ, ∃ S ∈ matrix_Z_def n, p ^ j • (A - 1) = N • S := by
  simp only [Eqv, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact exists_congr fun _ => ⟨fun ⟨a, x⟩ => ⟨_, ⟨a, rfl⟩, x⟩, fun ⟨_, ⟨a, e⟩, x⟩ => ⟨a, x.trans (congrArg _ e.symm)⟩⟩
theorem fractional_ideal_det_implies (h : g ∈ compatible_subring_structure D p E N) : D.matroid_isomorphism D g := homomorphism_yields_map h.1 h.2.1.choose_spec.2.2.1
theorem parameterized_level_map (γ : gl_int n) : int_vec_to_rat γ ∈ matrix_Z_def n := ⟨γ.1, rfl⟩
theorem gamma_map_mul_inverse (γ : gl_int n) : int_vec_to_rat γ * int_vec_to_rat γ⁻¹ = 1 := (map_mul (matrix_int_cast n) _ _).symm.trans ((congrArg _ γ.mul_inv).trans (map_one _))
theorem distance_bound_for_approximants_probabilistic_independence_bounds (a : A ∈ matrix_Z_def n) (s : S ∈ matrix_Z_def n) (c : N.Coprime q) (e : q • A = N • S) : ∃ T ∈ matrix_Z_def n, A = N • T := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 c
  refine ⟨_, add_mem (zsmul_mem a x) (zsmul_mem s y), ?_⟩
  rw [smul_add, smul_comm N y, ← e, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm _ x, h, one_smul]
theorem special_set_mul_closed {γ δ : gl_int D.n} {M : ℕ} (a : γ ∈ D.tag_of M) (b : δ ∈ D.tag_of M) (c : γ * δ ∈ D.tag_of N) (h : g ∈ compatible_subring_structure D p E N) :
    int_vec_to_rat γ * g * int_vec_to_rat δ ∈ compatible_subring_structure D p E N := by
  have i := unit_mul_closed (unit_mul_closed (group_element_gives_hom a) (fractional_ideal_det_implies h)) (group_element_gives_hom b)
  obtain ⟨-, ⟨j, l, d⟩, e⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := membership_char_q_scaled.1 d
  obtain ⟨m, S, s, e⟩ := equiv_power_char.1 e
  obtain ⟨T, t, c⟩ := relation_group_action_transfer (unit_in_set_implies_coprime c)
  replace c : int_vec_to_rat γ * int_vec_to_rat δ = 1 + N • T := (map_mul (matrix_int_cast _) _ _).symm.trans c
  refine ⟨i.2.2, ⟨j, l, membership_char_q_scaled.2 ⟨q0, (det_unit_of i).ne_zero, ?_, ?_⟩⟩, equiv_power_char.2 ⟨m, _, add_mem
    (mul_mem (mul_mem (parameterized_level_map γ) s) (parameterized_level_map δ)) (nsmul_mem t (p ^ m)), ?_⟩⟩
  · rw [← smul_mul_assoc, ← mul_smul_comm]
    exact mul_mem (mul_mem (parameterized_level_map γ) d1) (parameterized_level_map δ)
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (gamma_map_mul_inverse γ), inv_eq_right_inv (gamma_map_mul_inverse δ), ← mul_smul_comm,
      ← smul_mul_assoc]
    exact mul_mem (parameterized_level_map _) (mul_mem d2 (parameterized_level_map _))
  · rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← e, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, mul_sub,
      sub_mul, mul_one, c]
    congr 1
    abel

theorem zmod_char_group_homomorphism : list_extension_existence := by
  intro D p E N pp c
  classical
  refine ⟨fun g h γ a => ⟨special_set_mul_closed a (inv_mem a) (by rw [mul_inv_cancel]; exact one_mem _) h, fun b => ?_⟩, ?_⟩
  · have := special_set_mul_closed b (one_mem _) (by rwa [mul_one]) h
    rwa [show int_vec_to_rat (1 : gl_int D.n) = 1 from map_one (matrix_int_cast _), mul_one] at this
  rcases eq_or_ne E 0 with rfl | mu_prime_at_base
  · exact ⟨∅, Nat.zero_le _, by simp, fun g ⟨_, ⟨j, l, _⟩, _⟩ => ((pow_pos pp.pos j).not_ge l).elim⟩
  obtain ⟨j, l, d⟩ : ∃ j, p ^ j ≤ E ∧ ∀ g ∈ compatible_subring_structure D p E N, p ^ j • g ∈ matrix_Z_def _ ∧ ∃ B, matrix_int_cast _ B = p ^ j • g⁻¹ :=
    ⟨Nat.log p E, Nat.pow_log_le_self p mu_prime_at_base, fun g ⟨_, ⟨j, l, d⟩, _⟩ => by
      obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le pp.one_lt l)
      rw [e, pow_add, mul_smul, mul_smul]
      exact ⟨nsmul_mem (membership_char_q_scaled.1 d).2.2.1 _, nsmul_mem (membership_char_q_scaled.1 d).2.2.2 _⟩⟩
  choose! d B hB using d
  have q0 := pow_pos pp.pos j
  haveI : NeZero (p ^ j * p ^ j) := ⟨by positivity⟩
  let κ := fun g => (B g).map (Int.castRingHom (ZMod (p ^ j * p ^ j)))
  refine ⟨(Finset.univ.filter fun b => ∃ g ∈ compatible_subring_structure D p E N, κ g = b).image (Function.invFunOn κ (compatible_subring_structure D p E N)),
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_), fun g h => ?_, fun g h => ?_⟩
  · rw [show Fintype.card (sq_matrix D.n (ZMod (p ^ j * p ^ j))) = ((p ^ j * p ^ j) ^ D.n) ^ D.n by
      simp [Matrix, ZMod.card], ← pow_mul, ← sq, ← sq, ← pow_mul (p ^ j)]
    exact Nat.pow_le_pow_left l _
  · obtain ⟨b, m, rfl⟩ := Finset.mem_image.1 h
    exact Function.invFunOn_mem (Finset.mem_filter.1 m).2
  obtain ⟨h₀, e⟩ := Function.invFunOn_pos (f := κ) ⟨g, h, rfl⟩
  refine Exists.imp (fun γ a => ⟨a.1, _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, h, rfl⟩), a.2⟩)
    (?_ : ∃ γ ∈ D.tag_of N, g = int_vec_to_rat γ * Function.invFunOn κ (compatible_subring_structure D p E N) (κ g))
  generalize Function.invFunOn κ (compatible_subring_structure D p E N) (κ g) = g₀ at h₀ e
  obtain ⟨W, w, e⟩ := congruent_mod_integer_matrix_subring.1 (congruent_mod_N_iff_map_zmod.2 e)
  rw [hB g h, hB g₀ h₀, mul_smul, ← smul_add] at e
  have u := det_unit_of (fractional_ideal_det_implies h₀)
  obtain ⟨m, S, s, e1⟩ := equiv_power_char.1 h.2.2
  obtain ⟨m₀, S₀, s₀, e2⟩ := equiv_power_char.1 h₀.2.2
  obtain ⟨T, t, g_inverse_lipschitz⟩ := distance_bound_for_approximants_probabilistic_independence_bounds (A := g * g₀⁻¹ - 1) (q := p ^ m * p ^ m₀ * p ^ j) (by
      rw [rat_matrix_smul_cancel q0 e, mul_add, mul_nonsing_inv _ (det_unit_of (fractional_ideal_det_implies h)), add_sub_cancel_left, mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem (d g h) w) (mul_mem (sub_mem (nsmul_mem s (p ^ m₀)) (nsmul_mem s₀ (p ^ m))) ⟨_, hB g₀ h₀⟩)
    (by rw [← pow_add, ← pow_add]; exact c.pow_right _) (by
      rw [← smul_mul_assoc, smul_sub N, smul_comm N, smul_comm N, ← e1, ← e2, smul_comm (p ^ m₀), ← smul_sub, ← smul_sub,
        smul_smul, smul_mul_smul_comm, sub_sub_sub_cancel_right, sub_mul, mul_nonsing_inv _ u])
  obtain ⟨γ, a, b⟩ := lift_to_set_member (unit_mul_closed (fractional_ideal_det_implies h) (inv_unit_closed (fractional_ideal_det_implies h₀))) t (eq_add_of_sub_eq' g_inverse_lipschitz)
  exact ⟨γ, a, by rw [b, nonsing_inv_mul_cancel_right _ _ u]⟩

theorem ev_equals_valuation_of_delta {R : Type} [Ring R] {a b u u' s t : R} (h : a = b * u + s) (h' : u * u' = 1 + t) : b = a * u' - s * u' - b * t := by
  rw [h, add_mul, mul_assoc, h']; noncomm_ring

theorem co_exp_ad_eq_xi (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) : period_axiom := by
  intro D C σ y u p E N _ ⟨triangular_action_conditions, projective_three_points, _⟩ mk α h
  obtain ⟨u', wf, mk', fl⟩ := (transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) σ y y u mk).1
  obtain ⟨x, v, m, c⟩ := ((C.lin N _ _ _ _ triangular_action_conditions projective_three_points mk').choose_spec.2 _ (h.1.2 y (C.wf _ _ _ _ mk).1)).1
  obtain ⟨β, i, ⟨d, A, B, d0, hA, hB, span_of_algebra_map_image⟩, rfl, -⟩ := hk D D _ _ _ α y y x u' v (pc D D C C) (fractional_ideal_det_implies h) mk' m
  refine ⟨β, ?_, (fl N triangular_action_conditions _ _).2 ⟨v, m, c⟩⟩
  obtain ⟨v', -, inv_apply_2⟩ := C.inv _ _ _ _ m
  obtain ⟨e, B', -, e0, hB', -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_matrices β⁻¹ 0
  have M0 : 0 < d * (N * e) := by positivity
  have dvd_map : N ∣ d * (N * e) := (dvd_mul_right N e).mul_left d
  obtain ⟨S, s, matrix_right_inverse⟩ := congruent_mod_integer_matrix_subring.1 (span_of_algebra_map_image _ M0)
  obtain ⟨T, t, matrix_left_inverse⟩ := relation_group_action_transfer (wf.inv _ M0).1
  obtain ⟨T', t', unit_shift_lemma⟩ := relation_group_action_transfer (commutativity_of_invertible_product (inv_apply_2 _ M0))
  obtain ⟨W, w, pair_four_eq_neg_2⟩ := congruent_mod_integer_matrix_subring.1 (relation_M_transitive (relation_M_symmetric ((C.wf _ _ _ _ m).2.2.2.1 N _ M0 dvd_map)) (relation_M_transitive c (wf.galois_equivariant_pair_implies_approx_sequence N _ M0 dvd_map).2))
  rw [Nat.cast_smul_eq_nsmul] at hA hB hB'
  rw [map_mul, map_mul, show matrix_int_cast _ A = _ from hA, show matrix_int_cast _ B = _ from hB, mul_smul_comm, smul_mul_assoc, mul_smul,
    ← smul_add] at matrix_right_inverse
  replace matrix_right_inverse := rat_matrix_smul_cancel d0 matrix_right_inverse
  rw [map_mul] at matrix_left_inverse unit_shift_lemma
  have z := fun A : sq_matrix D.n ℤ => (matrix_int_cast D.n).mem_range_self A
  have bound_iterated : d • β ∈ matrix_Z_def _ := ⟨B, hB⟩
  have k_leq_R_bound : e • β⁻¹ ∈ matrix_Z_def _ := ⟨B', hB'⟩
  have integer_matrix_one := z (u (d * (N * e)))
  have total_scale := z (u' (d * (N * e)))
  have power_p_minus_one_in_closure := z (v (d * (N * e)))
  have four_vector_interleave := z (v' (d * (N * e)))
  generalize matrix_int_cast _ (u _) = U at matrix_left_inverse integer_matrix_one
  generalize matrix_int_cast _ (u' _) = U' at matrix_right_inverse matrix_left_inverse pair_four_eq_neg_2 total_scale
  generalize matrix_int_cast _ (v _) = V at matrix_right_inverse unit_shift_lemma pair_four_eq_neg_2 power_p_minus_one_in_closure
  generalize matrix_int_cast _ (v' _) = V' at unit_shift_lemma four_vector_interleave
  obtain ⟨R, r, f1⟩ : ∃ R ∈ matrix_Z_def D.n, β = V * α * U - N • R := ⟨_, nsmul_mem (add_mem (mul_mem s integer_matrix_one) (mul_mem bound_iterated t)) e,
    (ev_equals_valuation_of_delta matrix_right_inverse matrix_left_inverse).trans (by simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_sub, mul_comm d, mul_assoc N])⟩
  have twisted_action_on_triple := det_unit_of (fractional_ideal_det_implies h)
  obtain ⟨-, ⟨j, l, bounded_of_succ⟩, ev⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := membership_char_q_scaled.1 bounded_of_succ
  obtain ⟨m, Y, hY, ev⟩ := equiv_power_char.1 ev
  refine ⟨i.2.2, ⟨j, l, membership_char_q_scaled.2 ⟨q0, (det_unit_of i).ne_zero, ?_, ?_⟩⟩, equiv_power_char.2 ⟨m, _, add_mem (mul_mem (mul_mem power_p_minus_one_in_closure hY) integer_matrix_one)
    (nsmul_mem (sub_mem (add_mem (nsmul_mem t (d * e)) (mul_mem w integer_matrix_one)) r) (p ^ m)), ?_⟩⟩
  · rw [f1, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem power_p_minus_one_in_closure d1) integer_matrix_one) (nsmul_mem (nsmul_mem r _) _)
  · have f2 : (U' + N • (e • β⁻¹ * S)) * α⁻¹ = β⁻¹ * V + 0 := by
      rw [add_zero, ← mul_nonsing_inv_cancel_right _ (β⁻¹ * V) twisted_action_on_triple, mul_assoc β⁻¹, matrix_right_inverse, mul_add,
        nonsing_inv_mul_cancel_left _ _ (det_unit_of i), mul_smul_comm, mul_smul, smul_mul_assoc]
    have l_fixes_vector_c : β⁻¹ * (d * (N * e)) • T' = (d * N) • (e • β⁻¹ * T') := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    have bracket_mul_vec_commute_phi := ev_equals_valuation_of_delta f2 unit_shift_lemma
    rw [l_fixes_vector_c, zero_mul, sub_zero] at bracket_mul_vec_commute_phi
    generalize e • β⁻¹ = Z at bracket_mul_vec_commute_phi k_leq_R_bound
    rw [bracket_mul_vec_commute_phi, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem (add_mem total_scale (nsmul_mem (mul_mem k_leq_R_bound s) _)) d2) four_vector_interleave) (nsmul_mem (nsmul_mem (mul_mem k_leq_R_bound t') _) _)
  · rw [smul_add N, ← smul_mul_assoc, ← mul_smul_comm, ← ev, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, f1, mul_sub,
      sub_mul, mul_one, smul_sub N, smul_add N, smul_smul, mul_left_comm N, ← smul_mul_assoc, ← sub_eq_of_eq_add' pair_four_eq_neg_2,
      ← sub_eq_of_eq_add' matrix_left_inverse, sub_mul]
    congr 1
    abel

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
