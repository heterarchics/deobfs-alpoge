import Proofs.weight_positivity_split
import Proofs.reflection_map_properties
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

variable {w w' : integer_vector_equiv l}
variable (H Λ) in
def constant_function_predicate (w : integer_vector_equiv l) : Prop := ∃ ω ∈ transform_submonoid H Λ, ∀ v, w v = ω v
theorem constant_function_predicate.one_2 : constant_function_predicate H Λ (.refl _) := ⟨1, one_mem _, fun _ => rfl⟩
theorem constant_function_predicate.mul (h : constant_function_predicate H Λ w) (h' : constant_function_predicate H Λ w') : constant_function_predicate H Λ (w'.trans w) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem a c, fun v => by rw [AddEquiv.trans_apply, b, d]; rfl⟩
theorem constant_function_predicate.action_preserves_membership (h : constant_function_predicate H Λ w) : constant_function_predicate H Λ w.symm :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := submonoid_le_normalizer a
  ⟨ω, c, fun v => w.symm_apply_eq.2 (by rw [b]; exact (LinearMap.congr_fun d v).symm)⟩
variable (H Λ A) in
def def_root_group_frobenius : Set (sq_matrix n R) := {g | g ∈ G H Λ A ∧ ∃ w, spanning_communicator_condition H w g ∧ constant_function_predicate H Λ w}
theorem def_root_group_frobenius.mul (h : g ∈ def_root_group_frobenius H Λ A) (h' : g' ∈ def_root_group_frobenius H Λ A) : g * g' ∈ def_root_group_frobenius H Λ A :=
  let ⟨a, _, b, b'⟩ := h; let ⟨c, _, d, d'⟩ := h'; ⟨mul_mem a c, _, b.mul d, b'.mul d'⟩
theorem def_root_group_frobenius.tor (h : g ∈ T H A) : g ∈ def_root_group_frobenius H Λ A := ⟨torus_in_group_G h, _, torus_weight_shifted_refl h, .one_2⟩
theorem def_root_group_frobenius.action_preserves_membership (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ def_root_group_frobenius H Λ A) : ∃ g' ∈ def_root_group_frobenius H Λ A, g * g' = 1 :=
  let ⟨a, _, b, b'⟩ := h; let ⟨g', c, d⟩ := G_has_inverses γ a; ⟨g', ⟨c, _, b.action_preserves_membership d, b'.action_preserves_membership⟩, d⟩
theorem def_root_group_frobenius.N [Nontrivial R] (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ def_root_group_frobenius H Λ A) : g ∈ N H Λ A :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.vec_single_of_vanishing hj e⟩⟩
theorem unit_factor_two (γ : hypothesis_structure_nonzero_weights H R) (hm : IsUnit (m : R)) : ∃ p : R, 2 * p = m ∧ IsUnit p :=
  ⟨Ring.inverse 2 * m, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul hm⟩
theorem graded_hopf_algebra_structure.weight_zero_cross_relation (γ : graded_hopf_algebra_structure H R) (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ p : R, IsUnit p ∧ ∀ a ∈ A, ∀ b ∈ A,
    p * b * a = -1 → ∃ s ∈ def_root_group_frobenius H Λ A, x H i a = x H j (-b) * s * x H j (-b) := by
  have hj := wt_sum_zero_ne_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ.matrix_block_embedding j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := unit_factor_two γ.tohypothesis_structure_nonzero_weights hm
  refine ⟨p, up, fun a ha b hb f => ⟨_, ⟨mul_mem (mul_mem (root_elem_in_group_G hj (wt_sum_zero_mem_of_mem e h) hb) (root_elem_in_group_G hi h ha)) (root_elem_in_group_G hj (wt_sum_zero_mem_of_mem e h) hb), _,
    quadratic_form_identity_root_group_frobenius γ.tohypothesis_structure_nonzero_weights c hp f, _, generator_membership c (wt_sum_zero_mem_of_mem e h), fun _ => rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, x_mul_neg_x_eq_one γ.tohypothesis_structure_nonzero_weights hj, mul_one, ← mul_assoc, mul_eq_one_comm.1 (x_mul_neg_x_eq_one γ.tohypothesis_structure_nonzero_weights hj b), one_mul]
theorem spanning_communicator_condition.pass [Nontrivial R] (γ : hypothesis_structure_nonzero_weights H R) (hg : g ∈ G H Λ A) (h : spanning_communicator_condition H w g) (hi : H.wt i ≠ 0) (k : H.wt i ∈ Λ) :
    ∃ i' c, H.wt i' = w.symm (H.wt i) ∧ H.wt i' ≠ 0 ∧ H.wt i' ∈ Λ ∧ ∀ a, x H i a * g = g * x H i' (c * a) := by
  obtain ⟨g', g1, e⟩ := G_has_inverses γ hg
  obtain ⟨i', e1, e2⟩ := (h.action_preserves_membership e).ex γ g1 i
  refine ⟨i', g' i' i, e1, e1 ▸ (map_ne_zero_iff _ w.symm.injective).2 hi, by simpa using add_mem e2 k, fun a => ?_⟩
  rw [← one_mul (x H i a), ← e, mul_assoc g, (h.action_preserves_membership e).conj (group_elements_satisfy_homogeneous_degree_bound γ g1) hi e1, mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]
theorem good_pair_conjugation_idempotent (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ p_adic_field_data H Λ ⊤ ν) (v) : good_pair_structure_good_pair_approximation H R v * g * good_pair_structure_good_pair_approximation H R v = good_pair_structure_good_pair_approximation H R v := Matrix.ext fun a b => by
  rw [good_pair_structure_good_pair_approximation, mul_diagonal, diagonal_mul, diagonal_apply]
  by_cases f : H.wt a = H.wt b
  · rw [sub_eq_zero.1 (show g a b - (1 : sq_matrix n R) a b = 0 from ((graded_piece_characterization γ).1 h).2 a b fun z => filtration_element_nonzero_algebraic_group_decomposition z (sub_eq_zero.2 f)), one_apply, ← f]
    split_ifs <;> simp
  · rw [if_neg fun z : a = b => f (by rw [z])]
    split_ifs with p q
    exacts [(f (p.trans q.symm)).elim, mul_zero _, by simp, by simp]
theorem good_pair_structure_is_idempotent (v) : good_pair_structure_good_pair_approximation H R v * good_pair_structure_good_pair_approximation H R v = good_pair_structure_good_pair_approximation H R v := by
  rw [good_pair_structure_good_pair_approximation, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem relation_B_unique {P Q u u' : sq_matrix n R} (h1 : g * Q = P * g * Q) (h2 : P * g' = g' * Q) (h3 : P * u * P = P) (h4 : Q * u' * Q = Q)
    (e : u * g = g' * u') : g * Q = g' * Q :=
  calc g * Q = P * u * P * g * Q := by rw [h3, ← h1]
    _ = P * u * (P * g * Q) := by simp only [mul_assoc]
    _ = P * (u * g) * Q := by rw [← h1]; simp only [mul_assoc]
    _ = g' * (Q * u' * Q) := by rw [e, ← mul_assoc, h2]; simp only [mul_assoc]
    _ = g' * Q := by rw [h4]
theorem graded_hopf_algebra_structure.span_implies (γ : graded_hopf_algebra_structure H R) (h : parabolic_automorphism_structure H.L g) (e : g * good_pair_structure_good_pair_approximation H R 0 = good_pair_structure_good_pair_approximation H R 0) : g ∈ approx_condition_A H R {0} := fun a b f => by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (show H.wt a - H.wt b ≠ 0 from f)
  obtain ⟨z, hz⟩ := γ.tohypothesis_structure_nonzero_weights.ad_surjective (ad_commutes_with_diag (Pi.single k 1))
  have z0 : good_pair_structure_good_pair_approximation H R 0 *ᵥ z = z := funext fun s => by
    rw [good_pair_structure_good_pair_approximation, mulVec_diagonal]
    split_ifs with p
    exacts [one_mul _, by rw [γ.tohypothesis_structure_nonzero_weights.support_function_set (S := {0}) (y := z) (hz ▸ diag_in_weight_zero_space _) p, mul_zero]]
  have integer_matrix_one : g *ᵥ z = z := by rw [← z0, mulVec_mulVec, e]
  have := h z
  rw [integer_matrix_one, ← hz] at this
  have := matrix_eq_entrywise this a b
  rw [digit_weighted_with_piecewise_gamma, mul_diagonal, diagonal_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  exact (γ.sep a b k hk).mul_right_eq_zero.1 (by push_cast; linear_combination -this)
theorem spanning_communicator_condition.eval_shift_hom (h : spanning_communicator_condition H w g) (v) : g * good_pair_structure_good_pair_approximation H R v = good_pair_structure_good_pair_approximation H R (w v) * g * good_pair_structure_good_pair_approximation H R v := by rw [h.linear_map_lift, mul_assoc, good_pair_structure_is_idempotent]
theorem graded_hopf_algebra_structure.joint_condition_transfer (γ : graded_hopf_algebra_structure H R) (hm : parabolic_automorphism_structure H.L g) (h0 : g * good_pair_structure_good_pair_approximation H R 0 = good_pair_structure_good_pair_approximation H R 0 * g * good_pair_structure_good_pair_approximation H R 0) (hg : g' ∈ G H Λ A) (h : spanning_communicator_condition H w g')
    {u u'} (hu : u ∈ p_adic_field_data H Λ ⊤ μ) (hu' : u' ∈ p_adic_field_data H Λ ⊤ ν) (e : u * g = g' * u') : g = g' := by
  obtain ⟨s, s1, s2⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights hg
  have h1 := relation_B_unique h0 (by simpa only [map_zero] using h.linear_map_lift 0) (good_pair_conjugation_idempotent γ.tohypothesis_structure_nonzero_weights hu 0) (good_pair_conjugation_idempotent γ.tohypothesis_structure_nonzero_weights hu' 0) e
  have h2 := h.mul (zero_weight_shifted_refl (γ.span_implies ((group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights s1).mul hm) (by rw [mul_assoc, h1, ← mul_assoc, mul_eq_one_comm.1 s2, one_mul])))
  rw [← mul_assoc, s2, one_mul] at h2
  ext a b
  simpa [good_pair_structure_good_pair_approximation] using matrix_eq_entrywise (relation_B_unique (h2.eval_shift_hom (H.wt b)) (h.linear_map_lift _) (good_pair_conjugation_idempotent γ.tohypothesis_structure_nonzero_weights hu _) (good_pair_conjugation_idempotent γ.tohypothesis_structure_nonzero_weights hu' _) e) a b
theorem commutation_with_embedding : almost_complex_lattice_automorphic.transpose_relation H.L R * good_pair_structure_good_pair_approximation H R 0 = good_pair_structure_good_pair_approximation H R 0 * almost_complex_lattice_automorphic.transpose_relation H.L R := Matrix.ext fun a b => by
  rw [good_pair_structure_good_pair_approximation, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a + H.wt b = 0
  · simp [eq_neg_of_add_eq_zero_right f]
  · have : (H.L.c a * H.L.c b).trace = 0 := Finset.sum_eq_zero fun s _ => (Matrix.mul_apply (M := H.L.c a) (N := H.L.c b)).trans <|
      Finset.sum_eq_zero fun t _ => by_contra fun z => f (by
      have h1 := H.to_onnf_abbrev _ _ _ (left_ne_zero_of_mul z)
      rw [H.to_onnf_abbrev _ _ _ (right_ne_zero_of_mul z), ← add_assoc] at h1
      simpa using h1)
    simp [almost_complex_lattice_automorphic.transpose_relation, this]
theorem ad_of_single_is_diagonal (hi : H.wt i = 0) : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
  rw [ad_single_basis_image]; ext a b
  by_cases f : a = b
  · simp [f]
  · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (wt_zero_entry_forces_equal_nonzero hi z).1]
theorem left_inverse_implies_quadratic [IsDomain R] (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ N H Λ A) (e : g * g' = 1) : g' * good_pair_structure_good_pair_approximation H R 0 = good_pair_structure_good_pair_approximation H R 0 * g' * good_pair_structure_good_pair_approximation H R 0 := by
  have hm := group_elements_satisfy_homogeneous_degree_bound γ h.1
  have h0 : ∀ a j, H.wt a = 0 → H.wt j ≠ 0 → g a j = 0 := fun a j f hj => by_contra fun z => by
    obtain ⟨i, hi⟩ := h.2 j hj
    obtain rfl : a = i := by_contra fun y => z (hi a y)
    have c1 := hm.ad_linear_expansion e (Pi.single j 1)
    have c2 : ∀ M, g' * (g * M) = M := fun M => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
    have abs_le_one_cases : (g * ad H.L R (Pi.single j 1) * g') ^ 3 = g * ad H.L R (Pi.single j 1) ^ 3 * g' := by simp only [pow_succ, pow_zero, one_mul, mul_assoc, c2]
    rw [← c1, γ.uniform_ball j hj, mul_zero, zero_mul, vec_single_of_vanishing hi, ad_smul_linear_bilinear_symplectic_bounds, ad_of_single_is_diagonal f, smul_pow, diagonal_pow] at abs_le_one_cases
    have main_result_step_three := γ.inj (y := Pi.single a 1) (by
      rw [ad_of_single_is_diagonal f, ← diagonal_zero]; congr 1; funext s
      simpa [z] using matrix_eq_entrywise abs_le_one_cases s s)
    simpa using congrFun main_result_step_three a
  have h1 : gᵀ * good_pair_structure_good_pair_approximation H R 0 = good_pair_structure_good_pair_approximation H R 0 * gᵀ * good_pair_structure_good_pair_approximation H R 0 := Matrix.ext fun a b => by
    rw [good_pair_structure_good_pair_approximation, mul_diagonal, mul_diagonal, diagonal_mul, transpose_apply]
    by_cases p : H.wt a = 0 <;> by_cases q : H.wt b = 0 <;> simp [p, q, h0]
  have h2 : almost_complex_lattice_automorphic.transpose_relation H.L R * g' = gᵀ * almost_complex_lattice_automorphic.transpose_relation H.L R := by
    conv_lhs => rw [← hm.transpose_relation e]
    rw [mul_assoc, e, mul_one]
  refine ((isUnit_iff_isUnit_det _).2 γ.transpose_relation).mul_left_cancel ?_
  rw [← mul_assoc, h2, mul_assoc, commutation_with_embedding, ← mul_assoc, h1, ← mul_assoc, ← mul_assoc, commutation_with_embedding, mul_assoc _ _ g', h2]
  simp only [mul_assoc, commutation_with_embedding]

theorem graded_hopf_algebra_structure.existence_of_decomposition_with_ideal [Nontrivial R] (γ : graded_hopf_algebra_structure H R) (hμ : PerfectoidData H Λ μ) (hν : PerfectoidData H Λ ν) {J : Set (sq_matrix n R)} (h1 : 1 ∈ J)
    (left_kernel_of_one_minus_eps : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν ∨ ¬IsUnit a → ∀ y ∈ J, x H i a * y ∈ J) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ s ∈ def_root_group_frobenius H Λ ⊤, ∃ y ∈ J, g = u * s * y := by
  have := diophantine_union γ.tohypothesis_structure_nonzero_weights γ.constant_direction_field (Z := {z | ∃ s ∈ def_root_group_frobenius H Λ ⊤, ∃ y ∈ J, z = s * y}) ?_ hμ ⟨1, def_root_group_frobenius.tor (one_mem _), 1, h1, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, def_root_group_frobenius.mul (def_root_group_frobenius.tor (diagonal_in_full_torus t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi matrix_right_inverse e a _ ⟨s, ⟨s1, w, s2⟩, u, hu, rfl⟩
  obtain ⟨i', c, e1, p1, p2, two_pow_le_ack_three⟩ := s2.1.pass γ.tohypothesis_structure_nonzero_weights s1 hi matrix_right_inverse
  obtain ⟨j', d, e2, q_bracket_bound, pm_identity, ev_negation_identity⟩ := s2.1.pass γ.tohypothesis_structure_nonzero_weights s1 (wt_sum_zero_ne_zero e hi) (wt_sum_zero_mem_of_mem e matrix_right_inverse)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν ∨ ¬IsUnit (c * a)
  · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, left_kernel_of_one_minus_eps _ _ p1 p2 f u hu, rfl⟩, by rw [x_at_zero_is_one, one_mul, ← mul_assoc, two_pow_le_ack_three, mul_assoc]⟩
  obtain ⟨f1, f2⟩ := not_or.1 f
  obtain ⟨p, up, r⟩ := γ.weight_zero_cross_relation (A := ⊤) hi matrix_right_inverse e
  obtain ⟨b, hb⟩ := (up.mul (isUnit_of_mul_isUnit_right (not_not.1 f2))).exists_right_inv
  obtain ⟨s', r1, r2⟩ := r a trivial (-b) trivial (by linear_combination -hb)
  refine ⟨- -b, _, ⟨_, def_root_group_frobenius.mul r1 ⟨s1, w, s2⟩, _, left_kernel_of_one_minus_eps j' (d * - -b) q_bracket_bound pm_identity (Or.inl (by have := hν i' p1 p2; rw [weight_dot_product_negation e']; omega))
    u hu, rfl⟩, ?_⟩
  rw [r2, mul_assoc, ← mul_assoc (x H j _) s, ev_negation_identity]
  simp only [mul_assoc]
section
variable {k : Type} [Field k] (γ : graded_hopf_algebra_structure H k) {g : sq_matrix n k}
include γ
theorem graded_hopf_algebra_structure.double_unipotent_decomposition (hμ : PerfectoidData H Λ μ) (hν : PerfectoidData H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ s ∈ def_root_group_frobenius H Λ ⊤, ∃ u' ∈ p_adic_field_data H Λ ⊤ ν, g = u * s * u' :=
  γ.existence_of_decomposition_with_ideal hμ hν (J := {y | y ∈ p_adic_field_data H Λ (⊤ : Subring k) ν}) (one_mem (p_adic_field_data H Λ ⊤ ν)) (fun i a _ b c y hy => c.elim
    (fun c => mul_mem (x_mem_G_prime (A := ⊤) b c trivial) hy) fun c => by
    rwa [not_not.1 (mt isUnit_iff_ne_zero.2 c), x_at_zero_is_one, one_mul]) hg
theorem graded_hopf_algebra_structure.normal_subgroup_in_torus (h : g ∈ N H Λ ⊤) : g ∈ def_root_group_frobenius H Λ ⊤ := by
  obtain ⟨g', a, e⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights h.1
  obtain ⟨u, b, s, ⟨c, w, d, d'⟩, u', f, rfl⟩ := γ.double_unipotent_decomposition (all_ones_satisfies_weight_condition γ.constant_direction_field) (all_ones_satisfies_weight_condition γ.constant_direction_field) a
  obtain ⟨v, v1, v2⟩ := U_has_inverses γ.tohypothesis_structure_nonzero_weights b
  rw [γ.joint_condition_transfer (group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights a) (left_inverse_implies_quadratic γ.tohypothesis_structure_nonzero_weights h e) c d v1 f (by rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul])] at e
  exact ⟨h.1, _, d.action_preserves_membership (mul_eq_one_comm.1 e), d'.action_preserves_membership⟩
end
theorem graded_hopf_algebra_structure.ratio_in_torus (γ : graded_hopf_algebra_structure H R) (h2 : IsUnit (2 : A)) (a : g ∈ G H Λ A) (b : g' ∈ G H Λ A) (h : spanning_communicator_condition H w g) (h' : spanning_communicator_condition H w g') :
    ∃ t ∈ T H A, g = g' * t := by
  obtain ⟨r, r1, r2⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights b
  obtain ⟨s, -, s2⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights (mul_mem r1 a)
  exact ⟨r * g, γ.tor (group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights (mul_mem r1 a)) s2 (h.coprimality_of_Z_up (h'.action_preserves_membership r2)) fun i => G_entries_in_A h2 (mul_mem r1 a) i i,
    by rw [← mul_assoc, r2, one_mul]⟩
theorem graded_hopf_algebra_structure.finite_transversal [Nontrivial R] (γ : graded_hopf_algebra_structure H R) (h2 : IsUnit (2 : A)) : ∃ r : (Fin n → Fin n) → sq_matrix n R, (∀ f, r f ∈ def_root_group_frobenius H Λ A) ∧
    ∀ g ∈ def_root_group_frobenius H Λ A, ∃ f, ∃ t ∈ T H A, g = r f * t := by
  let Q : (Fin n → Fin n) → sq_matrix n R → Prop := fun f g => g ∈ G H Λ A ∧ ∃ w, (spanning_communicator_condition H w g ∧ constant_function_predicate H Λ w) ∧ ∀ j, H.wt (f j) = w (H.wt j)
  have : ∀ f, ∃ r ∈ def_root_group_frobenius H Λ A, (∃ g, Q f g) → Q f r := fun f => by
    by_cases h : ∃ g, Q f g
    · obtain ⟨g, a, w, b, c⟩ := h
      exact ⟨g, ⟨a, w, b⟩, fun _ => ⟨a, w, b, c⟩⟩
    · exact ⟨1, def_root_group_frobenius.tor (one_mem _), fun z => (h z).elim⟩
  choose r r1 r2 using this
  refine ⟨r, r1, fun g ⟨a, w, b⟩ => ?_⟩
  choose f hf using b.1.ex γ.tohypothesis_structure_nonzero_weights a
  obtain ⟨q_bracket_bound, w_is_grade_zero, pm_identity, ev_negation_identity⟩ := r2 f ⟨g, a, w, b, fun j => (hf j).1⟩
  exact ⟨f, γ.ratio_in_torus h2 a q_bracket_bound (fun s t z => b.1 s t (by rwa [← (hf t).1, ev_negation_identity])) pm_identity.1⟩

theorem weyl_group_bounded_transversal_main : Weyl_group_bounded_transversal := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := graded_hopp_exists_for_large_factorial σ
  refine ⟨c + n ^ n + 1, by omega, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.double_unipotent_decomposition (all_ones_satisfies_weight_condition σ) (all_ones_satisfies_weight_condition σ) hg
    exact ⟨u, a, s, def_root_group_frobenius.N γ.tohypothesis_structure_nonzero_weights b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.normal_subgroup_in_torus a
    obtain ⟨bound_iterated, _, k_leq_R_bound, -⟩ := γ.normal_subgroup_in_torus b
    exact γ.joint_condition_transfer (group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights a1) (by simpa only [map_zero] using a2.eval_shift_hom 0) bound_iterated k_leq_R_bound p q e
  · obtain ⟨r, r1, r2⟩ := γ.finite_transversal (Λ := Λ) (hc _ (by omega) _ ok.lift_mul_invariance).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact def_root_group_frobenius.N γ.tohypothesis_structure_nonzero_weights (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.normal_subgroup_in_torus hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
