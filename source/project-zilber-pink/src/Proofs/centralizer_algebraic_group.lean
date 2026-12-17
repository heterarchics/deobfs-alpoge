import Proofs.unipotent_weight_pairing
import Proofs.p_adic_valuation_approximation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open diophantine_valuation_approximation (def_null_condition parameter_conditions)
variable {ν μ : Fin l → ℤ} {Λ : lie_algebra_basis_structure l} {g g' : sq_matrix n R} {A : Subring R} {ϖ : Rˣ}

theorem H_inv_mul_self (ν) (ϖ : Rˣ) : H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * H.nat_poly_bound_growth_bound_predicates ν ϖ = 1 := mul_eq_one_comm.1 (differential_order.mul_inverse_eq_one ν ϖ)
theorem centralizer_char_algebraic_group_decomposition : def_null_condition H Λ A ϖ ν g ↔ g ∈ G H Λ A ∧ ∃ y ∈ G H Λ A, g * H.nat_poly_bound_growth_bound_predicates ν ϖ = H.nat_poly_bound_growth_bound_predicates ν ϖ * y := and_congr_right fun _ =>
  ⟨fun h => ⟨_, h, by rw [← mul_assoc, ← mul_assoc, differential_order.mul_inverse_eq_one, one_mul]⟩, fun ⟨y, a, b⟩ => by rwa [mul_assoc, b, ← mul_assoc, H_inv_mul_self, one_mul]⟩
variable (H Λ A ϖ ν) in
def centralizer_submonoid : Submonoid (sq_matrix n R) where
  carrier := {g | def_null_condition H Λ A ϖ ν g}
  one_mem' := centralizer_char_algebraic_group_decomposition.2 ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := fun a b => let ⟨a1, _, a2, a3⟩ := centralizer_char_algebraic_group_decomposition.1 a; let ⟨bound_iterated, _, k_leq_R_bound, card_le_two_pow_T⟩ := centralizer_char_algebraic_group_decomposition.1 b
    centralizer_char_algebraic_group_decomposition.2 ⟨mul_mem a1 bound_iterated, _, mul_mem a2 k_leq_R_bound, by rw [mul_assoc, card_le_two_pow_T, ← mul_assoc, a3, mul_assoc]⟩
theorem root_vector_in_submonoid {i} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) (hb : (ϖ ^ (-(H.wt i ⬝ᵥ ν)) : Rˣ) * a ∈ A) :
    x H i a ∈ centralizer_submonoid H ν Λ A ϖ := ⟨root_elem_in_group_G hi h ha, by rw [group_element_root_vector_commutation, mul_assoc, H_inv_mul_self, mul_one, dotProduct_neg]; exact root_elem_in_group_G hi h hb⟩
theorem G_le_submonoid : G H (weight_ker_subgroup Λ ν) A ≤ centralizer_submonoid H ν Λ A ϖ := fun _ h =>
  centralizer_char_algebraic_group_decomposition.2 ⟨G_monotone_in_Lambda inf_le_left h, _, G_monotone_in_Lambda inf_le_left h, differential_order.commute_orthogonal h (fun _ a => a.2) ϖ⟩
theorem weight_dot_product_bound_algebraic_group_decomposition (h : ϖ.1 ∈ A) {ρ} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ -ν) : p_adic_field_data H Λ A ρ ≤ centralizer_submonoid H ν Λ A ϖ :=
  upper_monotone_in_level fun i a b _ c => root_vector_in_submonoid a b.1 c (mul_mem (differential_order.uniformizer_power_in_A h (dotProduct_neg (H.wt i) ν ▸ r i b.2)) c)
theorem hypothesis_structure_nonzero_weights.invertibility_in_group (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ centralizer_submonoid H ν Λ A ϖ) : ∃ g' ∈ centralizer_submonoid H ν Λ A ϖ, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨a1, y, a2, a3⟩ := centralizer_char_algebraic_group_decomposition.1 h
  obtain ⟨g', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := γ.G_has_inverses a1
  obtain ⟨y', c1, c2, -⟩ := γ.G_has_inverses a2
  exact ⟨g', centralizer_char_algebraic_group_decomposition.2 ⟨bound_iterated, y', c1, by rw [← mul_one (g' * _), ← c2, mul_assoc, ← mul_assoc _ y, ← a3, mul_assoc, ← mul_assoc, card_le_two_pow_T, one_mul]⟩, k_leq_R_bound, card_le_two_pow_T⟩
theorem unit_separated_ring.mul_comm_le_mul_pow_add [IsLocalRing A] (γ : unit_separated_ring H A) (δ : graded_hopf_algebra_structure H A) (h : ϖ.1 ∈ A) (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A)
    (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : parameter_conditions H Λ A ϖ μ g) :
    ∃ μ', compatible_data H Λ μ μ' ∧ ∃ k ∈ centralizer_submonoid H ν Λ A ϖ, ∃ k' ∈ G H Λ A, g = k * H.nat_poly_bound_growth_bound_predicates μ' ϖ * k' := by
  obtain ⟨_, kappa_injective, k', matrix_left_inverse, rfl⟩ := hg
  obtain ⟨k, matrix_right_inverse, rfl⟩ := differential_order.G_over_A_lifts_to_top γ.two kappa_injective
  obtain ⟨ρ, r1, r2, -⟩ := γ.constant_direction_field.refine (-ν)
  obtain ⟨η, e1, e2, -⟩ := γ.constant_direction_field.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, cancellation_mod_three⟩, y, one_le_y_x, v, v1, y2, rfl⟩ := γ.local_ring_group_factorization δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) matrix_right_inverse
  obtain ⟨μ', hμ⟩ := differential_order.dual_rep w μ
  obtain ⟨-, z, integer_matrix_one, total_scale⟩ := centralizer_char_algebraic_group_decomposition.1 (mul_mem (Submonoid.mem_comap.1 (γ.equiv_extension_pointwise_iff δ (IsLocalRing.residue A) (M := (centralizer_submonoid H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (map_x_component A.subtype γ.two i c ▸ root_vector_in_submonoid a b c.2 (by
      have := mul_mem (differential_order.uniformizer_power_in_A h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => G_le_submonoid (differential_order.G_map_ring_hom γ.two (torus_in_group_G a))) one_le_y_x y2)) (weight_dot_product_bound_algebraic_group_decomposition h e2 (differential_order.mapMatrix_preserves_root_group_frobenius_2 γ.two v1)))
  refine ⟨μ', ⟨_, cancellation_mod_three, hμ⟩, _, weight_dot_product_bound_algebraic_group_decomposition h r2 (differential_order.mapMatrix_preserves_root_group_frobenius_2 γ.two u1), _, mul_mem (mul_mem (differential_order.G_map_ring_hom γ.two s1) integer_matrix_one) matrix_left_inverse, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), total_scale, ← mul_assoc, mul_assoc _ _ (H.nat_poly_bound_growth_bound_predicates μ ϖ),
    (map_preserves_algebraic_group_decomposition_5 A.subtype s2).nat_poly_bound_growth_bound_predicates hμ]
  simp only [mul_assoc]

theorem base_change_data.le {c c' : ℕ} (h : base_change_data c' A) (e : c ≤ c') : base_change_data c A := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial e
  exact ⟨b * d, mul_mem h1 (natCast_mem A d), by rw [← h2, hd]; push_cast; ring⟩
theorem trivial_implication_1 (eval_shift_hom : all_subsets_satisfy_property) : diophantine_valuation_approximation.factorization_via_weight_shift := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.parameterized_level_map
  obtain ⟨c', -, h2⟩ := eval_shift_hom n l H σ
  refine ⟨c + c', by omega, fun Λ F _ O ϖ dvd_map ok μ ν b m w_of_EE_identity w_of_WEx_identity => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.lift_mul_invariance
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, parameter_conditions H Λ O.toSubring ϖ ν (H.nat_poly_bound_growth_bound_predicates ν' ϖ) → compatible_data H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, parameter_conditions H Λ O.toSubring ϖ ν g → ∃ η, compatible_data H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        parameter_conditions H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, matrix_right_inverse, k', matrix_left_inverse, rfl⟩
      obtain ⟨η, a, d⟩ := σ.affine_set Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.subring_equiv_conjugation a
      obtain ⟨s', cancellation_mod_three, existence_bound_nat_param, -⟩ := γ'.G_has_inverses s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, differential_order.nonneg_nonzero_dot_one_positive q z⟩, _, mul_mem matrix_right_inverse s1, _,
        mul_mem cancellation_mod_three matrix_left_inverse, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, existence_bound_nat_param, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.nat_poly_bound_growth_bound_predicates ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ dvd_map (ok.le le_add_self) _ (torus_in_group_G (differential_order.mem_T ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := dvd_map
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.mul_comm_le_mul_pow_add (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, a_le_t_minus_invR_times_J_with_Q⟩ := nb (-ν) _ w_of_WEx_identity
  have kappa_injective : H.nat_poly_bound_growth_bound_predicates ν ϖ * k * H.nat_poly_bound_growth_bound_predicates (-ν) ϖ ∈ centralizer_submonoid H ν Λ O.toSubring ϖ :=
    centralizer_char_algebraic_group_decomposition.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, H_inv_mul_self, mul_one]⟩
  obtain ⟨r, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := γ'.invertibility_in_group kappa_injective
  have ackermann_bound_by_A : r * b * H.nat_poly_bound_growth_bound_predicates ν ϖ = H.nat_poly_bound_growth_bound_predicates (ν + μ') ϖ * y := by
    rw [← add_apply_2, ← one_mul (_ * y), ← minimum_exponential_sum_implies_zero_derivative, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ), ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ),
      H_inv_mul_self, one_mul, mul_assoc _ k, ← mul_assoc k, ← a_le_t_minus_invR_times_J_with_Q, ← mul_assoc (H.nat_poly_bound_growth_bound_predicates ν ϖ), ← mul_assoc (H.nat_poly_bound_growth_bound_predicates ν ϖ), differential_order.mul_inverse_eq_one, one_mul]
  obtain ⟨μ'', bound_iterated, t, k_leq_R_bound, z, card_le_two_pow_T, block_matrix_assembly⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, matrix_right_inverse, k', matrix_left_inverse, rfl⟩ := w_of_EE_identity
    exact ⟨_, mul_mem r1.1 matrix_right_inverse, k', matrix_left_inverse, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ centralizer_submonoid H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.nat_poly_bound_growth_bound_predicates η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.nat_poly_bound_growth_bound_predicates ν ϖ = H.nat_poly_bound_growth_bound_predicates (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.invertibility_in_group p
    obtain ⟨-, y', one_le_y_x, y2⟩ := centralizer_char_algebraic_group_decomposition.1 t1
    refine ⟨_, mul_mem one_le_y_x a3, ?_⟩
    rw [sub_eq_neg_add, ← add_apply_2, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← ackermann_bound_by_A, e]
    simp only [← mul_assoc t', ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-η) ϖ), t2, H_inv_mul_self, one_mul]
  obtain ⟨y', one_le_y_x, y2⟩ := q k_leq_R_bound block_matrix_assembly
  obtain ⟨y'', h_zero_set_cover, def_delta_weighted_term, -⟩ := γ'.G_has_inverses one_le_y_x
  obtain ⟨s, s1, s2⟩ := γ.subring_equiv_conjugation (σ.std_inner_product_bound_transfer (Λ := Λ) (ν := ν + μ') (σ.std_inner_product_transfer (p := (· ≤ 1)) a1.symm m1) (σ.std_inner_product_transfer (p := (· ≤ 1)) bound_iterated.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, card_le_two_pow_T, y'', h_zero_set_cover, by rw [y2, mul_assoc, def_delta_weighted_term, mul_one]⟩))
  obtain ⟨s', cancellation_mod_three, existence_bound_nat_param, -⟩ := γ'.G_has_inverses (G_monotone_in_Lambda inf_le_left s1)
  have le_two_pow_T : r * b = t * s * H.nat_poly_bound_growth_bound_predicates μ' ϖ * (s' * z) := by rw [block_matrix_assembly, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, existence_bound_nat_param, one_mul]
  have poly_struct_invariance := mul_mem k_leq_R_bound (G_le_submonoid s1)
  exact ⟨μ', _, _, _, γ.subring_equiv_conjugation a1, kappa_injective, poly_struct_invariance, centralizer_char_algebraic_group_decomposition.2 ⟨mul_mem cancellation_mod_three card_le_two_pow_T, by simpa only [add_sub_cancel_right] using q poly_struct_invariance le_two_pow_T⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← le_two_pow_T, ← mul_assoc, r2, one_mul]⟩

open Polynomial in
theorem trivial_implication_2_algebraic_group_decomposition (dim4_case6_evaluation_extension_holds : bounded_root_element_factorization) : diophantine_valuation_approximation.local_matrix_polynomial_property := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.parameterized_level_map
  obtain ⟨c', -, h2⟩ := dim4_case6_evaluation_extension_holds n l H σ
  refine ⟨c + 2 * c', by omega, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have witt_index_inl : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : sq_matrix n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ centralizer_submonoid H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, G_le_submonoid (torus_in_group_G ?_)⟩
    exact (t_upper_bound fun ν u a b => Submonoid.mem_comap.2 (phi_map_matrix_commutes C ν u ▸ unit_action_in_T ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, map_x_component _ t2, k_leq_R_bound]; simp [mul_assoc], by rw [map_mul, map_x_component _ t2, card_le_two_pow_T]; simp [x_at_zero_is_one],
      mul_mem (root_vector_in_submonoid p1 p2 (mul_mem (cm _ two_pow_le_ack_three) witt_index_inl) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ pow_four_le_two_pow) witt_index_inl)) block_matrix_assembly⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : sq_matrix n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, ad_single_basis_image, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := bound_iterated a j
    rw [List.length_cons]; omega

end almost_complex_lattice_automorphic.algebraic_group_decomposition
