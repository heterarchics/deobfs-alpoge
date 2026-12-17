import Proofs.polynomial_interpolation_transfer
import Proofs.schwarz_monotonicity_lemma
import Proofs.zariski_closure_saturation
import Proofs.intertwining_eigenspace

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A_succ2_E1
open Matrix almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.schwarz_vanishing_approximation almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation almost_complex_lattice_automorphic.galois_descent_framework.K mu_prime_at_base
open frobenius_lift_framework (OpSubgroupStructure integrated map_int_to_rat)
open W (integrality_conditions_main nonvanishing_up_to_scalar)
open lie_adjugation_intertwining (support_function_maximizer_membership auxiliary_large_condition bound_predicate)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition action_composition_group_action_height_bounds_2 gl_rep_one)
open galois_descent_framework (fiber_set_bounded_dependence_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem bounded_discreteness (D : data_bundle_almost_complex_lattice_automorphic) : ∃ Z : ℕ, ∀ γ ∈ D.tag_of 3, Z * matrix_determinant_diophantine_approximation.evaluation_norm_bound D D.y₀ (multiplicative_action_instance γ D.y₀ - D.y₀) < 1 → γ = 1 := by
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, C0, h⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.galois_coefficient_uniform_bound (D := D) L.lie_algebra_property_instance
  obtain ⟨T, hT⟩ := exists_nat_ge (C * ((1 + ‖D.y₀‖) * (1 + (1 + ‖D.y₀‖))))
  have fin : {A : sq_matrix D.n ℤ | ∀ i, A i ∈ {a : Fin D.n → ℤ | ∀ j, a j ∈ Set.Icc (-T : ℤ) T}}.Finite :=
    .pi' fun _ => .pi' fun _ => Set.finite_Icc _ _
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).union ((fin.image fun A => A.map (Int.cast : ℤ → ℝ) *ᵥ D.y₀ - D.y₀).diff
    (t := {0})).isCompact).exists_forall_le' (f := matrix_determinant_diophantine_approximation.evaluation_norm_bound D D.y₀) (a := 0)
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn fun v m =>
      (L.posDef_simultaneous_diagonalization_lie D.mem).dotProduct_mulVec_pos (m.elim (fun a z => by simp [z] at a) (·.2))
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := exists_nat_ge c⁻¹
  refine ⟨Z, fun γ g l => by_contra fun n => l.not_ge (le_trans ?_ (mul_le_mul one_point_weighted_sum_probabilistic_independence_bounds (?_ : c ≤ _) c0.le Z.cast_nonneg))⟩
  · exact (inv_mul_cancel₀ c0.ne').ge
  obtain l | l := le_total ‖multiplicative_action_instance γ D.y₀ - D.y₀‖ 1
  · refine hc _ (.inr ⟨⟨γ.1, fun i j => abs_le.1 (Int.cast_le (R := ℝ).1 ?_), rfl⟩, fun z =>
      n (action_separates_elements g (one_mem _) y0_in_domain_X ((sub_eq_zero.1 z).trans (gl_rep_one _).symm))⟩)
    rw [Int.cast_abs, Int.cast_natCast]
    refine (h γ (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g) _ y0_in_domain_X i j).trans (le_trans ?_ hT)
    have := norm_le_norm_sub_add (multiplicative_action_instance γ D.y₀) D.y₀
    gcongr; linarith
  generalize multiplicative_action_instance γ D.y₀ - D.y₀ = v at l
  have v0 : ‖v‖ ≠ 0 := (one_pos.trans_le l).ne'
  have := hc (‖v‖⁻¹ • v) (.inl (by simp [norm_smul, v0]))
  rw [← smul_inv_smul₀ v0 v, matrix_determinant_diophantine_approximation.evaluation_norm_bound, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact this.trans (le_trans (le_mul_of_one_le_left (c0.le.trans this) l) (le_mul_of_one_le_left
    (mul_nonneg (norm_nonneg _) (c0.le.trans this)) l))
theorem box_sum_over_finite_set (cn : image_density_property) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ Z : ℕ, ∀ Γ N, lie_adjugation_intertwining.filtration_pair D Γ N → ∃ Ξ : Finset _, Γ.relIndex (D.tag_of 3) ≤ Ξ.card ∧ support_function_maximizer_membership D Γ Z Ξ := by
  classical
  refine (bounded_discreteness D).imp fun Z h Γ N l => ?_
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨Q, _, r, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := exists_separated_finite_subset l.1 l.2.2.1 (le_refl (D.tag_of 3))
  refine ⟨Finset.univ.image fun q => multiplicative_action_instance (r q) D.y₀, ?_, fun y m => ?_⟩
  · rw [Finset.card_image_of_injective _ fun q q' e => minimum_exponential_sum_implies_zero_derivative q q' (by
      rw [action_separates_elements (r1 q) (r1 q') y0_in_domain_X e, mul_inv_cancel]; exact one_mem _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (fun q => QuotientGroup.mk ⟨_, inv_mem (r1 q)⟩) (QuotientGroup.forall_mk.2 fun γ =>
      (r2 _ (inv_mem γ.2)).imp fun q a => (QuotientGroup.eq.2 a).symm)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
  refine ⟨scaled_sum_in_lattice (r1 q) y0_in_domain_X, fun y' m' γ g o => ?_⟩
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 m'
  have e := h _ (mul_mem (inv_mem (r1 q)) (mul_mem (l.2.2.2 g) (r1 q'))) (lt_of_eq_of_lt (congrArg _
    (((matrix_determinant_diophantine_approximation.A.is_conj_transpose_inverse (congruence_element_maps_to_group cn (r1 q))).evaluation_norm_bound (a' := D.y₀) (m' := D.mem) _ _).symm.trans (congrArg _ ((mulVec_sub _ _ _).trans
      (congrArg (· - _) ((action_composition_group_action_height_bounds_2 _ _ _).symm.trans (by rw [mul_inv_cancel_left, action_composition_group_action_height_bounds_2]))))))) o)
  rw [inv_mul_eq_one] at e
  obtain rfl := minimum_exponential_sum_implies_zero_derivative q q' (by rwa [e, mul_inv_cancel_right])
  exact ⟨right_eq_mul.1 e, rfl⟩
set_option maxHeartbeats 800000 in
theorem prime_power_vanishing (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cls : list_extension_existence) {p j : ℕ} (E : ℕ) (pp : p.Prime) (c : Nat.Coprime 3 p) {G}
    (g : D.symplectic_change_of_basis 3 j G) (n : ∃ y ∈ D.X, G y ≠ 0) : ∃ m ≤ E ^ (2 * D.n ^ 2), ∃ f, D.symplectic_change_of_basis 3 (j * m) f ∧ (∃ y ∈ D.X, f y ≠ 0) ∧
      ∀ a ∈ compatible_subring_structure D p E 3, ∀ y ∈ D.X, G (integrality_conditions_main a y) = 0 → f y = 0 := by
  classical
  obtain ⟨ch, -⟩ := matrix_entry_bound_conjTranspose D
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨t, ⟨t1, t2, sum_bounded_by_next_growth⟩, basis_product⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card (cls D p E 3 pp c).2
  have un : ∀ a ∈ t, ∀ b ∈ t, ∀ γ ∈ D.tag_of 3, a = map_int_to_rat γ.1 * b → a = b := fun a u b v γ w e => by_contra fun n =>
    (Finset.card_erase_lt_of_mem u).not_ge (basis_product ⟨Finset.card_erase_le.trans t1, fun _ m => t2 (Finset.mem_of_mem_erase m),
      fun g m => by
        obtain ⟨δ, d, g₀, m₀, rfl⟩ := sum_bounded_by_next_growth g m
        obtain rfl | o := eq_or_ne g₀ a
        · exact ⟨δ * γ, mul_mem d w, b, Finset.mem_erase.2 ⟨Ne.symm n, v⟩, by rw [mul_integral_extension_automorphism_2, mul_assoc, ← e]⟩
        · exact ⟨δ, d, g₀, Finset.mem_erase.2 ⟨o, m₀⟩, rfl⟩⟩ Finset.card_erase_le)
  have submonoid_element_is_nonsingular := fun a : t => rational_matrix_to_real_group (fractional_ideal_det_implies (t2 a.2))
  have product_height : ∀ s : Finset t, ∏ a ∈ s, fiber_set_bounded_dependence_structure D (map_to_real_x a.1) j G ∈ symplectic_family_condition D := fun s =>
    prod_mem fun a _ => preserves_function_space cn L.lie_algebra_property_instance L.lie_instance ch (submonoid_element_is_nonsingular a) g.1
  refine ⟨t.card, t1, ∏ a : t, fiber_set_bounded_dependence_structure D (map_to_real_x a.1) j G, ⟨product_height _, fun γ w y m => ?_⟩, ?_, fun a' u' y m z => ?_⟩
  · choose δ d π q e using fun a : t => sum_bounded_by_next_growth _ (special_set_mul_closed (one_mem _) w ((one_mul γ).symm ▸ w) (t2 a.2))
    simp only [show int_vec_to_rat (1 : gl_int D.n) = 1 from map_one (matrix_int_cast _), one_mul] at e
    rw [Finset.prod_apply, Finset.prod_apply, pow_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Fintype.prod_bijective (fun a : t => (⟨π a, q a⟩ : t)) (Finite.injective_iff_bijective.1 fun a b o => Subtype.ext
      (un _ a.2 _ b.2 _ (mul_mem (d a) (inv_mem (d b))) ?_)) _ _ fun a => transform_function_equivariance cn (submonoid_element_is_nonsingular a) (submonoid_element_is_nonsingular ⟨_, q a⟩) w (by
        rw [← linear_action_on_integer_vector_matches_real_embedding, ← linear_action_on_integer_vector_matches_real_embedding, ← L.rat_det_mul, ← L.rat_det_mul]; exact congrArg map_to_real_x (e a)) (g.2 _ (d a)) m
    rw [← mul_one a.1, ← mul_one b.1, ← gamma_map_mul_inverse γ, ← mul_assoc, ← mul_assoc b.1, e, e, show π a = π b from congrArg Subtype.val o,
      mul_integral_extension_automorphism_2, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (map_int_to_rat (δ b)⁻¹.1), inverse_property, one_mul]
  · have ir := (le_H_plus_one_times_pi D ⊤ D.y₀ ⟨y0_in_domain_X, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩).2.2.2.2.2.2.2.1
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => exact ⟨_, y0_in_domain_X, one_ne_zero⟩
    | insert a s o ih =>
      by_contra! z
      obtain ⟨b, m', n⟩ := n
      obtain ⟨y, m, rfl⟩ := (L.equiv_implies_bijective_and_image_containment (fractional_ideal_det_implies (t2 a.2))).2 m'
      exact (ir _ _ (preserves_function_space cn L.lie_algebra_property_instance L.lie_instance ch (submonoid_element_is_nonsingular a) g.1).1 (product_height s).1 fun y m =>
        (congrFun (Finset.prod_insert o) y).symm.trans (z y m.1)).elim (fun u => n ((transform_vanishing_characterization cn (submonoid_element_is_nonsingular a) m).1 (u y ⟨m, L.mem_real_span_top⟩)))
        fun u => ih.elim fun y v => v.2 (u y ⟨v.1, L.mem_real_span_top⟩)
  obtain ⟨δ, d, a, u, rfl⟩ := sum_bounded_by_next_growth a' u'
  have := g.2 δ⁻¹ (inv_mem d) (multiplicative_action_instance δ (integrality_conditions_main a y)) (scaled_sum_in_lattice d ((t2 u).1.2 y m))
  rw [matrix_product_composition_filtered_ring_approximation, mapped_eval_equals_eigenvalue] at z
  rw [transfer_structure_congruence.action_inv_right, z, mul_zero] at this
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, u⟩ : t)) ((transform_vanishing_characterization (f := G) (k := j) cn (submonoid_element_is_nonsingular ⟨a, u⟩) m).2 this)
theorem cluster_set_def {X : ℝ} {A M E b n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hM : Real.log M ≤ X) (hE : (E : ℝ) ≤ X)
    (l : n ≤ A * M ^ b + A * E ^ b) : Real.log (1 + n) ≤ (b + 2) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have a2 := Real.le_exp_of_log_le hM
  have a3 : (E : ℝ) ≤ Real.exp X := by linarith
  have a_le_t_minus_invR_times_J_with_Q : (n : ℝ) ≤ Real.exp X * Real.exp X ^ b + Real.exp X * Real.exp X ^ b := (Nat.cast_le.2 l).trans (by push_cast; gcongr)
  have ackermann_bound_by_A := one_le_mul_of_one_le_of_one_le (show 1 ≤ Real.exp X by linarith) (one_le_pow₀ (show 1 ≤ Real.exp X by linarith) (n := b))
  rw [Real.log_le_iff_le_exp (by positivity), add_mul, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add]
  nlinarith
def polynomial_expression_quadratic_form_packing_bounds {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
theorem main_inequality_bound_quadratic_form_packing_bounds {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (derivation_integrality : 2 ≤ U) (eisenstein_lambert_series : 0 < J) (kappa_injective : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (spec_condition_a : 0 ≤ T)
    (height_zero_real : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊polynomial_expression_quadratic_form_packing_bounds c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * polynomial_expression_quadratic_form_packing_bounds c U := by rw [polynomial_expression_quadratic_form_packing_bounds]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) eisenstein_lambert_series

set_option maxHeartbeats 1000000 in
theorem property_transfer_bounded_discreteness_inequalities (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (S : zeta_measure_structure) : main_hypothesis_bundle_3_analytic_functions_and_graded_rings S := by
  intro holds_quadratic_form_packing_bounds aux compatibility_condition_holds_lattice_conjugation_properties vanishing_characterization pl lp cls seminorm_vanishes_on_j _ D₀ D ι _ cr
  classical
  by_cases al : polynomial_data_structure (S.C D₀)
  swap
  · exact ⟨0, fun X _ _ _ _ _ x _ _ _ _ _ _ _ _ one_point_to_k => (al ⟨x, (one_point_to_k x (.inl rfl)).1.1, X,
      bounded_growth_implies_nonvanishing (one_point_to_k x (.inl rfl)).1.1 (one_point_to_k x (.inl rfl)).2⟩).elim⟩
  obtain ⟨⟨c₁, holds_quadratic_form_packing_bounds⟩, ⟨c₂, aux⟩, ⟨c₃, lp⟩, Z, fb⟩ := And.intro (holds_quadratic_form_packing_bounds D₀ cr al D.n) (And.intro (aux D.n) (And.intro (lp D₀ cr) (box_sum_over_finite_set cn D)))
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_destructured_2, -⟩, -⟩, -⟩ := cr
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * D₀.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b + 3 + 1) * (c₁ + c₃ + Z + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := A.to_mvpolynomial ((4 * .X ^ 2 + .X + (2 * (polynomial_expression_quadratic_form_packing_bounds c₂ .X + 1) + 1)) ^ c₂)
  obtain ⟨e', coroot_commutes_with_other_e⟩ := A.to_mvpolynomial ((4 * (.X ^ κ) ^ 2 * .X) ^ c₂ * .X ^ (2 * D.n ^ 2))
  simp only [polynomial_expression_quadratic_form_packing_bounds, map_pow, map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X] at he coroot_commutes_with_other_e
  refine ⟨κ * e + e', fun X Γ N M A k x y p v E d s0 lam_eq _ pt _ hX cp st _ ad_orthogonality tower_one_lower_bound => ?_⟩
  obtain ⟨A', s0, i0, sub⟩ : ∃ A', auxiliary_large_condition Γ M A' D.n X ∧ ι ∈ A' ∧ A ⊆ A' := ⟨_, s0, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
  obtain ⟨h_remaining_16, bounded_of_succ, lv, span_of_pair, iterated_schwartz_lemma_alg_closed, lambda_slope, ι', Y₀, h_eval_nonzero, box_nat, hA⟩ := id s0
  obtain ⟨⟨one_point_to_k, hx⟩, one_point_to_pair_snd, hy⟩ := And.intro (pt x (.inl rfl)) (pt y (.inr rfl))
  have g_indexed_property_equiv : OpSubgroupStructure p (M ^ 3) := ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), cp.pow_left 3⟩
  have mu_prime_at_base := weighted_sum_implies_E_positive st
  have orthogonal_complement_factorization : (Module.finrank ℚ k + E : ℝ) ≤ X := (le_add_of_nonneg_right p.cast_nonneg).trans hX
  have etale_mod_p_lifting : (E : ℝ) ≤ X := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans orthogonal_complement_factorization
  obtain ⟨-, s₁, n₁, m₁, e₁⟩ := cls D₀ p E _ v.hp.1 g_indexed_property_equiv.2.2
  obtain ⟨Q, _, r, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := exists_separated_finite_subset g_indexed_property_equiv.1 (le_refl (D₀.tag_of (M ^ 3))) (le_refl (D₀.tag_of 3))
  have box_theta_transform : Fintype.card Q ≤ M ^ b := by
    haveI : NeZero (M ^ 3) := ⟨g_indexed_property_equiv.1.ne'⟩
    refine (Fintype.card_le_of_injective (fun q => (r q).1.map (Int.cast : ℤ → ZMod (M ^ 3))) fun q q' o => minimum_exponential_sum_implies_zero_derivative q q'
      ((mem_set_iff_norm_and_coprime (r1 q) (r1 q')).2 (transfer_structure_congruence.congruent_mod_N_iff_map_zmod.2 o))).trans_eq ?_
    exact (show _ = ((M ^ 3) ^ D₀.n) ^ D₀.n from Fintype.card_fun.trans (by simp)).trans (by rw [hb, ← pow_mul, ← pow_mul, sq])
  have span_of_bilinear_pair : 1 ≤ X := one_le_two.trans span_of_pair
  have psi_alpha : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (b + 3 : ℕ) * X + 2 → j ≤ c₁ + c₃ + Z + 1 → t ^ j ≤ X ^ κ := fun t j t0 l l' => by
    rw [hκ, pow_mul]
    exact (pow_le_pow_left₀ t0 (l.trans (by
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right (nat_plus_one_le_pow_of_two_le span_of_pair (b + 3)) (zero_le_one.trans span_of_bilinear_pair)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ span_of_bilinear_pair) l')
  replace tower_one_lower_bound := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ span_of_bilinear_pair (Nat.le_add_right _ e')) d.cast_nonneg).trans_lt tower_one_lower_bound
  have UW : X ^ κ ≤ (N + X) ^ κ := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left N.cast_nonneg) κ
  rw [pow_mul] at tower_one_lower_bound
  generalize X ^ κ = U at tower_one_lower_bound psi_alpha UW
  push_cast at psi_alpha
  have left_gap_positive_part_langlands_T_sequence_bounds : 0 ≤ b * X := by positivity
  have unit_X_power : X ≤ U := (pow_one X).symm.trans_le (psi_alpha X 1 (by linarith) (by linarith) (by omega))
  have poly_set_from_zeta : (Z : ℝ) ≤ U := le_trans (by exact_mod_cast Z.lt_two_pow_self.le) (psi_alpha 2 Z zero_le_two (by linarith) (by omega))
  have derivation_integrality := span_of_pair.trans unit_X_power
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨ρ, w, z, em, span_inclusion, ch, w₁, w₂, lw, pb⟩ := holds_quadratic_form_packing_bounds D ι' Y₀ h_remaining_16 bounded_of_succ h_eval_nonzero
  have base_u_squared : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (psi_alpha (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have projective_bounded_module := base_u_squared ρ (le_add_self.trans em.pos.2.2.2.2)
  have base_u_squared_2 := base_u_squared w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A', rho_structure ((S.C D₀).θ 3) z α w₁ w₂ U := fun α i => by
    obtain ⟨p1, p2, two_pow_le_ack_three, -, f, pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition⟩ := pb _ _ (hA α i).1 (hA α i).2.1 lv.1
    have := Real.log_natCast_nonneg M
    exact ⟨p1, p2, two_pow_le_ack_three, by linarith, f, pow_four_le_two_pow, ad_H_is_diagonalizable, fun i => monotonicity_in_bound (hecke_Hv_satisfies_condition i) (psi_alpha _ _ (by positivity) (by linarith) (by omega))
      fun _ _ => rfl⟩
  obtain ⟨P₀, hP, countable_polynomial⟩ : ∃ P₀ : Finset _, (∀ b, b ∈ P₀ ↔ ∃ α ∈ A', ∃ q, integrality_conditions_main α (multiplicative_action_instance (r q) x) = b) ∧ P₀.card ≤ A'.card * M ^ b :=
    ⟨Finset.image₂ (fun α q => integrality_conditions_main α (multiplicative_action_instance (r q) x)) A' Finset.univ, fun b => by simp,
      (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ box_theta_transform)⟩
  obtain ⟨P₁, hP', h_comm_result⟩ : ∃ P₁ : Finset _, (∀ b, b ∈ P₁ ↔ ∃ α ∈ A', ∃ g ∈ s₁, integrality_conditions_main α (integrality_conditions_main g y) = b) ∧ P₁.card ≤ A'.card * E ^ b :=
    ⟨Finset.image₂ (fun α g => integrality_conditions_main α (integrality_conditions_main g y)) A' s₁, fun b => Finset.mem_image₂, (Finset.card_image₂_le _ _ _).trans
      (Nat.mul_le_mul_left _ (n₁.trans (Nat.pow_le_pow_right mu_prime_at_base (by omega))))⟩
  have h_xi_subset : ↑(P₀ ∪ P₁) ⊆ D.X := fun b m => (Finset.mem_union.1 m).elim
    (fun m => let ⟨α, i, q, e⟩ := (hP b).1 m; e ▸ (pb α i).1.2 _ (scaled_sum_in_lattice (r1 q) one_point_to_k.1))
    fun m => let ⟨α, i, _, q, e⟩ := (hP' b).1 m; e ▸ (pb α i).1.2 _ ((m₁ q).1.2 _ one_point_to_pair_snd.1)
  have h_lift_cond_2 := cluster_set_def span_of_pair lambda_slope iterated_schwartz_lemma_alg_closed etale_mod_p_lifting ((Finset.card_union_le _ _).trans (add_le_add countable_polynomial h_comm_result))
  obtain ⟨s, 𝔇, β, h, cs, wr⟩ := ch _ h_xi_subset
  have p_adic_prime_nonzero : 0 ≤ Real.log (1 + (P₀ ∪ P₁).card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  replace cs := monotone_in_bound_schwarz_lemma_monotonicity_4 cs (psi_alpha _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := vector_bound_propagation cs
  have hp : ∀ b ∈ P₀, nonvanishing_up_to_scalar (4 * U ^ 2) (s b) := fun b m => by
    have extended_sum_with_sigma := h_xi_subset (Finset.mem_union_left _ m)
    obtain ⟨α, i, q, rfl⟩ := (hP b).1 m
    obtain ⟨t, t0, o⟩ := theta_proportional_under_action (card_le_two_pow_T (S.C D₀)) (r1 q) one_point_to_k.1
    obtain ⟨n0, u, u0, a⟩ := bounded_growth_implies_nonvanishing one_point_to_k.1 hx
    exact monotone_in_bound_schwarz_lemma_monotonicity_3 (hs _ extended_sum_with_sigma _ ((pl _ _ _ _ _ _ _ _ _ _ (pb α i)).1 _ (scaled_sum_in_lattice (r1 q) one_point_to_k.1) X (by linarith) (implies_nonvanishing_schwarz_lemma_monotonicity em extended_sum_with_sigma)
      ⟨o ▸ smul_ne_zero t0 n0, u / t, div_ne_zero u0 t0, fun i => by
        rw [o, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ t0]; exact a i⟩))
      (by nlinarith [mul_le_mul base_u_squared_2 unit_X_power (by linarith) (by linarith)])
  obtain ⟨h_dense_subspace, l', fr⟩ := fb Γ N lam_eq
  have index_three := (hP _).2 ⟨ι, i0, (r2 1 (one_mem _)).choose, rfl⟩
  have log_n_le_x : Real.log N ≤ X := (Real.log_le_log (Nat.cast_pos.2 lam_eq.1) (Nat.cast_le.2 (Nat.le_of_dvd lv.1 ‹_›))).trans iterated_schwartz_lemma_alg_closed
  obtain ⟨K, K0, F, main_upper_bound_expression, approx_zero_diophantine_approximation_main_3, tail_span, shift_deriv, multiplicative_theta_operator_algebra⟩ := aux D Γ N w _ (4 * U ^ 2) s 𝔇 β h bounded_of_succ ⟨⟨ρ, _, z, (base_u_squared _ le_rfl).trans UY, em, span_inclusion,
    monotone_in_bound_schwarz_lemma_monotonicity_4 cs UY⟩, wr, lam_eq, by linarith, by linarith, h_xi_subset, _, Finset.mem_union_left _ index_three, hp _ index_three⟩
    (P₀.filter (· ∈ bound_predicate S k y x M A)) ((Finset.filter_subset _ _).trans Finset.subset_union_left) h_dense_subspace d Z _
    (2 * (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1) + 1) 0 (fun b m => hp b (Finset.mem_filter.1 m).1)
    (ad_orthogonality.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b (Finset.mem_filter.1 m).2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ polynomial_expression_quadratic_form_packing_bounds c₂ U by rw [polynomial_expression_quadratic_form_packing_bounds]; positivity)
        push_cast
        gcongr
        exact this) (he U derivation_integrality)) d.cast_nonneg) tower_one_lower_bound)
  have block_embed : ∀ α ∈ A', ∀ δ ∈ D₀.tag_of (M ^ 3), ∃ γ ∈ Γ, ∀ u, integrality_conditions_main α (multiplicative_action_instance δ u) = multiplicative_action_instance γ (integrality_conditions_main α u) :=
    fun α i δ q => ((compatibility_condition_holds_lattice_conjugation_properties D₀ D _ X Γ M A' h_destructured_2 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun u => by
      rw [← mapped_eval_equals_eigenvalue, ← matrix_product_composition_filtered_ring_approximation, o.2, matrix_product_composition_filtered_ring_approximation, mapped_eval_equals_eigenvalue]⟩
  have construct_submodule_family : ∀ α ∈ A, ∃ g ∈ s₁, integrated D F (integrality_conditions_main α (integrality_conditions_main g y)) K := fun α i => by
    by_contra! no
    obtain ⟨k', G, span_of_algebra_map_image, constraint_function, cone_membership_divisibility, norm_squared_bound, h_coeff_bound_5⟩ := shift_deriv K (s₁.image fun g => integrality_conditions_main α (integrality_conditions_main g y)) (fun b m => Finset.mem_union_right _
      ((hP' b).2 ⟨α, sub i, Finset.mem_image.1 m⟩)) fun b m => let ⟨g, a, e⟩ := Finset.mem_image.1 m; e ▸ no g a
    obtain ⟨ψ, h1, h2, h3⟩ := (pl _ _ _ _ _ _ _ _ _ _ (pb α (sub i))).2 _ _ G constraint_function.1.1 ((seminorm_vanishes_on_j _ _ _ _ _ _ _ _ _ _ z one_pos cone_membership_divisibility).1 sz)
    obtain ⟨g, c, -, z0⟩ := lp X _ _ k x y p v E 1 _ ((K + K) * (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1)) (fun _ => ψ) g_indexed_property_equiv one_point_to_k one_point_to_pair_snd hy orthogonal_complement_factorization (by positivity) st
      (fun _ => ⟨h1, h2⟩) (fun γ c t t' g1 g2 cg => by
        obtain ⟨q, a⟩ := r2 γ c
        obtain ⟨γ', c', e1⟩ := block_embed α (sub i) _ a
        have extended_sum_with_sigma := scaled_sum_in_lattice c one_point_to_k.1
        refine ⟨0, (h3 _ extended_sum_with_sigma).2 _ (h_coeff_bound_5 _ ((pb α (sub i)).1.2 _ extended_sum_with_sigma) _ ?_)⟩
        change integrated D F (integrality_conditions_main α _) _
        rw [← inv_mul_cancel_right γ (r q), action_composition_group_action_height_bounds_2, e1]
        exact ((vanishing_characterization D).2.2 Γ lv.2.2.2 _ F main_upper_bound_expression γ' c' _ ((pb α (sub i)).1.2 _ (scaled_sum_in_lattice (r1 q) one_point_to_k.1)) _).2 ((congrArg _ (by ring)).mp
          (approx_zero_diophantine_approximation_main_3 _ (Finset.mem_filter.2 ⟨(hP _).2 ⟨α, sub i, q, rfl⟩, α, i, r q, r1 q, t, t', g1, g2,
            transfer_structure_congruence.relation_M_transitive (transfer_structure_congruence.approx_cong_mul transfer_structure_congruence.congruent_mod_N_refl (transfer_structure_congruence.relation_M_symmetric ((mem_set_iff_norm_and_coprime c (r1 q)).1 a))) cg, rfl⟩)))) (by
        have := main_inequality_bound_quadratic_form_packing_bounds (c := c₂) derivation_integrality (show (0 : ℝ) < K + K by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg
          (by positivity) ρ.cast_nonneg (span_of_bilinear_pair.trans unit_X_power) span_of_algebra_map_image (base_u_squared w₁ (le_self_add.trans lw)) base_u_squared_2
          (psi_alpha (X + 2) c₃ (by positivity) (by linarith) (by omega)) projective_bounded_module
        push_cast
        simpa only [mul_one] using this)
    replace z0 := (h3 _ (c.1.2 _ one_point_to_pair_snd.1)).1 z0
    obtain ⟨δ, c1, g, m, rfl⟩ := e₁ g c
    obtain ⟨γ, c2, e1⟩ := block_embed α (sub i) δ c1
    have := constraint_function.2 γ⁻¹ (inv_mem c2) _ (scaled_sum_in_lattice (lv.2.2.2 c2) (h_xi_subset (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, m, rfl⟩))))
    rw [transfer_structure_congruence.action_inv_right, ← e1, ← mapped_eval_equals_eigenvalue δ, ← matrix_product_composition_filtered_ring_approximation (map_int_to_rat δ.1), show G (integrality_conditions_main α (integrality_conditions_main (map_int_to_rat δ.1 * g) y)) = 0 from z0, mul_zero] at this
    exact norm_squared_bound _ (Finset.mem_image_of_mem _ m) this
  obtain ⟨j, G, delta_x_expansion_sum, g1, g2, eta2_over_eta3_cubed⟩ := multiplicative_theta_operator_algebra (by_contra fun o => (tail_span h_dense_subspace (fun b m => ⟨1, one_mem _, b, m, (gl_rep_one b).symm⟩) l' fr).elim
    fun b a => a.2 (analytic_functions_and_graded_rings.A.eq_on_transfer (f := fun _ => 0) (fun y m => (not_not.1 fun u => o ⟨y, m, u⟩).symm) (Asymptotics.isBigO_zero _ _)))
  obtain ⟨m, m1, f, f1, f2, l_fixes_vector_c⟩ := prime_power_vanishing cn matrix_entry_bound_conjTranspose le_H_plus_one_times_pi cls E v.hp.1 (cp.coprime_dvd_left lv.2.1) g1 g2
  have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
  refine ⟨_, f, le_trans ?_ ((coroot_commutes_with_other_e _ (by linarith)).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))), f1, f2,
    fun α i => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul (delta_x_expansion_sum.trans (by gcongr; linarith)) ((Nat.cast_le.2 m1).trans (by rw [Nat.cast_pow]; gcongr; linarith))
      m.cast_nonneg (by positivity)
  obtain ⟨g, a, o⟩ := construct_submodule_family α i
  obtain ⟨g', a', e1⟩ := (compatibility_condition_holds_lattice_conjugation_properties D₀ D _ X Γ M A' h_destructured_2 s0 α (sub i)).2 p E v.hp.1 cp g (m₁ a)
  obtain ⟨t, rfl⟩ := lv.2.1
  refine l_fixes_vector_c g' ⟨a'.1, a'.2.1, equiv_power_char.2 ((equiv_power_char.1 a'.2.2).imp fun _ ⟨T, u, u'⟩ => ⟨_, nsmul_mem u t, u'.trans (mul_smul _ _ _)⟩)⟩ _
    ((pb α (sub i)).1.2 _ one_point_to_pair_snd.1) ?_
  rw [← matrix_product_composition_filtered_ring_approximation, ← e1, matrix_product_composition_filtered_ring_approximation]
  exact eta2_over_eta3_cubed _ (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, a, rfl⟩)) o

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A_succ2_E1
