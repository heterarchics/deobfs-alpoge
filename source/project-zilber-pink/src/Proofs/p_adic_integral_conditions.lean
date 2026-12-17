import Proofs.integral_adjoint_diagonalization
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open frobenius_lift_framework (OpSubgroupStructure is_clearable_by_scaling map_int_to_rat)
section
variable {p n N N' : ℕ} {Lt : structure_alt_jac n} {q : primes_neq_p p} {c c' : ℤ} {h : vec_2 n ℚ_[q.1.1]} {τ τ' g : sq_matrix n (contraction_like_map p)}
theorem unit_norm_condition_p_adic_valuation_galois_2.mul (a : unit_norm_condition_p_adic_valuation_galois_2 N τ) (b : unit_norm_condition_p_adic_valuation_galois_2 N' τ') : unit_norm_condition_p_adic_valuation_galois_2 (N * N') (τ * τ') := ⟨Nat.mul_pos a.1 b.1, a.2.1.mul b.2.1,
  unit_criterion_iff.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (unit_criterion_iff.1 a.2.2.1 q).hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 b.2.2.1 q),
  unit_criterion_iff.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm, Nat.cast_mul, ← smul_mul_smul_comm]; exact (unit_criterion_iff.1 b.2.2.2 q).hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 a.2.2.2 q)⟩
theorem unit_one_is_integral_over_n (h0 : 0 < N) : unit_norm_condition_p_adic_valuation_galois_2 N (1 : sq_matrix n (contraction_like_map p)) := integral_matrix_criterion h0 (mul_one _) fun _ => ⟨nat_smul_preserves_entrywise_bound_one rho_identity_quotient_lift_trivial _, nat_smul_preserves_entrywise_bound_one rho_identity_quotient_lift_trivial _⟩
theorem unit_norm_condition_p_adic_valuation_galois_2.divisibility_lift_from_elements (a : unit_norm_condition_p_adic_valuation_galois_2 N τ) (d : N ∣ N') (h0 : 0 < N') : unit_norm_condition_p_adic_valuation_galois_2 N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (unit_one_is_integral_over_n (Nat.pos_of_mul_pos_left h0))
theorem unit_norm_condition_p_adic_valuation_galois_2.evaluation_alg_hom_at_point (a : unit_norm_condition_p_adic_valuation_galois_2 N τ) : nilpotent_mod_p_condition N τ := ⟨a.1, 1, one_pos, fun k => unit_criterion_iff.2 fun q => by
  rw [Nat.cast_one, one_smul]; exact (unit_criterion_iff.1 a.2.2.1 q).pow k⟩
theorem nilpotent_mod_p_condition.mul (a : nilpotent_mod_p_condition N τ) (b : nilpotent_mod_p_condition N' τ') (k : Commute τ τ') : nilpotent_mod_p_condition (N * N') (τ * τ') := by
  obtain ⟨a0, d, d0, a⟩ := a
  obtain ⟨index_three, d', d1, b⟩ := b
  refine ⟨Nat.mul_pos a0 index_three, d * d', Nat.mul_pos d0 d1, fun m => unit_criterion_iff.2 fun q => ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← smul_mul_smul_comm, ((k.smul_left _).smul_right _).mul_pow, ← smul_mul_smul_comm]
  exact (unit_criterion_iff.1 (a m) q).hasDeriv_mul_eventuallyEq (unit_criterion_iff.1 (b m) q)
theorem nilpotent_mod_p_condition.divisibility_lift_from_elements (a : nilpotent_mod_p_condition N τ) (d : N ∣ N') (h0 : 0 < N') : nilpotent_mod_p_condition N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (unit_one_is_integral_over_n (Nat.pos_of_mul_pos_left h0)).evaluation_alg_hom_at_point (.one_right _)
theorem rational_integral_implies {θ : sq_matrix n ℚ} (a : is_clearable_by_scaling N θ) : unit_norm_condition_p_adic_valuation_galois_2 N (semiconj_map p θ) := by
  obtain ⟨h0, h1, A, B, a, b⟩ := a
  have e : semiconj_map p θ * semiconj_map p θ⁻¹ = 1 := by rw [← map_preserves_multiplication_p_adic_valuation_galois_2, mul_nonsing_inv _ h1.isUnit, map_preserves_one_p_adic_valuation_galois_2]
  exact ⟨h0, .of_mul_eq_one _ e, unit_criterion_iff.2 fun q => by rw [← map_commutes_with_nsmul, ← a]; exact int_reduction_norm_bounded A,
    unit_criterion_iff.2 fun q => by rw [inv_eq_right_inv e, ← map_commutes_with_nsmul, ← b]; exact int_reduction_norm_bounded B⟩
variable (Lt q c h τ) in
def eigenvalue_scaling_condition_p_adic_valuation_galois_2 : Prop := (∀ q', q' ≠ q → ev_injective_second q' τ = 1) ∧ ∀ (x : vec_2 n ℚ_[q.1.1]) (i : ℤ), ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
  ev_injective_second q τ *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
theorem projection_matrix (q : primes_neq_p p) : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
theorem eigenvalue_scaling_condition_p_adic_valuation_galois_2.mul (a : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q c h τ) (b : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q c' h τ') : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q (c + c') h (τ * τ') :=
  ⟨fun q' e => by rw [map_mul, a.1 q' e, b.1 q' e, mul_one], fun x i e => by
    rw [map_mul, ← mulVec_mulVec, b.2 x i e, mulVec_smul, a.2 x i e, smul_smul, add_mul, zpow_add₀ (projection_matrix q), mul_comm]⟩
theorem eigenvalue_scaling_condition_p_adic_valuation_galois_2.pow (a : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q c h τ) (k : ℕ) : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q (k * c) h (τ ^ k) := by
  induction k with
  | zero => exact ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul a
theorem eigenvalue_scaling_condition_p_adic_valuation_galois_2.action_preserves_membership (a : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q c h τ) (e : τ' * τ = 1) : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q (-c) h τ' :=
  ⟨fun q' b => by rw [← Matrix.mul_one (ev_injective_second q' τ'), ← a.1 q' b, ← map_mul, e, map_one, a.1 q' b], fun x i b => by
    rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (projection_matrix q)), ← mulVec_smul, ← a.2 x i b, mulVec_mulVec, ← map_mul, e,
      map_one, one_mulVec]⟩
theorem eigenvalue_scaling_condition_p_adic_valuation_galois_2.special_perm_commutes_with_product (a : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q c h τ) (z : is_algebraic_int Lt h) (b : Lie.is_good_transform Lt g) (f : ev_injective_second q g *ᵥ h = h) : Commute τ g := ev_eq_implies_f_eq_f fun q' => by
  rw [map_mul, map_mul]
  by_cases e : q' = q
  · subst e
    refine ad_eigenvalue_determines_matrix z fun i x k => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, a.2 x i k, mulVec_smul, a.2 _ i (by rw [← mulVec_smul, ← k, parabolic_automorphism_structure.commutator_x (lie_condition_preserved_under_eval b q').2, f])]
  · rw [a.1 q' e, Matrix.mul_one, Matrix.one_mul]
theorem norm_bound_transfer_p_adic_valuation_galois_2 {r : ℝ} {m : ℕ} (hm : ‖((q.1.1 ^ m : ℕ) : ℚ_[q.1.1])‖ * r ≤ 1) (a : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 r (ev_injective_second q g)) (b : ∀ q', q' ≠ q → matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 (ev_injective_second q' g))
    (q' : primes_neq_p p) : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 (((q.1.1 ^ m : ℕ) : ℚ_[q'.1.1]) • ev_injective_second q' g) := by
  by_cases e : q' = q
  · subst e
    exact fun i j => (a.smul _ i j).trans hm
  · exact nat_smul_preserves_entrywise_bound_one (b q' e) _
theorem eigenvalue_scaling_condition_p_adic_valuation_galois_2.eigenvalue_scaling_integral_power (a : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q c h τ) (e : τ * τ' = 1) : ∃ m, unit_norm_condition_p_adic_valuation_galois_2 (q.1.1 ^ m) τ := by
  obtain ⟨r, -, b⟩ := matrix_entrywise_norm_bound_exists (ev_injective_second q τ)
  obtain ⟨s, -, b'⟩ := matrix_entrywise_norm_bound_exists (ev_injective_second q τ')
  obtain ⟨m, hm⟩ := small q.1.1 (max r s)
  exact ⟨m, integral_matrix_criterion (pow_pos q.1.2.pos m) e fun q' =>
    ⟨norm_bound_transfer_p_adic_valuation_galois_2 hm (fun i j => (b i j).trans (le_max_left _ _)) (fun q' f => a.1 q' f ▸ one_satisfies_p_adic_valuation_galois_2) q',
      norm_bound_transfer_p_adic_valuation_galois_2 hm (fun i j => (b' i j).trans (le_max_right _ _)) (fun q' f => (a.action_preserves_membership (mul_eq_one_comm.1 e)).1 q' f ▸ one_satisfies_p_adic_valuation_galois_2) q'⟩⟩
theorem eigenvalue_scaling_condition_p_adic_valuation_galois_2.evaluation_alg_hom_at_point (a : eigenvalue_scaling_condition_p_adic_valuation_galois_2 Lt q c h τ) (z : is_algebraic_int Lt h) {A : ℕ}
    (b : ∀ (i : ℤ) x, x ≠ 0 → ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → 0 ≤ A + c * i) : nilpotent_mod_p_condition (q.1.1 ^ A) τ := by
  obtain ⟨r, -, hr⟩ := z.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨m, hm⟩ := small q.1.1 r
  refine ⟨pow_pos q.1.2.pos A, _, pow_pos q.1.2.pos m, fun k => unit_criterion_iff.2 (norm_bound_transfer_p_adic_valuation_galois_2
    (g := (((q.1.1 ^ A : ℕ) : contraction_like_map p) • τ) ^ k) hm (hr _ fun i x x0 e =>
    ⟨((q.1.1 : ℚ_[q.1.1]) ^ (A + c * i)) ^ k, ?_, ?_⟩) fun q' e => norm_bounded_by_p_adic_valuation_galois_2.pow (q := q')
      (a := ((q.1.1 ^ A : ℕ) : contraction_like_map p) • τ) (nat_smul_preserves_entrywise_bound_one (a.1 q' e ▸ one_satisfies_p_adic_valuation_galois_2 : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 1 (ev_injective_second q' τ)) _) k)⟩
  · rw [norm_pow, norm_zpow]
    exact pow_le_one₀ (by positivity) (zpow_le_one₀ (norm_pos_iff.2 (projection_matrix q)) (nat_le_pow_T q _) (b i x x0 e))
  · rw [smul_pow, ← Nat.cast_pow, show ev_injective_second q (_ • τ ^ k) = (((q.1.1 ^ A) ^ k : ℕ) : ℚ_[q.1.1]) • ev_injective_second q (τ ^ k) from rfl, smul_mulVec,
      (a.pow k).2 x i e, smul_smul, zpow_add₀ (projection_matrix q), mul_pow, mul_assoc, mul_comm (k : ℤ), _root_.zpow_mul]
    simp
end
theorem bounded_linear_form_existence (A countable_polynomial n : ℕ) : ∃ c, ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ countable_polynomial → j ≤ (3 * Z) ^ countable_polynomial → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have total_scale : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c total_scale 3).trace_JAJA (j := 1) ⟨total_scale, Z.cast_nonneg, (pow_one _).ge⟩).p_is_nonunit countable_polynomial
    ((Le.c total_scale A).trace_JAJA ((t.q_nonneg a).le_add_dup (t.q_nonneg b))).le_add_dup ((Le.c total_scale n).q_nonneg d)⟩
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem section_retraction_structure.equiv_extension_pointwise_iff {t θ N} (coefficient_true_branch : section_retraction_structure D t θ N) {F : Type} [Field F] [CharZero F] {m : ℕ} (h0 : 0 < m) (v : vec_2 D.n F) :
    θ.map Rat.cast ^ m *ᵥ v = v ↔ ad D.L F (cast_vec_to_field F (cast_vec_int_to_rat t)) *ᵥ v = 0 := by
  have e : ((θ ^ m - 1).map Rat.cast : sq_matrix D.n F) = θ.map Rat.cast ^ m - 1 :=
    (map_sub (Rat.castHom F).mapMatrix _ _).trans (by rw [map_pow, map_one]; rfl)
  have k : ∀ x, (θ ^ m - 1) *ᵥ x = 0 ↔ ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ x = 0 := fun x => by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, (coefficient_true_branch.2.2 m h0).2]
  rw [ad_of_coe_eq_map_coe, ← sub_eq_zero, show θ.map Rat.cast ^ m *ᵥ v - v = (θ ^ m - 1).map Rat.cast *ᵥ v by rw [e, sub_mulVec, one_mulVec]]
  exact ⟨kernel_inclusion_adjoin fun x => (k x).1, kernel_inclusion_adjoin fun x => (k x).2⟩
theorem section_retraction_structure.y {t θ N y} (coefficient_true_branch : section_retraction_structure D t θ N) (opaque_satisfies_relation_at_tau : ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0) : matrix_degree_bounded.transpose_2 θ y = y :=
  (pow_one (θ.map Rat.cast : sq_matrix D.n ℝ) ▸ (coefficient_true_branch.equiv_extension_pointwise_iff one_pos y).2 (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]; exact opaque_satisfies_relation_at_tau) :)
theorem section_retraction_structure.pair_height_add (h_eigen_cond : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) {t θ N y} (coefficient_true_branch : section_retraction_structure D t θ N) (hy : y ∈ D.X) (opaque_satisfies_relation_at_tau : ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0) {F : Type} [Field F]
    [CharZero F] {m : ℕ} (h0 : 0 < m) {A : sq_matrix D.n F} (c : Commute A (θ.map Rat.cast)) : ∃ i ≤ D.n, ∀ k, 0 < k → ∀ v,
      (A * θ.map Rat.cast ^ (m * i)) ^ k *ᵥ v = v → ad D.L F (cast_vec_to_field F (cast_vec_int_to_rat t)) *ᵥ v = 0 ∧ A ^ k *ᵥ v = v := by
  have s : separable_element (θ.map Rat.cast ^ m : sq_matrix D.n F) := (separable_element.map (Rat.castHom F)
    (h_eigen_cond D y hy θ coefficient_true_branch.1.2.1.1 (condition_implies_p_adic_valuation_galois_2 coefficient_true_branch.1).2.1 (coefficient_true_branch.y opaque_satisfies_relation_at_tau)).2.1).val_adjugate (pow_mem (Algebra.self_mem_adjoin_singleton _ _) m)
  obtain ⟨i, a, b⟩ := commuting_matrix_fixed_point_bound (c.pow_right m) (fun k kappa_injective v e => by
    rw [sub_mulVec, one_mulVec, (coefficient_true_branch.equiv_extension_pointwise_iff h0 v).2 ((coefficient_true_branch.equiv_extension_pointwise_iff (Nat.mul_pos h0 kappa_injective) v).1 (by rwa [pow_mul])), sub_self]) fun v e => by
    simp only [sub_mulVec, one_mulVec, sub_eq_zero] at e ⊢
    simpa using s.iterate_R_ge_two 1 (by simpa using e)
  refine ⟨i, a, fun k kappa_injective v e => ?_⟩
  rw [pow_mul] at e
  have := b k kappa_injective v e
  rw [((c.pow_right m).pow_right i).mul_pow, ← mulVec_mulVec, exists_power_fixing (exists_power_fixing this i)] at e
  exact ⟨(coefficient_true_branch.equiv_extension_pointwise_iff h0 v).1 this, e⟩
theorem section_retraction_structure.span_implies {t θ N} (coefficient_true_branch : section_retraction_structure D t θ N) {F : Type} [Field F] [CharZero F] {g : sq_matrix D.n F} (a : Lie.is_good_transform D.L g) {m : ℕ} (h0 : 0 < m)
    (c : Commute g (θ.map Rat.cast ^ m)) : g *ᵥ cast_vec_to_field F (cast_vec_int_to_rat t) = cast_vec_to_field F (cast_vec_int_to_rat t) := by
  refine commuting_ad_eigenvalue_action (M_nonsingular D.mem) a (ad_of_coe_eq_map_coe (F := F) (cast_vec_int_to_rat t) ▸ Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) ?_ c)
  have := Subalgebra.mem_map.2 ⟨_, (coefficient_true_branch.2.2 m h0).1, (rfl : (Rat.castHom F).mapMatrix.toRatAlgHom _ = _)⟩
  rwa [AlgHom.map_adjoin, Set.image_singleton, map_pow] at this

theorem positive_definite_preserved_by (grp : ring_structure_axiom) (property_downward : joint_property_prop) (red : self_referential_property) (rat : cross_domain_galois_bound) (adic_cover_finite_subcover : telescoping_average_bound) (good_pair_implies_separability_p_adic_valuation_galois_2_3 : good_pair_implies_separability_p_adic_valuation_galois_2_2) (keep : closure_under_operation_property_p_adic_valuation_galois_2) (to_function : ring_homomorphism_properties) (theta_log_map : p_adic_torus_element_property_p_adic_valuation_galois_2) (main_construction_satisfies_rank_det_property : annihilator_pairing_property)
    (h_eigen_cond : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : operator_trace_invariance := fun D C g ite_choice => by
  obtain ⟨cG, hG, grp⟩ := grp D C g ite_choice
  obtain ⟨nat_seq_to_real_seq, hI, property_downward⟩ := property_downward D C g ite_choice
  obtain ⟨abs_le_one_cases, -, red⟩ := red D C g ite_choice
  obtain ⟨main_result_step_three, -, rat⟩ := rat D C g ite_choice
  obtain ⟨countable_polynomial, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g ite_choice
  obtain ⟨main_result_final, -, good_pair_implies_separability_p_adic_valuation_galois_2_3⟩ := good_pair_implies_separability_p_adic_valuation_galois_2_3 D C g ite_choice
  obtain ⟨inverse_jacobian_column, extract_witness_from_existential_bounded_field_degree_framework⟩ := uniform_integer_eigenvalue_bound D.n
  obtain ⟨main_classification_result, block_matrix_assembly⟩ := bounded_linear_form_existence (cG * inverse_jacobian_column) countable_polynomial (nat_seq_to_real_seq * D.n)
  refine ⟨cG + nat_seq_to_real_seq + abs_le_one_cases + main_result_step_three + countable_polynomial + main_result_final + main_classification_result + 3, by omega, fun p hp e eg hc q P b γ u h2 bs m0 lie_subalgebra_from_embedding ⟨U₀, a0, tower_one_lower_bound⟩ cg => ?_⟩
  obtain ⟨gp, sub, -, -, tau⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨h_floor_bounds, J_fast_growing_bounds_algebraic⟩ := property_downward p e eg (by omega)
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  have two_pow_le_ack_three : 3 < p := by omega
  have gamma_inv_map := bs.2.2.2.1
  have u0 : (transpose_relation D.L ℚ).det ≠ 0 := M_nonsingular D.mem
  have lq : ∀ M, ∀ k ∈ unit_approximation_set D p M, matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ‖(q.1.1 : ℚ_[q.1.1])‖ (ev_injective_second q k - 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[q.1.1] {ev_injective_second q k} ∧
      ∀ z, ad D.L _ a *ᵥ z = 0 ↔ ev_injective_second q k *ᵥ z = z := fun M k m a => theta_log_map D _ _ h2 (lie_condition_preserved_under_eval (J_fast_growing_bounds_algebraic k m.1).1 q) fun i j => ⟨a i j, by
    rw [inv_eq_right_inv (B := ev_injective_second q k⁻¹) (by rw [← map_mul, K.right_inverse_in_units_set two_pow_le_ack_three m.1, map_one])]
    exact unit_criterion_iff.1 m.2.2 q i j⟩
  have real_inner_product_compatibility : ∀ M, ∀ k ∈ unit_approximation_set D p M, matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ‖(M : ℚ_[q.1.1])‖ (ev_injective_second q k - 1) := fun M k m => by
    have := matrix_eval_iff_entrywise_bound.1 (equiv_iff_valuation.1 m.2.1 q)
    rwa [map_sub, map_one] at this
  obtain ⟨a, a1, a2⟩ := lq 3 γ gamma_inv_map (congruent_mod_integer_matrix_subring lie_subalgebra_from_embedding q cg)
  obtain ⟨h, h', z, z', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := tower_one_lower_bound a ((good_pair_implies_separability_p_adic_valuation_galois_2_3 p e eg (by omega) P b γ bs q).val_adjugate a1)
    fun x m => adjoin_element_preserves_invariant_subspace (galois_action_preserves_subspace (keep D C _ _ u U₀ m0 a0) lie_subalgebra_from_embedding q) a1 _ (coe_mem_span m)
  have growth_subalgebra : ∀ M N, OpSubgroupStructure p M → ∀ θ ∈ transfer_structure_congruence D p, approximable_by_witness P (P.mul_preservation θ) → unit_norm_condition_p_adic_valuation_galois_2 N θ → ∀ τ ∈ e.good_p_adic_elements, Commute τ γ → Commute τ θ →
      ∃ i ≤ (M * N * p) ^ countable_polynomial, ∃ j ≤ (M * N * p) ^ countable_polynomial, i ≠ j ∧ ∃ κ ∈ unit_approximation_set D p M, ∃ η ∈ e.good_p_adic_elements, η = τ ^ i * κ * τ⁻¹ ^ j ∧ Commute η γ ∧
        Commute η θ ∧ approximable_by_witness P (P.mul_preservation η) := fun M N l θ m r d τ m' k k' => by
    have t : ∀ (i : ℕ) {x}, Commute τ x → (τ ^ i)⁻¹ * x * τ ^ i = x := fun i x k => by
      rw [Matrix.mul_assoc, ← (k.pow_left i).eq, ← Matrix.mul_assoc, K.left_inverse_in_units_set two_pow_le_ack_three (mem_set_pow_closed (sub m') i), Matrix.one_mul]
    obtain ⟨i, i_two_ge_one, j, delta_x_expansion_sum, ne, κ, h_kappa_witness, h_eta_ne_one, choose_property_2, h_eta_4, eta_lt_quarter⟩ := adic_cover_finite_subcover p e eg (by omega) M N γ θ ℕ (Finset.range ((M * N * p) ^ countable_polynomial + 1))
      (fun _ => P) (τ ^ ·) l (by simp) m fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1, r, mem_set_pow_closed (sub m') i,
        by rw [t i k]; exact element_integrality_from_set two_pow_le_ack_three gamma_inv_map, by rwa [t i k']⟩
    exact ⟨i, Finset.mem_range_succ_iff.1 i_two_ge_one, j, Finset.mem_range_succ_iff.1 delta_x_expansion_sum, ne, κ, h_kappa_witness, _, h_eta_ne_one, by rw [inv_pow'], choose_property_2, h_eta_4,
      ((r2 _ _).2 eta_lt_quarter).1⟩
  have lv : ∀ m, OpSubgroupStructure p (3 * q.1.1 ^ m) := fun m => ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos m), dvd_mul_right _ _,
    (K.abs_le_one_cases two_pow_le_ack_three).mul_left (K.distance_bound_for_approximants_probabilistic_independence_bounds hp.out q m)⟩
  have eqv_scaling : ∀ x ∈ e.good_p_adic_elements, ∀ k : ℕ, x ^ k ∈ e.good_p_adic_elements := fun x m k =>
    Nat.rec (pow_zero x ▸ gi.1) (fun k ih => pow_succ x k ▸ (gi.2 _ ih).2.2 _ m) k
  have inv_apply_2 : ∀ τ ∈ e.good_p_adic_elements, ∀ j : ℕ, τ⁻¹ ^ j * τ ^ j = 1 := fun τ m j => by rw [inv_pow', K.left_inverse_in_units_set two_pow_le_ack_three (mem_set_pow_closed (sub m) j)]
  have theta_nonzero_on_X : ∀ {i j : ℕ}, i ≠ j → j * (-cG : ℤ) + i * cG ≠ 0 := fun {i j} ne f => ne (by
    have : (cG : ℤ) * i = cG * j := by linarith
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 hG.ne') this)
  constructor
  · obtain ⟨τ, sc_inv_lam_pow_le_one, (h_tau_pow : eigenvalue_scaling_condition_p_adic_valuation_galois_2 D.L q cG h τ)⟩ := tau q h z
    obtain ⟨P₀, w, h_gaussian_step, eisenstein_e2⟩ := is_algebraic_int.independent_evaluations_bound z
    obtain ⟨r, height_zero_real, commutator_x⟩ := matrix_entrywise_norm_bound_exists P₀
    obtain ⟨s, s0, bs'⟩ := matrix_entrywise_norm_bound_exists P₀⁻¹
    obtain ⟨m, hm⟩ := small q.1.1 (s * r)
    have fiber_norm_scaling : ∀ k ∈ unit_approximation_set D p (3 * q.1.1 ^ (m + 1)), matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ‖(q.1.1 : ℚ_[q.1.1])‖ (matrix_conjugate (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).2 (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).1 (ev_injective_second q k) - 1) := fun k f => by
      rw [ring_hom_sub_one]
      refine fun i j => ((bs'.mul (fun i j => (real_inner_product_compatibility _ k f i j).trans (norm_monotone_divisibility q (dvd_mul_left _ _))) s0.le (norm_nonneg _)).mul commutator_x
        (by positivity) height_zero_real.le i j).trans ?_
      rw [pow_succ, Nat.cast_mul, norm_mul]
      nlinarith [norm_nonneg (q.1.1 : ℚ_[q.1.1])]
    obtain ⟨i, -, j, -, ne, κ, h_kappa_witness, η, h_eta_ne_one, choose_property_2, h_eta_4, -, eta_lt_quarter⟩ := growth_subalgebra _ 1 (lv (m + 1)) 1 (sub gi.1) (by rw [one_p_adic_valuation_galois_2_2]; exact (r1 P bs.integral_at_top).1)
      (unit_one_is_integral_over_n one_pos) τ sc_inv_lam_pow_le_one (h_tau_pow.special_perm_commutes_with_product z (J_fast_growing_bounds_algebraic γ gamma_inv_map.1).1 ((a2 h).1 (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, bound_iterated, neg_zero]))) (.one_right _)
    have e1 : P₀⁻¹ * ev_injective_second q (τ⁻¹ ^ j) * (ev_injective_second q (τ ^ j) * P₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₀, ← map_mul, inv_apply_2 τ sc_inv_lam_pow_le_one, map_one, Matrix.one_mul, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).2]
    have e2 : matrix_conjugate e1 (mul_eq_one_comm.1 e1) (ev_injective_second q η) = (diagonal fun a => (q.1.1 : ℚ_[q.1.1]) ^ ((j * (-cG : ℤ) + i * cG) * w a)) *
        matrix_conjugate (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).2 (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).1 (ev_injective_second q κ) := by
      simp only [matrix_conjugate, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Matrix.one_mul (diagonal _), ← (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).2, Matrix.mul_assoc _ P₀, ← eigenvector_matrix_diagonal_product fun a =>
        (((h_tau_pow.action_preserves_membership (K.left_inverse_in_units_set two_pow_le_ack_three (sub sc_inv_lam_pow_le_one))).pow j).mul (h_tau_pow.pow i)).2 _ _ (eisenstein_e2 a), choose_property_2]
      simp only [map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 h_gaussian_step).1, Matrix.one_mul, ← Matrix.mul_assoc _ (ev_injective_second q (τ ^ j)), ← map_mul, inv_apply_2 τ sc_inv_lam_pow_le_one, map_one,
        Matrix.one_mul]
    refine ⟨η, h_eta_ne_one, eta_lt_quarter, h_eta_4, fun k kappa_injective => main_construction_satisfies_rank_det_property D _ _ (P₀ * (diagonal fun a => if w a = 0 then 1 else 0) * (P₀⁻¹ * ev_injective_second q (τ⁻¹ ^ j))) h
      (h_floor_bounds _ (eqv_scaling η h_eta_ne_one k) q) (is_algebraic_int.at_5 z) k_leq_R_bound ?_ fun v f f' => ?_⟩
    · rw [← Matrix.mul_assoc (ad D.L _ h), ← Matrix.mul_assoc (ad D.L _ h), eigenvector_matrix_diagonal_product eisenstein_e2, Matrix.mul_assoc P₀, diagonal_mul_diagonal,
        show (diagonal _ : sq_matrix D.n ℚ_[q.1.1]) = 0 from diagonal_eq_zero.2 (funext fun a => by split_ifs <;> simp [*]),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← one_mulVec v, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hyp (fiber_norm_scaling κ h_kappa_witness) (fiber_norm_scaling _ (K.inverse_in_level_set two_pow_le_ack_three h_kappa_witness)) (by
        rw [← map_mul, ← map_mul, K.left_inverse_in_units_set two_pow_le_ack_three h_kappa_witness.1, map_one, map_one]) kappa_injective (j := D.n) (v := (P₀⁻¹ * ev_injective_second q (τ⁻¹ ^ j)) *ᵥ v) (by
          rw [← e2, ← map_pow, ← map_pow, ring_hom_sub_one, ← map_pow, show matrix_conjugate e1 _ _ = _ * _ * _ from rfl, mulVec_mulVec,
            Matrix.mul_assoc _ (ev_injective_second q (τ ^ j) * P₀), mul_eq_one_comm.1 e1, Matrix.mul_one, ← mulVec_mulVec]
          exact by rw [show (ev_injective_second q (η ^ k) - 1) ^ D.n *ᵥ v = 0 from f, mulVec_zero]) fun a o => ?_, mulVec_zero]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_zero P₀, (mulVec_injective_iff_isUnit.2 h_gaussian_step).eq_iff] at f'
      have := congrFun f' a
      rwa [mulVec_diagonal, if_pos ((mul_eq_zero.1 o).resolve_left (theta_nonzero_on_X ne)), one_mul] at this
  · intro t θ N cN coefficient_true_branch opaque_satisfies_relation_at_tau t_is_divisible_by_p
    obtain ⟨h, z, hb, k_sigma_bound⟩ := extract_witness_from_existential_bounded_field_degree_framework D.L _ h' u0 z'
    have le_two_pow_T : ∀ x, ad D.L _ h *ᵥ x = 0 ↔ ev_injective_second q γ *ᵥ x = x := fun x => ((k_sigma_bound x).symm.trans (card_le_two_pow_T x).symm).trans (a2 x)
    obtain ⟨τ, sc_inv_lam_pow_le_one, (h_tau_pow : eigenvalue_scaling_condition_p_adic_valuation_galois_2 D.L q cG h τ)⟩ := tau q h z
    have tau_exists := h_tau_pow.action_preserves_membership (K.left_inverse_in_units_set two_pow_le_ack_three (sub sc_inv_lam_pow_le_one))
    have fixed_point_mod_p := divisibility_implies_fixed_point_mod_p hp.out two_pow_le_ack_three lie_subalgebra_from_embedding (to_function D C _ _ u m0 t opaque_satisfies_relation_at_tau)
    have ring_hom_eval : semiconj_map p θ ∈ transfer_structure_congruence D p := K.alpha_construction_in_target_set coefficient_true_branch.1
    have ev_injective_mul : ev_injective_second q (semiconj_map p θ) *ᵥ h = h := (pow_one (θ.map Rat.cast : sq_matrix D.n ℚ_[q.1.1]) ▸ (coefficient_true_branch.equiv_extension_pointwise_iff one_pos h).2 (by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, (le_two_pow_T _).2 (matrix_eq_iff_componentwise.1 fixed_point_mod_p q), neg_zero]) :)
    have mul_preservation_data : ∀ i : ℕ, approximable_by_witness P (P.mul_preservation (semiconj_map p θ ^ i)) := fun i => by
      induction i with
      | zero => rw [pow_zero, one_p_adic_valuation_galois_2_2]; exact (r1 P bs.integral_at_top).1
      | succ i ih => exact (((r2 _ _).2 ih).2.1 ⟨P.y, _, P.E * matrix_degree_bounded.le_pow_base_bound θ⁻¹⟩ (.inr ⟨N, cN, θ, coefficient_true_branch.1, (coefficient_true_branch.y opaque_satisfies_relation_at_tau).symm,
          by simp [triplet_structure.mul_preservation, bs.1, pow_succ'], by rw [Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, K.left_inv_2 coefficient_true_branch.1, one_integral_extension_automorphism, Matrix.mul_one]; rfl⟩)).param_matrix P.E
    have h_indep_family_5 := h_tau_pow.special_perm_commutes_with_product z (J_fast_growing_bounds_algebraic γ gamma_inv_map.1).1 ((le_two_pow_T h).1 (ad_self_zero h))
    have h_indep_family_3 := h_tau_pow.special_perm_commutes_with_product z (J_fast_growing_bounds_algebraic _ ring_hom_eval).1 ev_injective_mul
    have h_total_degree_6 : unit_norm_condition_p_adic_valuation_galois_2 N (semiconj_map p θ) := rational_integral_implies (condition_implies_p_adic_valuation_galois_2 coefficient_true_branch.1)
    obtain ⟨i, i_two_ge_one, j, delta_x_expansion_sum, ne, κ, h_kappa_witness, η, h_eta_ne_one, choose_property_2, h_eta_4, eta_lt_quarter, h_last_12⟩ := growth_subalgebra _ N (lv 1) _ ring_hom_eval (pow_one (semiconj_map p θ) ▸ mul_preservation_data 1) h_total_degree_6 τ sc_inv_lam_pow_le_one h_indep_family_5 h_indep_family_3
    have commute_kappa_gamma : Commute κ γ := by
      have := (((phi_galois_inverse (gi.2 _ sc_inv_lam_pow_le_one).1 h_indep_family_5).pow_left i).mul_left h_eta_4).mul_left (h_indep_family_5.pow_left j)
      rwa [choose_property_2, Matrix.mul_assoc, Matrix.mul_assoc, inv_apply_2 τ sc_inv_lam_pow_le_one, Matrix.mul_one, ← Matrix.mul_assoc, inv_apply_2 τ sc_inv_lam_pow_le_one, Matrix.one_mul] at this
    have h_mem_insert_3 := (J_fast_growing_bounds_algebraic κ h_kappa_witness.1).1
    have h_ev_injective_fixes : ev_injective_second q κ *ᵥ h = h := by
      obtain ⟨x, -, c0_prime_bound⟩ := lq _ κ h_kappa_witness fun i j => (real_inner_product_compatibility _ κ h_kappa_witness i j).trans (norm_monotone_divisibility q ((dvd_pow_self _ one_ne_zero).mul_left _))
      have := (c0_prime_bound a).2 (commuting_ad_eigenvalue_action u0 (lie_condition_preserved_under_eval h_mem_insert_3 q) (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (commute_kappa_gamma.map (ev_injective_second q))))
      exact (c0_prime_bound h).1 (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, (k_sigma_bound x).1 ((card_le_two_pow_T x).1 (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, this, neg_zero])), neg_zero])
    have T := (tau_exists.pow j).mul (h_tau_pow.pow i)
    have eta_eq_tau_inv_pow : η = τ⁻¹ ^ j * τ ^ i * κ := by
      rw [choose_property_2, ← ((tau_exists.pow j).special_perm_commutes_with_product z ⟨((gi.2 _ (eqv_scaling τ sc_inv_lam_pow_le_one i)).1).mul h_mem_insert_3.1, parabolic_automorphism_structure.mul (J_fast_growing_bounds_algebraic _ (mem_set_pow_closed (sub sc_inv_lam_pow_le_one) i)).1.2 h_mem_insert_3.2⟩ (by
        rw [map_mul, ← mulVec_mulVec, h_ev_injective_fixes, (h_tau_pow.pow i).2 h 0 (by simp [ad_self_zero])]; simp)).eq, Matrix.mul_assoc]
    have mat_of_sum := T.special_perm_commutes_with_product z h_mem_insert_3 h_ev_injective_fixes
    have h_gamma_le_mul : κ ∈ unit_approximation_set D p 3 := ⟨h_kappa_witness.1, fun i j q' => (h_kappa_witness.2.1 i j q').trans (norm_monotone_divisibility q' (dvd_mul_right _ _)), h_kappa_witness.2.2⟩
    obtain ⟨_, hy, -⟩ := bs.integral_at_top.1
    obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := coefficient_true_branch.pair_height_add h_eigen_cond hy opaque_satisfies_relation_at_tau hI (eta_lt_quarter.map (ev_injective_second q))
    have h_pow_in_good_set : semiconj_map p θ ^ (nat_seq_to_real_seq * k) ∈ e.good_p_adic_elements := pow_mul (semiconj_map p θ) nat_seq_to_real_seq k ▸ eqv_scaling _ (J_fast_growing_bounds_algebraic _ ring_hom_eval).2 k
    have h_galois_2 := (gi.2 _ h_eta_ne_one).2.2 _ h_pow_in_good_set
    have triangular_action_conditions : 0 < q.1.1 * N := Nat.mul_pos q.1.2.pos coefficient_true_branch.1.1
    have dvd_map : ∀ a b c, a + b ≤ c → q.1.1 ^ a * 1 * N ^ b ∣ (q.1.1 * N) ^ c := fun a b c f => by
      rw [mul_one, mul_pow]
      exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have fx : ∀ m, 0 < m → ∀ v, ev_injective_second q η ^ m *ᵥ v = v → ev_injective_second q γ *ᵥ v = v := fun m m1 v f => by
      have h_lie_preserved := lie_condition_preserved_under_eval (J_fast_growing_bounds_algebraic _ (mem_set_pow_closed (sub h_eta_ne_one) m)).1 q
      have h_ev_pow_fixes : ev_injective_second q (η ^ m) *ᵥ h = h := map_pow (ev_injective_second q) η m ▸ exists_power_fixing (by
        rw [eta_eq_tau_inv_pow, map_mul, ← mulVec_mulVec, h_ev_injective_fixes, T.2 h 0 (by simp [ad_self_zero])]; simp) m
      refine (le_two_pow_T v).1 (z.equiv_extension_pointwise_iff (W := LinearMap.eqLocus (ev_injective_second q (η ^ m)).mulVecLin .id) (fun v (f : ev_injective_second q (η ^ m) *ᵥ v = v) =>
        (parabolic_automorphism_structure.commutator_x h_lie_preserved.2 h v).trans (by rw [h_ev_pow_fixes, f]; rfl)) (fun l p_adic_prime_nonzero v (f : ev_injective_second q (η ^ m) *ᵥ v = v) o => by_contra fun v0 => ?_) v (map_pow (ev_injective_second q) η m ▸ f :))
      replace f := congrArg norm f
      rw [eta_eq_tau_inv_pow, mat_of_sum.eq, mat_of_sum.symm.mul_pow, map_mul, ← mulVec_mulVec, matrix_entrywise_norm_bound_p_adic_valuation_galois_2.lift_map_ring_equiv_compat (matrix_eval_iff_entrywise_bound.1 ((modular_set_implies_condition h_gamma_le_mul q).1.pow m))
        (matrix_eval_iff_entrywise_bound.1 ((modular_set_implies_condition h_gamma_le_mul q).2.pow m)) (by rw [← map_mul, inv_apply_2 κ (approximation_subgroup_membership_from_level3 h_gamma_le_mul), map_one]), (T.pow m).2 v l o, norm_smul,
        mul_eq_right₀ (norm_ne_zero_iff.2 v0), norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne] at f
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m1.ne') (theta_nonzero_on_X ne)) p_adic_prime_nonzero f
    refine ⟨_, h_galois_2, ((r2 _ _).2 (mul_preservation_data _)).2.1 _ (.inl (mul_p_adic_valuation_galois_2_5 (P := P) _ _ ▸ ((r2 _ _).2 h_last_12).2.2 _ (sub h_pow_in_good_set))),
      h_eta_4.mul_left (Commute.pow_left (galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 (J_fast_growing_bounds_algebraic γ gamma_inv_map.1).1 fixed_point_mod_p).symm _), fun m m1 v v' f f' => ?_,
      matrix_eq_iff_componentwise.2 fun q' => coefficient_true_branch.span_implies (lie_condition_preserved_under_eval (J_fast_growing_bounds_algebraic _ (sub h_galois_2)).1 q') one_pos (pow_one (θ.map Rat.cast : sq_matrix D.n ℚ_[q'.1.1]) |>.symm ▸
        (eta_lt_quarter.mul_left ((Commute.refl _).pow_left _)).map (ev_injective_second q')), ?_, ?_⟩
    · have t : ∀ v, ev_injective_second q ((η * semiconj_map p θ ^ (nat_seq_to_real_seq * k)) ^ m) *ᵥ v = v → _ := fun v f => matrix_left_inverse m m1 v (by
        rwa [map_pow, map_mul, map_pow] at f)
      exact ad_ker_pairing_zero q lie_subalgebra_from_embedding t_is_divisible_by_p (t v f).1 (t v' f').1 (fx m m1 v (t v f).2) (fx m m1 v' (t v' f').2)
    · refine ((eta_eq_tau_inv_pow ▸ (T.evaluation_alg_hom_at_point z (A := cG * inverse_jacobian_column * (i + j)) fun l x x0 o => ?_).mul (element_integrality_from_set two_pow_le_ack_three h_gamma_le_mul).evaluation_alg_hom_at_point mat_of_sum).mul (h_total_degree_6.pow _).evaluation_alg_hom_at_point
        (eta_lt_quarter.pow_right _)).divisibility_lift_from_elements (dvd_map _ _ _ ?_) (pow_pos triangular_action_conditions _)
      · have := abs_le.1 (hb l x x0 o)
        have a1 := mul_nonneg (mul_nonneg cG.cast_nonneg i.cast_nonneg) (neg_le_iff_add_nonneg'.1 this.1)
        have a2 := mul_nonneg (mul_nonneg cG.cast_nonneg j.cast_nonneg) (sub_nonneg.2 this.2)
        push_cast
        linarith
      · rw [pow_one, mul_assoc 3, mul_assoc 3] at i_two_ge_one delta_x_expansion_sum
        exact_mod_cast (block_matrix_assembly _ i j _ (h2.trans_le ((Nat.le_mul_of_pos_right _ coefficient_true_branch.1.1).trans (Nat.le_mul_of_pos_right _ hp.out.pos)))
          i_two_ge_one delta_x_expansion_sum (Nat.mul_le_mul_left _ matrix_right_inverse)).up (j := cG + nat_seq_to_real_seq + abs_le_one_cases + main_result_step_three + countable_polynomial + main_result_final + main_classification_result + 3) (by omega)
    · obtain ⟨m, d⟩ := T.eigenvalue_scaling_integral_power (K.right_inverse_in_units_set two_pow_le_ack_three (K.target_set_mul_closed (mem_set_pow_closed (K.inverse_in_units_set two_pow_le_ack_three (sub sc_inv_lam_pow_le_one)).2 j) (mem_set_pow_closed (sub sc_inv_lam_pow_le_one) i)))
      exact ⟨_, ((eta_eq_tau_inv_pow ▸ d.mul (element_integrality_from_set two_pow_le_ack_three h_gamma_le_mul)).mul (h_total_degree_6.pow _)).divisibility_lift_from_elements (dvd_map _ _ _ le_rfl) (pow_pos triangular_action_conditions _)⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
