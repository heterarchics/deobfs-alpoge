import Proofs.involution_height_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
open NormedSpace (exp)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {x x' y u v : vec_2 D.n ℝ} {P P' γ : gl_int D.n} {T : ℝ}

theorem Z_satisfies_relation (hy : y ∈ D.X) (hu : u ∈ special_mu_set D.L) (d : 𝐐[D, y] (u - y) (u - y) < 2 / 3) : u ∈ D.X := by
  have p := X_mem_domain_of_L hy
  have C := matrix_entry_bound_conjTranspose hy
  obtain ⟨Y, a, z, b, t, e⟩ := eval_shift_hom p hu
  suffices k : z = y by
    rw [e, k]
    exact exp_ad_preserves_set Y hy
  obtain ⟨-, e1, e2, -⟩ := a.ex p
  have poly_size_bound : left_mult_conjugation D.L y *ᵥ z = z := t ▸ left_inverse_on_vector
  have unit_l_adic_element : exp (-ad D.L ℝ Y) *ᵥ z = witt_vector_twist D y u := by
    show _ = left_mult_conjugation D.L y *ᵥ u
    rw [e, ← poly_size_bound, mulVec_mulVec z (exp (ad D.L ℝ Y)), e1, ← mulVec_mulVec, trace_norm_weight p, poly_size_bound]
  have bu : exp (-ad D.L ℝ Y) *ᵥ u = z := by rw [e, mulVec_mulVec, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _), one_mulVec]
  have embed_to_r_vector := e2.posSemidef.dotProduct_mulVec_nonneg (u - z)
  rw [← mulVec_mulVec, mulVec_sub, bu, unit_l_adic_element] at embed_to_r_vector
  replace embed_to_r_vector := embed_to_r_vector.trans_eq (twisted_bilinear_form_eval y (u - z) (z - witt_vector_twist D y u)).symm
  replace poly_size_bound : witt_vector_twist D y z = z := poly_size_bound
  have matrix_right_inverse : 𝐐[D, y] u (witt_vector_twist D y u) = 𝐐[D, y] z z := by
    rw [cartan_involution_structure.twisted_bilinear_form_eval, cartan_involution_structure.twisted_bilinear_form_eval, C.sq, poly_size_bound, e]
    exact congrArg _ ((D_satisfies_property_2 D).iso Y z z)
  have matrix_left_inverse := C.twisted_form_theta_invariant z u
  have unit_shift_lemma := C.f_subadditivity_property (u - y) (witt_vector_twist D y (u - y))
  have pair_four_eq_neg_2 := C.f_subadditivity_property (u - z) (u - y)
  rw [poly_size_bound] at matrix_left_inverse
  rw [C.twisted_form_theta_invariant, map_sub (witt_vector_twist D y), show witt_vector_twist D y y = y from left_inverse_on_vector, sub_sub_sub_cancel_right] at unit_shift_lemma
  rw [sub_sub_sub_cancel_left] at pair_four_eq_neg_2
  generalize 𝐐[D, y] (u - y) (u - y) = δ at d unit_shift_lemma pair_four_eq_neg_2
  have K_difference_in_span : 𝐐[D, y] (y - z) (y - z) < 4 := by
    generalize 𝐐[D, y] (y - z) (y - z) = ε at pair_four_eq_neg_2 ⊢
    simp only [map_sub, LinearMap.sub_apply, C.twisted_form_theta_invariant, C.twisted_form_symmetric (witt_vector_twist D y u) u, C.twisted_form_symmetric u z] at embed_to_r_vector unit_shift_lemma pair_four_eq_neg_2
    linarith
  refine joint_condition_transfer p b t fun k => ?_
  obtain ⟨v, v0, k⟩ := exists_mulVec_eq_zero_iff.2 k
  rw [← ad_subtractive_simultaneous_diagonalization_lie, add_mulVec, ofNat_mulVec, pow_two, ← mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at k
  have bounded_isotropic_set_cardinality := C.has_transition (y - z) ⁅y - z, v⁆
  rw [show ⁅y - z, ⁅y - z, v⁆⁆ = _ from k, quadratic_form_scalar_homogeneity_filtration_weight_decomposition] at bounded_isotropic_set_cardinality
  have ackermann_7_realization := mul_le_mul_of_nonneg_left (C.has_transition (y - z) v) (C.twisted_form_nonneg (y - z))
  nlinarith [mul_lt_mul_of_pos_right (mul_self_lt_mul_self (C.twisted_form_nonneg _) K_difference_in_span) (C.p_inv_positive v0)]

theorem of_commute_condition {g : sq_matrix D.n ℝ} (H : ∀ u v : vec_2 D.n ℝ, g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆) : parabolic_automorphism_structure D.L g := fun u =>
  mulVec_injective (funext fun v => (mulVec_mulVec v _ _).symm.trans ((H u v).trans (mulVec_mulVec v _ _)))

theorem lift_to_set_member (H : parabolic_automorphism_structure D.L (gl_int_to_matrix_R ℝ γ)) (m : x ∈ D.X) (m' : gl_int_to_matrix_R ℝ γ *ᵥ x ∈ D.X) {M : ℕ} (c : congruent_mod_n M γ.1 1) : γ ∈ D.tag_of M :=
  Subgroup.subset_closure ⟨⟨fun a => mulVec_injective (funext fun b => int_cast_injective_main_reduction_assembly (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_mul_cast_commutes, ← bracket_cast_eq_ad_mulVec, ← bracket_cast_eq_ad_mulVec, matrix_mul_cast_commutes, matrix_mul_cast_commutes]
      exact H.commutator_x _ _)),
    Set.Subset.antisymm (Set.image_subset_iff.2 fun _ k => R.group_action_preserves_orbit_forward H (gl_int_to_matrix_R_inv γ).1 (X_mem_domain_of_L m) m' ((on_X_is_X m).ge k)) fun v k =>
      ⟨_, (on_X_is_X m).le (R.group_action_preserves_orbit_backward H (gl_int_to_matrix_R_inv γ).1 (X_mem_domain_of_L m) m' k), by rw [multiplicative_action_instance, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]⟩⟩, c⟩

theorem basis_change_action_on_standard_basis (i : Fin D.n) : gl_int_to_matrix_R ℝ (P' * P⁻¹) *ᵥ fin2_to_int_embedding P i = fin2_to_int_embedding P' i := by rw [← divisibility_mul_matrix_product, inv_mul_cancel_right]
theorem repr_invariance_under_change_of_basis (v : vec_2 D.n ℝ) (i : Fin D.n) : (fin2_to_int_embedding P').repr (gl_int_to_matrix_R ℝ (P' * P⁻¹) *ᵥ v) i = (fin2_to_int_embedding P).repr v i := by
  rw [lattice_basis_repr_eq_inv_mulVec, lattice_basis_repr_eq_inv_mulVec, mulVec_mulVec, ← gl_int_to_matrix_R_mul, inv_mul_cancel_left]

theorem change_of_basis_in_group (m : x ∈ D.X) (m' : x' ∈ D.X) (h1 : ∀ i j k, (fin2_to_int_embedding P').repr ⁅fin2_to_int_embedding P' i, fin2_to_int_embedding P' j⁆ k = (fin2_to_int_embedding P).repr ⁅fin2_to_int_embedding P i, fin2_to_int_embedding P j⁆ k)
    (h2 : ∀ i j, P'.1 i j % 3 = P.1 i j % 3)
    (h3 : 𝐐[D, x'] (gl_int_to_matrix_R ℝ (P' * P⁻¹) *ᵥ x - x') (gl_int_to_matrix_R ℝ (P' * P⁻¹) *ᵥ x - x') < 2 / 3) : P' * P⁻¹ ∈ D.tag_of 3 := by
  have k : ∀ i j, gl_int_to_matrix_R ℝ (P' * P⁻¹) *ᵥ ⁅fin2_to_int_embedding P i, fin2_to_int_embedding P j⁆ = ⁅fin2_to_int_embedding P' i, fin2_to_int_embedding P' j⁆ := fun i j =>
    (fin2_to_int_embedding P').ext_elem fun k => (repr_invariance_under_change_of_basis _ k).trans (h1 i j k).symm
  have H : parabolic_automorphism_structure D.L (gl_int_to_matrix_R ℝ (P' * P⁻¹)) := of_commute_condition fun u v => by
    rw [← (fin2_to_int_embedding P).sum_repr u, ← (fin2_to_int_embedding P).sum_repr v]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, mulVec_sum, mulVec_smul, k, basis_change_action_on_standard_basis]
  refine lift_to_set_member H m (Z_satisfies_relation m' (H.special_mu_set (gl_int_to_matrix_R_inv _).1 (X_mem_domain_of_L m)) h3) fun p q => ?_
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (h2 p k).symm) _

theorem finite_transversal {A ι : Type} [Fintype ι] (f : A → ι → ℝ) {N : ι → ℝ} (triangular_action_conditions : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) :
    ∃ s : Finset A, (s.card : ℝ) ≤ ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ s, ∀ i, |f a' i - f a i| < 1 := by
  classical
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, Nat.cast_zero.trans_le (Finset.prod_nonneg fun i _ => by linarith [triangular_action_conditions i]), fun a => isEmptyElim a⟩
  refine ⟨(Fintype.piFinset fun i => Finset.Icc (-(⌈N i⌉₊ : ℤ)) ⌈N i⌉₊).image (Function.invFun fun a i => ⌊f a i⌋),
    (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun a => ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_),
      fun i => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (Function.invFun_eq (f := fun a i => ⌊f a i⌋) ⟨a, rfl⟩) i)⟩⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    gcongr with i
    rw [Int.card_Icc, show ((⌈N i⌉₊ : ℤ) + 1 - -⌈N i⌉₊).toNat = 2 * ⌈N i⌉₊ + 1 by omega]
    push_cast
    linarith [Nat.ceil_lt_add_one (triangular_action_conditions i)]
  · have := abs_le.1 ((h a i).trans (Nat.le_ceil _))
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), by exact_mod_cast (Int.floor_le _).trans this.2⟩

theorem integers_separated_by_one {a b : ℝ} (p : ∃ m : ℤ, a = m) (q : ∃ m : ℤ, b = m) (h : |a - b| < 1) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro p q
  have : |a - b| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
theorem ad_orthogonality (t : 2 ≤ T) {r : ℝ} {i j : ℕ} (h : r ^ 2 ≤ T ^ i) (l : i ≤ j) : |r| ≤ T ^ j :=
  abs_le.2 (abs_le_of_sq_le_sq' (h.trans ((computable_pred_nat_le_computable_function_closure_5 t (by omega)).trans_eq (pow_mul T j 2))) (by positivity))
theorem square_power_bound (t : 2 ≤ T) {r : ℝ} {i : ℕ} (z : 0 ≤ r) (h : r ≤ T ^ i) : r ^ 2 ≤ T ^ (i + i) := (pow_two r).trans_le (product_le_pow_sum t h h z)
theorem product_power_bound_main_reduction_assembly (t : 2 ≤ T) (i : ℕ) {k l : ℕ} (h : k ≤ l) : (2 * T ^ i + 3) ^ k ≤ T ^ ((i + 3) * l) := by
  have a : 1 ≤ T ^ i := one_le_pow₀ (by linarith)
  have b : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two t 3
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ (i + 3) by rw [pow_add]; nlinarith) k).trans ?_
  rw [← pow_mul]
  exact computable_pred_nat_le_computable_function_closure_5 t (Nat.mul_le_mul_left _ h)

theorem limit_height_le_a (m : x ∈ D.X) {A : ℝ} (mem_A_zero_iff : 0 ≤ A) {R : Fin D.n → ℝ} (h : ∀ i, |R i * (fin2_to_int_embedding P).repr u i - R i * (fin2_to_int_embedding P).repr v i| < 1)
    (k : ∀ i, D.n ^ 2 * 𝐐[D, x] (fin2_to_int_embedding P i) (fin2_to_int_embedding P i) ≤ A * R i ^ 2) : 𝐐[D, x] (u - v) (u - v) ≤ A ∧ 𝐐[D, x] (v - u) (v - u) ≤ A := by
  refine (and_iff_left_of_imp fun a => ?_).2 ((Q_leq_hom_subgroup m (P := P) (A := A / D.n ^ 2) fun i => ?_).trans ?_)
  · rwa [← neg_sub, ← neg_one_smul ℝ, quadratic_form_scalar_homogeneity_filtration_weight_decomposition, neg_one_sq, one_mul]
  · have := (sq_lt_one_iff_abs_lt_one _).2 (h i)
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 i.pos) 2), map_sub, Finsupp.sub_apply]
    nlinarith [mul_le_mul_of_nonneg_left (k i) (sq_nonneg ((fin2_to_int_embedding P).repr u i - (fin2_to_int_embedding P).repr v i)),
      mul_le_mul_of_nonneg_left this.le mem_A_zero_iff]
  · by_cases z : (D.n : ℝ) ^ 2 = 0
    · rwa [z, zero_mul]
    · exact (mul_div_cancel₀ _ z).le

theorem bounded_quadratic_form_condition_main_reduction_assembly.restrict_upper (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) (l : D.n ≤ n) {j : ℕ} (h : 𝐐[D, x] v v ≤ T ^ j) (i : Fin D.n) :
    (fin2_to_int_embedding P).repr v i ^ 2 ≤ T ^ (j + exp_decay_factor n) := (U.restrict_upper s.1 v i).trans (product_le_pow_sum s.2.1 h ((s.dual_rep l).2 i) ((matrix_entry_bound_conjTranspose s.1).twisted_form_nonneg _))
theorem bounded_quadratic_form_condition_main_reduction_assembly.one_2 (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) (i : Fin D.n) : 𝐐[D, x] (fin2_to_int_embedding P i) (fin2_to_int_embedding P i) ≤ T ^ 1 := (s.2.2 i).trans_eq (pow_one T).symm
theorem bounded_quadratic_form_condition_main_reduction_assembly.scaled_y0 (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) (l : D.n ≤ n) (j : ℕ) (i : Fin D.n) : (T ^ j * (fin2_to_int_embedding P).repr x i) ^ 2 ≤ T ^ (j + j + (n + exp_decay_factor n)) :=
  (mul_pow _ _ 2).trans_le (product_le_pow_sum s.2.1 (square_power_bound s.2.1 (pow_nonneg (by linarith [s.2.1]) j) le_rfl)
    (s.restrict_upper l ((quadratic_form_bound_on_lattice (X_mem_domain_of_L s.1)).trans (nat_le_pow_main_reduction_assembly l s.2.1)) i) (sq_nonneg _))
theorem count_in_set (l : D.n ≤ n) (t : 2 ≤ T) {q : ℝ} (z : 0 ≤ q) (h : q ≤ T ^ 1) : D.n ^ 2 * q ≤ T ^ (n + n + 1) :=
  product_le_pow_sum t (square_power_bound t (Nat.cast_nonneg _) (nat_le_pow_main_reduction_assembly l t)) h z

def e2 (n : ℕ) : ℕ := (exp_decay_factor n + 3 * n + 2 + 3) * (3 * (n * (n * n)))
theorem zmod_char_group_homomorphism (l : D.n ≤ n) (t : 2 ≤ T) {A ι : Type} [Fintype ι] (x : A → vec_2 D.n ℝ) (P : A → gl_int D.n) (s : ∀ a, bounded_quadratic_form_condition_main_reduction_assembly D (x a) (P a) T)
    (f : A → ι → ℝ) {N : ι → ℝ} (triangular_action_conditions : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) : ∃ S : Finset A,
      (S.card : ℝ) ≤ T ^ e2 n * ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ S, P a' * (P a)⁻¹ ∈ D.tag_of 3 ∧ ∀ i, |f a' i - f a i| < 1 := by
  refine (finite_transversal (ι := (Fin 3 × Fin D.n × Fin D.n × Fin D.n) ⊕ ι) (fun a => Sum.elim (fun p =>
    ![(fin2_to_int_embedding (P a)).repr ⁅fin2_to_int_embedding (P a) p.2.1, fin2_to_int_embedding (P a) p.2.2.1⁆ p.2.2.2, ((P a).1 p.2.1 p.2.2.1 % 3 : ℤ),
      T ^ (n + 1) * (fin2_to_int_embedding (P a)).repr (x a) p.2.1] p.1) (f a)) (N := Sum.elim (fun _ => T ^ (exp_decay_factor n + 3 * n + 2)) N)
    (Sum.forall.2 ⟨fun _ => pow_nonneg (by linarith) _, triangular_action_conditions⟩) fun a => Sum.forall.2 ⟨fun ⟨c, i, j, k⟩ => ?_, h a⟩).imp fun S =>
      And.imp (le_trans' ?_) (forall_imp fun a => Exists.imp fun a' => And.imp_right fun k => ⟨?_, fun i => k (.inr i)⟩)
  · have C := matrix_entry_bound_conjTranspose (s a).1
    fin_cases c
    · exact ad_orthogonality t ((s a).restrict_upper l ((C.has_transition _ _).trans (product_le_pow_sum t ((s a).one_2 i) ((s a).one_2 j) (C.twisted_form_nonneg _))) k) (by omega)
    · have : |(P a).1 i j % 3| ≤ 2 := abs_le.2 (by omega)
      exact le_trans (b := 2) (show |(((P a).1 i j % 3 : ℤ) : ℝ)| ≤ 2 by exact_mod_cast this)
        (t.trans (le_self_pow₀ (by linarith) (by omega)))
    · exact ad_orthogonality t ((s a).scaled_y0 l _ i) (by omega)
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (product_power_bound_main_reduction_assembly t _ (by gcongr)) (Finset.prod_nonneg fun i _ => by linarith [triangular_action_conditions i])
  · refine change_of_basis_in_group (s a).1 (s a').1 (fun i j r => integers_separated_by_one (basis_repr_is_integer (lattice_closed_under_bracket (basis_vector_in_lattice i) (basis_vector_in_lattice j)) r) (basis_repr_is_integer (lattice_closed_under_bracket (basis_vector_in_lattice i) (basis_vector_in_lattice j)) r)
      (k (.inl (0, i, j, r)))) (fun i j => Int.cast_injective (integers_separated_by_one ⟨_, rfl⟩ ⟨_, rfl⟩ (k (.inl (1, i, j, j)))))
      ((limit_height_le_a (s a').1 (P := P a') (A := 1 / 2) (by norm_num) (R := fun _ => T ^ (n + 1)) (fun i => ?_) fun i => ?_).2.trans_lt
        (by norm_num))
    · rw [repr_invariance_under_change_of_basis]
      exact k (.inl (2, i, i, i))
    · have := count_in_set l t ((matrix_entry_bound_conjTranspose (s a').1).twisted_form_nonneg _) ((s a').one_2 i)
      linarith [sum_le_pow_succ t this this, show (T ^ (n + 1)) ^ 2 = T ^ (n + n + 1 + 1) by ring]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
