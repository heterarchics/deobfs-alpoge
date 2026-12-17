import Proofs.uniform_matrix_integrality
import Proofs.growth_bound_predicates_2
import Proofs.existence_bound_param
import Proofs.bounded_complexity_conjecture
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product toR_jacobian_eq up)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T (poly_eval_comp clear)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y v : vec_2 D.n ℝ} {T : ℝ}
theorem bounded_conjugation_existence_diophantine_bounded_representation (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (g : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds g) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (C : ℕ) => 0 < C ∧ ∀ σ ∈ symm_implies g, ∀ (𝒜 : Set (matrix_over g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds A) ∧ trace_JAJA (cast_to_complex σ) (int_matrix_to_real_matrix_quadratic_form_bounds A) ≤ ν) → cast_to_complex σ ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' 𝒜) → ∃ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g,
      (∀ i j, |cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, anti_commutes_with_J A → ∀ i j, (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * trace_JAJA (cast_to_complex σ) A := by
  obtain ⟨c, hc, gamma_existence_2⟩ := gamma_existence_2 g
  obtain ⟨a, ha, H⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.valuation_growth_bounds_2.existence_bound_nat_param matrix_quadratic_form_bounds.root_counting_bound_unconditional g hc
  obtain ⟨b, hb, H'⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.valuation_growth_bounds_2.Q_a_le_J matrix_quadratic_form_bounds.tau_plus_U_at_least_one_assertion g ha
  have m0 := lt_min ha hb
  obtain ⟨R, hR⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.ceiling_search (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
  obtain ⟨bad_reduction_condition, galois_root_adjoin, valuation_bounded_by_prime_power, asymptotic_height_bound⟩ : 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν nu_nonzero_parabolic h hs => ?_⟩
  obtain ⟨δ, r⟩ := gamma_existence_2 σ hσ
  have e := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma δ hσ
  obtain ⟨χ, x1, c0_prime_bound⟩ : ∃ χ : fin_g_coproduct g → ℝ, (∀ i, χ (.inl i) = ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im) ∧
    matrix_quadratic_form_bounds.p_adic_condition a (matrix_quadratic_form_bounds.neg_j_times_tau (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ _ _ _ _ m0 ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ Unit _ _ _ ha c0_prime_bound).1 _ m0 (min_le_left _ _))).2 _ _
    ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ Unit _ _ _ hb (H' _ _ c0_prime_bound).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, anti_commutes_with_J A → ∀ i j, χ i * (χ j)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) i j ^ 2 ≤ R * trace_JAJA (cast_to_complex σ) A := fun A s i j => by
    have n : trace_JAJA (cast_to_complex σ) A = trace_JAJA (cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ)) (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) := by
      rw [trace_JAJA, trace_JAJA, e, ← mul_assoc, trace_mul_comm _ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) (int_matrix_to_real_matrix_quadratic_form_bounds δ.1), inverse_representative_determinant_product, one_mul]
    have s' := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.conjugation_preserves_predicate δ s
    generalize int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = trace_JAJA (cast_to_complex σ) A by
      rw [n, trace_JAJA, ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.val_adjugate period_domain_axiom_holds_matrix_quadratic_form_bounds r.1 s', ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.action_tensor_product, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) asymptotic_height_bound).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have one_le_r_mul_nu : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le bad_reduction_condition nu_nonzero_parabolic
  have one_le_y_x : ∀ i, (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) _ _ = 0
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds, int_matrix_to_real_matrix_quadratic_form_bounds, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have integer_matrix_one : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left integer_matrix_one (mul_self_nonneg (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im)]
  have y2 : ∀ i, ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 galois_root_adjoin).trans (le_mul_of_one_le_right R.cast_nonneg nu_nonzero_parabolic))
  have h_zero_set_cover : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, one_le_y_x i⟩, by rw [(x1 i).2]; exact ⟨one_le_y_x i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |matrix_quadratic_form_bounds.multiplicative_map_preserves_nilpotent ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) galois_root_adjoin).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (one_le_y_x i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have shift_two := (le_mul_of_one_le_left (abs_nonneg _) valuation_bounded_by_prime_power).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) + matrix_quadratic_form_bounds.multiplicative_map_preserves_nilpotent ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ).map im)) i j) (matrix_quadratic_form_bounds.multiplicative_map_preserves_nilpotent ((matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left one_le_r_mul_nu R.cast_nonneg, mul_le_mul_of_nonneg_right bad_reduction_condition (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := c0_prime_bound.2.1 i
    have p2 := c0_prime_bound.2.1 j
    have matrix_right_inverse := k A s i j
    have := mul_le_mul (mul_le_mul (h_zero_set_cover i).2 (h_zero_set_cover j).1 p2.le (by positivity)) matrix_right_inverse (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * A * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) i j)]
variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q) {m : ℕ} {V : sq_matrix D.n ℤ} {R : Fin D.n → matrix_over g ℤ}
include h
omit h
theorem opaque_existence_theorem (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (combine_tori : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) : bounded_complexity_statement (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c q D _ l r τ B => ∃ m V R, bounded_representation_data l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), section_data D Z y → ∃ P δ, bounded_commutator_data D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, coefficient_true_branch⟩ := bounded_conjugation_existence_diophantine_bounded_representation gamma_existence_2 g
  obtain ⟨c, combine_tori⟩ := combine_tori n
  obtain ⟨e, e1, e2, g_inverse_lipschitz⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.exists_implies_eventually_at_top <| show ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e from ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 matrix_right_inverse h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := level_c_preservation h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have edge_valuation_dichotomy : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k kappa_injective => le_self_pow₀ (by linarith) kappa_injective.ne'
  have double_poly_map : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ e_base_sequence (by linarith) _).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))
  have q_bracket_bound : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((nat_le_power_of_two t _).trans (computable_pred_nat_le_computable_function_closure_5 t (Nat.le_succ _))))).trans ((p_ne_two_jet_integral_uniqueness t _).trans (computable_pred_nat_le_computable_function_closure_5 t g_inverse_lipschitz))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := computable_pred_nat_le_computable_function_closure_5 t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (nat_le_power_of_two t _).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)), double_poly_map.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    q_bracket_bound.trans l1⟩, fun y hy one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  obtain ⟨P, hP⟩ := (combine_tori D B n1 s1 matrix_right_inverse 3 Z y one_point_weighted_sum_probabilistic_independence_bounds).1
  replace hP : ∀ i, evaluation_norm_bound D y (int_to_real_matrix_map (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ computable_pred_nat_le_computable_function_closure_5 (hx ▸ t) e2)
  obtain ⟨Z', integer_matrix_one, total_scale⟩ := exists_commute h
  have span_of_pair : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := coefficient_true_branch _ (reindexed_product_function h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.span_implies h hy (P.1ᵀ i)
        refine ⟨(z.trace_JAJA h hy f1).1, (z.trace_JAJA h hy f1).2.trans ?_⟩
        have := bounded_pairwise_distance hy.1 (int_to_real_matrix_map (P.1ᵀ i))
        have := bounded_pairwise_distance hy.1 (int_to_real_matrix_map (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(integer_matrix_one A a).2.1, (trace_JAJA_eq_integer (reindexed_product_function h hy) (integer_matrix_one A a).2.1 ((total_scale y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (integer_matrix_one A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((total_scale y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := vector_decomposition_by_partition P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = int_matrix_to_real_matrix_quadratic_form_bounds V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, matrix_mul_cast_commutes _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((poly_eval_comp _ _ t).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (poly_eval_comp _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
