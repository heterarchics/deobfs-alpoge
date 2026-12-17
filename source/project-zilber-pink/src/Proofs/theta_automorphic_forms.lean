import Proofs.embedded_subgroup_embedding

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.signed_divisors
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial theta_series_lie_algebra.siegel_parabolic_covering
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem automorphic_form_additivity {Γ : Subgroup (multiplicative_submultiplicative g)} {f f' : triplet_structure g → (Fin g → ℂ) → ℂ} (h : jacobi_form_conditions Γ k m f) (h' : jacobi_form_conditions Γ k m f') :
    jacobi_form_conditions Γ k m (f + f') := by
  refine ⟨h.holo.add h'.holo, fun γ a τ b z => ?_, fun τ b z x y => ?_, fun γ c c0 => ?_⟩
  · simp only [Pi.add_apply, h.inv γ a τ b, h'.inv γ a τ b, mul_add]
  · show f τ _ + f' τ _ = _ * (f τ z + f' τ z)
    rw [h.cross_rel τ b, h'.cross_rel τ b, mul_add]
  · obtain ⟨C, hC⟩ := h.bdd γ c c0
    obtain ⟨C', hC'⟩ := h'.bdd γ c c0
    refine ⟨C + C', fun τ a b z => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (hC τ a b z) (hC' τ a b z)

theorem automorphic_form_finset_sum {Γ : Subgroup (multiplicative_submultiplicative g)} {ι : Type} (s : Finset ι) {f : ι → triplet_structure g → (Fin g → ℂ) → ℂ}
    (h : ∀ i ∈ s, jacobi_form_conditions Γ k m (f i)) : jacobi_form_conditions Γ k m (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => automorphic_form_additivity)
    ⟨differentiableOn_const 0, by simp, by simp, fun _ _ _ => ⟨0, by simp⟩⟩ h

theorem theta_single_zero_eval (μ : neighborhood_structure (n + 1) ℚ) (t : ℂ) : weighted_trace μ (t • single 0 0 1) = exp_decay_factor (μ 0 0 * t) := by
  rw [weighted_trace, Matrix.mul_smul, trace_smul, trace_mul_single]
  simp [mul_comm]

theorem theta_constant_function_zero : theta_log_map (1 : Fin n → ℂ) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [theta_log_map, diagonal_apply]

theorem decomposition_theta_automorphic_forms (p : parameter_triple g n) : reindexed_product_function p = reindexed_product_function (p.1, p.2.1, 1) + corner_pair g (theta_log_map p.2.2) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [reindexed_product_function, corner_pair, theta_constant_function_zero, Matrix.add_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem shifted_formula (μ : neighborhood_structure (n + 1) ℚ) (α : Fin n → ℕ) (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) : weighted_trace μ (theta_log_map y) = ∏ j, y j ^ α j := by
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [weighted_trace, theta_log_map, trace, diag_apply, mul_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add, Matrix.map_apply, h, exp_decay_factor, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [← exp_log (hy j), ← exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem theta_shifted_lattice_transformation (H : derivation_basis_structure) {γ : multiplicative_submultiplicative (g + (n + 1))} {γ₀ : multiplicative_submultiplicative g} {l : fin_g_coproduct g → ℤ} {κ} (d : structure_block_decomposition γ γ₀ (matrix_map_subtype n l) κ) {τ : triplet_structure g}
    (hτ : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) {s : triplet_structure (n + 1)} (hs : s.IsSymm) : multiplicative_action_instance γ.1 (scaled_y0 τ (matrix_map_subtype n v) s) =
      scaled_y0 (multiplicative_action_instance γ₀.1 τ) (matrix_map_subtype n (toR (omega_is_good γ₀.1) *ᵥ v + fun i => (l i : ℝ))) (s + real_cast_bound_at_level (map_to_real_x κ) +
        (-(alternating_bilinear_form_siegel_parabolic_covering (fun i => (l i : ℝ)) (toR (omega_is_good γ₀.1) *ᵥ v) : ℂ)) • single 0 0 1) := by
  have e : map_to_real_x (nat_matrix_to_int (matrix_map_subtype n l)) = matrix_map_subtype n fun i => (l i : ℝ) := by
    rw [nat_matrix_to_int, map_to_real_x, hankel_matrix_map_commutes _ Int.cast_zero, hankel_matrix_map_commutes _ Rat.cast_zero]
    simp
  rw [H.action_preserves_structure hτ _ hs d, coprimality_of_Z_up, e, hankel_matrix_mul_vector, hankel_matrix_additive, make_tuple, Matrix.mul_assoc, Matrix.mul_assoc, hankel_matrix_mul_vector (J _ _), hankel_matrix_mul_vector (J _ _),
    transposed_hankel_product_is_scalar, transposed_hankel_product_is_scalar, add_assoc]
  congr 2
  have := alternating_bilinear_form_antisymmetry (fun i => (l i : ℝ)) (toR (omega_is_good γ₀.1) *ᵥ v)
  rw [alternating_bilinear_form_siegel_parabolic_covering] at this
  rw [this, alternating_bilinear_form_siegel_parabolic_covering]
  ext i j
  simp only [real_cast_bound_at_level, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp
  ring

theorem automorphic_form_from_extended_lattice (H : derivation_basis_structure) (coefficient_true_branch : quadratic_form_norm_bound_matrix_quadratic_form_bounds) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) (l : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} {tower_fixed_subgroup : Subgroup (multiplicative_submultiplicative (g + (n + 1)))}
    (ex : ∀ γ₀ ∈ Γ, ∀ x : fin_g_coproduct g → ℤ, ∃ γ ∈ tower_fixed_subgroup, structure_block_decomposition γ γ₀ (matrix_map_subtype n x) 0) {μ : neighborhood_structure (n + 1) ℚ} {u : triplet_structure (g + (n + 1)) → ℂ}
    (h : growth_condition_siegel_parabolic_covering M (2 * k) μ u) (i : structure_involution_properties tower_fixed_subgroup k u) (hm : μ 0 0 = m) : jacobi_form_conditions Γ k m fun τ z => u (reindexed_product_function (τ, z, 1)) := by
  have doubly_stochastic_map : ∀ τ ∈ symm_implies g, ∀ (v : fin_g_coproduct g → ℝ) (t : ℂ),
      u (scaled_y0 τ (matrix_map_subtype n v) (0 + t • single 0 0 1)) = exp_decay_factor (m * t) * u (scaled_y0 τ (matrix_map_subtype n v) 0) := fun τ a v t => by
    rw [H.additive_in_weights a _ isSymm_zero, h.idx _ (H.lift_zero_mem a _ isSymm_zero) _ (scalar_single_is_symm_siegel_parabolic_covering_2 t), theta_single_zero_eval, hm, Rat.cast_natCast]
  have e0 : exp_decay_factor 0 = 1 := by simp [exp_decay_factor]
  have successor_index_selector : ∀ τ ∈ symm_implies g, ∀ v, alg_hom_rename m (fun τ z => u (reindexed_product_function (τ, z, 1))) τ v = u (scaled_y0 τ (matrix_map_subtype n v) 0) := fun τ a v => by
    rw [alg_hom_rename, theta_shift_identity_siegel_parabolic_covering, theta_constant_function_zero, doubly_stochastic_map τ a, mul_right_comm, ← add_mul_single_index_vector_analyticity, add_neg_cancel, e0, one_mul]
  have law : ∀ γ₀ ∈ Γ, ∀ (x : fin_g_coproduct g → ℤ), ∀ τ ∈ symm_implies g, ∀ v,
      u (scaled_y0 (multiplicative_action_instance γ₀.1 τ) (matrix_map_subtype n (toR (omega_is_good γ₀.1) *ᵥ v + fun i => (x i : ℝ))) 0) =
        exp_decay_factor (m * (alternating_bilinear_form_siegel_parabolic_covering (fun i => (x i : ℝ)) (toR (omega_is_good γ₀.1) *ᵥ v) : ℝ)) * ((den γ₀.1 τ).det ^ k * u (scaled_y0 τ (matrix_map_subtype n v) 0)) := by
    intro γ₀ a x τ b v
    obtain ⟨γ, p, d⟩ := ex γ₀ a x
    have := i γ p _ (H.lift_zero_mem b (matrix_map_subtype n v) isSymm_zero)
    rw [H.denominator_determinant_invariant d, H.proj_left_inverse b _ isSymm_zero, theta_shifted_lattice_transformation H d b v isSymm_zero,
      show (0 : triplet_structure (n + 1)) + real_cast_bound_at_level (map_to_real_x (0 : neighborhood_structure (n + 1) ℚ)) = 0 by ext; simp [real_cast_bound_at_level, map_to_real_x],
      doubly_stochastic_map _ (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ b)] at this
    rw [← this, ← mul_assoc, ← add_mul_single_index_vector_analyticity, mul_neg, add_neg_cancel, e0, one_mul]
  refine ((decomposition_preserved_under_polynomial_op g).2 Γ k m _).2 ⟨h.jet_implies.comp (f := fun (p : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) i j =>
    reindexed_product_function (Matrix.of p.1, p.2, (1 : Fin n → ℂ)) i j) (Differentiable.differentiableOn (differentiable_pi.2 fun i =>
      differentiable_pi.2 fun j => ?_)) fun p a => (pi_single_rational_in_subring H decomposition_preserved_under_polynomial_op (p := (Matrix.of p.1, p.2, 1))
        ⟨a, fun _ => one_ne_zero⟩).1, fun γ a τ b v => ?_, fun τ b v x => ?_, fun γ c c0 => ?_⟩
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have col_dot_symm : ∀ a b, Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => matrix_map_subtype n p.2 a b := fun a b => by
      refine Fin.cases ?_ (fun b => ?_) b
      · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.2 a
        fun_prop
      · exact differentiable_const (0 : ℂ)
    simp only [reindexed_product_function, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.1 i j
      fun_prop
    · exact col_dot_symm i j
    · exact col_dot_symm j i
    · exact differentiable_const (theta_log_map 1 i j)
  · have := law γ a 0 τ b v
    rw [show (fun i => (((0 : fin_g_coproduct g → ℤ) i : ℤ) : ℝ)) = 0 by funext i; simp, add_zero, alternating_bilinear_form_siegel_parabolic_covering, zero_dotProduct, ofReal_zero,
      mul_zero, e0, one_mul] at this
    rw [successor_index_selector _ (poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ b), successor_index_selector τ b, this]
  · have := law 1 Γ.one_mem x τ b v
    have d1 : den (1 : multiplicative_submultiplicative g).1 τ = 1 := by
      ext i j
      simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, one_apply]
    rw [poly_q.gl_rep_one H.choice_q_H_pi_bound, show toR (omega_is_good (1 : multiplicative_submultiplicative g).1) = 1 by ext i j; simp [toR, omega_is_good, one_apply, apply_ite], one_mulVec, d1,
      det_one, one_pow, one_mul] at this
    rw [successor_index_selector τ b, successor_index_selector τ b, this, alternating_bilinear_form_siegel_parabolic_covering]
  · obtain ⟨C, C0, b⟩ := h.extract_witness_from_existential_bounded_field_degree_framework
    choose D hD using fun x : separating_model_data g M => coefficient_true_branch g (fun i => ((x i : ℕ) : ℚ) / M) c c0
    obtain ⟨γ', d⟩ := H.existence_of_theta γ (0 : is_product_function g (n + 1) ℤ) isSymm_zero fun i j => ⟨0, by simp [nat_matrix_to_int]⟩
    refine ⟨C * ‖D‖ ^ (2 * k), fun τ t embed_to_r_vector v => ?_⟩
    have a := poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ t
    have t0 := H.lift_zero_mem t (0 : is_product_function g (n + 1) ℝ) isSymm_zero
    have n0 := H.norm_ratio_identity_parabolic_decomposition l d.h_fixes_low_vectors t0 k
    rw [H.tau_projection_commutes_with_action d t0, H.denominator_determinant_invariant d, H.proj_left_inverse t _ isSymm_zero] at n0
    have n1 : ‖rational_theta_series M τ‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
      (hD x _ t embed_to_r_vector).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
    rw [successor_index_selector _ a]
    refine (b _ (H.lift_zero_mem a _ isSymm_zero)).trans ?_
    rw [H.representative_s_projection a _ isSymm_zero, H.proj_left_inverse a _ isSymm_zero, theta_zero_matrix, norm_one, mul_one, n0, mul_comm (‖_‖ ^ k),
      ← mul_assoc]
    gcongr

def state_machine_mono (n d : ℕ) : Set (neighborhood_structure (n + 1) ℚ) := {μ | μ.IsSymm ∧ μ 0 0 = d / 2 ∧ ∀ j : Fin n, ∃ a : ℕ, μ j.succ j.succ = a / 2}

theorem half_integer_matrices_nonempty : orthogonal_idempotent_decomposition_spectral_decomposition_core (state_machine_mono n) := by
  refine ⟨⟨isSymm_zero, by simp, fun _ => ⟨0, by simp⟩⟩, fun i j a x b y => ⟨x.1.add y.1, ?_, fun l => ?_⟩⟩
  · rw [Matrix.add_apply, x.2.1, y.2.1, Nat.cast_add, add_div]
  · obtain ⟨p, hp⟩ := x.2.2 l
    obtain ⟨q, hq⟩ := y.2.2 l
    exact ⟨p + q, by rw [Matrix.add_apply, hp, hq, Nat.cast_add, add_div]⟩

theorem uniform_degree_homogeneity (H : derivation_basis_structure) (bound_iterated : germ_valuation_axioms) (G : good_function_structure_probabilistic_independence_bounds g M c 𝒯) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g (n + 1) M 𝒯) (D : cell_lifting_data g (n + 1) M (sub_zero_one n)) :
    ∃ d₀ m₀ : ℕ, (∀ i, (fun T => D.θ T i) ∈ exists_bounded_solution_with_divisibility g M d₀ (state_machine_mono n m₀)) ∧
      ∀ (s : ℂ) x, monomial_two_var D.α (s • x) = s ^ d₀ • monomial_two_var D.α x := by
  have : ∀ (o : optional_ordered_pair (n + 1)) i, ∃ a : ℕ, fin_enum_to_poly_ring o i * fin_enum_to_poly_ring o i = a := fun o i => by
    rcases o with _ | p
    · exact ⟨0, by simp [fin_enum_to_poly_ring]⟩
    · simp only [fin_enum_to_poly_ring, Option.elim]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose approx_norm norm_sq_le_bound using this
  obtain ⟨d₀, m₀, h⟩ : ∃ d₀ m₀ : ℕ, ∀ i, ∑ x ∈ (D.α i).support, D.α i x = d₀ ∧
      ∑ x ∈ (D.α i).support, D.α i x * approx_norm x.1 0 = m₀ := by
    rcases isEmpty_or_nonempty (Fin D.n) with e | ⟨⟨i₀⟩⟩
    · exact ⟨0, 0, fun i => e.elim i⟩
    refine ⟨_, _, fun i => ⟨(D.hom i i₀).1, Nat.cast_injective (R := ℚ) (a₂ := ∑ x ∈ (D.α i₀).support,
      D.α i₀ x * approx_norm x.1 0) ?_⟩⟩
    have := (D.hom i i₀).2 _ (Submodule.mem_span_singleton_self _)
    have e : ∀ y : Fin (n + 1) → ℚ, y ⬝ᵥ (single 0 0 1 : neighborhood_structure (n + 1) ℚ) *ᵥ y = y 0 * y 0 := fun y => by
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
    simpa only [Finsupp.sum, e, norm_sq_le_bound, Nat.cast_sum, Nat.cast_mul] using this
  refine ⟨d₀, m₀, fun i => ?_, fun s x => funext fun i => ?_⟩
  · have := finprod_preserves_growth_class half_integer_matrices_nonempty (D.α i).support fun x _ => pow_preserves_growth_class half_integer_matrices_nonempty ((co_is_approximation H bound_iterated G graded_alg_hom_iterated x).shifted_set (Q := state_machine_mono n (approx_norm x.1 0))
      ⟨Matrix.IsSymm.ext fun a b => by simp [siegel_parabolic_covering.filter_mul_step, mul_comm], by simp [siegel_parabolic_covering.filter_mul_step, norm_sq_le_bound], fun j => ⟨approx_norm x.1 j.succ, by
        simp [siegel_parabolic_covering.filter_mul_step, norm_sq_le_bound]⟩⟩) (D.α i x)
    simp only [mul_one, (h i).1, (h i).2] at this
    convert this using 1
    funext T
    simp [cell_lifting_data.θ, monomial_two_var, Finsupp.prod]
  · simp only [monomial_two_var, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, (h i).1]

theorem zero_locus_correspondence_theta_automorphic_forms (H : derivation_basis_structure) (st : power_existence_for_subgroups) (coefficient_true_branch : quadratic_form_norm_bound_matrix_quadratic_form_bounds) (bound_iterated : germ_valuation_axioms) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) (G : good_function_structure_probabilistic_independence_bounds g M c 𝒯) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g (n + 1) M 𝒯)
    (D : cell_lifting_data g (n + 1) M (sub_zero_one n)) {Γ : Subgroup (multiplicative_submultiplicative g)} {tower_fixed_subgroup : Subgroup (multiplicative_submultiplicative (g + (n + 1)))} (hP : ∀ γ ∈ tower_fixed_subgroup, fixes_low_vectors γ)
    (ex : ∀ γ₀ ∈ Γ, ∀ x : fin_g_coproduct g → ℤ, ∃ γ ∈ tower_fixed_subgroup, structure_block_decomposition γ γ₀ (matrix_map_subtype n x) 0) {h : triplet_structure (g + (n + 1)) → ℂ} (hh : h ∈ F.theta_specialization D.θ) :
    ∃ f ∈ jacobi_forms_set Γ n, ∀ p ∈ convex_set_univ g n, f p = 0 ↔ ∃ γ ∈ tower_fixed_subgroup, h (multiplicative_action_instance γ.1 (reindexed_product_function p)) = 0 := by
  classical
  obtain ⟨k, P, hom, -, rfl⟩ := hh
  obtain ⟨d₀, m₀, t1, t2⟩ := uniform_degree_homogeneity H bound_iterated G graded_alg_hom_iterated D
  obtain ⟨e, e0, holds_quadratic_form_packing_bounds⟩ := wt H st G.compatible_structure_canonical_family (θ := co (r := n + 1) M) fun T t x => co_none_eq bound_iterated t x
  obtain ⟨S, hS⟩ := graded_alg_hom_iterated.fin
  have w := pow_preserves_growth_class half_integer_matrices_nonempty (homogeneous_eval_preserves_growth_class half_integer_matrices_nonempty t1 hom) (2 * e)
  rw [mul_assoc] at w
  obtain ⟨j, Φ, a, b, d⟩ := norm_exp_lam_k H G.compatible_structure_canonical_family hP (Γ₁ := star_preserves_lie_bracket g (n + 1) M) (finite_coset_selection S.finite_toSet fun γ m =>
    ((hS γ (hP γ m)).2).imp fun _ x => ⟨x.1, x.2.2⟩) half_integer_matrices_nonempty w fun γ m T t => by
      obtain ⟨m1, double_poly_map⟩ := (graded_alg_hom_iterated.mem γ).1 m
      obtain ⟨s, -, hs⟩ := double_poly_map T t
      have : eval (s ^ d₀ • monomial_two_var D.α (co M T)) P = (s ^ d₀) ^ k * eval (monomial_two_var D.α (co M T)) P :=
        poly_q.aeval_homogeneous_scaling_rank_dimension_growth hom (RingHom.id ℂ) (s ^ d₀) _
      change eval (monomial_two_var _ _) P ^ _ = _ * eval (monomial_two_var _ _) P ^ _
      rw [pow_mul _ e, ← holds_quadratic_form_packing_bounds γ m1 double_poly_map T t s hs, hs, t2, this]
      ring
  obtain ⟨s, u, x, rfl⟩ := split H hP a (fun μ h => h.1) b
  have : ∀ μ : neighborhood_structure (n + 1) ℚ, ∃ α : Fin n → ℕ, μ ∈ s → ∀ j, μ j.succ j.succ = α j / 2 := fun μ => by
    by_cases m : μ ∈ s
    · choose α hα using (x μ m).1.2.2
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun k => absurd k m⟩
  choose α hα using this
  refine ⟨_, ⟨_, j * (e * (k * m₀)), s.image α, fun a => ∑ μ ∈ s.filter fun μ => α μ = a, fun τ z => u μ (reindexed_product_function (τ, z, 1)),
    fun a _ => automorphic_form_finset_sum _ fun μ m => automorphic_form_from_extended_lattice H coefficient_true_branch decomposition_preserved_under_polynomial_op G.compatible_structure_canonical_family ex (x μ (Finset.mem_filter.1 m).1).2.1
      (x μ (Finset.mem_filter.1 m).1).2.2 (by
        rw [(x μ (Finset.mem_filter.1 m).1).1.2.1]
        push_cast
        ring), rfl⟩, fun p hp => Iff.trans (Eq.congr_left ?_) ((d _ (pi_single_rational_in_subring H decomposition_preserved_under_polynomial_op hp).1).trans (by simp [e0.ne']))⟩
  rw [Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to fun μ m => Finset.mem_image_of_mem α m]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ m => ?_
  obtain ⟨m1, rfl⟩ := Finset.mem_filter.1 m
  rw [decomposition_theta_automorphic_forms p, (x μ m1).2.1.idx _ (pi_single_rational_in_subring H decomposition_preserved_under_polynomial_op (p := (p.1, p.2.1, 1)) ⟨hp.1, fun _ => one_ne_zero⟩).1 (theta_log_map p.2.2)
    (isSymm_diagonal _), shifted_formula μ _ (hα μ m1) hp.2, mul_comm]

end theta_series_lie_algebra.signed_divisors
