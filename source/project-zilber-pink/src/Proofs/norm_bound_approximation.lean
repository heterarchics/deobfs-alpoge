import Proofs.quadratic_form_cone_existence
import Proofs.matrix_bound_quadratic_form
import Proofs.phragmen_lindelof_decay
import Proofs.descent_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G.I
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U Filter Topology
open W (height_growth_structure p_adic_norm_formula irreducibility_and_nonzero)
open NormedSpace (exp)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl)
open scoped N.special_point_condition
open Complex hiding exp
open P (zero_mem_V)
open H (small_nats_distinct_mod_p_private weight_positive_phragmen_lindelof_decay membership_implies_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n}
theorem casted_element_in_set (property_downward : descent_approximation_framework.joint_property_prop) (s : irreducibility_and_nonzero D) {M : ℕ} (d : 3 ∣ M) (h : γ ∈ D.tag_of M) : γ.1.map (Int.castRingHom ℝ) ∈ height_growth_structure D := by
  choose A hA using fun i j => (Int.natCast_dvd_natCast.2 d).trans ((((field_property_instance D M).1 γ).1 h).2 i j)
  convert property_downward D (map_int_to_rat γ) 1 s ((field_property_instance D M).2 γ (membership_implies_condition h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [map_int_to_rat, Matrix.one_apply, this]) using 1
  exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem cutoff_function_def {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (h : T ≤ l * ‖j‖ ^ 2) (m : ℕ) : ‖1 / j ^ (2 * m)‖ * (l * ‖j‖ ^ 2) ^ m = l ^ m := by
  have : ‖j‖ ≠ 0 := fun z => by rw [z] at h; linarith
  rw [norm_div, norm_one, norm_pow, pow_mul, mul_pow]
  field_simp
theorem transpose_2 {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (q : T ≤ l * ‖j‖ ^ 2) {e ν m : ℕ} (k : e * (ν + 1) ≤ m) :
    ‖1 / j ^ (2 * m)‖ * ((l * ‖j‖ ^ 2) ^ e) ^ ν * (l * ‖j‖ ^ 2) ^ e ≤ l ^ m := by
  rw [← cutoff_function_def t q m, mul_assoc, ← pow_succ, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) k) (norm_nonneg _)
theorem affine_set {ι p : Type} {f : ι → p → ℤ} {j : ι → ℂ} {i₁ : ι} {T Λ : ℝ} {e ν m a ζ M : ℕ} (span_inclusion : ∀ (β : ι → ℝ) (F : ι → ℂ) (K : ℝ), 0 ≤ K →
    (∀ i, 1 ≤ β i ∧ (∀ q, |(f i q : ℝ)| ≤ β i) ∧ ‖F i‖ * β i ^ ν ≤ K) → ‖∑' i, F i‖ ≤ K * 2 ^ ζ) (t : 2 ≤ T)
    (s : Summable fun i => 1 / j i ^ (2 * m)) (h : ∀ i, T ≤ Λ * ‖j i‖ ^ 2 ∧ ∀ q, |(f i q : ℝ)| ≤ (Λ * ‖j i‖ ^ 2) ^ e ∧
      (M : ℤ) ∣ f i q - f i₁ q) (proper_subgroup_existence : Function.Injective f) (matrix_left_inverse : Λ * ‖j i₁‖ ^ 2 = T ^ a) (k : e * (ν + 1) ≤ m)
    (rational_cast_linear_maps : T ^ (a * m + ζ + 1 + 1) ≤ M) : ‖1 / j i₁ ^ (2 * m)‖ ≤ 2 * ‖∑' i, 1 / j i ^ (2 * m)‖ := by
  have unit_shift_lemma := cutoff_function_def t (h i₁).1 m
  have pair_four_eq_neg_2 := fun q => ((h i₁).2 q).1
  rw [matrix_left_inverse, ← pow_mul] at unit_shift_lemma pair_four_eq_neg_2
  have K_difference_in_span := product_le_pow_sum t (le_refl (T ^ (a * m))) (pow_le_pow_left₀ zero_le_two t ζ) (by positivity)
  replace K_difference_in_span := (sum_le_pow_succ t (sum_le_pow_succ t K_difference_in_span K_difference_in_span) (sum_le_pow_succ t K_difference_in_span K_difference_in_span)).trans rational_cast_linear_maps
  have bounded_isotropic_set_cardinality := (computable_pred_nat_le_computable_function_closure_5 t (Nat.mul_le_mul_left a ((Nat.le_mul_of_pos_right e ν.succ_pos).trans k))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := ζ) one_le_two))
  classical
  have ackermann_7_realization := span_inclusion _ (fun i => if i = i₁ then 0 else 1 / j i ^ (2 * m)) (‖1 / j i₁ ^ (2 * m)‖ / 2 / 2 ^ ζ) (by positivity) fun i =>
    ⟨one_le_pow₀ (by linarith [(h i).1]), fun q => ((h i).2 q).1, by
      split_ifs with q
      · rw [norm_zero, zero_mul]
        positivity
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (proper_subgroup_existence.ne q)
      have q_bracket_bound := Int.cast_mono (R := ℝ) (Int.le_abs_of_dvd (sub_ne_zero.2 hp) ((h i).2 p).2)
      rw [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at q_bracket_bound
      replace q_bracket_bound := q_bracket_bound.trans ((abs_sub _ _).trans (add_le_add ((h i).2 p).1 ((pair_four_eq_neg_2 p).trans bounded_isotropic_set_cardinality)))
      rw [div_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right (((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _)
        (pow_nonneg ((abs_nonneg _).trans ((h i).2 p).1) _)))).trans ((transpose_2 t (h i).1 k).trans unit_shift_lemma.ge)) (by positivity)
      linarith [show 0 ≤ T ^ (a * m) * 2 ^ ζ by positivity]⟩
  have ackermann_8_realization := norm_le_add_norm_add (1 / j i₁ ^ (2 * m)) (∑' i, if i = i₁ then 0 else 1 / j i ^ (2 * m))
  rw [← s.tsum_eq_add_tsum_ite i₁] at ackermann_8_realization
  rw [div_mul_cancel₀ _ (by positivity)] at ackermann_7_realization
  linarith
theorem finsupp_of_tuple {p q : Type} [Fintype p] [Fintype q] (Z : gl_int D.n → Matrix p q ℤ) {ν e r : ℕ} (l : Fintype.card (p × q) ≤ ν) {g : sq_matrix D.n ℂ}
    (j_sigma_mul_epsilon_sigma : ∀ γ γ', Z γ = Z γ' → D.twisted_determinant (g * integer_cast_bound_at_level D γ) = D.twisted_determinant (g * integer_cast_bound_at_level D γ')) {A : ℝ} (A1 : 1 ≤ A) (h : ∀ u ∈ D.X, ∃ Λ ≤ A * (1 + ‖u‖) ^ r,
      ∀ γ, preserves_structure D.L D.y₀ γ → 1 ≤ Λ * ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) u‖ ^ 2 ∧ abs_val_le_pow ((Z γ).map (Int.castRingHom ℝ)) ((Λ * ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) u‖ ^ 2) ^ e)) :
    B.nat_le_mul_bound g (3 ^ ν * A ^ (e * ν + 1)) ((r + 2) * (e * ν + 1)) := fun u mu => by
  obtain ⟨Λ, matrix_right_inverse, h⟩ := h u mu
  have s1 : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg _)
  generalize 1 + ‖u‖ = s at matrix_right_inverse s1 ⊢
  have kappa_injective := one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ (n := r) s1)
  have matrix_left_inverse : ∀ v : ℝ, 1 ≤ v → 3 ^ ν * (A * s ^ r * v ^ 2) ^ (e * ν + 1) ≤ 3 ^ ν * A ^ (e * ν + 1) * (s * v) ^ ((r + 2) * (e * ν + 1)) :=
    fun v v1 => by
      rw [pow_mul _ (r + 2), mul_assoc (3 ^ ν), ← mul_pow, mul_pow s, mul_assoc]
      gcongr <;> omega
  refine ⟨fun γ ia => ?_, fun v v1 S hs => ?_⟩
  · have pair_four_eq_neg_2 := matrix_left_inverse 1 le_rfl
    rw [one_pow, mul_one, mul_one] at pair_four_eq_neg_2
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 ((h γ ia).1.trans ?_)) (mul_le_mul_of_nonneg_right (((le_self_pow₀ kappa_injective
      (Nat.succ_ne_zero _)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))).trans pair_four_eq_neg_2) (norm_nonneg _))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (matrix_right_inverse.trans (le_self_pow₀ kappa_injective two_ne_zero)) (sq_nonneg _)
  have unit_shift_lemma := one_le_mul_of_one_le_of_one_le kappa_injective (one_le_pow₀ (n := 2) v1)
  choose! γ hγ using hs
  refine (nat_exp_growth_bound S (fun φ => Z (γ φ)) (fun φ a φ' a' q => (hγ φ a).2.1.trans ((congrArg (fun (F : vec_2 D.n ℝ → ℂ) (x : D.X) => F x.1)
    (j_sigma_mul_epsilon_sigma _ _ q)).trans (hγ φ' a').2.1.symm)) (one_le_pow₀ (n := e) unit_shift_lemma) fun φ a i j => ((h _ (hγ φ a).1).2 i j).trans (pow_le_pow_left₀
      (zero_le_one.trans (h _ (hγ φ a).1).1) (mul_le_mul matrix_right_inverse (pow_le_pow_left₀ (norm_nonneg _) (hγ φ a).2.2 2) (sq_nonneg _)
        (zero_le_one.trans kappa_injective)) _)).trans (le_trans ?_ (matrix_left_inverse v v1))
  rw [mul_comm (Fintype.card q), ← Fintype.card_prod, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) l) (pow_le_pow_right₀ unit_shift_lemma ((Nat.mul_le_mul_left _ l).trans (Nat.le_succ _)))
    (by positivity) (by positivity)
theorem zero_t {b : D.cone_data_approximation_admissibility} {x y k Y : vec_2 D.n ℝ} {g : sq_matrix D.n ℂ} (bound_iterated : special_direction_structure b x k) (teichmuller_lift_one_teichmuller_lift_aggregation : ad D.L ℝ k *ᵥ Y = Y) (t1 : D.structure_morphism_data (I • unit_conjugate Y) x y)
    (t2 : ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.structure_morphism_data (I • unit_conjugate (σ • Y)) x y) (g1 : ∀ z, D.filter_add_step D.y₀ * g * D.e2 (b.cone_vector z) = D.filter_add_step D.y₀ * g)
    (g2 : ‖D.twisted_determinant g x‖ ^ 2 = inner_product_of_Z_up D x) : ‖D.twisted_determinant g y‖ ^ 2 ≤ inner_product_of_Z_up D y * matrix_determinant_diophantine_approximation.t_pow_r_eq D y x := by
  obtain ⟨c, rfl⟩ : ∃ c, H.local_index_type b c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((bound_iterated.top Y).1 teichmuller_lift_one_teichmuller_lift_aggregation)
  replace t1 : N.is_fixed_point_condition D (H.G b c I) x y := by rw [H.G, H.exponential_linearity]; exact t1
  have hx := bound_iterated.mem.1
  have matrix_right_inverse := pow_le_pow_left₀ (norm_nonneg _) (H.norm_monotone_on_imaginary_axis hx (fun ζ z => H.analytic_continuation_imaginary_axis hx (by
    rw [H.G, H.exponential_linearity, show (I * ζ.im) • unit_conjugate (H.local_index_type b c) = I • unit_conjugate (ζ.im • H.local_index_type b c) from funext fun i => by simp [unit_conjugate, mul_assoc]]
    exact t2 _ z)) zero_le_one (show 1 ≤ 2 * I.im by simp)) 2
  have matrix_left_inverse := H.j_cocycle_multiplicative hx t1 g
  rw [show D.twisted_determinant (g * _) x = D.twisted_determinant g x by rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, ← mul_assoc, H.G, g1, data_bundle_almost_complex_lattice_automorphic.twisted_determinant]] at matrix_left_inverse
  rw [matrix_left_inverse, norm_mul, mul_pow] at g2
  rw [ofReal_one, mul_one] at matrix_right_inverse
  refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos (norm_pos_iff.2 (H.jacobian_nonzero_on_domain hx t1)) 2) (pow_pos (norm_pos_iff.2 (H.nonzero_phragmen_lindelof_decay hx t1)) 2))
  rw [← mul_assoc, g2, mul_mul_mul_comm, H.abs_le_one_cases hx t1, H.reduce_mod_n_eq_map hx t1, mul_left_comm, ← sq]
  exact mul_le_mul_of_nonneg_left matrix_right_inverse (weight_positive_phragmen_lindelof_decay hx).le

theorem x_eps_minus_p_factors (property_downward : descent_approximation_framework.joint_property_prop) (nu : ackermann_growth_bounds_3) (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (unit_valuation_one_implies_isometry : spectral_decomposition_property_matrix_determinant_diophantine_approximation) (submatrix_2 : domain_structural_conditions) (n : ℕ) : ∃ c k : ℕ, 0 < k ∧ ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → irreducibility_and_nonzero D →
    ∃ Φ : ℕ → vec_2 D.n ℝ → ℝ, ∀ T M y x h, pure_shimura_bounds_composite_structure D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.symplectic_change_of_basis M k E ∧
      1 ≤ 2 * (p_adic_norm_formula D k E y * √(matrix_determinant_diophantine_approximation.t_pow_r_eq D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, unit_valuation_one_implies_isometry⟩ := unit_valuation_one_implies_isometry n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  obtain ⟨c₂, swap_flag⟩ := existence_of_kernel_matrix scalar_mul_preserves_valuation n ν c₁
  obtain ⟨a, e, co⟩ := index_type_constructor nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, span_inclusion⟩ := sum_bound_bounded_arithmetic_instances_2
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  have m1 : 2 * (ν * ν) + (c' + 1) ≤ m := hm ▸ Nat.le_mul_of_pos_left _ e.succ_pos
  have double_poly_map : (e + 1) * (2 * (ν * ν) + 1) ≤ m := hm ▸ Nat.mul_le_mul_left _ (by omega)
  refine ⟨(a + 1 * n * 2) * m + ζ * (ν * ν) + 1 + 1, 2 * m, by omega, fun D l sp => ?_⟩
  obtain ⟨C₀, C1, block_extract_lower_right⟩ := uniform_quadratic_bound D
  refine ⟨fun T u => (T ^ a * ((C₀ * (1 + ‖u‖) ^ 2) ^ (1 * n)) ^ 2 / inner_product_of_Z_up D u) ^ m * 2 ^ (ζ * (ν * ν)), fun T M y x h S block_matrix_type rational_cast_linear_maps => ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := existence_of_approximating_polynomial S
  have hx := K.1
  have t := K.2.1
  obtain ⟨s, τ, κ, Y, theta_specialization, teichmuller_lift_one_teichmuller_lift_aggregation, t1, t2⟩ := H.sq_implies hx S.pt.2.2.1
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := (unit_valuation_one_implies_isometry D l T 1 y x h s τ κ one_pos S theta_specialization).2.2.1
  obtain ⟨p1, p2⟩ := theta_proportionality one_pos S theta_specialization
  obtain ⟨g, N, height_bound_implications, g1, g2, period_domain_implies_product_expansion⟩ := mem_open_map_mul lie_algebra_property_instance lie_instance H.property_N small_nats_distinct_mod_p_private D b x _ bound_iterated
  have N2 := height_bound_implications.trans l
  have choice_q_H_pi_bound : Fintype.card (Fin N → Fin D.n) ≤ ν := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hν]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right n.succ_pos N2)
  obtain ⟨d, W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩ := swap_flag D T N _ x P b.N l N2 choice_q_H_pi_bound K k_leq_R_bound
  obtain ⟨d0, wK, delta_x_expansion_sum, period_domain_implies_product_expansion⟩ := period_domain_implies_product_expansion d W W_cubed_zero W_Ex_zero_if_EE_eigen h_val_eq_max
  have m_divisible_by_three : Fintype.card (Fin d × (Fin N → Fin D.n)) ≤ ν * ν := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul w_of_EE_identity choice_q_H_pi_bound
  have pt : ∀ u ∈ D.X, ∀ (F : sq_matrix D.n ℝ) (Q : gl_int D.n) L ℓ γ, preserves_structure D.L D.y₀ γ → (∀ j, 𝐐[D, u] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) →
      abs_val_le_pow L ℓ → 0 ≤ ℓ → (W * t_pow_r_eq (Fin N) γ.1).map (Int.castRingHom ℝ) * (t_pow_r_eq (Fin N) F * L) =
        (W * t_pow_r_eq (Fin N) γ.1).map (Int.castRingHom ℝ) * t_pow_r_eq (Fin N) (gl_int_to_matrix_R ℝ Q) →
      T ≤ T ^ a * ℓ ^ 2 / inner_product_of_Z_up D u * ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) u‖ ^ 2 ∧ abs_val_le_pow ((W * t_pow_r_eq (Fin N) γ.1 * t_pow_r_eq (Fin N) Q.1).map (Int.castRingHom ℝ))
        ((T ^ a * ℓ ^ 2 / inner_product_of_Z_up D u * ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) u‖ ^ 2) ^ (e + 1)) := fun u mu F Q L ℓ γ ia hF hL p_adic_prime_nonzero eL => by
    obtain ⟨σ, p, k, R, h_prime_order, ad_scaling_real_extended, rk, eval_poly_mv_at, hR, e1, e2, g_inverse_lipschitz⟩ := period_domain_implies_product_expansion u mu γ ia
    replace eL := (Matrix.map_mul.trans (congrArg _ (coefficient_map_commutes _ Q.1))).trans eL.symm
    have cr : ∀ A : Matrix (Fin d) (Fin N → Fin D.n) ℤ, (A.map (Int.castRingHom ℝ)).map ofRealHom = A.map (Int.castRingHom ℂ) :=
      fun A => Matrix.ext fun _ _ => ofReal_intCast _
    exact co D T x P N d _ l N2 choice_q_H_pi_bound w_of_EE_identity d0 K w_of_WEx_identity _ F p k L R ℓ σ _ _ u mu hF hL p_adic_prime_nonzero (weight_positive_phragmen_lindelof_decay mu) h_prime_order ad_scaling_real_extended rk eval_poly_mv_at hR (P_cast_injective_on_matrices (P_cast_injective_on_matrices W_Ex_zero_if_EE_eigen γ) Q)
      (by rw [eL, e1, Matrix.smul_mul, Matrix.mul_assoc _ _ L])
      (by rw [← cr, eL, Matrix.map_mul, cr, e2, Matrix.smul_mul, Matrix.mul_assoc _ _ L, Matrix.mul_assoc R, ← Matrix.map_mul]) g_inverse_lipschitz
  have j_sigma_mul_epsilon_sigma : ∀ γ γ' Q : gl_int D.n, W * t_pow_r_eq (Fin N) γ.1 * t_pow_r_eq (Fin N) Q.1 = W * t_pow_r_eq (Fin N) γ'.1 * t_pow_r_eq (Fin N) Q.1 →
      D.twisted_determinant (g * integer_cast_bound_at_level D γ) = D.twisted_determinant (g * integer_cast_bound_at_level D γ') := fun γ γ' Q e => funext fun u => (delta_x_expansion_sum _ _ 1 (by
    have := congrArg (·.map (Int.castRingHom ℂ) * t_pow_r_eq (Fin N) (Q⁻¹.1.map (Int.castRingHom ℂ))) e
    simp only [Matrix.map_mul, coefficient_map_commutes, Matrix.mul_assoc, height_inv_le, mul_one] at this
    exact this.trans (one_smul _ _).symm) u).trans (one_mul _)
  have combined_gauge_map := fun u (mu : u ∈ D.X) γ ia => (q_selfadjoint_factorization (T := 0) (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L mu)) (by simp)).elim fun F q => q.elim fun F' q =>
    q.elim fun _ q => pt u mu F 1 _ _ γ ia (one_is_bounded_ratio q.1 q.2.1) (submatrix_bound_from_full (block_extract_lower_right u mu).1.2.1 N2 (scaled_matrix_bound (block_extract_lower_right u mu).1 q.2.1)) (by positivity)
      (by rw [← constant_kronecker_product_multiplicative, ← mul_assoc, q.1, one_mul])
  have T1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨ι, γ, i₁, h_gamma_lt, h_intro_104, h_size_bound_6, congruent_implies_div⟩ := final_property small_nats_distinct_mod_p_private submatrix_2 M (k := 2 * m) (finsupp_of_tuple _ m_divisible_by_three (fun _ _ => j_sigma_mul_epsilon_sigma _ _ 1) (r := 2 * (1 * n * 2 + c₀))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) T1) (one_le_pow₀ (n := 1 * n * 2 + c₀) C1)) fun u mu => ⟨_, by
      have kappa_injective := (nu D l u mu _ zero_mem_V).2.2.1
      rw [matrix_determinant_diophantine_approximation.t_pow_r_eq, A.bilinear_form_basepoint_one small_nats_distinct_mod_p_private mu, quadratic_form_at_basepoint small_nats_distinct_mod_p_private, norm_one, one_pow, div_one, mul_one] at kappa_injective
      refine (div_le_iff₀ (weight_positive_phragmen_lindelof_decay mu)).2 ((le_mul_of_one_le_right (by positivity) (kappa_injective.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one ((quadratic_form_equals_bilinear _ _).ge.trans' ((matrix_entry_bound_conjTranspose zero_mem_V).twisted_form_nonneg _))) (block_extract_lower_right u mu).2 _) (weight_positive_phragmen_lindelof_decay mu).le))).trans_eq ?_)
      generalize 1 + ‖u‖ = s
      ring, fun γ ia => (combined_gauge_map u mu γ ia).imp_left T1.trans⟩) (by omega)
  have proper_subgroup_existence : ∀ Q : gl_int D.n, Function.Injective fun i (p : Fin d × (Fin N → Fin D.n)) =>
      (W * t_pow_r_eq (Fin N) (γ i).1 * t_pow_r_eq (Fin N) Q.1) p.1 p.2 := fun Q i j q => h_intro_104 i j (j_sigma_mul_epsilon_sigma _ _ Q (Matrix.ext fun a b => congrFun q (a, b)))
  refine ⟨_, h_size_bound_6, ?_, fun u mu => ?_⟩
  swap
  · have q := fun i => combined_gauge_map u mu _ (membership_implies_condition (h_gamma_lt i))
    have o := fun i => one_le_pow₀ (n := e + 1) (T1.trans (q i).1)
    exact span_inclusion _ _ _ _ _ _ _ m_divisible_by_three (proper_subgroup_existence 1) (pow_nonneg (div_nonneg (mul_nonneg (pow_nonneg T.cast_nonneg _) (sq_nonneg _)) (weight_positive_phragmen_lindelof_decay mu).le) _)
      fun i => ⟨o i, fun p => (q i).2 p.1 p.2,
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (o i)) _)) (o i)).trans (transpose_2 t (q i).1 double_poly_map)⟩
  clear combined_gauge_map block_extract_lower_right nu co swap_flag unit_valuation_one_implies_isometry period_domain_implies_product_expansion w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen h_val_eq_max h_size_bound_6
  have eval_mv_poly_map := S.pt.2.2.2
  rw [← eval_mv_poly_map] at t1
  have hy := t1.1
  have gy := weight_positive_phragmen_lindelof_decay hy
  obtain ⟨χ, hχ⟩ := eigenvector_on_annihilator (p := Fin d) (κ := Fin N) p1
  have re : uniformly_expressible_family D (exp (ad D.L ℝ h)) := exp_ad_preserves_data_structure D h
  have matrix_right_inverse : ‖D.twisted_determinant g y‖ ^ 2 = Real.exp χ ^ 2 * inner_product_of_Z_up D y := by
    have matrix_right_inverse := congrArg norm (delta_x_expansion_sum ((exp (ad D.L ℝ h)).map ofRealHom) 1 (Real.exp χ) (by
      rw [← coefficient_map_commutes, C_ratio_one, Matrix.mul_one, show W.map (Int.castRingHom ℂ) = (W.map (Int.castRingHom ℝ)).map ofRealHom from
        Matrix.ext fun _ _ => (ofReal_intCast _).symm, ← Matrix.map_mul, show _ * t_pow_r_eq _ _ = Real.exp χ • W.map (Int.castRingHom ℝ) from
        funext fun k => eigenvector_of_matrix_exponential (congrFun (hχ _ wK) k)]
      exact Matrix.ext fun _ _ => ofReal_mul _ _) x)
    have matrix_left_inverse := A.jacobian_norm_measure_invariance re hx
    rw [show D.twisted_determinant (g * Matrix.map _ ofRealHom) x = _ from A.bilinear_form_group_action_transform re hx g, ← eval_mv_poly_map, norm_mul, norm_mul, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos χ).le] at matrix_right_inverse
    rw [← eval_mv_poly_map] at matrix_left_inverse
    refine mul_right_cancel₀ (weight_positive_phragmen_lindelof_decay hx).ne' ?_
    generalize ‖real_part_of_2i_mu D _ x‖ = J, ‖D.twisted_determinant g y‖ = j, ‖D.twisted_determinant g x‖ = i at matrix_right_inverse matrix_left_inverse g2
    linear_combination (inner_product_of_Z_up D y * (j * J + Real.exp χ * i)) * matrix_right_inverse - j ^ 2 * matrix_left_inverse + Real.exp χ ^ 2 * inner_product_of_Z_up D y * g2
  obtain ⟨F, F', δ, f1, f2, l_fixes_vector_c⟩ := q_selfadjoint_factorization (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hx)) (adjoint_anti_commute (X_mem_domain_of_L hx) ((pp_membership_iff (X_mem_domain_of_L hx)).1 S.pt.2.2.1))
  have sp := fun i => pt y hy (exp (ad D.L ℝ h) * F) P (diagonal (fun I => if ∑ j, δ (I j) < χ then 0 else Real.exp (-∑ j, δ (I j))) *
    t_pow_r_eq (Fin N) (F' * gl_int_to_matrix_R ℝ P)) (Real.exp (-χ) * T ^ (1 * n)) _ (membership_implies_condition (h_gamma_lt i)) (fun j => by
      rw [← mulVec_mulVec, eval_mv_poly_map, quadratic_form_invariance_under_group re.1, one_is_bounded_ratio f1 f2]) (fun I J => by
      rw [diagonal_mul, abs_mul]
      refine mul_le_mul ?_ (submatrix_bound_from_full t N2 (scaled_matrix_bound K f2) I J) (abs_nonneg _) (Real.exp_pos _).le
      split_ifs with q
      exacts [abs_zero.trans_le (Real.exp_pos _).le, (Real.abs_exp _).trans_le (Real.exp_le_exp.2 (neg_le_neg (not_lt.1 q)))])
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg T.cast_nonneg _)) (by
      rw [show t_pow_r_eq (Fin N) (gl_int_to_matrix_R ℝ P) = t_pow_r_eq (Fin N) F * t_pow_r_eq (Fin N) (F' * gl_int_to_matrix_R ℝ P) by rw [← constant_kronecker_product_multiplicative, ← mul_assoc, f1, one_mul],
        show exp (ad D.L ℝ h) * F = F * diagonal fun i => Real.exp (δ i) by
          rw [l_fixes_vector_c, ← inv_eq_right_inv f1, Matrix.exp_conj _ _ (.of_mul_eq_one _ f1), Matrix.exp_diagonal, inv_eq_right_inv f1, mul_assoc,
            mul_eq_one_comm.1 f1, mul_one, Pi.exp_def, Real.exp_eq_exp_ℝ],
        constant_kronecker_product_multiplicative F, show t_pow_r_eq (Fin N) (diagonal _) = _ from diagonal_product_formula _, Matrix.map_mul, coefficient_map_commutes]
      simp only [← Matrix.mul_assoc]
      refine congrArg (· * _) (Matrix.ext fun a I => ?_)
      rw [mul_diagonal, mul_diagonal, ← Real.exp_sum]
      split_ifs with q
      · exact (mul_zero _).trans (low f1 l_fixes_vector_c hχ (fun w m μ l z a => annihilator_invariance (p2 μ l z a) m) wK (casted_element_in_set property_downward sp block_matrix_type (h_gamma_lt i)) a I q).symm
      · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have matrix_left_inverse : T ^ a * (Real.exp (-χ) * T ^ (1 * n)) ^ 2 / inner_product_of_Z_up D y * ‖D.twisted_determinant (g * integer_cast_bound_at_level D (γ i₁)) y‖ ^ 2 = T ^ (a + 1 * n * 2) := by
    rw [(congruent_implies_div y hy).1, matrix_right_inverse, Real.exp_neg, pow_add, pow_mul _ _ 2]
    clear * - gy
    field_simp
  have cg : ∀ i, (W * t_pow_r_eq (Fin N) (γ i).1 * t_pow_r_eq (Fin N) P.1).map (Int.castRingHom (ZMod M)) =
      (W * t_pow_r_eq (Fin N) P.1).map (Int.castRingHom (ZMod M)) := fun i => by
    rw [Matrix.map_mul, Matrix.map_mul, coefficient_map_commutes, show (γ i).1.map (Int.castRingHom (ZMod M)) = Matrix.map 1 (Int.castRingHom (ZMod M)) from
      Matrix.ext fun a b => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((((field_property_instance D M).1 _).1 (h_gamma_lt i)).2 a b)).symm, ← coefficient_map_commutes,
      C_ratio_one, ← Matrix.map_mul, Matrix.mul_one, ← Matrix.map_mul]
  have ackermann_7_realization := affine_set (span_inclusion _ _ _ _ · · · m_divisible_by_three (proper_subgroup_existence P)) t (congruent_implies_div y hy).2.of_norm (fun i => ⟨(sp i).1, fun p => ⟨(sp i).2 p.1 p.2,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((cg i₁).trans (cg i).symm) p.1) p.2)⟩⟩) (proper_subgroup_existence P) matrix_left_inverse double_poly_map
      (by exact_mod_cast rational_cast_linear_maps)
  have height_zero_real : 0 ≤ matrix_determinant_diophantine_approximation.t_pow_r_eq D y x := div_nonneg (mul_pos gy (weight_positive_phragmen_lindelof_decay hx)).le (sq_nonneg _)
  have ackermann_9_realization : 0 < ‖D.twisted_determinant g y‖ ^ 2 := matrix_right_inverse ▸ mul_pos (pow_pos (Real.exp_pos χ) 2) gy
  rw [p_adic_norm_formula, mul_comm 2 m, pow_mul (inner_product_of_Z_up D y), pow_mul (matrix_determinant_diophantine_approximation.t_pow_r_eq D y x), Real.sqrt_sq (pow_nonneg gy.le _), Real.sqrt_sq (pow_nonneg height_zero_real _), mul_assoc,
    ← mul_pow, ← mul_assoc, mul_comm m 2]
  refine le_trans ?_ (mul_le_mul ackermann_7_realization (pow_le_pow_left₀ ackermann_9_realization.le (zero_t bound_iterated teichmuller_lift_one_teichmuller_lift_aggregation t1 t2 g1 g2) m)
    (pow_nonneg ackermann_9_realization.le _) ((norm_nonneg _).trans ackermann_7_realization))
  rw [(congruent_implies_div y hy).1, norm_div, norm_one, norm_pow, pow_mul, one_div_mul_cancel (pow_pos ackermann_9_realization m).ne']

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G.I
