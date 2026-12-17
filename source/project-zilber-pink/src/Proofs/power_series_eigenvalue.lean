import Proofs.eigenvector_intertwining
import Proofs.integral_closure_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.linear_embedding_extension
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q Filter Topology
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open Lie (is_good_transform)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : approx_condition_A} {E : period_domain_seminorm_axiom_bundle s D} {q c : sq_matrix s.s.N ℂ} {x y : vec_2 D.n ℝ} {Z a z : vec_2 s.s.N ℂ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l}
  {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ} {N M : ℕ} {θ : sq_matrix D.n ℚ} {K : IntermediateField ℚ ℂ} {g : matrix_degree_bounded.tale_data_structure C s.s K N} {ξ : g.R →+* ℂ}
open W (bounded_integral_element_conjecture_hypothesis_coercions)
open p_adic_quotient_completion (integral_monotone_bound integral_add_strict anti_commute_lift integral_of_nonneg_bound)

theorem fixed_point_membership (ch : almost_complex_lattice_automorphic.N.arc_relation_property) (p : analytic_path_structure s E 0 y) (e : E *ᵥ unit_conjugate y = c_i_nonzero s)
    (h : ∀ Z, main_arithmetic_geometry_results s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) : a = 0 := by
  have G := h_mu_property s
  have h : ∀ Z, main_arithmetic_geometry_results s.H s.μ ⊤ Z → matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ ex s.H Z *ᵥ a = 0 := fun Z l => funext fun i => by
    rw [matrix_mv_polynomial_entries, mulVec_diagonal]; split_ifs with b <;> simp [h Z l i, *]
  have lo : ∀ v, main_arithmetic_geometry_results s.H s.μ ⊤ (matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ v) := fun v => fixed_vector_implies (by rw [mulVec_mulVec, matroid_structure_entropy_decomposition_determinant_4]) fun _ _ => trivial
  have pm : ∀ v : vec_2 s.s.N ℂ, vector_weight_support s.H {w | w ⬝ᵥ s.μ ≤ -1} v → matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ v = v := fun v b => Z_is_fixed_vector (Λ := ⊤) fun i e =>
    ⟨le_antisymm (b i e) (abs_le.1 (G.w i)).1, trivial⟩
  have du : ∀ u, (∀ Z, main_arithmetic_geometry_results s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ u = 0) → ad s.H.L ℂ u * matrix_mv_polynomial_entries s.H s.μ ℂ = 0 ∧
      matrix_mv_polynomial_entries s.H (-s.μ) ℂ * ad s.H.L ℂ u = 0 := fun u b => by
    have c : ad s.H.L ℂ u * matrix_mv_polynomial_entries s.H s.μ ℂ = 0 := Matrix.ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, b _ (lo _), neg_zero, zero_mulVec]
    exact ⟨c, transpose_eq_zero.1 (((isUnit_iff_isUnit_det _).2 G.k).mul_left_eq_zero.1 (by
      rw [transpose_mul, mul_assoc, transpose_sign_identity, ← mul_assoc, ad_transpose_anti_commute, neg_mul, mul_assoc, c, mul_zero, neg_zero]))⟩
  have downward_map : weight_diagonal_matrix s.H s.μ ℂ = matrix_mv_polynomial_entries s.H (-s.μ) ℂ - matrix_mv_polynomial_entries s.H s.μ ℂ := by
    rw [weight_diagonal_matrix, matrix_mv_polynomial_entries, matrix_mv_polynomial_entries, diagonal_sub]
    refine congrArg _ (funext fun i => ?_)
    have := abs_le.1 (G.w i)
    rcases (by omega : s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1) with b | b | b <;> simp [b]
  have h0 := h 0 fun _ b => (b rfl).elim
  rw [le_exp_sub_one, one_mulVec] at h0
  have h1 : ∀ Z, main_arithmetic_geometry_results s.H s.μ ⊤ Z → matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 ∧ ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => by
    have b := h Z l
    have b' := h _ (neg_z_preserves_property l)
    rw [← pm _ ((hypothesis_structure_nonzero_weights.lo l).map_submodule_by_linear ((hypothesis_structure_nonzero_weights.lo l).map_submodule_by_linear (T := {w | w ⬝ᵥ s.μ ≤ 1}) (U := {w | w ⬝ᵥ s.μ ≤ 0}) (x := a) (fun i _ => (abs_le.1 (G.w i)).2)
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 1) => (add_dotProduct u v s.μ).trans_le (by omega))
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 0) => (add_dotProduct u v s.μ).trans_le (by omega))]
    simp only [ex, ad_negation_simultaneous_diagonalization_lie, neg_sq, add_mulVec, mulVec_add, one_mulVec, h0, neg_mulVec, mulVec_neg, smul_mulVec, mulVec_smul,
      Ring.inverse_eq_inv'] at b b'
    rw [pow_two, ← mulVec_mulVec] at b b'
    exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • (b - b'), by linear_combination (norm := module) b + b'⟩
  have h2 : ∀ Z', main_arithmetic_geometry_results s.H s.μ ⊤ Z' → ∀ Z, main_arithmetic_geometry_results s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z' *ᵥ a = 0 := fun Z' l' Z l => by
    have b := (h1 _ (low_add_decompose l l')).2
    rw [ad_additive_adjoint_structure_constants, add_mulVec, add_mulVec, mulVec_add, mulVec_add, (h1 Z l).2, (h1 Z' l').2, L.twisted_discriminant Z' Z, G.ad_orthogonality l' l, ad_zero_simultaneous_diagonalization_lie, zero_mulVec] at b
    linear_combination (norm := module) (2 : ℂ)⁻¹ • b
  have h3 : matrix_mv_polynomial_entries s.H (-s.μ) ℂ *ᵥ a = 0 := G.ad_injective_via_dot_product fun v => by
    obtain ⟨b, b'⟩ := du _ (h2 _ (lo v))
    have := ad_trace_bilinear_form (L := s.H.L) (ad s.H.L ℂ (matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ v) *ᵥ a) G.h
    rw [G.ad_h_maps_to_mu, downward_map, mul_sub, b, sub_zero, trace_mul_comm, b', trace_zero, ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, ad_skew_orthogonality, neg_neg, ad_antisymmetric_simultaneous_diagonalization_lie, G.ad_h_maps_to_mu, downward_map,
      sub_mulVec, h0, sub_zero, mulVec_neg, dotProduct_neg, neg_eq_zero, dot_product_symmetry, mulVec_mulVec, ← transpose_sign_identity, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, matroid_structure_entropy_decomposition_determinant_4] at this
    rwa [dot_product_symmetry]
  have a0 : vector_weight_support s.H {w | w ⬝ᵥ s.μ = 0} a := fun i b => by
    have := congrFun (show weight_diagonal_matrix s.H s.μ ℂ *ᵥ a = 0 by rw [downward_map, sub_mulVec, h0, h3, sub_zero]) i
    simpa [weight_diagonal_matrix, mulVec_diagonal, b] using this
  have h4 : ∀ Z, main_arithmetic_geometry_results s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => (pm _ ((hypothesis_structure_nonzero_weights.lo l).map_submodule_by_linear a0
    fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ = 0) => (add_dotProduct u v s.μ).trans_le (by omega))).symm.trans (h1 Z l).1
  obtain ⟨S, u⟩ := (frame_at_zero_iff.1 p).2.1
  refine (u.twisted_eval_hom a).symm.trans ((u.ker _).2 fun x m => ?_)
  obtain ⟨l, b⟩ := p_adic_lift_bound ch p e m
  generalize E *ᵥ D.co y x = Z at l b
  have b := fixed_vector_implies (Λ := ⊤) (le_R_implies_le_E.1 (frame_at_zero_iff.1 (neg_Z_equiv.2 b)).2.2) fun _ _ => trivial
  have b : ad s.H.L ℂ a *ᵥ (c_i_nonzero s - (ex s.H (-Z) * E) *ᵥ unit_conjugate x) = 0 := by
    rw [← Z_is_fixed_vector (μ := -s.μ) (Λ := ⊤) fun i e => ⟨a0.ad.map_submodule_by_linear (U := {w | w ⬝ᵥ (-s.μ) = -1}) (T := {w | w ⬝ᵥ (-s.μ) = -1}) (fun i e => (b i e).1)
      (fun u (b : _ = _) v (c : _ = _) => show _ = _ by rw [add_dotProduct, c, dotProduct_neg, b]; rfl) i e, trivial⟩, mulVec_mulVec,
      (du a h4).2, zero_mulVec]
  rw [mulVec_sub, c_i_nonzero, mulVec_smul, ad_antisymmetric_simultaneous_diagonalization_lie, G.ad_h_maps_to_mu, downward_map, sub_mulVec, h0, h3, sub_zero, neg_zero, smul_zero, zero_sub, neg_eq_zero,
    ← mulVec_mulVec, ← show ex s.H (-Z) *ᵥ a = a by simp [ex, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h4 _ (neg_z_preserves_property l)],
    ← parabolic_automorphism_structure.commutator_x (G.ex_mul_vec_eq_id (neg_z_preserves_property l)).1.2, (mulVec_injective_of_isUnit (G.ex_mul_vec_eq_id (neg_z_preserves_property l)).1.1).eq_iff' (mulVec_zero _)] at b
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, u.as, ad_antisymmetric_simultaneous_diagonalization_lie, b, neg_zero, mulVec_zero]
theorem condition_from (p : analytic_path_structure s E 0 y) : cone_image_property s ⊤ 0 y ⊤ E := by
  have z : cast_vec_int_to_rat (0 : vec_2 D.n ℤ) = 0 := funext fun _ => Int.cast_zero
  obtain ⟨S, u⟩ := (frame_at_zero_iff.1 p).2.1
  refine ⟨⟨⟨p.1, fun _ _ _ _ => trivial, L.mem_real_span_top⟩, trivial, fun _ _ => by rw [z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec], fun a _ h b _ => h b trivial, 0,
    trivial, fun _ _ => trivial⟩, p, Set.ext fun v => ⟨fun _ _ _ => trivial, fun _ => ⟨_, ⟨by
      rw [show (fun i => ((0 : vec_2 D.n ℤ) i : ℂ)) = 0 from funext fun _ => Int.cast_zero, ad_zero_simultaneous_diagonalization_lie, zero_mulVec], fun x _ => ?_⟩, u.twisted_eval_hom v⟩⟩⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ _)]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, L.mem_real_span_top, funext fun j => by
    simp only [unit_conjugate, Pi.single_apply]; split_ifs <;> simp⟩)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
theorem le_pow_monotone (u : a ≤ X ^ i) (l : i ≤ j) : a ≤ X ^ j := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem sum_le_pow_succ (u : a ≤ X ^ i) (v : b ≤ X ^ j) : a + b ≤ X ^ (i + j + 1) := by
  have := le_pow_monotone h u (Nat.le_add_right i j)
  have := le_pow_monotone h v (Nat.le_add_left j i)
  rw [pow_succ]; nlinarith [pow_pos (show 0 < X by linarith) (i + j)]
omit h in
theorem intertwining_pow (a0 : 0 ≤ a) (u : a ≤ X ^ i) : a ^ j ≤ X ^ (i * j) := pow_mul X i j ▸ pow_le_pow_left₀ a0 u j
end
theorem rational_num_bound (c₁ c₂ c₃ : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => le_pow_monotone h (intertwining_pow (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (sum_le_pow_succ h (u.trans_eq (pow_one X).symm) (sum_le_pow_succ h (sum_le_pow_succ h (v.trans_eq (pow_one X).symm) w) (intertwining_pow (by positivity)
      (sum_le_pow_succ h (sum_le_pow_succ h (v.trans_eq (pow_one X).symm) (sum_le_pow_succ h (sum_le_pow_succ h (intertwining_pow n.cast_nonneg w) (intertwining_pow n.cast_nonneg w)) (intertwining_pow n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem index_type_constructor {S : zeta_measure_structure} (property_R_monotone : lie_adjugation_intertwining.main_claim_60_from S) (main_result_S : lie_adjugation_intertwining.prop_step_bound_10_to_30) (triple_y_one_one_y_inv : orbit_local_density_condition) (block_index_injection : coefficient_integrality_bound) (fl : existence_of_power_series_solutions) (option_eval_selector : weight_bound_on_solution_coefficients) (cr : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D)
    (g : matrix_degree_bounded.tale_data_structure (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : ∃ c₂ : ℕ, ∀ ξ y (E : period_domain_seminorm_axiom_bundle s D) k η U t Λ
    (q c : sq_matrix s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.is_pull_family ξ y E → (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → cone_image_property s U t y Λ (q * E) → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → is_good_transform s.H.L q → strict_weight_vanishing s.H s.μ q →
    multiplier_structure D D n θ → transpose_2 θ y = y → E * le_pow_base_bound θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : vec_2 s.s.N (MvPowerSeries (Fin (evaluate_group_homomorphism_at_point s Λ)) ℂ), main_arithmetic_geometry_results s.H s.μ ⊤ W ∧ main_arithmetic_geometry_results s.H s.μ ⊤ W' ∧ main_arithmetic_geometry_results s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      strict_weight_vanishing s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ strict_weight_vanishing s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → bounded_rational_scaling (X ^ c₂) ((W i).coeff ν) ∧ bounded_rational_scaling (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, property_R_monotone⟩ := property_R_monotone D cr
  obtain ⟨c₂, main_result_S⟩ := main_result_S D cr
  obtain ⟨c₄, c0, nu⟩ := rational_num_bound c₁ c₂ c₃
  choose ce block_index_injection using fun d => block_index_injection d 3
  choose matrix_conjugate option_eval_selector using fun d => option_eval_selector D _ s K N g d 3 fd
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * matrix_conjugate d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de q_bracket_bound pm_identity hk f e x1 c0_prime_bound n0_times_c0_cubed_bound => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on q_bracket_bound pm_identity hk f e
  obtain ⟨w_of_EE_identity, w_of_WEx_identity, -⟩ := triple_y_one_one_y_inv D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := theta_nonvanishing_and_ratio on
  have eta_pos := ho.1
  have kappa_injective : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have span_of_pair : 2 ≤ X := by linarith
  have span_of_bilinear_pair : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n span_of_pair (add_nonneg kappa_injective eta_pos) x1 c0_prime_bound n0_times_c0_cubed_bound
  have p := hk.1
  have property_R_monotone := property_R_monotone y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← w_of_WEx_identity] at property_R_monotone
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → bounded_rational_scaling ((X ^ c₄) ^ (ce (evaluate_group_homomorphism_at_point s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (evaluate_group_homomorphism_at_point s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, poly_q, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain⟩ := property_R_monotone (fun i => .X (J (finSuccEquiv _ i))) hi ho (strong_implies_weak_condition A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (right_inv_2 hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := iff_integral_extension_automorphism.1 hk; ⟨A, B, a, b⟩⟩ (main_result_S y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := gaussian_sum_period_domain _ (w_of_EE_identity ⟨_, scalar_multiple_q_submodule_and_formal_series l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, power_series_solution_structure (d := evaluate_group_homomorphism_at_point s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine integral_monotone_bound (block_index_injection _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (span_of_pair.trans span_of_bilinear_pair) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans poly_q).trans nu)
      (fun μ => ?_) (fun i => integral_monotone_bound ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono (lie_adjoint_and_bilinear_forms μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (evaluate_group_homomorphism_at_point s Λ) + 1)) ^ matrix_conjugate (evaluate_group_homomorphism_at_point s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * matrix_conjugate d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * matrix_conjugate d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have option_eval_selector := fun ψ W => option_eval_selector (evaluate_group_homomorphism_at_point s Λ) _ ξ ψ W ((span_of_pair.trans span_of_bilinear_pair).trans (le_self_pow₀ (by linarith) (ce (evaluate_group_homomorphism_at_point s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨integral_monotone_bound (option_eval_selector _ _ m (fun j => key (.inl j)) i ν d) b,
    integral_monotone_bound (option_eval_selector _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem relation_B_unique {A : Type} [CommRing A] (G : hypothesis_structure_nonzero_weights s.H s.μ A) {k : sq_matrix s.s.N A} {Z Z' : vec_2 s.s.N A} (a : weight_condition_and_lattice_diff s.H ⊤ k) (l : main_arithmetic_geometry_results s.H s.μ ⊤ Z)
    (l' : main_arithmetic_geometry_results s.H s.μ ⊤ Z') (f : strict_weight_vanishing s.H s.μ (ex s.H (-Z) * k)) (f' : strict_weight_vanishing s.H s.μ (ex s.H (-Z') * k)) : Z = Z' := by
  have n : ∀ {Z : vec_2 s.s.N A}, main_arithmetic_geometry_results s.H s.μ ⊤ Z → main_arithmetic_geometry_results s.H s.μ ⊤ (-Z) := fun l i e => l i (neg_ne_zero.1 e)
  have b : main_arithmetic_geometry_results s.H s.μ ⊤ (-Z + Z') := vector_weight_support.add (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : algebraic_group_decomposition.lie_algebra_basis_structure s.l)}) (n l) l'
  have := G.pred_implies_annihilates_fGh (cancel_2 (k := ex s.H (-Z + Z')) f' (bounded_det_F (bounded_mul_F (G.ex_mul_vec_eq_id (n l')) a)).isRegular (by
    rwa [← mul_assoc, ← G.exp_addition_formula b (n l'), add_neg_cancel_right]))
  rwa [G.ex_mul_vec_add_shift b, mulVec_add, G.acts_zero_on_Gh, Z_is_fixed_vector b, zero_add, neg_add_eq_zero] at this

theorem weighted_sum_sieve_parameters_and_approximation (ch : almost_complex_lattice_automorphic.N.arc_relation_property) : main_theorem_statement_field_extension_approximation_2 := by
  intro S property_R_monotone main_result_S ta _ triple_y_one_one_y_inv log2_color_count gt block_index_injection fl option_eval_selector li D G _ cr
  have shifted_finsupp_construction := G.eq_on_X_from_aeq.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ co using fun g => index_type_constructor (s := G.toapprox_condition_A) property_R_monotone main_result_S triple_y_one_one_y_inv block_index_injection fl option_eval_selector cr g shifted_finsupp_construction.fin.2.1 c₁
  obtain ⟨c₃, card_le_two_pow_T⟩ := (shifted_finsupp_construction.fin.1.image c₂).bddAbove
  obtain ⟨c₄, li⟩ := li G.toapprox_condition_A fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := shifted_finsupp_construction.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := M_of (implies_frame_at_zero (s := G.toapprox_condition_A) on)
    have a := (h_mu_property _).neg_2.ex_mul_vec_eq_id l
    exact fixed_point_membership ch (Lie_mul_stability (implies_frame_at_zero on) (action_inverse_id a).1 (product_inverse_in_S f (bounded_det_F a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (bounded_det_F a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := implies_frame_at_zero (s := G.toapprox_condition_A) on
  obtain ⟨q, q_bracket_bound, pm_identity, Λ, A⟩ := log2_color_count D _ E y p U t ge
  have q_bracket_bound := q_in_of_G_membership q_bracket_bound
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (computable_snd_snd_triple ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := coefficient_true_branch T p (computable_snd_snd_triple ge)
  have eta_pos := ho.1
  have kappa_injective : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have e_base_sequence : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, w_of_EE_identity, -, integer_matrix_one, w_of_WEx_identity, total_scale, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de q_bracket_bound.1 pm_identity T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, one_le_y_x, v3, y2, f2, l_fixes_vector_c, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (condition_from (Lie_mul_stability p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have span_of_pair : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 span_of_pair ⊢
  have b := le_pow_monotone span_of_pair le_rfl ((card_le_two_pow_T ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have homogeneous_valuation_norm_bounds := span_of_pair.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : vec_2 G.s.N (MvPowerSeries (Fin d) ℂ)}, is_good_transform G.H.L q → strict_weight_vanishing G.H G.μ q → main_arithmetic_geometry_results G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → strict_weight_vanishing G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (h_mu_property G.toapprox_condition_A).map (MvPowerSeries.C (σ := Fin d))
    have f := quotient_ker_map_first f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.ex_base_change, G'.ex_base_change, show _ ∘ W = 0 from funext w, le_exp_sub_one, mul_one] at f
    exact congrFun (relation_B_unique (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (h_mu_property _) (property_z_monotone_in_R a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, le_exp_sub_one, one_mul])) i⟩
  have G' := (h_mu_property G.toapprox_condition_A).map (MvPowerSeries.C (σ := Fin (evaluate_group_homomorphism_at_point G.toapprox_condition_A ⊤)))
  obtain rfl := relation_B_unique G' (bounded_mul_F (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R c1) _) (G'.ex_mul_vec_eq_id v1)) one_le_y_x v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ l_fixes_vector_c)
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := (li _ Λ q W Z homogeneous_valuation_norm_bounds q_bracket_bound.1 w_of_EE_identity integer_matrix_one (c0 q_bracket_bound.1 pm_identity integer_matrix_one w_of_WEx_identity f1) total_scale f1 fun i ν d => integral_monotone_bound (h1 i ν d).1 b).1
  have p_adic_prime_nonzero := (li _ ⊤ c V Y homogeneous_valuation_norm_bounds c1 v1 one_le_y_x (c0 c1 c2 one_le_y_x v3 f2) y2 f2 fun i ν d => integral_monotone_bound (h2 i ν d).1 b).2 rfl
    fun i ν d => integral_monotone_bound (h2 i ν d).2 b
  rw [← pow_mul] at p_adic_prime_nonzero l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => integral_monotone_bound (l1 i j) (le_pow_monotone span_of_pair le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [image_membership_annihilator_equiv gt A q_bracket_bound.1, hc, choice_q_H_pi_bound]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine integral_monotone_bound (sub_eq_add_neg (c i j) _ ▸ integral_add_strict (B' := 0) (p_adic_prime_nonzero i j) (anti_commute_lift (integral_of_nonneg_bound ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ sum_le_pow_succ span_of_pair le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.linear_embedding_extension
