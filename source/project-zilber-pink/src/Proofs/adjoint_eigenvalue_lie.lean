import Proofs.analytic_eigenspace_manifold

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.S.adic_lifting_conditions
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set Topology
variable {n d : ℕ} {D : theta_structure_torus_fourier_theta_series n} {ξ ν μ μ₀ : vec_2 n ℂ} {X : Matrix (Fin d) (Fin n) ℂ}

theorem b_self_zero (x : vec_2 n ℂ) : ad D.L ℂ x *ᵥ x = 0 := by linear_combination (norm := module) (2⁻¹ : ℂ) • ad_antisymmetric_simultaneous_diagonalization_lie (L := D.L) x x
theorem iterate_f_bound {M : sq_matrix n ℂ} (h : X * M = -X) : X * p_minus M = X := by
  rw [p_minus, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.neg_mul, h]; module
theorem val_D_L (h : X * ad D.L ℂ μ = -X) (t : structure_morphism_data D μ₀ ξ μ) : X *ᵥ (μ₀ + ξ) = 0 := by
  have a := congrArg (X *ᵥ ·) t
  have b := congrArg (X *ᵥ ·) (b_self_zero (D := D) μ)
  simp only [mulVec_mulVec, h, neg_mulVec, mulVec_zero, mulVec_sub X] at a b
  linear_combination (norm := module) (2⁻¹ : ℂ) • a - b
theorem determinant_nat_abs (c : μ ∈ special_mu_set D) (h : X * ad D.L ℂ μ = -X) (e : ad D.L ℂ μ *ᵥ ν = ν) : X * ad D.L ℂ ν = 0 := by
  rw [← iterate_f_bound h, Matrix.mul_assoc, ultrametric_bounded_growth_conclusion (trace_nilpotency_bound c) e, Matrix.mul_zero]
theorem mem_open_map_mul (c₀ : μ₀ ∈ special_mu_set D) (c : μ ∈ special_mu_set D) (e : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (t : structure_morphism_data D μ₀ ξ μ) :
    X * ad D.L ℂ μ = -X ↔ X * e2 D ξ * ad D.L ℂ μ₀ = -(X * e2 D ξ) := by
  obtain ⟨a, b⟩ := e2_nilpotent_inverse (ad_mu_cubed_eigenvalue_neg_one_consequence (trace_nilpotency_bound c₀) e).2
  have m : e2 D ξ *ᵥ μ₀ = μ₀ + ξ := by
    simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie ξ μ₀, e, neg_neg, b_self_zero, smul_zero, add_zero]
  have s : ad D.L ℂ μ = ad D.L ℂ (μ₀ + ξ) + ad D.L ℂ (μ - (μ₀ + ξ)) := by rw [← ad_additive_adjoint_structure_constants, add_sub_cancel]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := determinant_nat_abs c h t
    rw [s, Matrix.mul_add, this, add_zero] at h
    rw [Matrix.mul_assoc, a, m, ← Matrix.mul_assoc, h, Matrix.neg_mul]
  · obtain ⟨p, q⟩ : ∃ p, e2 D ξ *ᵥ p = μ - (μ₀ + ξ) := ⟨e2 D (-ξ) *ᵥ _, by rw [mulVec_mulVec, b, one_mulVec]⟩
    rw [structure_morphism_data, s, add_mulVec, b_self_zero, add_zero, ← q, ← m, ← a.commutator_x] at t
    have := determinant_nat_abs c₀ h (mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ b) t)
    rw [s, ← q, ← m, a.ad_linear_expansion b, a.ad_linear_expansion b, Matrix.mul_add]
    simp only [← Matrix.mul_assoc]
    rw [h, this, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc, b, Matrix.mul_one]
theorem bounded_factorial_instance {P : sq_matrix n ℂ} {K : Submodule ℂ (vec_2 n ℂ)} (r : Module.finrank ℂ K = d) (h : ∀ v, P *ᵥ v ∈ K) (k : ∀ v ∈ K, P *ᵥ v = v) :
    ∃ (A : Matrix (Fin n) (Fin d) ℂ) (Y : Matrix (Fin d) (Fin n) ℂ), A * Y = P ∧ Y * A = 1 :=
  let ε := LinearEquiv.ofFinrankEq K (vec_2 d ℂ) (r.trans (Module.finrank_fin_fun ℂ).symm)
  ⟨LinearMap.toMatrix' (K.subtype ∘ₗ ε.symm.toLinearMap), LinearMap.toMatrix' (ε.toLinearMap ∘ₗ P.mulVecLin.codRestrict K h),
    eigenvector_separation fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact congrArg Subtype.val (ε.symm_apply_apply _), eigenvector_separation fun v => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
      exact (congrArg ε (Subtype.ext (k _ (ε.symm v).2))).trans (ε.apply_symm_apply v)⟩
theorem analytic (x) : AnalyticAt ℝ X.mulVec x := ((LinearMap.toContinuousLinearMap X.mulVecLin).analyticAt x).restrictScalars
theorem top_level_sigma_equals_base {M : sq_matrix n ℂ} : Mᵀ * Xᵀ = -Xᵀ ↔ X * M = -X := by rw [← transpose_mul, ← transpose_neg, transpose_inj]
theorem lift_to_extended_index (h : μ₀ ∈ special_mu_set D) : ∃ g g' y₀, is_admissible_sub D y₀ ∧ parabolic_automorphism_structure D.L g ∧ g * g' = 1 ∧ μ₀ = g *ᵥ m₀ D y₀ ∧
    g.mulVec '' {μ | ∃ y ∈ has_relatively_compact_range D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = iterated_twist D y v s} = affine_set D μ₀ := by
  obtain ⟨y, v, s, h, boolean_component_weight, hs, e⟩ := h
  obtain rfl : μ₀ = iterated_twist D y v s := e
  obtain ⟨a, b, c⟩ := e2_product_properties (y := y) boolean_component_weight hs
  refine ⟨_, _, y, h, a, b, c, Subset.antisymm ?_ fun μ q => ⟨(e2 D (-unit_conjugate v) * e2 D (-s)) *ᵥ μ, (height_bound_iff_monic_polynomial h boolean_component_weight hs).1 ?_, by rw [mulVec_mulVec, b, one_mulVec]⟩⟩
  · rintro _ ⟨μ, q, rfl⟩
    rw [← mulVec_mulVec, e2_linear_on_grade_two hs, ← cayley_exponential_complexification]
    exact one_plus_ad_preserves_eigenspace h boolean_component_weight hs hs (stability_implies_eigenspace_preservation (grade1_element_satisfies_stability h boolean_component_weight hs boolean_component_weight) ((height_bound_iff_monic_polynomial h boolean_component_weight hs).2 q))
  · rw [← mulVec_mulVec, e2_linear_on_grade_two ((G D ℂ 2).neg_mem hs), ← embedding_is_odd, ← cayley_exponential_complexification]
    exact stability_implies_eigenspace_preservation (grade1_element_satisfies_stability h boolean_component_weight hs ((G D ℝ 1).neg_mem boolean_component_weight)) (one_plus_ad_preserves_eigenspace h boolean_component_weight hs ((G D ℂ 2).neg_mem hs) q)

theorem local_analytic_chart_existence_holds : local_analytic_chart_existence_automorphic_transfer_framework := fun n D μ₀ h₀ => by
  have c₀ := trace_nilpotency_bound h₀
  obtain ⟨g, g', y₀, hy, a, b, e₀, h_lift_index⟩ := lift_to_extended_index h₀
  have b' := mul_eq_one_comm.1 b
  obtain ⟨O, Ψ, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩ := index_type_constructor n D y₀ hy
  have p1 : ad D.L ℂ μ₀ * p_minus (ad D.L ℂ μ₀) = -p_minus (ad D.L ℂ μ₀) := by rw [p_minus, mul_smul_comm, mul_sub, ← mul_assoc, c₀, ← smul_neg, neg_sub]
  have p2 : p_minus (ad D.L ℂ μ₀) * ad D.L ℂ μ₀ = -p_minus (ad D.L ℂ μ₀) := by rw [p_minus, smul_mul_assoc, sub_mul, c₀, ← smul_neg, neg_sub]
  have two_pow_le_ack_three : ∀ v, ad D.L ℂ μ₀ *ᵥ v = -v → p_minus (ad D.L ℂ μ₀) *ᵥ v = v := fun v e => by
    rw [p_minus, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
  obtain ⟨A, Y, e1, g_inverse_lipschitz⟩ := bounded_factorial_instance (P := p_minus (ad D.L ℂ μ₀)) (K := LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (d := good_dim D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
    (fun v => by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, add_mul, p1, one_mul, neg_add_cancel, zero_mulVec])
    fun v q => two_pow_le_ack_three v (eq_neg_of_add_eq_zero_left (by simpa [add_mulVec] using q))
  have iterate_bound_by_next_a : p_minus (ad D.L ℂ μ₀) * A = A := by rw [← e1, Matrix.mul_assoc, g_inverse_lipschitz, Matrix.mul_one]
  have indexed_family_pullback_along_sigma : Y * p_minus (ad D.L ℂ μ₀) = Y := by rw [← e1, ← Matrix.mul_assoc, g_inverse_lipschitz, Matrix.one_mul]
  have A_j_le_F : ad D.L ℂ μ₀ * A = -A := by rw [← iterate_bound_by_next_a, ← Matrix.mul_assoc, p1, Matrix.neg_mul]
  have def_height_bounds_and_constructions_5 : Y * ad D.L ℂ μ₀ = -Y := by rw [← indexed_family_pullback_along_sigma, Matrix.mul_assoc, p2, Matrix.mul_neg]
  have complement_wrt_subalgebra_sup : ∀ w, ad D.L ℂ μ₀ *ᵥ A *ᵥ w = -(A *ᵥ w) := fun w => by rw [mulVec_mulVec, A_j_le_F, neg_mulVec]
  have exp_decay_factor := fun w => (e2_nilpotent_inverse (ad_mu_cubed_eigenvalue_neg_one_consequence c₀ (complement_wrt_subalgebra_sup w)).2).2
  have mp : ∀ w, g' *ᵥ A *ᵥ w ∈ O → g *ᵥ Ψ (g' *ᵥ A *ᵥ w) ∈ affine_set D μ₀ := fun w q => h_lift_index.le ⟨_, n0_mul_pow_three_le_no.le ⟨_, q, rfl⟩, rfl⟩
  have tr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → structure_morphism_data D μ₀ (A *ᵥ w) (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) := fun w q => by
    have := (k_times_Co_le _ q).2.2.2.map a
    rwa [← e₀, mulVec_mulVec _ g g', b, one_mulVec] at this
  have period_domain_implies_product_expansion := fun w q X => mem_open_map_mul (X := X) (d := good_dim D μ₀) h₀ (connectedComponentIn_subset _ _ (mp w q)) (complement_wrt_subalgebra_sup w) (tr w q)
  have sj : ∀ μ ∈ affine_set D μ₀, ∃ w, g' *ᵥ A *ᵥ w ∈ O ∧ g *ᵥ Ψ (g' *ᵥ A *ᵥ w) = μ := fun μ q => by
    obtain ⟨_, ⟨ξ, m, rfl⟩, rfl⟩ := ((congrArg _ n0_mul_pow_three_le_no).trans h_lift_index).ge q
    refine ⟨Y *ᵥ g *ᵥ ξ, ?_⟩
    rw [mulVec_mulVec _ A Y, e1, two_pow_le_ack_three _ (by rw [e₀, ← a.commutator_x, (k_times_Co_le ξ m).1, mulVec_neg]), mulVec_mulVec, b', one_mulVec]
    exact ⟨m, rfl⟩
  have fr : ∀ w, g' *ᵥ A *ᵥ w ∈ O → matrix_factorization_of_submodule D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) ((e2 D (-(A *ᵥ w)))ᵀ * Yᵀ :) := fun w q => by
    have k : Y * e2 D (-(A *ᵥ w)) * e2 D (A *ᵥ w) = Y := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (exp_decay_factor w), Matrix.mul_one]
    rw [← transpose_mul]
    refine ⟨mp w q, (top_level_sigma_equals_base (X := Y * e2 D (-(A *ᵥ w)))).2 ((period_domain_implies_product_expansion w q _).2 (by rw [k]; exact def_height_bounds_and_constructions_5)),
      (rank_transpose (Y * e2 D (-(A *ᵥ w)))).trans ((rank_le_height _).antisymm ?_)⟩
    have := rank_mul_le_left (Y * e2 D (-(A *ᵥ w))) (e2 D (A *ᵥ w) * A)
    rwa [← Matrix.mul_assoc, k, g_inverse_lipschitz, rank_one, Fintype.card_fin] at this
  have relation_B_unique : ∀ w w' F, g' *ᵥ A *ᵥ w ∈ O → g' *ᵥ A *ᵥ w' ∈ O → matrix_factorization_of_submodule D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w)) F →
      matrix_factorization_of_submodule D μ₀ (g *ᵥ Ψ (g' *ᵥ A *ᵥ w')) F → w = w' := fun w w' F q q' f f' => by
    have r := (rank_transpose (of F)).trans f.2.2
    replace f := (top_level_sigma_equals_base (X := (of F)ᵀ)).1 f.2.1
    replace f' := (top_level_sigma_equals_base (X := (of F)ᵀ)).1 f'.2.1
    generalize (of F)ᵀ = X at f f' r
    have z : ad D.L ℂ (A *ᵥ w) * A = 0 := by
      have := congrArg (· * A) (ad_mu_cubed_eigenvalue_neg_one_consequence c₀ (complement_wrt_subalgebra_sup w)).1
      simpa only [Matrix.mul_assoc, iterate_bound_by_next_a, Matrix.zero_mul] using this
    have k := iterate_f_bound ((period_domain_implies_product_expansion w q X).1 f)
    rw [← e1, ← Matrix.mul_assoc, Matrix.mul_assoc X, show e2 D (A *ᵥ w) * A = A by
      simp [e2, Matrix.add_mul, pow_two, Matrix.mul_assoc, z]] at k
    refine mulVec_injective_of_isUnit (A := X * A) (mulVec_surjective_iff_isUnit.1 fun u => ?_) ?_
    · obtain ⟨x, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range X.mulVecLin) (r.trans (by simp))).ge (x := u) trivial
      exact ⟨Y *ᵥ e2 D (-(A *ᵥ w)) *ᵥ x, by
        rw [mulVec_mulVec, k, mulVec_mulVec, Matrix.mul_assoc, exp_decay_factor, Matrix.mul_one, mulVecLin_apply]⟩
    · have := (val_D_L f (tr w q)).trans (val_D_L f' (tr w' q')).symm
      rwa [mulVec_add, mulVec_add, add_right_inj, mulVec_mulVec, mulVec_mulVec] at this
  have al : ∀ w, AnalyticAt ℝ (fun w => g' *ᵥ A *ᵥ w) w := fun w => (analytic _).comp (analytic w)
  refine ⟨Yᵀ, A, {w | g' *ᵥ A *ᵥ w ∈ O}, fun w => g *ᵥ Ψ (g' *ᵥ A *ᵥ w), isOpen_iff_mem_nhds.2 fun w q =>
    ((al w).continuousAt.tendsto.eventually (k_times_Co_le _ q).2.1).mono fun w k => k ?_,
    one_le_I_one.linear_preimage ((g'.mulVecLin ∘ₗ A.mulVecLin).restrictScalars ℝ), ⟨mp, fun w q w' q' e => relation_B_unique w w' _ q q' (fr w q)
      ((congrArg (matrix_factorization_of_submodule D μ₀ · _) e).mp (fr w q)), sj⟩, fun w q => (analytic _).comp ((k_times_Co_le _ q).2.2.1.comp (f := fun w => g' *ᵥ A *ᵥ w) (al w)),
    by simp only [mulVec_zero, positive_definite_preserved_by, ← e₀], A_j_le_F, by rw [← transpose_mul, g_inverse_lipschitz, transpose_one], fr, fun μ μ' F f f' => ?_⟩
  · rw [show m₀ D y₀ = g' *ᵥ μ₀ by rw [e₀, mulVec_mulVec, b', one_mulVec], ← (a.action_preserves_membership b).commutator_x, complement_wrt_subalgebra_sup, mulVec_neg]
  · obtain ⟨w, q, rfl⟩ := sj μ f.1
    obtain ⟨w', q', rfl⟩ := sj μ' f'.1
    rw [relation_B_unique w w' F q q' f f']

end automorphic_transfer_framework.S.adic_lifting_conditions
