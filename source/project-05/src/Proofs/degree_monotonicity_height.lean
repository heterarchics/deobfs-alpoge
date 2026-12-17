module
public import Proofs.transcendence_setup
public import Proofs.algebraic_independence_approx
public import Proofs.specialization_transcendence
public import Proofs.poly_coefficient_norms
public import Proofs.transcendence_basis_extension
public import Proofs.double_variable_encoding
public import Proofs.finite_place_log_bound
public import Proofs.schur_vanishing_degree_bound
public import Proofs.valuation_stabilizer_subgroup
public import Proofs.algebraic_independence_vanishing
public import Proofs.derivation_schur_vanishing
public import Proofs.height_algebra_map_bound
public import Proofs.iterated_growth_bound_4
public import Proofs.algebraic_independence_eval

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace schur_vanishing_and_height_bounds

private theorem relation_monotone_in_degree_degree_monotonicity_and_splitting {S : number_field_setup} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.setup_satisfies_conditions g θ) :
    S.setup_satisfies_conditions g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, mu_factor, poly_vanishing_at_theta⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, mu_factor.mono h, poly_vanishing_at_theta⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : bounded_rational_expression e w t) : bounded_rational_expression e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem eval_transfer_across_isomorphism {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : structure_equivalence_under_substitution (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let multi_poly_index_map : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ multi_poly_index_map (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp multi_poly_index_map =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ multi_poly_index_map (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ multi_poly_index_map (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp multi_poly_index_map)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private theorem aeval_preserved_under_subalgebra_hom {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) (q : MvPolynomial n E) (hq : aeval t q = 0) :
    aeval (fun i => φ ⟨t i, ht i⟩) q = 0 := by
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

set_option maxHeartbeats 1000000 in
theorem height_bound_with_additive_subgroup {G G' G'' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hJ' : level_relation 1 G' G'') (hT : derivation_height_bounds G)
    (bound_result_2 : algebraic_independence_and_fast_growing_iterates G G') (h_log_height_7 : existence_of_good_extension G) (h_cast_nonneg_3 : intermediate_field_existence_derivation_height_main G) (abs_fp_eq_fp : derivation_decomposition_derivation_height_main G)
    (h_kernel_bound_3 : valuation_ring_witness G) (h_holomorphic_inv : place_transfer_via_polynomial G) (mult_eval_graded_ideal : schwarz_lemma_auxiliary_bound G) (S : number_field_setup) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.good_point_condition_good_points_derivations o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : aeval_scaling_coefficients σ)
    (bounded_dependence_10 : ∀ i, field_extension_data g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (z : Fin (S.r + 1) → F) (P : S.G.pointed_stalk_hom S.E)
    (hP : P.compatibility_condition_extension_data_boundedness fun l => algebraMap F S.E (z l)) (h_stabilizer_comap : P.is_pull_family σ) :
    ∃ (H : AddSubgroup (S.G.pointed_stalk_hom S.E)) (Q : S.G.pointed_stalk_hom S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.subgroup_transfer_condition (G'' g) H ∧ Q.compatibility_condition_extension_data_boundedness (fun l => (y l : S.E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).is_pull_family σ) ∧ finrank F F' ≤ G'' g ∧
        logHeight y ≤ G'' g * S.ω.restricted_log_height_good_points_derivations z + shifted_bound_function_algebraic_independence_bounding G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  obtain ⟨hlt, -, -, tower_growth_result, hsum, -⟩ := growth_hierarchy_axioms_holds G hG
  obtain ⟨o, hΛ, ho⟩ := hP.representative_satisfies_nonvanishing_condition
  have h_cross_block : z o ≠ 0 := fun h => ho (by simp [h])
  set x : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (z l / z o) with h_x_def
  have hPx : P.compatibility_condition_extension_data_boundedness x := by
    convert hP.smul (inv_ne_zero ho) using 1
    funext l
    simp [x, div_eq_inv_mul]
  have hx : S.ω.base_point_condition o x := ⟨hΛ, by simp [x, h_cross_block], fun i => hPx.system_aeval_vanishing S.homogeneous i⟩
  have h_x_decomposition : ∀ i, aeval x (σ i) = 0 := (hPx.membership_iff_range_subset hσ).1 h_stabilizer_comap
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_omega_cond, hξ, sigma_fixes_xi, hbasis, h_spec_prop, hspec, h_subsolution⟩ :=
    transcendence_basis_extension_schur_vanishing_and_height_bounds hG bound_result_2 S hS bounded_dependence_10 hx h_x_decomposition le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨matrix_transform_vanishing, h_meromorphic_entries⟩ : ∃ matrix_transform_vanishing : S.G.pointed_stalk_hom Ω, matrix_transform_vanishing.compatibility_condition_extension_data_boundedness ξ :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.good_tuple_condition_transcendence_setup m matrix_transform_vanishing o ξ T := ⟨hξ, h_meromorphic_entries, hbasis.1, h_spec_prop⟩
  have local_smoothness : S.setup_satisfies_conditions m θ := relation_monotone_in_degree_degree_monotonicity_and_splitting hgm hS
  have setup_satisfies_cond : S.setup_satisfies_conditions (G m) θ := relation_monotone_in_degree_degree_monotonicity_and_splitting (hlt m).le local_smoothness
  obtain ⟨C, ⟨Γ⟩⟩ := h_cast_nonneg_3 S m θ local_smoothness Ω matrix_transform_vanishing o ξ T hSP hbasis
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨unbounded_inductive_solvability_transcendence_main_conjectures, η, H, δ, o', b, T', hη, h_coeff_zero_eq, term_jmjwwx, tree_last_prop, hδ, h_loc_bound, hstab, h_stability⟩ :=
    abs_fp_eq_fp S (G m) θ setup_satisfies_cond Ω C matrix_transform_vanishing o ξ Γ
  obtain ⟨K₀, _, _, _, _, Z, orthogonal_pair_l, h_q, T₀, morphism_evaluation_at_points, h_mem_z⟩ := h_log_height_7 S m θ local_smoothness K o₁ ζ hgen
  obtain ⟨N, n, h_compat_residue, y, h_factorial_bound_2, hy, hint⟩ := h_kernel_bound_3 S (G m) θ setup_satisfies_cond K₀ Z orthogonal_pair_l h_q T₀ morphism_evaluation_at_points h_mem_z Ω C matrix_transform_vanishing o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_construction, h_weighted_sum, weighted_sum⟩ := derivation_weighted_sum_construction S C Γ hN n h_compat_residue y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := tower_growth_result 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := tower_growth_result 2 3 m m (by norm_num) le_rfl
  have h_card_sum_4 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (tower_growth_result 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 h_factorial_bound_2).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, h_bounded_poly, h_log_height_eval, h_inductive_result_2⟩ := mult_eval_graded_ideal S (G^[3] m) θ (relation_monotone_in_degree_degree_monotonicity_and_splitting (hgm.trans ((hlt m).le.trans h13)) hS) C Γ.a N Γ.p Γ.u n h_compat_residue
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_card_sum_4 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => eval_vanishes_monotone h13 (Γ.bounded_algebraic_dependence_2 i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => h_construction j D i⟩) h_weighted_sum
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_condition, -⟩ := hS
    exact h_condition.2.2.2.1.trans hgm
  have one_minus_s_sq : G m ≤ G^[4] m := tower_growth_result 1 4 m m (by norm_num) le_rfl
  have h_sq_le_pow4 : G (G m) ≤ G^[4] m := tower_growth_result 2 4 m m (by norm_num) le_rfl
  have h_witness_33 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (tower_growth_result 1 2 m m (by norm_num) le_rfl)
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  let h_xi_succ : Option (Fin N) × Fin (S.r + 1) → Ω := fun q => q.1.elim (ξ q.2) fun j => algebraMap C Ω (y j q.2)
  have witness_2 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have h_card_bound_20 : Fintype.card (Option (Fin N) × Fin (S.r + 1)) ≤ G^[4] m := by
    have hN1 : N + 1 ≤ G^[3] m := (hsum 2 m N 1 h_factorial_bound_2 h_witness_33).1
    have h_cubic_identity : S.r + 1 ≤ G^[3] m := hr1.trans ((hlt m).le.trans h13)
    have := (hsum 3 m (N + 1) (S.r + 1) hN1 h_cubic_identity).2.1
    simpa [Fintype.card_prod, Fintype.card_option] using this
  have bounded_submodule_family : EB.good_tuple_structure_truncated_gauge_approximation (G^[4] m) h_xi_succ := by
    refine ⟨witness_2, h_card_bound_20, fun q => ?_⟩
    rcases q with ⟨_ | j, l⟩
    · exact (Γ.size l).mono one_minus_s_sq
    · exact (algebraic_independence_sum_extension _ ((hy j).2.2.2.1 l).1).mono h_sq_le_pow4
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨hpS, upper_endpoint_nnreal, h_aeval_in_set, nonempty_set, r_nonneg, h_eventually_bound, valid_branch_chart⟩ := h_holomorphic_inv EB (G^[4] m) S.r N S.ω.Λ h_xi_succ bounded_submodule_family fun O hO h_comap_bound => by
    obtain ⟨j, hj⟩ := hint O (fun c => valuation_subring_algebraic_element O hO c) h_comap_bound
    exact ⟨j, hj⟩
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with h_span
  set x_i_in_e : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x with h_set_def
  set j_invariant_formula_sigma_embedding_derivations : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) fun l => z l / z o with h_sigma_def
  have hxF : x_i_in_e = fun i => algebraMap F S.E (j_invariant_formula_sigma_embedding_derivations i) := by
    funext i
    rcases i with _ | l
    · exact IsScalarTower.algebraMap_apply S.k F S.E θ
    · rfl
  have hWx : def_specialization S.E W x_i_in_e := by
    have h := algebraic_independence_option_extension (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      rcases i with _ | l
      · exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      · rfl
    rw [e]
    exact h
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let theta_power_homogeneous_poly : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) ξ)
  have h_pow_le_3 : G m ≤ G^[5] m := tower_growth_result 1 5 m m (by norm_num) le_rfl
  have h_iterate_product_bound : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have h_gauge_approximation : EB.good_tuple_structure_truncated_gauge_approximation (G^[4] m) W := by
    refine ⟨witness_2, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.algebraic_independence_transfer_transcendence_setup local_smoothness v).mono (((hlt m).le.trans one_minus_s_sq))
      · exact (Γ.size l).mono one_minus_s_sq
  have hquot : ∀ q, bounded_rational_expression (G^[5] m) W (theta_power_homogeneous_poly q) := by
    rintro ((_ | (⟨i, b⟩ | ⟨j, l⟩)) | (i | l))
    · refine ⟨X none, 1, ((bounded_poly_closure_properties_holds (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (h_witness_33.trans (tower_growth_result 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (bounded_poly_closure_properties_holds (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : theta_power_homogeneous_poly (Sum.inl (some (Sum.inl (i, b)))) = algebraMap S.E Ω (Γ.lam i b) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact approx_monotone_in_bound_v2 h_pow_le_3 (Γ.bounded_algebraic_dependence_2 i b).2
    · exact approx_monotone_in_bound_v2 h_iterate_product_bound (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ h_gauge_approximation
        ((algebraic_independence_sum_extension _ ((hy j).2.2.2.1 l).1).mono h_sq_le_pow4) ((hy j).2.2.2.1 l).2)
    · exact approx_monotone_in_bound_v2 h_pow_le_3 (Γ.quot i)
    · refine ⟨X (some l), 1, ((bounded_poly_closure_properties_holds (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 _).mono
        (h_witness_33.trans (tower_growth_result 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (bounded_poly_closure_properties_holds (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        rfl
  choose semiconj_map countable_alg_closed hqa hqb h_q_ne_zero_2 h_cover_witness using hquot
  choose h_single_poly h_vanishing_wit w_vanishing h_eta_nonneg using fun l => single_element_polynomial_vanishing hu (term_jmjwwx l)
  let multi_poly_index_map : MvPolynomial (Fin Γ.a) ℤ →+*
      MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ :=
    (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let char_zero_reduction := fun l => (h_single_poly l).map multi_poly_index_map
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_condition, -⟩ := hS
    exact h_condition.2.2.2.2.2.1.trans hgm
  have h_card_pair_sum : Fintype.card (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ≤ G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have inv_g_succ_le_one : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp inv_g_succ_le_one).2.1
    have norm_inv_two_real_le_one : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (tower_growth_result 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_factorial_bound_2 norm_inv_two_real_le_one).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (tower_growth_result 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (tower_growth_result 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha).1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h_pow_le_pow : G^[5] m ≤ G^[6] m := tower_growth_result 5 6 m m (by norm_num) le_rfl
    linarith
  have iterate_le_bound : G^[5] m ≤ G^[50] m := tower_growth_result 5 50 m m (by norm_num) le_rfl
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)))) ≤ G^[50] m := by
    intro g'' h_pos_anti
    have reduction_coordinate_height_dichotomy := (hsum 6 m _ _ (tower_growth_result 5 6 m m (by norm_num) le_rfl) h_pos_anti).1
    have h7 := (hsum 7 m _ _ reduction_coordinate_height_dichotomy (h_card_pair_sum.trans (tower_growth_result 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := tower_growth_result 9 50 m m (by norm_num) le_rfl
  have hbx : ∀ q, aeval x_i_in_e (countable_alg_closed q) ≠ 0 := fun q => h_subsolution _ ((hqb q).mono iterate_le_bound) (h_q_ne_zero_2 q)
  have hR : ∀ l, (char_zero_reduction l).eval₂ (aeval theta_power_homogeneous_poly).toRingHom (algebraMap C Ω (η l)) = 0 := by
    intro l
    rw [Polynomial.eval₂_map]
    have e : (aeval theta_power_homogeneous_poly).toRingHom.comp multi_poly_index_map =
        (aeval fun i => algebraMap C Ω (Γ.u i)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show aeval theta_power_homogeneous_poly (rename (Sum.inr ∘ Sum.inl) p) = aeval (fun i => algebraMap C Ω (Γ.u i)) p
      rw [aeval_rename]
      rfl
    rw [e]
    exact eval₂_map (algebraMap C Ω) Γ.u (h_single_poly l) (η l) (h_eta_nonneg l)
  have hlead : ∀ l, aeval (fun q => aeval x_i_in_e (semiconj_map q) / aeval x_i_in_e (countable_alg_closed q)) (char_zero_reduction l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))]
    refine schwarz_zippel_nonvanishing_ratio hG (hM _ (tower_growth_result 2 6 m m (by norm_num) le_rfl)) W x_i_in_e h_subsolution semiconj_map countable_alg_closed (fun q => ⟨hqa q, hqb q⟩) theta_power_homogeneous_poly h_q_ne_zero_2 h_cover_witness _
      (((h_vanishing_wit l).2 _).rename _) ?_
    change aeval theta_power_homogeneous_poly (rename (Sum.inr ∘ Sum.inl) (h_single_poly l).leadingCoeff) ≠ 0
    rw [aeval_rename]
    have e : aeval (theta_power_homogeneous_poly ∘ (Sum.inr ∘ Sum.inl)) (h_single_poly l).leadingCoeff = algebraMap C Ω (aeval Γ.u (h_single_poly l).leadingCoeff) := by
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e]
    exact fun h => w_vanishing l ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h)
  obtain ⟨A, φ, h_complexity_bound_3, h_w_ne_zero, h_trace_eq, h_image_in_nhds, hφw, h_last_component_7⟩ :=
    existence_specialized_roots W x_i_in_e hWx semiconj_map countable_alg_closed theta_power_homogeneous_poly hbx h_cover_witness (fun l => algebraMap C Ω (η l)) char_zero_reduction hR hlead
  have lift_upper_half_plane : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval x_i_in_e p = algebraMap F S.E (aeval j_invariant_formula_sigma_embedding_derivations p) := by
    intro p
    rw [hxF, ← aeval_algebraMap_apply]
    rfl
  let project_shifted_filter : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → F := fun q => aeval j_invariant_formula_sigma_embedding_derivations (semiconj_map q) / aeval j_invariant_formula_sigma_embedding_derivations (countable_alg_closed q)
  have gal_embeddings_transitivity : ∀ q, φ ⟨theta_power_homogeneous_poly q, h_w_ne_zero q⟩ = algebraMap F S.E (project_shifted_filter q) := fun q => by rw [hφw q, lift_upper_half_plane, lift_upper_half_plane, map_div₀]
  have h_substitution_equiv_3 : structure_equivalence_under_substitution theta_power_homogeneous_poly project_shifted_filter := eq_of_alg_hom_image A φ theta_power_homogeneous_poly h_w_ne_zero project_shifted_filter gal_embeddings_transitivity
  have kernel_nonzero : ∀ (f : MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ) (g'' : ℕ), g'' ≤ G^[6] m → bounded_height_number_field_structure g'' f → aeval theta_power_homogeneous_poly f ≠ 0 →
      aeval project_shifted_filter f ≠ 0 := by
    intro f g'' hg hf hfw h0
    refine schwarz_zippel_nonvanishing_ratio hG (hM g'' hg) W x_i_in_e h_subsolution semiconj_map countable_alg_closed (fun q => ⟨hqa q, hqb q⟩) theta_power_homogeneous_poly h_q_ne_zero_2 h_cover_witness f hf hfw ?_
    have e : (fun q => aeval x_i_in_e (semiconj_map q) / aeval x_i_in_e (countable_alg_closed q)) = algebraMap F S.E ∘ project_shifted_filter :=
      funext fun q => by rw [Function.comp_apply, lift_upper_half_plane, lift_upper_half_plane, map_div₀]
    rw [e, aeval_algebraMap_apply, h0, map_zero]
  have h_shifted_filter_eq : ∀ l, project_shifted_filter (Sum.inr (Sum.inr l)) = z l / z o := fun l =>
    (algebraMap F S.E).injective (by rw [← gal_embeddings_transitivity]; exact h_image_in_nhds (some l))
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => project_shifted_filter (Sum.inl i)
  have h_transcendence_ext : structure_equivalence_under_substitution W' x' := by
    intro f hf
    have h := h_substitution_equiv_3 (rename Sum.inl f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have h_iterate_product_bound_2 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact tower_growth_result 4 5 m m (by norm_num) le_rfl
  have h_weighted_result : aeval x' hh ≠ 0 := by
    have h := kernel_nonzero (rename Sum.inl hh) (G (G^[3] m)) (h_iterate_product_bound_2.trans (tower_growth_result 5 6 m m (by norm_num) le_rfl)) (h_bounded_poly.rename _) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') hh ≠ 0
      rw [aeval_algebraMap_apply]
      exact fun h => h_log_height_eval ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  let C_times_plus_T_pow : Option (Fin N) × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) :=
    fun q => q.1.elim (Sum.inr (Sum.inr q.2)) fun j => Sum.inl (some (Sum.inr (j, q.2)))
  have h_theta_decomposition : h_xi_succ = theta_power_homogeneous_poly ∘ C_times_plus_T_pow := by
    funext q
    rcases q with ⟨_ | j, l⟩ <;> rfl
  have h_least : structure_equivalence_under_substitution h_xi_succ (project_shifted_filter ∘ C_times_plus_T_pow) := by
    intro f hf
    have h := h_substitution_equiv_3 (rename C_times_plus_T_pow f) (by rw [aeval_rename, ← h_theta_decomposition]; exact hf)
    rwa [aeval_rename] at h
  have ideal_sheaf_boundary : aeval (project_shifted_filter ∘ C_times_plus_T_pow) hpS ≠ 0 := by
    have h := kernel_nonzero (rename C_times_plus_T_pow hpS) (G (G^[4] m)) (h_iterate_product_bound.trans (tower_growth_result 5 6 m m (by norm_num) le_rfl)) (h_aeval_in_set.rename _) (by rw [aeval_rename, ← h_theta_decomposition]; exact nonempty_set)
    rwa [aeval_rename] at h
  obtain ⟨big_o_algebra, h_cd_positive, log_norm_bound⟩ := existence_bounded_place_set S.ω z hΛ h_cross_block upper_endpoint_nnreal r_nonneg
  have h_dominant_coord : ∀ v ∉ big_o_algebra, ∃ j, dominant_coordinate_at_place S.ω.Λ v fun l => x' (some (.inr (j, l))) := by
    intro v boolean_component_weight
    obtain ⟨eval_eq_value, h_v_exists_4⟩ := h_cd_positive v boolean_component_weight
    have e : (fun l => (project_shifted_filter ∘ C_times_plus_T_pow) (none, l)) = fun l => z l / z o := funext fun l => h_shifted_filter_eq l
    obtain ⟨j, hj⟩ := valid_branch_chart F (project_shifted_filter ∘ C_times_plus_T_pow) h_least ideal_sheaf_boundary v eval_eq_value (by rw [e]; exact h_v_exists_4)
    exact ⟨j, hj⟩
  have hbound := h_inductive_result_2 F x' h_transcendence_ext h_weighted_result big_o_algebra h_dominant_coord
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))), structure_equivalence_under_substitution (theta_power_homogeneous_poly ∘ e) (project_shifted_filter ∘ e) := by
    intro ι₀ e f hf
    have h := h_substitution_equiv_3 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  let mv_polynomial_split_var_equiv : Fin N × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) := fun q => Sum.inl (some (Sum.inr q))
  have h_card_iterate_bound : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
    have norm_inv_two_real_le_one : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (tower_growth_result 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_factorial_bound_2 norm_inv_two_real_le_one).2.1
    have hca := Γ.card
    have ha : Γ.a + 1 ≤ G^[3] m :=
      ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
        (tower_growth_result 2 3 m m (by norm_num) le_rfl)
    have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  choose residue_subfield h_vanishing_2 h_schur_vanishing h_galois_scaling using fun i => schur_type_polynomial_vanishing hT.1 hG (E := S.E) Γ.u hu
    (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_card_iterate_bound
    (fun q => ((hy q.1).2.2.2.1 q.2).1.mono h_sq_le_pow4) (fun D hD => weighted_sum D fun j l => hD (j, l)) i
  have h_iterate_bound_9 : G (G (G^[4] m)) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
  have root := hT.2.2.2.2.2.2.1
  have height_bound_shifted_2 : ∀ i, diophantine_approximation_height_bounds.ht (project_shifted_filter (Sum.inr (Sum.inl i))) ≤
      G (G (G (G^[4] m))) * (1 + ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q))) := by
    intro i
    refine root _ F _ (fun q => project_shifted_filter (mv_polynomial_split_var_equiv q)) _ (residue_subfield i) (h_vanishing_2 i) ?_ ?_
    · obtain ⟨k, hk⟩ := h_schur_vanishing i
      refine ⟨k, ?_⟩
      have h := kernel_nonzero (rename mv_polynomial_split_var_equiv ((residue_subfield i).coeff k)) _ h_iterate_bound_9 (((h_vanishing_2 i).2 k).rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
      rwa [aeval_rename] at h
    · have sym_implies := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) (residue_subfield i) (Γ.u i) (h_galois_scaling i)
      have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) mv_polynomial_split_var_equiv)
      rw [show theta_power_homogeneous_poly ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) mv_polynomial_split_var_equiv) =
          fun o => o.elim (theta_power_homogeneous_poly (Sum.inr (Sum.inl i))) (theta_power_homogeneous_poly ∘ mv_polynomial_split_var_equiv) from funext fun o => by cases o <;> rfl,
        show project_shifted_filter ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) mv_polynomial_split_var_equiv) =
          fun o => o.elim (project_shifted_filter (Sum.inr (Sum.inl i))) (project_shifted_filter ∘ mv_polynomial_split_var_equiv) from funext fun o => by cases o <;> rfl] at hs
      exact eval_transfer_across_isomorphism hs (residue_subfield i) sym_implies
  let e : Fin (S.r + 1) → S.E := fun l => φ ⟨algebraMap C Ω (η l), h_trace_eq l⟩
  have h_phi_eq_2 : (fun q => φ ⟨theta_power_homogeneous_poly q, h_w_ne_zero q⟩) = algebraMap F S.E ∘ project_shifted_filter := funext gal_embeddings_transitivity
  have h_aeval_eq_2 : (fun q => aeval x_i_in_e (semiconj_map q) / aeval x_i_in_e (countable_alg_closed q)) = algebraMap F S.E ∘ project_shifted_filter :=
    funext fun q => by rw [Function.comp_apply, lift_upper_half_plane, lift_upper_half_plane, map_div₀]
  have h_log_f : ∀ l, aeval project_shifted_filter (char_zero_reduction l).leadingCoeff ≠ 0 := by
    intro l h0
    apply hlead l
    rw [h_aeval_eq_2, aeval_algebraMap_apply, h0, map_zero]
  have h_max_ideal_pow_eq : ∀ l, Polynomial.aeval (e l) ((char_zero_reduction l).map (aeval project_shifted_filter).toRingHom) = 0 := by
    intro l
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F S.E).comp (aeval (R := ℤ) project_shifted_filter).toRingHom =
        (aeval (R := ℤ) fun q => φ ⟨theta_power_homogeneous_poly q, h_w_ne_zero q⟩).toRingHom := by
      rw [h_phi_eq_2]
      refine RingHom.ext fun p => ?_
      show algebraMap F S.E (aeval project_shifted_filter p) = aeval (algebraMap F S.E ∘ project_shifted_filter) p
      rw [aeval_algebraMap_apply]
    rw [e1]
    exact h_last_component_7 l
  obtain ⟨F', hF', f'_bound, total_coeff_degree⟩ := number_field_degree_bound_schur_vanishing_and_height_bounds e (fun _ => G (G m)) fun l =>
    ⟨_, fun h0 => h_log_f l (by
        have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (R := ℤ) project_shifted_filter).toRingHom (h_log_f l)
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact h.symm),
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (h_vanishing_wit l).1), h_max_ideal_pow_eq l⟩
  let yQ : Fin (S.r + 1) → F' := fun l => ⟨e l, f'_bound l⟩
  have aeval_vanishes : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval η q = 0 → aeval e q = 0 := by
    intro q hq
    have h_aeval_zero_11 : aeval (fun l => algebraMap C Ω (η l)) (map (algebraMap S.k S.E) q) = 0 := by
      rw [aeval_map_algebraMap, show (fun l => algebraMap C Ω (η l)) = algebraMap C Ω ∘ η from rfl,
        aeval_algebraMap_apply, hq, map_zero]
    have h := aeval_preserved_under_subalgebra_hom A φ (fun l => algebraMap C Ω (η l)) h_trace_eq _ h_aeval_zero_11
    rwa [aeval_map_algebraMap] at h
  have h_place_height : e o = 1 := by
    have h := aeval_vanishes (X o - 1) (by simp [hη.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.pointed_stalk_hom S.E, Q.compatibility_condition_extension_data_boundedness e :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous (fun i => aeval_vanishes _ (hη.2.2 i))
      ⟨o, hη.1, by rw [h_place_height]; exact one_ne_zero⟩
  have log_height_comp : P.compatibility_condition_extension_data_boundedness fun l => φ ⟨ξ l, h_complexity_bound_3 (some l)⟩ := by
    have e2 : (fun l => φ ⟨ξ l, h_complexity_bound_3 (some l)⟩) = x := funext fun l => h_image_in_nhds (some l)
    rw [e2]
    exact hPx
  obtain ⟨hPQ, h_parity_preserving⟩ := valuation_difference_in_stabilizer_subgroup S h_meromorphic_entries h_coeff_zero_eq tree_last_prop (by rw [← hδ]; exact h_loc_bound) hstab hσ
    ((h_meromorphic_entries.membership_iff_range_subset hσ).2 sigma_fixes_xi) A φ (fun l => h_complexity_bound_3 (some l)) h_trace_eq log_height_comp hQ
  obtain ⟨hlt', -, -, h_growth_hierarchy, -⟩ := growth_hierarchy_axioms_holds G' hJ'.1
  have h_g_le_g_2 : ∀ b, G' b ≤ G'' b := fun b =>
    (h_growth_hierarchy 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (h_growth_hierarchy 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' g := fun i hi =>
    ((tower_growth_result i 50 m m hi le_rfl).trans h_omega_cond).trans (h_g_le_g_2 g)
  have eval_sum_result : ∀ i, i ≤ 10 → G^[i] m ≤ G^[10] m := fun i hi => tower_growth_result i 10 m m hi le_rfl
  haveI := hF'
  let block_determinant_construction : Fin Γ.a → F := fun i => project_shifted_filter (Sum.inr (Sum.inl i))
  have h_height_bound_8 : ∀ l, diophantine_approximation_height_bounds.ht (yQ l) ≤ G (G (G m)) * (1 + ∑ i, diophantine_approximation_height_bounds.ht (block_determinant_construction i)) := by
    intro l
    have h := root (G (G m)) F' (Fin Γ.a) (fun i => algebraMap F F' (block_determinant_construction i)) (yQ l) (h_single_poly l) (h_vanishing_wit l) ?_ ?_
    · simpa only [height_invariant_under_extension] using h
    · refine ⟨(h_single_poly l).natDegree, ?_⟩
      change aeval (algebraMap F F' ∘ block_determinant_construction) (h_single_poly l).leadingCoeff ≠ 0
      rw [aeval_algebraMap_apply]
      refine (map_ne_zero _).2 ?_
      have h1 := h_log_f l
      rw [Polynomial.leadingCoeff_map_of_injective
        (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))] at h1
      change aeval project_shifted_filter (rename (Sum.inr ∘ Sum.inl) (h_single_poly l).leadingCoeff) ≠ 0 at h1
      rwa [aeval_rename] at h1
    · apply (algebraMap F' S.E).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have eval_rename_sum_inr_eq_aeval_map : (algebraMap F' S.E).comp (aeval (R := ℤ) fun i => algebraMap F F' (block_determinant_construction i)).toRingHom =
          (aeval (R := ℤ) fun q => φ ⟨theta_power_homogeneous_poly q, h_w_ne_zero q⟩).toRingHom.comp multi_poly_index_map := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' S.E (aeval (algebraMap F F' ∘ block_determinant_construction) p) =
          aeval (fun q => φ ⟨theta_power_homogeneous_poly q, h_w_ne_zero q⟩) (rename (Sum.inr ∘ Sum.inl) p)
        rw [aeval_rename, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F F' S.E, h_phi_eq_2,
          ← aeval_algebraMap_apply]
        rfl
      rw [eval_rename_sum_inr_eq_aeval_map, ← Polynomial.eval₂_map]
      exact h_last_component_7 l
  have h_witness_48 : finrank F F' ≤ G^[3] m := by
    have norm_inv_two_real_le_one : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (tower_growth_result 1 2 m m (by norm_num) le_rfl))
    have house_pow_le_pow_house : (G (G m)) ^ (S.r + 1) ≤ G^[3] m := (hsum 2 m (G^[2] m) (S.r + 1) le_rfl norm_inv_two_real_le_one).2.2.1
    calc finrank F F' ≤ ∏ _l : Fin (S.r + 1), G (G m) := total_coeff_degree
      _ = (G (G m)) ^ (S.r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ G^[3] m := house_pow_le_pow_house
  refine ⟨H, Q, F', hF', yQ, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, δ, o', b, T',
    h_stability.2.1, h_stability.1.2.1, h_stability.2.2.1, fun l => (h_stability.2.2.2 l).mono (hto 2 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← h_loc_bound]; rfl⟩, hQ, hPQ, h_parity_preserving, ?_, ?_⟩
  · exact h_witness_48.trans (hto 3 (by norm_num))
  set d := finrank ℚ F with h_diff_def
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc : 0 ≤ S.ω.restricted_log_height_good_points_derivations z := by
    unfold gluing_data_structure_derivation_height_main.restricted_log_height_good_points_derivations
    refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have h_approx_bound_12 : ∀ {L : Type} [Field L] [NumberField L] (t : L), 0 ≤ diophantine_approximation_height_bounds.ht t := fun t =>
    div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have log_height_nonneg_4 : 0 ≤ ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q)) := Finset.sum_nonneg fun _ _ => h_approx_bound_12 _
  have h_bound_38 : 0 ≤ ∑ i, diophantine_approximation_height_bounds.ht (block_determinant_construction i) := Finset.sum_nonneg fun _ _ => h_approx_bound_12 _
  have hY : (d : ℝ) * ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q)) ≤ (G^[10] m : ℝ) * (S.ω.restricted_log_height_good_points_derivations z + d * Real.log upper_endpoint_nnreal) +
      (G (G^[10] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have bounded_rational_projection_from_linear_map : (d : ℝ) * ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q)) = ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (d : ℝ) * (Height.logHeight₁ (project_shifted_filter (mv_polynomial_split_var_equiv q)) / d) = _
      field_simp
      rfl
    have height_sum_le : ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ i, Height.logHeight₁ (x' i) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 := Height.zero_le_logHeight₁ (x' none)
      have h2 : 0 ≤ ∑ a, Height.logHeight₁ (x' (some (Sum.inl a))) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      linarith
    have hR1 : 0 ≤ Real.log upper_endpoint_nnreal := Real.log_nonneg (by exact_mod_cast r_nonneg)
    have field_descent_to_valuation : (G (G^[3] m) : ℝ) ≤ G^[10] m := by
      exact_mod_cast (show G (G^[3] m) ≤ G^[10] m from
        (Function.iterate_succ_apply' G 3 m).symm.le.trans (eval_sum_result 4 (by norm_num)))
    have iterate_mono_x : (G (G^[3] m + d) : ℝ) ≤ G (G^[10] m + d) := by
      exact_mod_cast hG.1 (Nat.add_le_add_right (eval_sum_result 3 (by norm_num)) d)
    have hcs : 0 ≤ S.ω.restricted_log_height_good_points_derivations z + d * Real.log upper_endpoint_nnreal := by positivity
    have valuation_subring_integral_2 := mul_le_mul_of_nonneg_left log_norm_bound (Nat.cast_nonneg (G (G^[3] m)) : (0 : ℝ) ≤ G (G^[3] m))
    have analytic_approx := mul_le_mul_of_nonneg_right field_descent_to_valuation hcs
    have iterated_tower_bounds_2 := mul_le_mul_of_nonneg_right iterate_mono_x (show (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith)
    rw [bounded_rational_projection_from_linear_map]
    linarith [height_sum_le, hbound]
  have hU : ∑ i, diophantine_approximation_height_bounds.ht (block_determinant_construction i) ≤ (Γ.a : ℝ) * (G^[10] m : ℝ) * (1 + ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q))) := by
    have h7 : (G (G (G (G^[4] m))) : ℝ) ≤ G^[10] m := by exact_mod_cast (eval_sum_result 7 (by norm_num))
    calc ∑ i, diophantine_approximation_height_bounds.ht (block_determinant_construction i) ≤ ∑ _i : Fin Γ.a, (G^[10] m : ℝ) * (1 + ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q))) :=
          Finset.sum_le_sum fun i _ => (height_bound_shifted_2 i).trans (mul_le_mul_of_nonneg_right h7 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : ∑ l, diophantine_approximation_height_bounds.ht (yQ l) ≤ ((S.r + 1 : ℕ) : ℝ) * (G^[10] m : ℝ) * (1 + ∑ i, diophantine_approximation_height_bounds.ht (block_determinant_construction i)) := by
    have h3 : (G (G (G m)) : ℝ) ≤ G^[10] m := by exact_mod_cast (eval_sum_result 3 (by norm_num))
    calc ∑ l, diophantine_approximation_height_bounds.ht (yQ l) ≤ ∑ _l : Fin (S.r + 1), (G^[10] m : ℝ) * (1 + ∑ i, diophantine_approximation_height_bounds.ht (block_determinant_construction i)) :=
          Finset.sum_le_sum fun l _ => (h_height_bound_8 l).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL : logHeight yQ ≤ (finrank F F' : ℝ) * d * ∑ l, diophantine_approximation_height_bounds.ht (yQ l) := by
    calc logHeight yQ ≤ (finrank ℚ F' : ℝ) * ∑ l, diophantine_approximation_height_bounds.ht (yQ l) := log_height_sum_bound_schur_vanishing_and_height_bounds yQ
      _ = _ := by rw [← Module.finrank_mul_finrank ℚ F F']; push_cast; ring
  have ha : Γ.a ≤ G^[10] m := (by have := Γ.card; omega : Γ.a ≤ G m).trans (eval_sum_result 1 (by norm_num))
  have hn : S.r + 1 ≤ G^[10] m := hr1.trans ((hlt m).le.trans (eval_sum_result 1 (by norm_num)))
  have hR' : upper_endpoint_nnreal ≤ G^[10] m := h_eventually_bound.trans (h_iterate_product_bound.trans (eval_sum_result 5 (by norm_num)))
  exact iterated_growth_bound_schur_vanishing_and_height_bounds left_kernel_of_one_minus_eps hJ' h_omega_cond hc hD (h_witness_48.trans (eval_sum_result 3 (by norm_num))) ha hn r_nonneg hR' hY hU hV hL

end schur_vanishing_and_height_bounds

open schur_vanishing_and_height_bounds in
theorem two_step_hop_full_bound : schur_vanishing_and_height_bounds := by
  intro G G' G'' left_kernel_of_one_minus_eps hJ' hT bound_result_2 h_log_height_7 h_cast_nonneg_3 abs_fp_eq_fp h_kernel_bound_3 h_holomorphic_inv mult_eval_graded_ideal g k _ _ θ r ι ι' _ ρ hρ ω G₀ homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hsize analyticity_hyp K _ _ o ζ
    hgen σ hσ bounded_dependence_10 F E _ _ _ _ _ _ _ _ z P hP h_stabilizer_comap
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact height_bound_with_additive_subgroup left_kernel_of_one_minus_eps hJ' hT bound_result_2 h_log_height_7 h_cast_nonneg_3 abs_fp_eq_fp h_kernel_bound_3 h_holomorphic_inv mult_eval_graded_ideal ⟨k, r, ι, ρ, hρ, ω, G₀, homogeneous_submodule_as_span, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, E⟩
    ⟨inferInstance, hsize, analyticity_hyp⟩ K o ζ hgen hσ bounded_dependence_10 F z P hP h_stabilizer_comap

end valuation_height_bounds_4.derivation_height_main
