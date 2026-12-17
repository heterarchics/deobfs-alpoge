module
public import Proofs.derivation_height_nonvanishing
public import Proofs.galois_torsion_root_bounds
public import Proofs.mv_polynomial_galois_fixed
public import Proofs.adjoin_range_galois_subgroup
public import Proofs.conjugated_derivation_galois
public import Proofs.trans_degree_iteration
public import Proofs.derivation_extension_kernel
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open bounded_height_framework.V.algebraic_independence_bounding galois_torsion_and_derivations

theorem implication_from_divisibility_closure_holds : galois_torsion_and_derivations := by
  intro _ G G' left_kernel_of_one_minus_eps hT h_cast_nonneg_3 abs_fp_eq_fp h_param_scheme S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hbasis
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have h_inj_result : Lift G G' := left_kernel_of_one_minus_eps.lift
  obtain ⟨_, h_condition, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_condition.2.2.2.1
  have h_remainder_13 : S.ω.g ≤ g := h_condition.2.2.2.2.2.1
  have bound_monotone_exponent : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => h_inj_result.le hx hi
  obtain ⟨C, ⟨Γ⟩⟩ := h_cast_nonneg_3 S g θ hS Ω P o ξ T hP hbasis
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨Q, η, H, δ, o', b, T', hη, hQ, h_theta_bound_5, -, hδ, hH, h_diff_implies_strict, h_comp_witness⟩ :=
    abs_fp_eq_fp S (G g) θ (hS.mono (hG.lower_tail_sup g).le) Ω C P o ξ Γ
  subst hδ
  set f := IsScalarTower.toAlgHom S.k C Ω
  have hQf : (S.G.map S.homogeneous f Q).compatibility_condition_extension_data_boundedness fun l => f (η l) := S.G.base_change_map_ideal_hom_spec S.homogeneous f hQ
  have eventually_eq_f : S.ω.base_point_condition o fun l => f (η l) :=
    ⟨hη.1, show f (η o) = 1 by rw [hη.2.1, map_one], fun i => by
      rw [← MvPolynomial.comp_aeval_apply, hη.2.2 i, map_zero]⟩
  have h_bounded_dependence_20 : ∀ l, bounded_dependence_with_constant (G^[3] g) (fun t : T => ξ t) (f (η l)) := fun l =>
    transcendence_degree_iteration_step hG hT hbasis Γ (h_theta_bound_5 l)
  obtain ⟨a, w, hw, hfix, log_height_upper_bound_height_bounds_and_monotonicity⟩ := transcendence_basis_independence_iteration hG hT hS hP hbasis Γ
  have bounded_dependence : ∀ l, bounded_dependence_with_constant (G^[40] (G^[3] g)) w (f (η l)) := fun l =>
    log_height_upper_bound_height_bounds_and_monotonicity _ (η l) (hG.le_iterate_self 3 g) (h_bounded_dependence_20 l)
  obtain ⟨n, quadratic_form_real_part_nonnegativity, hnle, nat_le_mul_height_2⟩ := torsion_bound_galois_module P hw hfix hQf bounded_dependence hH
  have hM : G^[40] (G^[3] g) ≤ G^[43] g := hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 40 le_rfl
  have hn : n ≤ G' g := by
    refine bound_monotone_exponent (i := 45) (hnle.trans (hG.factorial_leq_growth (hG.two_pow_q_le_C hM ?_))) (by norm_num)
    exact hr.trans (hG.le_iterate_self 43 g)
  have h2g : 2 * g ≤ G^[1] g := by simpa [two_mul] using hG.c_plus_8_le_C (i := 0) le_rfl le_rfl
  have h_two_g_le_iter : 2 * G (G g) ≤ G^[3] g := by
    simpa [two_mul] using hG.c_plus_8_le_C (i := 2) (x := G (G g)) (y := G (G g)) le_rfl le_rfl
  obtain ⟨V₁, hV₁, hτ₁⟩ := existence_of_finite_generating_set h_param_scheme (hP.mono (by omega : g ≤ 2 * g)) (by omega : 2 * (S.r + 1) ≤ 2 * g)
  have h_iso : g ≤ G (G g) := (hG.lower_tail_sup g).le.trans (hG.lower_tail_sup (G g)).le
  obtain ⟨V₂, hV₂, hτ₂⟩ := existence_of_finite_generating_set h_param_scheme (h_comp_witness.mono (by omega : G (G g) ≤ 2 * G (G g)))
    (by omega : 2 * (S.r + 1) ≤ 2 * G (G g))
  set V₃ : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  have hp : Γ.p ≤ G g := by have := Γ.card; omega
  have hV₃ : bounded_finset_derivation_height_main (G^[2] g) V₃ := by
    refine ⟨Finset.card_image_le.trans ?_, fun t ht => ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.entropy_subadditive (i := 1) hp (h_remainder_13.trans (hG.le_iterate_self 1 g))
    · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 ht
      exact (Γ.bounded_algebraic_dependence_2 i c).1.mono (hG.le_iterate_self 1 (G g))
  have hV : bounded_finset_derivation_height_main (G' g) (V₁ ∪ V₂ ∪ V₃) := by
    refine ((hV₁.stab_union hV₂).stab_union hV₃).mono (bound_monotone_exponent (i := 7) ?_ (by norm_num))
    have e1 : G (2 * g) ≤ G^[5] g := hG.up (hG.iterate_bound_apply_g h2g) (by norm_num)
    have e2 : G (2 * G (G g)) ≤ G^[5] g := hG.up (hG.iterate_bound_apply_g h_two_g_le_iter) (by norm_num)
    have eval_rename_sum_inr_eq_aeval_map : G^[2] g ≤ G^[5] g := hG.lift_iterate_monotone (by norm_num) le_rfl
    have h_off_diag_zero := hG.c_plus_8_le_C e1 e2
    have c_plus_8_le_c := hG.c_plus_8_le_C (hG.up h_off_diag_zero (le_refl 6)) (hG.up eval_rename_sum_inr_eq_aeval_map (by norm_num : 5 ≤ 6))
    exact c_plus_8_le_c
  have obtain_witness_2 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ c, Γ.lam i c • S.derivation_component D P c = 0) → ∀ l, D (f (η l)) = 0 := by
    intro D hD l
    have hu := (Γ.kernel D).2 hD
    have halg := (Γ.closure (f (η l))).1 ⟨η l, rfl⟩
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D.restrictScalars ℚ)
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) halg
  have automorphism_fixes_union : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V₁ ∪ V₂ ∪ V₃, τ t = t) → ∀ x,
      (x ∈ S.frobenius_twisted_vector P ↔ S.base_tag_true τ x ∈ S.frobenius_twisted_vector P) ∧ (x ∈ H ↔ S.base_tag_true τ x ∈ H) := by
    intro τ hτ x
    refine ⟨hτ₁ τ (fun t ht => hτ t (by simp [ht])) x, ?_⟩
    have h2 := hτ₂ τ (fun t ht => hτ t (by simp [ht])) x
    rwa [hH] at h2
  exact ⟨
    { H := H
      Q := S.G.map S.homogeneous f Q
      η := fun l => f (η l)
      p := Γ.p
      lam := Γ.lam
      n := n
      V := V₁ ∪ V₂ ∪ V₃
      sized := hP.mono (bound_monotone_exponent (i := 0) le_rfl (by norm_num))
      basis := hbasis
      map_4 := ⟨eventually_eq_f, hQf, fun l => (h_bounded_dependence_20 l).mono (bound_monotone_exponent le_rfl (by norm_num))⟩
      frobenius_twisted_eq := hH
      approximation_closed_under_subtraction := ⟨o', b, T', h_comp_witness.mono (bound_monotone_exponent (i := 2) le_rfl (by norm_num))⟩
      le := h_diff_implies_strict
      exists_mth_root_in_idele_group := add_subgroup_property _ hH
      index := ⟨quadratic_form_real_part_nonnegativity, hn, nat_le_mul_height_2⟩
      constants := ⟨hV, hp.trans (bound_monotone_exponent (i := 1) le_rfl (by norm_num)), fun i c =>
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, c), Finset.mem_univ _, rfl⟩)⟩
      frame := Γ.constant
      h_col_matrix_zero := obtain_witness_2
      basis_decomposition_implies_property := automorphism_fixes_union }⟩

end valuation_height_bounds_4.derivation_height_main
