import Mathlib
import Proofs.weierstrass_curve_parametrization_2
import Proofs.weierstrass_elliptic_functions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.coordinate_subspace_projections

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z

noncomputable section

def coordinate_subspace_linear_equiv (J : Finset (Fin 4)) : recurrence_seq J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := fun i => (v : Fin 4 → ℂ) i
  invFun g := ⟨fun i => if h : i ∈ J then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, v.2 i hi]
  right_inv g := by
    funext i
    simp [i.2]

theorem coordinate_subspace_dimension (J : Finset (Fin 4)) : Module.finrank ℂ (recurrence_seq J) = J.card := by
  rw [(coordinate_subspace_linear_equiv J).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem submodule_of_coordinate_subspace_has_basis (J : Finset (Fin 4)) (P : Submodule ℂ (Fin 4 → ℂ)) (hP : P ≤ recurrence_seq J) :
    ∃ u : Fin J.card → Fin 4 → ℂ, Module.finrank ℂ P ≤ J.card ∧ LinearIndependent ℂ u ∧
      (∀ j, u j ∈ recurrence_seq J) ∧ ∀ j : Fin J.card, (j : ℕ) < Module.finrank ℂ P → u j ∈ P := by
  set P' : Submodule ℂ (recurrence_seq J) := P.comap (recurrence_seq J).subtype with hP'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P'
  have ha : Module.finrank ℂ P' = Module.finrank ℂ P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  let conditional_selector := Module.finBasis ℂ P'
  let bQ := Module.finBasis ℂ Q
  let B := (conditional_selector.prod bQ).map (Submodule.prodEquivOfIsCompl P' Q hQ)
  have hab : Module.finrank ℂ P' + Module.finrank ℂ Q = J.card := by
    rw [← coordinate_subspace_dimension J, Module.finrank_eq_card_basis B]
    simp
  let B' := B.reindex (finSumFinEquiv.trans (finCongr hab))
  refine ⟨fun j => ((B' j : recurrence_seq J) : Fin 4 → ℂ), ?_, ?_, fun j => (B' j).2, ?_⟩
  · rw [← ha, ← hab]
    exact Nat.le_add_right _ _
  · exact B'.linearIndependent.map' (recurrence_seq J).subtype (Submodule.ker_subtype _)
  · intro j hj
    rw [← ha] at hj
    have hj' : (finSumFinEquiv.trans (finCongr hab)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : (B' j : recurrence_seq J) ∈ P' := by
      simp only [B', Module.Basis.reindex_apply, hj', B, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact (conditional_selector ⟨j, hj⟩).2
    exact hmem

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.coordinate_subspace_projections

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.coordinate_subspace_projections

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z

theorem complement_projection_maps_into_coordinate_subspace {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V)
    (W : Submodule ℂ (Fin 4 → ℂ)) : W.map (proj h) ≤ recurrence_seq J := by
  rintro _ ⟨w, -, rfl⟩
  exact (Submodule.projectionOnto (recurrence_seq J) V h w).2

theorem proj_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V)
    (w : Fin 4 → ℂ) : proj h w ∈ recurrence_seq J :=
  (Submodule.projectionOnto (recurrence_seq J) V h w).2

theorem evaluation_ideal_contains_kernel (h_vanishing_3 : approximable_class_algebra_closure) {l : ℂ} (Λ : lattice_relation_data l) :
    base_ideal Λ ≤ RingHom.ker (MvPolynomial.aeval Λ.zeta_eval_pair) := by
  intro b hb
  rw [RingHom.mem_ker]
  exact h_vanishing_3 l Λ _ (half_lattice_property Λ) b hb

end elliptic_torsion_conjecture.weierstrass_period_bounds.coordinate_subspace_projections

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.coordinate_subspace_projections

theorem base_z_property : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.main_theorem_conjunction_taylor_shift_ideal_variety := by
  intro h_intro_85 h_vanishing_3 h_inj_2 h_bound_intro h_intro_param_4 h_bound_param_3 h_bound_param_2 term_molqgx h_inj_3 h_param_19 hinj bound_add_diophantine_approximation_bounds_7 h_normal_form l Λ D T hT F hF total_coeff_degree h_homogeneous_in_set hβ
  obtain ⟨r, -, p, hp, hIp, hpq, e, he, c, valued_unique_under_divisibility⟩ :=
    h_intro_85 (fun r => eigenspace_approximation_bound Λ F (r * ((144 * D) ^ 2 + 1))) (RingHom.ker (MvPolynomial.aeval Λ.zeta_eval_pair))
      (RingHom.ker_isPrime _)
      (fun r _ => ideal_monotone_in_n Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      (by
        refine sup_le (evaluation_ideal_contains_kernel h_vanishing_3 Λ) ?_
        rw [Ideal.span_le]
        rintro b ⟨κ, hκ, rfl⟩
        exact RingHom.mem_ker.mpr (h_homogeneous_in_set κ (hκ.trans_lt hT)))
  have h_intro_var_69 : eigenspace_approximation_bound Λ F (r * ((144 * D) ^ 2 + 1)) ≤ p :=
    (ideal_monotone_in_n Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hIp
  have h_base_ideal_le_p : base_ideal Λ ≤ p := le_sup_left.trans h_intro_var_69
  have h_point_map_additive : rename_low_vars F ∈ p :=
    hIp (Ideal.mem_sup_right (Ideal.subset_span ⟨fun _ => 0, by simp, rfl⟩))
  have kernel_nonzero : (definable_by_bounded_degree_polynomials Λ p).Nonempty :=
    ⟨fun i => Λ.half_periods i / 2, half_lattice_property Λ, fun b hb => RingHom.mem_ker.mp (hpq hb)⟩
  refine h_param_19 l Λ D (Stab Λ p) (h_inj_2 l Λ p F hF h_point_map_additive kernel_nonzero) hβ ?_
  intro J h Γ hΓ hdist
  obtain ⟨p1, hgen⟩ := h_bound_param_3 l Λ p hp J Γ
  obtain ⟨u, h_sigma_pow, h_basis_prop, h_submodule_basis, h_basis⟩ := submodule_of_coordinate_subspace_has_basis J _ (complement_projection_maps_into_coordinate_subspace h Λ.period_range_submodule)
  have h_gamma_in_recurrence : ∀ γ ∈ Γ, γ ∈ recurrence_seq J := by
    intro γ hγ
    obtain ⟨la, -, rfl⟩ := hΓ γ hγ
    exact proj_mem h la
  refine h_inj_3 hinj l Λ D ((144 * D) ^ 2 + 1) c (sig Λ h) J u Γ p1
    (target_set_definition Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1) (Nat.le_add_left _ _) rfl h_sigma_pow h_submodule_basis h_basis_prop
    h_gamma_in_recurrence hdist hgen.1 (fun γ hγ i hi => (hgen.2 i hi).1 γ hγ)
    (h_bound_intro l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 total_coeff_degree) ?_
  intro γ hγ
  rw [h_intro_param_4 bound_add_diophantine_approximation_bounds_7 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 u total_coeff_degree h_submodule_basis h_gamma_in_recurrence hgen γ hγ]
  exact ⟨fun f hf => h_bound_param_2 l Λ F ((144 * D) ^ 2 + 1) r p J h Γ p1 u hIp h_basis hΓ γ hγ f hf,
    fun k => term_molqgx h_normal_form hinj l Λ F (r * ((144 * D) ^ 2 + 1)) c p e J h Γ p1 u hp h_base_ideal_le_p h_intro_var_69 he valued_unique_under_divisibility
      kernel_nonzero rfl h_submodule_basis h_basis_prop hΓ hgen γ hγ k⟩

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.coordinate_subspace_projections

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.U

theorem period_pair_nonzero_implies_nonsingular (L : PeriodPair) (c z : ℂ) (h : weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z ≠ 0) :
    z ∉ L.lattice ∧ (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c).toAffine.Nonsingular (shifted_weierstrass_p_weierstrass_curve_parametrization L c z) (half_deriv_weierstrass_p_weierstrass_curve_parametrization L z) := by
  by_contra hc
  apply h
  simp only [weierstrass_parametrization_point, dif_neg hc]

end elliptic_torsion_conjecture.weierstrass_period_bounds.coordinate_subspace_projections

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.weierstrass_period_bounds.coordinate_subspace_projections WeierstrassCurve.Affine

theorem z_property_from_injectivity (h : weierstrass_p_injective_mod_lattice_weierstrass_curve_parametrization) : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.injectivity_on_nonlattice := h

theorem z_property_from_surjectivity (h : weierstrass_p_surjective_weierstrass_curve_parametrization) : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.surjectivity_onto_weierstrass_curve := by
  intro L x y hxy
  obtain ⟨z, hz, hx⟩ := h L x
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hx] at hsq
  have hfac : (PeriodPair.derivWeierstrassP L z - y) * (PeriodPair.derivWeierstrassP L z + y) = 0 := by
    linear_combination hsq - hxy
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨z, hz, hx, by linear_combination h1⟩
  · refine ⟨-z, by simpa using hz, by rw [L.weierstrassP_neg, hx], ?_⟩
    rw [L.derivWeierstrassP_neg]
    linear_combination -h1

theorem z_property_from_matrix_inverse_det_derivative (h : derivation_integrality) : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.addition_formula_wp := by
  intro L a b ha hb hab kernel_nonzero
  obtain ⟨det_function_exists, existence_of_differentiable_determinant_function, -⟩ := h L 0
  have key := det_function_exists a b
  have Ha := period_pair_nonzero_implies_nonsingular L 0 a (fun h0 => ha ((existence_of_differentiable_determinant_function a).mp h0))
  have height_bound_condition_valuation_equivalence_asymptotics := period_pair_nonzero_implies_nonsingular L 0 b (fun h0 => hb ((existence_of_differentiable_determinant_function b).mp h0))
  have Hab := period_pair_nonzero_implies_nonsingular L 0 (a + b) (fun h0 => hab ((existence_of_differentiable_determinant_function (a + b)).mp h0))
  have hx : shifted_weierstrass_p_weierstrass_curve_parametrization L 0 a ≠ shifted_weierstrass_p_weierstrass_curve_parametrization L 0 b := by simpa [shifted_weierstrass_p_weierstrass_curve_parametrization] using kernel_nonzero
  simp only [weierstrass_parametrization_point, dif_pos Ha, dif_pos height_bound_condition_valuation_equivalence_asymptotics, dif_pos Hab] at key
  rw [Point.add_of_X_ne hx] at key
  simp only [Point.some.injEq] at key
  have matrix_right_inverse := key.1
  rw [slope_of_X_ne hx] at matrix_right_inverse
  simp only [addX, shifted_weierstrass_p_weierstrass_curve_parametrization, half_deriv_weierstrass_p_weierstrass_curve_parametrization, weierstrass_curve_from_period_pair_weierstrass_curve_parametrization] at matrix_right_inverse
  have hd : PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  simp only [zero_div, sub_zero, zero_mul, add_zero] at matrix_right_inverse
  rw [matrix_right_inverse]
  field_simp
  ring

end elliptic_torsion_conjecture.weierstrass_period_bounds
