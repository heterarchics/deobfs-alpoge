import Proofs.automorphic_form_group_action

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.homogeneous_vanishing_approximation
open Matrix almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance B.approx_pair_polynomial_approximation_bounds_2 MvPolynomial
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ Λ : Subgroup (gl_int D.n)} {k j r : ℕ} {f : period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {J J' : vec_2 D.n ℝ}
  {B B' : period_domain_seminorm_axiom_bundle D.L D.y₀}
variable (Γ k) in
def modular_form_submodule : Submodule ℂ (period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) where
  carrier := {f | modular_form_structure D.L D.y₀ Γ k f}
  add_mem' := relation_additive_automorphic_form_group_action_relations
  zero_mem' := relation_zero_k
  smul_mem' := fun c f h => by
    have := generating_mul (f := fun _ => c) (k := 0) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖c‖ ^ 2, fun _ _ _ => by simp⟩ h
    rw [zero_add] at this
    exact this
theorem f_eval_valuation_le_one (l : Λ ≤ Γ) (h : modular_form_structure D.L D.y₀ Γ k f) : modular_form_structure D.L D.y₀ Λ k f := ⟨h.1, h.2, fun γ u => h.3 γ (l u), h.4⟩
theorem homogeneous_polynomial_eval (h : ∀ i, modular_form_structure D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    modular_form_structure D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, P.coeff m • ∏ i ∈ m.support, θ i ^ m i from funext fun B => by simp [eval_eq]]
  refine (modular_form_submodule Γ (k * j)).sum_mem fun m u => (modular_form_submodule Γ _).smul_mem _ ?_
  rw [← show ∑ i ∈ m.support, m i = j from by_contra fun z => mem_support_iff.1 u (p.coeff_eq_zero z), Finset.mul_sum]
  exact relation_finset_product _ fun i => relation_power_automorphic_form_group_action_relations (h i) _
def has_base_supp (f : period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (J : vec_2 D.n ℝ) : Prop := ∀ B, matrix_factorization_of_submodule D.L D.y₀ J B → f B = 0
theorem ratio_of_values_A1 (lv : F.theta_abelian_variety_heights) (l : Λ ≤ Γ) (g : Γ ≤ D.tag_of 1) (h : (Λ.subgroupOf (D.tag_of 1)).FiniteIndex) : galois_scheme_definitions D.L D.y₀ Γ :=
  ⟨fun _ u => good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv (g u), _, Set.finite_range fun q : D.tag_of 1 ⧸ Λ.subgroupOf (D.tag_of 1) => q.out.1, fun γ u =>
    ⟨_, ⟨(⟨γ, good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv u⟩ : D.tag_of 1), rfl⟩, l (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))⟩⟩
theorem fin (lv : F.theta_abelian_variety_heights) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : fast_growing_bounds_algebraic.B.efficient_domain_existence) (a : galois_scheme_definitions D.L D.y₀ Γ) {ι : Type} (g : ι → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ)
    (h : ∀ i, ∃ k, modular_form_structure D.L D.y₀ Γ k (g i)) : ∃ s : Set ι, s.Finite ∧ ∀ J ∈ D.X, (∀ i ∈ s, has_base_supp (g i) J) → ∀ i, has_base_supp (g i) J := by
  obtain ⟨_, ⟨s, u, rfl⟩, m⟩ := (subgroup_finiteness_property_base D Γ a).1.wf ((fun s : Set ι => {J ∈ D.X | ∀ i ∈ s, has_base_supp (g i) J}) '' {s | s.Finite})
    ⟨_, ∅, Set.finite_empty, rfl⟩ (Set.forall_mem_image.2 fun s _ => (theta_specialization D Γ (fun γ u => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (a.1 γ u)) _).1
      ⟨g '' s, Set.forall_mem_image.2 fun i _ => h i, Set.ext fun J => and_congr_right fun _ =>
        ⟨fun z => Set.forall_mem_image.2 z, fun z i v => z _ ⟨i, v, rfl⟩⟩⟩)
  exact ⟨s, u, fun J x y i => (m ⟨insert i s, u.insert i, rfl⟩ (fun _ z => ⟨z.1, fun i v => z.2 i (.inr v)⟩) ⟨x, y⟩).2 i (.inl rfl)⟩
variable (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition)
include fr
theorem iterate_R_ge_two (u : matrix_factorization_of_submodule D.L D.y₀ J B) (v : matrix_factorization_of_submodule D.L D.y₀ J B') (k : ℕ) : ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ f, modular_form_structure D.L D.y₀ Γ k f → f B' = s * f B := by
  obtain ⟨B₀, T, d, _, -, -, -, h⟩ := fr D
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity, -⟩ := ((h J u.1).2.2.2.2.2 B u).2
  obtain ⟨w', w_of_WEx_identity, W_cubed_zero, -⟩ := ((h J u.1).2.2.2.2.2 B' v).2
  refine ⟨w.det ^ k / w'.det ^ k, div_ne_zero (pow_ne_zero k w_is_grade_zero) (pow_ne_zero k w_of_WEx_identity), fun Γ f a => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero k w_of_WEx_identity), mul_comm (w.det ^ k)]
  exact ((congrArg (f · * _) W_cubed_zero).trans (a.wt _ _ (h J u.1).1 w' w_of_WEx_identity)).trans ((congrArg (f · * _) w_of_EE_identity).trans (a.wt _ _ (h J u.1).1 w w_is_grade_zero)).symm
variable (h : ∀ i, modular_form_structure D.L D.y₀ Γ k (θ i))
include h
theorem fderiv_scalar_mul_analytic (u : matrix_factorization_of_submodule D.L D.y₀ J B) {x} : x ∈ span_membership_set D.L D.y₀ θ {J} ↔ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B :=
  ⟨by
    rintro ⟨_, rfl, B', v, s, s0, rfl⟩
    obtain ⟨t, t0, e⟩ := iterate_R_ge_two fr u v k
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => by rw [e Γ _ (h i), mul_assoc]⟩, fun e => ⟨J, rfl, B, u, e⟩⟩
theorem exists_compact_containing_distributions (σ : ℂ ≃+* ℂ) (u : matrix_factorization_of_submodule D.L D.y₀ J B) (v : matrix_factorization_of_submodule D.L D.y₀ J' B') {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, σ (θ i B) = s * θ i B') :
    (σ ∘ ·) '' span_membership_set D.L D.y₀ θ {J} = span_membership_set D.L D.y₀ θ {J'} := Set.ext fun x => by
  simp only [Set.mem_image, fderiv_scalar_mul_analytic fr h u, fderiv_scalar_mul_analytic fr h v]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, t0, rfl⟩, rfl⟩
    exact ⟨σ t * s, mul_ne_zero (by simpa using t0) s0, funext fun i => by simp [e, mul_assoc]⟩
  · rintro ⟨t, t0, rfl⟩
    exact ⟨_, ⟨σ.symm (t * s⁻¹), by simp [t0, s0], rfl⟩, funext fun i => by simp [e, mul_assoc, s0]⟩
end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.homogeneous_vanishing_approximation
