import Proofs.diophantine_approx_bounds_2
import Proofs.lie_algebra_ad_stability

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.K
open almost_complex_lattice_automorphic Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [derivation_basis_structure K E] {T : section_retraction_structure K} {L : structure_alt_jac n} {D : data_bundle_almost_complex_lattice_automorphic}
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family proj_second_component)

theorem norm_definable_in_complex_case [class_zero_characterization T] [class_preserves_equivalence T s] [Field E] [PerfectoidData K E] [sc_reaches_class s (to_lex_ordering K E) i] [bounded_by_s_class s D.L j] : class_bounded_equivalence T s (fun _ (g : sq_matrix D.n E) => N.is_good_transform D g) (max i j + 16) :=
  have h := (inferInstance : class_bounded_equivalence T s (fun _ (g : sq_matrix D.n E × Unit) => IsUnit g.1.det ∧ ∀ x, g.1 * ad D.L E x = ad D.L E (g.1 *ᵥ x) * g.1) _)
  (h.comp _ _ _ (h' := pair_well_formed h.c)).up'
instance class_bounded_equivalence.gamma_in_level3_implies_L_property [class_zero_characterization T] [class_preserves_equivalence T s] [Field E] [PerfectoidData K E] [sc_reaches_class s (to_lex_ordering K E) i] [bounded_by_s_class s D.L j] [derivation_basis_structure K α] {f : α → sq_matrix D.n E} [function_definable T s f k] :
    class_bounded_equivalence T s (fun _ a => N.is_good_transform D (f a)) (max (max i j + 16) k + 2) := norm_definable_in_complex_case.compose_single α f k
variable [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] [derivation_basis_structure ℝ α]
theorem domain_membership_definable [bounded_by_s_class s D.L j] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ y => y ∈ special_mu_set D.L) (j + 23) :=
  have h := (inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (y : vec_2 D.n ℝ × Unit) => ad D.L ℝ y.1 ^ 3 = -ad D.L ℝ y.1 ∧ (D.real_quadratic_operator y.1).PosDef) _)
  (h.comp _ _ _ (h' := pair_well_formed h.c)).up'
instance class_bounded_equivalence.special_mu_set [bounded_by_s_class s D.L j] {f : α → vec_2 D.n ℝ} [function_definable theta_series_sum_theta_series_lie_algebra s f i] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => f a ∈ special_mu_set D.L) (max (j + 23) i + 2) := domain_membership_definable.compose_single α f i
instance class_bounded_equivalence.pp [bounded_by_s_class s D.L j] {f g : α → vec_2 D.n ℝ} [function_definable theta_series_sum_theta_series_lie_algebra s f i] [function_definable theta_series_sum_theta_series_lie_algebra s g k] :
    class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => f a ∈ D.pp (g a)) (max j (max i k) + 14) :=
  (class_bounded_equivalence.compose_two (S := fun _ v y => ∃ x, ad D.L ℝ y *ᵥ x = v) inferInstance α f g i k).up'
instance class_bounded_equivalence.transitive_via [bounded_by_s_class s D.L j] {f : α → sq_matrix D.n ℂ} {g : α → vec_2 D.n ℝ} [function_definable theta_series_sum_theta_series_lie_algebra s f i] [function_definable theta_series_sum_theta_series_lie_algebra s g k] :
    class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => D.good_matrix_predicate (f a) (g a)) (max j (max i k) + 30) :=
  (class_bounded_equivalence.compose_two (S := fun _ v y => D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.filter_add_step y) * v * D.filter_add_step y = 0) inferInstance α f g i k).up'
instance function_definable_alt.co [bounded_by_s_class s D.L j] : function_definable_alt theta_series_sum_theta_series_lie_algebra s (fun p : vec_2 D.n ℝ × vec_2 D.n ℝ => D.co p.1 p.2) (j + 50) :=
  ⟨(inferInstance : bracket_structure theta_series_sum_theta_series_lie_algebra s (fun p : vec_2 D.n ℝ × vec_2 D.n ℝ =>
    I • ((D.pm p.2 * D.pm p.1 + (1 - D.pm p.2) * (1 - D.pm p.1))⁻¹ *ᵥ (D.pm p.2 *ᵥ unit_conjugate p.1))) _).up'⟩
variable [diophantine_approx_class s D j]
omit [derivation_basis_structure ℝ α] in
theorem domain_X_membership_definable : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ y => y ∈ D.X) (j + 45) :=
  (inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (y : vec_2 D.n ℝ) => ∃ b : vec_2 D.n ℝ, ((1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ b = 0 ∧
    PosDef (D.real_quadratic_operator D.y₀ * (1 - ad D.L ℝ b ^ 2) : sq_matrix D.n ℝ)) ∧
    ((1 - ad D.L ℝ b)⁻¹ * (1 + ad D.L ℝ b)) *ᵥ D.y₀ = y) _).up'.congr_pred fun _ y => by
      exact (Set.ext_iff.1 (L.lie_algebra_property_instance _ D.L _ D.mem).1.image_eq y).symm
instance class_bounded_equivalence.affine_set {f : α → vec_2 D.n ℝ} [function_definable theta_series_sum_theta_series_lie_algebra s f i] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => f a ∈ D.X) (max (j + 45) i + 2) := domain_X_membership_definable.compose_single α f i
instance class_bounded_equivalence.submonoid_element_is_nonsingular {f : α → sq_matrix D.n ℝ} [function_definable theta_series_sum_theta_series_lie_algebra s f i] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => uniformly_expressible_family D (f a)) (max i j + 55) :=
  ((inferInstance : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (g : sq_matrix D.n ℝ × Unit) => N.is_good_transform D g.1 ∧ ∀ y ∈ D.X, g.1 *ᵥ y ∈ D.X) _).compose_two
    (S := fun _ g _ => uniformly_expressible_family D g) α f (fun _ => ()) i i (v := ⟨⟨(class_bounded_equivalence.const (h := ⟨Fintype.card_sum.trans_le
      (sc_reaches_class.b_matrix_equality_from_gamma (function_definable.p (T := theta_series_sum_theta_series_lie_algebra) (f := f)).g.c).le⟩)).congr_pred fun _ _ => iff_true_intro rfl⟩⟩)).up'
section
variable {x y : α → vec_2 D.n ℝ} [u : function_definable theta_series_sum_theta_series_lie_algebra s x k] [v : function_definable theta_series_sum_theta_series_lie_algebra s y l]
instance class_bounded_equivalence.lift_frame_iff {g : α → sq_matrix D.n ℂ} [function_definable theta_series_sum_theta_series_lie_algebra s g i] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => N.is_fixed_point_condition D (g a) (x a) (y a)) (max (max i j) (max k l) + 55) :=
  (class_bounded_equivalence.compose_two (S := fun _ g (p : vec_2 D.n ℝ × vec_2 D.n ℝ) => p.2 ∈ D.X ∧ D.filter_add_step p.2 *ᵥ (unit_conjugate p.2 - g *ᵥ unit_conjugate p.1) = unit_conjugate p.2 - g *ᵥ unit_conjugate p.1)
    inferInstance α g (fun a => (x a, y a)) i _ (v := ⟨u.p.mk' v.p⟩)).up'
instance class_bounded_equivalence.transpose_2 {g : α → vec_2 D.n ℂ} [function_definable theta_series_sum_theta_series_lie_algebra s g i] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ a => D.structure_morphism_data (g a) (x a) (y a)) (max (max i j) (max k l) + 80) :=
  (class_bounded_equivalence.lift_frame_iff (g := fun a => D.e2 (g a))).up'
end
instance function_definable_alt.twisted_determinant : function_definable_alt theta_series_sum_theta_series_lie_algebra s (fun p : sq_matrix D.n ℂ × vec_2 D.n ℝ => D.twisted_determinant p.1 p.2) (j + 70) :=
  ⟨(bracket_structure.comp₂ (g := fun (g : sq_matrix D.n ℂ) ξ => (D.filter_add_step D.y₀ * g * D.e2 ξ * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀)).det) bracket_structure.of_symm_c _ Prod.fst
    (fun p : sq_matrix D.n ℂ × vec_2 D.n ℝ => D.co D.y₀ p.2) _ _).up'⟩
instance function_definable_alt.determinant_of_identity_is_zero : function_definable_alt theta_series_sum_theta_series_lie_algebra s (D.co D.y₀) (j + 55) := ⟨(function_definable_alt.co.p.comp₂ _ (fun _ => D.y₀) (fun y => y) _ _).up'⟩
instance function_definable_alt.proj_second_component : function_definable_alt theta_series_sum_theta_series_lie_algebra s (proj_second_component D) (j + 62) :=
  ⟨(bracket_structure.comp (g := fun ξ : vec_2 D.n ℂ => D.e2 (-star ξ)) function_definable_alt.filter_add_step.p _ (D.co D.y₀) _ (h' := ⟨function_definable_alt.determinant_of_identity_is_zero.p⟩)).up'⟩
instance function_definable_alt.inner_product_of_Z_up : function_definable_alt theta_series_sum_theta_series_lie_algebra s (matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D) (j + 85) :=
  ⟨(function_definable_alt.implies_E.p.comp _ _ _ (h' := ⟨function_definable_alt.twisted_determinant.p.comp₂ _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component D) (fun y => y) _ _ (u := ⟨function_definable_alt.proj_second_component.p⟩)⟩)).up'⟩

example {R : ℕ} (alternating_form : bounded_equivalence_instance_two) (h : bounded_integral_element_bounded_integrality D R) : derivation_eval_structure (A 150 R) fun b : ℝ => ∀ y ∈ D.X, ‖y‖ * matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y ≤ b ∧ ‖D.co D.y₀ y‖ ≤ b := by
  have := alternating_form.sc_from_ack_two h.1
  have : diophantine_approx_class (sc_from_ack_two h.1) D 0 := ⟨h⟩
  exact predicate_approximation_truncation (sc_from_ack_two h.1) 150

end fast_growing_bounds_algebraic.K
