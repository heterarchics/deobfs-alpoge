import Proofs.weight_eigenspace_actions

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.S
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set Filter Topology
open theta_series_lie_algebra (real_cast_bound_at_level)
variable {n m : ℕ} {D : theta_structure_torus_fourier_theta_series n} {y y₀ : vec_2 n ℝ} {ξ δ : vec_2 n ℂ}

def reduction_and_galois_descent : Prop := ∀ n (D : theta_structure_torus_fourier_theta_series n) y₀, is_admissible_sub D y₀ → ∃ (O : Set (vec_2 n ℂ)) (Ψ : vec_2 n ℂ → vec_2 n ℂ), Convex ℝ O ∧ 0 ∈ O ∧ Ψ 0 = m₀ D y₀ ∧
  (∀ ξ ∈ O, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ (∀ᶠ ζ in 𝓝 ξ, ad D.L ℂ (m₀ D y₀) *ᵥ ζ = -ζ → ζ ∈ O) ∧ AnalyticAt ℝ Ψ ξ ∧ structure_morphism_data D (m₀ D y₀) ξ (Ψ ξ)) ∧
  Ψ '' O = {μ | ∃ y ∈ has_relatively_compact_range D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = iterated_twist D y v s}
section
variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {w : E}
theorem linear_map_is_analytic (T : F →ₗ[ℝ] F') {f : E → F} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => T (f x)) w :=
  ((LinearMap.toContinuousLinearMap T).analyticAt _).comp h
theorem analytic_smul_const (c : ℂ) {f : E → vec_2 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => c • f x) w :=
  linear_map_is_analytic ((LinearMap.lsmul ℂ _ c).restrictScalars ℝ) h
theorem left_multiply_analytic (A : Matrix (Fin m) (Fin n) ℂ) {f : E → vec_2 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => A *ᵥ f x) w :=
  linear_map_is_analytic (A.mulVecLin.restrictScalars ℝ) h
theorem analytic_ad_action_product {f g : E → vec_2 n ℂ} (h : AnalyticAt ℝ f w) (h' : AnalyticAt ℝ g w) : AnalyticAt ℝ (fun x => ad D.L ℂ (f x) *ᵥ g x) w :=
  analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ =>
    (linear_map_is_analytic ((entryLinearMap ℂ ℂ i j ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).restrictScalars ℝ) h).fun_mul (analyticAt_pi_iff.1 h' j)
theorem analytic_inverse_matrix {k : E → sq_matrix n ℝ} (h : ∀ p q, AnalyticAt ℝ (fun y => k y p q) w) (h0 : (k w).det ≠ 0) (p q) :
    AnalyticAt ℝ (fun y => (k y)⁻¹ p q) w := by
  let R : Subring (E → ℝ) :=
    { carrier := {f | AnalyticAt ℝ f w}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      neg_mem' := AnalyticAt.neg
      one_mem' := analyticAt_const
      zero_mem' := analyticAt_const }
  let H : sq_matrix n R := Matrix.of fun p q => ⟨_, h p q⟩
  let e : E → R →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp R.subtype
  have h1 : AnalyticAt ℝ (fun y => (k y).det) w := AnalyticAt.congr H.det.2 (Eventually.of_forall fun y => (e y).map_det H)
  refine ((h1.fun_inv h0).fun_mul (H.adjugate p q).2).congr (Eventually.of_forall fun y => ?_)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e y).map_adjugate H) p) q)
end
theorem analytic_on_set {L : structure_alt_jac n} {b : vec_2 n ℝ} (h : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y) : AnalyticAt ℝ (real_to_complex L y) b := by
  have a : ∀ p q, AnalyticAt ℝ (fun x => ad L ℝ x p q) b := fun p q => linear_map_is_analytic (entryLinearMap ℝ ℝ p q ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℝ) analyticAt_id
  exact analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ => (Finset.univ.analyticAt_fun_sum fun k _ =>
    (analytic_inverse_matrix (k := fun x => 1 - ad L ℝ x) (fun p q => analyticAt_const.fun_sub (a p q)) (cayley_denominator_invertible h).ne_zero i k).fun_mul
      ((analyticAt_const (v := (1 : sq_matrix n ℝ) k j)).fun_add (a k j))).fun_mul (analyticAt_const (v := y j))
theorem eigenvector_decomposition_reLm {L : structure_alt_jac n} (e : ad L ℂ (unit_conjugate y) *ᵥ ξ = -I • ξ) : eigenvector_equation L y (reLm ∘ ξ) ∧ Lie.evaluated_family_in_kernel L y (reLm ∘ ξ) = ξ := by
  rw [ad_complex_lifts_real] at e
  have a : ad L ℝ y *ᵥ (reLm ∘ ξ) = imLm ∘ ξ := (real_linear_map_commutes_with reLm _ ξ).symm.trans ((congrArg (reLm ∘ ·) e).trans (funext fun i => by simp))
  have b : ad L ℝ y *ᵥ (imLm ∘ ξ) = -(reLm ∘ ξ) := (real_linear_map_commutes_with imLm _ ξ).symm.trans ((congrArg (imLm ∘ ·) e).trans (funext fun i => by simp))
  exact ⟨anti_commutation_iff.2 (by rw [a, b]), by rw [Lie.evaluated_family_in_kernel, Lie.commutator_x, a, ← complex_decomposition_real_imag]⟩
theorem complex_rational_matrix_commute (α : Matrix (Fin m) (Fin n) ℚ) (y : vec_2 n ℝ) : map_int_poly_to_rat ℂ α *ᵥ unit_conjugate y = unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ y) := by
  rw [← commutes_with_matrix_vector_mult, ← rational_matrix_map_compat ofRealHom]; rfl
namespace weight_split_data
variable {L' : structure_alt_jac m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : weight_split_data D L' α β) (h : is_admissible_sub D y₀)
include A
theorem abs_bound (y : vec_2 n ℝ) : map_int_poly_to_rat ℂ α *ᵥ m₀ D y = -I • unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ y) := by
  rw [m₀, mulVec_sub, mulVec_smul, mulVec_smul, A.alpha_mul_w_zero, complex_rational_matrix_commute, smul_zero, sub_zero]
theorem span_covers_top (e : ad D.L ℂ (m₀ D y) *ᵥ ξ = -ξ) : ad L' ℂ (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ y)) *ᵥ map_int_poly_to_rat ℂ α *ᵥ ξ = -I • map_int_poly_to_rat ℂ α *ᵥ ξ := by
  have := congrArg (fun x => I • map_int_poly_to_rat ℂ α *ᵥ x) e
  simpa [A.alpha_adjoint_bilinear, A.abs_bound, ad_smul_linear_bilinear_symplectic_bounds, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, smul_mulVec, smul_smul, mulVec_neg, -mulVec_mulVec] using this
include h
theorem kernel_triviality_adjoint_action_eigenvector_3 (d0 : δ ∈ G D ℂ 0) (q : map_int_poly_to_rat ℂ α *ᵥ δ = 0) (p : ∀ z ∈ G D ℝ 0, map_int_poly_to_rat ℝ α *ᵥ z = 0 → unit_conjugate z ⬝ᵥ transpose_relation D.L ℂ *ᵥ δ = 0) : δ = 0 :=
  base_zero_as fun f => by
    have a : map_int_poly_to_rat ℝ α *ᵥ (f ∘ δ) = 0 := by
      rw [← real_linear_map_commutes_with, show real_cast_bound_at_level (map_int_poly_to_rat ℝ α) = map_int_poly_to_rat ℂ α from rational_matrix_map_compat ofRealHom α, q]; exact funext fun _ => f.map_zero
    have b : ∀ z ∈ G D ℝ 0, map_int_poly_to_rat ℝ α *ᵥ z = 0 → z ⬝ᵥ transpose_relation D.L ℝ *ᵥ (f ∘ δ) = 0 := fun z u v => by
      rw [← real_linear_map_commutes_with, ← f.map_zero, ← p z u v, complex_set_is_real_embedding]
      simp [dotProduct, unit_conjugate, real_cast_bound_at_level, ← real_smul]
    exact A.cast_vec_int_to_rat h (real_part_preserves_grading f d0) a (b _ w_is_grade_zero A.alpha_mul_w_zero) (b _ (real_part_preserves_grading f d0) a)
theorem spec_condition_a (hy : y ∈ has_relatively_compact_range D y₀) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (b : reLm ∘ (map_int_poly_to_rat ℂ α *ᵥ ξ) ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L' (map_int_poly_to_rat ℝ α *ᵥ y₀))
    (q : map_int_poly_to_rat ℝ α *ᵥ y = real_to_complex L' (map_int_poly_to_rat ℝ α *ᵥ y₀) (reLm ∘ (map_int_poly_to_rat ℂ α *ᵥ ξ))) : structure_morphism_data D (m₀ D y₀) ξ (m₀ D y) := by
  have a := m0y_in_zero_eigenspace (has_relatively_compact_range.nondegenerate_implies_pure hy)
  have k := sub_mem a (add_mem (m0y_in_zero_eigenspace h) x0)
  refine sub_eq_zero.1 (A.kernel_triviality_adjoint_action_eigenvector_3 h (sub_mem (ad_level_zero_maps_to_level_k a k) k) ?_ fun z z0 integer_matrix_one => ?_)
  · have := eigenvalue_I_of_shifted_vector (D := ⟨m, L', _, A.special_mu_set h⟩) (A.special_mu_set h) b
    rw [← q, (eigenvector_decomposition_reLm (A.span_covers_top e)).2, data_bundle_almost_complex_lattice_automorphic.embed_right_real] at this
    rw [mulVec_sub, A.alpha_adjoint_bilinear, show map_int_poly_to_rat ℂ α *ᵥ (m₀ D y - (m₀ D y₀ + ξ)) = -I • (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ y) - (unit_conjugate (map_int_poly_to_rat ℝ α *ᵥ y₀) + I • map_int_poly_to_rat ℂ α *ᵥ ξ)) by
      rw [mulVec_sub, mulVec_add, A.abs_bound, A.abs_bound, smul_sub, smul_add, smul_smul]; simp, A.abs_bound, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, this,
      smul_smul (-I) I]
    simp
  · have c : ∀ a ∈ G D ℂ 0, ∀ b, unit_conjugate z ⬝ᵥ transpose_relation D.L ℂ *ᵥ ad D.L ℂ a *ᵥ b = 0 := fun a u b => by
      rw [← neg_eq_zero, ← ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, (A.alpha_x_zero_iff_orthogonal (scaled_evaluation_set z0)).1 (by rw [complex_rational_matrix_commute, integer_matrix_one, embedding_preserves_zero_special_eigenspace_transform]) a u]; simp
    rw [mulVec_sub, dotProduct_sub, c _ a, show m₀ D y - (m₀ D y₀ + ξ) = -I • unit_conjugate (y - y₀) + ad D.L ℂ (m₀ D y₀) *ᵥ ξ by
      rw [e, m₀, m₀, show unit_conjugate (y - y₀) = unit_conjugate y - unit_conjugate y₀ from map_sub (real_to_complex_linear_map_simultaneous_diagonalization_lie n) _ _]; module, mulVec_add, dotProduct_add, c _ (m0y_in_zero_eigenspace h),
      mulVec_smul, dotProduct_smul, ← LT.A.real_bilinear_form_complex_coeq, (A.span_of_algebra_map_image h hy).2 z z0 integer_matrix_one]
    simp
theorem finite_selection_bound : ∃ γ : vec_2 m ℝ →ₗ[ℝ] vec_2 n ℝ, ∀ y ∈ has_relatively_compact_range D y₀, y₀ + γ (map_int_poly_to_rat ℝ α *ᵥ y - map_int_poly_to_rat ℝ α *ᵥ y₀) = y := by
  let S : Submodule ℝ (vec_2 n ℝ) := G D ℝ 0 ⊓
    { carrier := {d | ∀ z ∈ G D ℝ 0, map_int_poly_to_rat ℝ α *ᵥ z = 0 → z ⬝ᵥ transpose_relation D.L ℝ *ᵥ d = 0}
      add_mem' := fun a b z u v => by rw [mulVec_add, dotProduct_add, a z u v, b z u v, add_zero]
      zero_mem' := fun _ _ _ => by simp
      smul_mem' := fun _ _ a z u v => by rw [mulVec_smul, dotProduct_smul, a z u v, smul_zero] }
  obtain ⟨γ, l⟩ := ((map_int_poly_to_rat ℝ α).mulVecLin ∘ₗ S.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun d q =>
    Subtype.ext (A.cast_vec_int_to_rat h d.2.1 q (d.2.2 _ w_is_grade_zero A.alpha_mul_w_zero) (d.2.2 _ d.2.1 q)))
  exact ⟨S.subtype ∘ₗ γ, fun y q => by
    rw [← mulVec_sub, ← eq_sub_iff_add_eq']
    exact congrArg Subtype.val (LinearMap.congr_fun l ⟨y - y₀, sub_mem (S := Submodule ℝ _) (has_relatively_compact_range.nondegenerate_implies_pure q).1 h.1, (A.span_of_algebra_map_image h q).2⟩)⟩
end weight_split_data
def lift (D : theta_structure_torus_fourier_theta_series n) (y : vec_2 n ℝ) (ξ : vec_2 n ℂ) : vec_2 n ℂ :=
  let v := ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ poly_q D ℂ *ᵥ ξ)
  iterated_twist D y v (lie_adjoint_and_bilinear_forms D ℂ *ᵥ ξ - (2 : ℂ)⁻¹ • ad D.L ℂ (unit_conjugate v) *ᵥ poly_q D ℂ *ᵥ ξ)
theorem lift_analytic {f : vec_2 n ℂ → vec_2 n ℝ} (h : AnalyticAt ℝ f ξ) : AnalyticAt ℝ (fun x => lift D (f x) x) ξ := by
  have a : AnalyticAt ℝ (fun x => m₀ D (f x)) ξ := (analytic_smul_const _ (linear_map_is_analytic (real_to_complex_linear_map_simultaneous_diagonalization_lie n) h)).fun_sub analyticAt_const
  have b := left_multiply_analytic (poly_q D ℂ) (analyticAt_id (z := ξ))
  have c := linear_map_is_analytic (real_to_complex_linear_map_simultaneous_diagonalization_lie n ∘ₗ ((-2 : ℝ) • reLm).compLeft _) (analytic_ad_action_product (D := D) a b)
  have d := (a.fun_add (analytic_ad_action_product (D := D) c a)).fun_add (analytic_smul_const 2⁻¹ (analytic_ad_action_product (D := D) c (analytic_ad_action_product (D := D) c a)))
  simp only [lift, factorization_special_eigenspace_transform, e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact d.fun_add (analytic_ad_action_product ((left_multiply_analytic _ analyticAt_id).fun_sub (analytic_smul_const _ (analytic_ad_action_product c b))) d)
theorem index_type_constructor : reduction_and_galois_descent := fun n D y₀ h => by
  obtain ⟨m, L', α, β, A⟩ := val_adjugate D
  obtain ⟨γ, g⟩ := A.finite_selection_bound h
  obtain ⟨χ, p⟩ := h.2.2.1
  replace p : hermitian_complex_structure D y₀ χ := fun v q => (p v q).2
  have P := A.special_mu_set h
  let b : vec_2 n ℂ →ₗ[ℝ] vec_2 m ℝ := reLm.compLeft _ ∘ₗ (map_int_poly_to_rat ℂ α).mulVecLin.restrictScalars ℝ
  have index_three : ∀ ξ, reLm ∘ (map_int_poly_to_rat ℂ α *ᵥ poly_p D ℂ *ᵥ ξ) = b ξ := fun ξ => by rw [mulVec_mulVec, A.alpha_mul_projection_eq_alpha]; rfl
  have k : ∀ ξ, b ξ ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L' (map_int_poly_to_rat ℝ α *ᵥ y₀) → ∃ y ∈ has_relatively_compact_range D y₀, map_int_poly_to_rat ℝ α *ᵥ y = real_to_complex L' (map_int_poly_to_rat ℝ α *ᵥ y₀) (b ξ) := fun ξ q =>
    (A.bijective_linear_mul h).surjOn ((complexify_cone_eq_image P).1.ge ⟨_, q, rfl⟩)
  have boolean_component_weight : ∀ y ∈ has_relatively_compact_range D y₀, ∀ ξ, _ ∈ G D ℝ 1 := fun y q ξ => real_part_preserves_grading ((-2 : ℝ) • reLm) (ad_level_zero_maps_to_level_k (m0y_in_zero_eigenspace (has_relatively_compact_range.nondegenerate_implies_pure q)) (identity_map_ofReal ξ))
  have hs := fun y q ξ => sub_mem (double_poly_map ξ) (Submodule.smul_mem _ (2 : ℂ)⁻¹ (ad_level_one_maps_to_level_two (scaled_evaluation_set (boolean_component_weight y q ξ)) (identity_map_ofReal ξ)))
  refine ⟨{ξ | ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ} ∩ b ⁻¹' reindex_family_via_equiv_structure_transfer_via_reindexing L' (map_int_poly_to_rat ℝ α *ᵥ y₀),
    fun ξ => lift D (y₀ + γ (real_to_complex L' (map_int_poly_to_rat ℝ α *ᵥ y₀) (b ξ) - map_int_poly_to_rat ℝ α *ᵥ y₀)) ξ, Convex.inter (fun u a v c s t _ _ _ => ?_)
    (cayley_domain_convex.linear_preimage b), ⟨by simp, by simpa using (cayley_zero_in_domain P).1⟩, ?_, fun ξ q => ⟨q.1, ?_, lift_analytic (analyticAt_const.fun_add
      (linear_map_is_analytic γ (((analytic_on_set q.2).comp (linear_map_is_analytic b analyticAt_id)).fun_sub analyticAt_const))), ?_⟩, subset_antisymm ?_ ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_smul, mulVec_smul, a, c, smul_neg, smul_neg, neg_add]
  · simp only [map_zero, ← (cayley_zero_in_domain P).2, sub_self, add_zero, lift, mulVec_zero, smul_zero]
    rw [show _ ∘ (0 : vec_2 n ℂ) = 0 from funext fun _ => map_zero _, at_zero_special_eigenspace_transform h (zero_mem _), add_zero]
  · filter_upwards [b.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (set_is_neighborhood (D := ⟨m, L', _, P⟩) P q.2)]
      with ζ a e using ⟨e, a (eigenvector_decomposition_reLm (A.span_covers_top e)).1⟩
  · obtain ⟨y, a, e⟩ := k ξ q.2
    obtain ⟨e0, e1⟩ := domain_conditions (m0y_in_zero_eigenspace h) q.1
    have t := A.spec_condition_a h a (zero_ring_subsingleton ξ) e0 (index_three ξ ▸ q.2) (index_three ξ ▸ e)
    have := iterated_tower_bounds h (has_relatively_compact_range.nondegenerate_implies_pure a) (zero_ring_subsingleton ξ) e0 t (boolean_component_weight y a ξ) (hs y a ξ) (real_part_adjoint_identity h (has_relatively_compact_range.nondegenerate_implies_pure a) (zero_ring_subsingleton ξ) e0 t p ((A.span_of_algebra_map_image h a).1 χ p) (identity_map_ofReal ξ) e1)
    rw [sub_add_cancel, c_vertex_element] at this
    simp only [← e, g y a]
    exact this
  · rintro _ ⟨ξ, q, rfl⟩
    obtain ⟨y, a, e⟩ := k ξ q.2
    exact ⟨y, a, _, boolean_component_weight y a ξ, _, hs y a ξ, by simp only [← e, g y a]; rfl⟩
  rintro _ ⟨y, a, v, c, s, d, rfl⟩
  obtain ⟨u, u1, double_submodule_via_product⟩ := (complexify_cone_eq_image P).1.le (A.mulvec_maps_to_image h a)
  obtain ⟨ξ, x0, e, f⟩ : ∃ ξ ∈ G D ℂ 0, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ reLm ∘ (map_int_poly_to_rat ℂ α *ᵥ ξ) = u := by
    have z := eigenvalue_neg_I_lie (D := ⟨m, L', _, P⟩) u1.1
    have i := A.alpha_mul_u_in_grading_zero (Lie.evaluated_family_in_kernel L' (map_int_poly_to_rat ℝ α *ᵥ y₀) u)
    refine ⟨p_minus (ad D.L ℂ (m₀ D y₀)) *ᵥ map_int_poly_to_rat ℂ β *ᵥ Lie.evaluated_family_in_kernel L' (map_int_poly_to_rat ℝ α *ᵥ y₀) u, ?_, by rw [mulVec_mulVec, h_times_p_minus_identity (ad_m0y_cubed_idempotent h), neg_mulVec],
      .trans (congrArg (reLm ∘ ·) (?_ : _ = Lie.evaluated_family_in_kernel L' (map_int_poly_to_rat ℝ α *ᵥ y₀) u)) (real_part_of_lie_is_b (D := ⟨m, L', _, P⟩) (map_int_poly_to_rat ℝ α *ᵥ y₀) u)⟩
    · rw [p_minus, smul_mulVec, sub_mulVec, ← mulVec_mulVec]
      exact Submodule.smul_mem _ _ (sub_mem (ad_level_zero_maps_to_level_k (m0y_in_zero_eigenspace h) (ad_level_zero_maps_to_level_k (m0y_in_zero_eigenspace h) i)) (ad_level_zero_maps_to_level_k (m0y_in_zero_eigenspace h) i))
    · simp only [data_bundle_almost_complex_lattice_automorphic.embed_right_real] at z
      simp only [p_minus, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, A.alpha_adjoint_bilinear, A.abs_bound, A.alpha_beta_projection_identity, ad_smul_linear_bilinear_symplectic_bounds, z]
      match_scalars; ring_nf; simp; norm_num
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := analytic_diophantine_approximation h (has_relatively_compact_range.nondegenerate_implies_pure a) x0 e (A.spec_condition_a h a x0 e (f ▸ u1) (f ▸ double_submodule_via_product.symm)) (scaled_evaluation_set c)
  have opaque_implication_3 := add_mem d (Submodule.smul_mem _ (2 : ℂ)⁻¹ (ad_level_one_maps_to_level_two (scaled_evaluation_set c) t1))
  obtain ⟨p0, p1, p2⟩ := is_lift_unique x0 t1 opaque_implication_3
  have implies_four_properties := (index_three _).symm.trans ((congrArg (fun x => reLm ∘ (map_int_poly_to_rat ℂ α *ᵥ x)) p0).trans f)
  refine ⟨_, ⟨?_, (congrArg (· ∈ _) implies_four_properties).mpr u1⟩, ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_add _ ξ, e, t2, embed_inr_to_complex h opaque_implication_3]; abel
  · simp only [implies_four_properties, double_submodule_via_product, g y a, lift, p1, p2, sum_bounded_by_next_growth, reLm_composition_ad_m0y (has_relatively_compact_range.nondegenerate_implies_pure a) c, add_sub_cancel_right]
end automorphic_transfer_framework.S
