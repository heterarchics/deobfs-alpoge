import Proofs.adjoint_lie_algebra_2
import Proofs.trace_quadratic_form
import Proofs.theta_series_torus

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.U
open Matrix automorphic_forms automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative fin_g_coproduct multiplicative_action_instance h_omega_set symm_implies cast_to_complex toR anti_commutes_with_J inverse_sq_list symplectic_action_axiom analytic_coordinate_subalgebra self_referential_property group_element_matrix_bound ring_hom_row_transfer int_matrix_to_real_matrix_quadratic_form_bounds)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set preserves_structure)
open automorphic_forms.quaternion_lie_algebra_lift.N (trace_of_triple_product int_to_real_matrix_map unit_inverse_product_is_one ad_map_apply quadratic_form_ad_invariant ad_preserves_lattice complex_lift_adjoint_compat ring_equiv_agree_on_adjoin trace_conjugation_equals_trace_form quadratic_form_nonneg_trace_quadratic_form_lattice)
open automorphic_forms.quaternion_lie_algebra_lift.N renaming ad → matrix_conjugate
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

theorem den {κ : Type} [Fintype κ] (A : κ → matrix_over g ℚ) :
    ∃ (D : ℤ) (C : κ → matrix_over g ℤ), (D : ℝ) ≠ 0 ∧ ∀ k, int_to_real_matrix_map (C k) = (D : ℝ) • toR (A k) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × fin_g_coproduct g × fin_g_coproduct g => A p.1 p.2.1 p.2.2
  choose c hc using h
  exact ⟨D, fun k => of fun i j => c (k, i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero D.2), fun k =>
    Matrix.ext fun i j => by simpa [int_to_real_matrix_map, toR] using congrArg (Rat.cast : ℚ → ℝ) (hc (k, i, j))⟩

theorem conj_map_sylvester (δ ε : multiplicative_submultiplicative g) (Y) : matrix_conjugate (δ * ε) Y = matrix_conjugate δ (matrix_conjugate ε Y) := by
  rw [ad_map_apply, ad_map_apply, ad_map_apply]
  simp only [_root_.mul_inv_rev, Submonoid.coe_mul, map_mul, mul_assoc]

theorem ad_action_one_eq_id (Y : matrix_over g ℝ) : matrix_conjugate 1 Y = Y := by
  rw [ad_map_apply, inv_one, Submonoid.coe_one, map_one, mul_one, one_mul]

open scoped MatrixOrder in
theorem le_iff_gen_mem {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosDef) :
    ∃ C : ℝ, ∀ X, (P * X).PosSemidef → ∀ i, (P * X) i i ≤ C * X.trace := by
  obtain ⟨c, c0, H⟩ := matrix_quadratic_form_bounds.torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series h.inv
  refine ⟨c⁻¹, fun X p i => (le_inv_mul_iff₀ c0).2 ?_⟩
  obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  conv_rhs => rw [← nonsing_inv_mul_cancel_left P X ((isUnit_iff_isUnit_det _).1 h.isUnit), e, ← mul_assoc,
    trace_mul_comm]
  rw [e, mul_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left ((sq (B k i)).ge.trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (B k j)) (Finset.mem_univ i))) c0.le).trans (H (B k))

theorem index {G A : Type} [Group G] (H : Subgroup G) (f : G → A) (h : (Set.range f).Finite)
    (k : ∀ a b, f a = f b → a * b⁻¹ ∈ H) : H.FiniteIndex := by
  have := h.to_subtype
  have := Finite.of_injective (fun q : G ⧸ H => (⟨f q.out⁻¹, _, rfl⟩ : Set.range f)) fun p q e => by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (inv_inv q.out ▸ k _ _ (Subtype.ext_iff.1 e))
  exact H.finiteIndex_of_finite_quotient

variable {c : group_action_separation_structure L J₀ g m}

theorem coefficient_true_branch (l1 : inverse_sq_list) {τ x} (h : c.morphism_compatibility_structure τ x) (u) :
    cast_to_complex τ * continuous_linear_map_pi_proj ℝ c u * cast_to_complex τ = -continuous_linear_map_pi_proj ℝ c ((1 + (2 : ℝ) • ad L ℝ x ^ 2) *ᵥ u) := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_add, map_smul, ← commutator_embed_embed,
    ← smul_right_inj (two_ne_zero' ℝ), smul_neg, smul_add, smul_sub, ← mul_smul_comm 2 _ (continuous_linear_map_pi_proj ℝ c _),
    ← smul_mul_assoc 2 (continuous_linear_map_pi_proj ℝ c _), ← commutator_embed_embed, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) a * continuous_linear_map_pi_proj ℝ c u + continuous_linear_map_pi_proj ℝ c u * a

theorem poly_size_bound (l1 : inverse_sq_list) {τ x} (h : c.morphism_compatibility_structure τ x) (w) : cast_to_complex τ * low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w * cast_to_complex τ = -low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [← show low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w * c.matrix_update_algebra_hom x = c.matrix_update_algebra_hom x * _ from ((rho_z_commute c w x).smul_right 2).add_right (z_map_self_commute c w _), mul_assoc, a,
    mul_neg_one]

theorem commute_polynomial_with_gamma {γ} (h : preserves_structure L J₀ γ) (x) : (1 + (2 : ℝ) • ad L ℝ (gl_int_to_matrix_R ℝ γ *ᵥ x) ^ 2) * gl_int_to_matrix_R ℝ γ =
    gl_int_to_matrix_R ℝ γ * (1 + (2 : ℝ) • ad L ℝ x ^ 2) := by
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, ← ad_int_equivariance h, ← mul_assoc,
    ← ad_int_equivariance h, mul_assoc]

theorem closure_transfer_across_spans (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (x w) : anti_commutes_with_J (continuous_linear_map_pi_proj ℝ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w) := by
  obtain ⟨s, a, b⟩ := (choice_cp_log_q_bound g).2.1
  exact (b _).1 (Submodule.span_mono (Set.image_mono fun A h => (a A).2 (closure_is_subalgebra c choice_cp_log_q_bound A h)) ((toR_mem_span_toR c _).2 ⟨x, w, rfl⟩))

theorem norm (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (p : J₀ ∈ special_mu_set L) : ∃ C : ℝ, ∀ γ, preserves_structure L J₀ γ → ∀ τ, c.morphism_compatibility_structure τ (gl_int_to_matrix_R ℝ γ *ᵥ J₀) → ∀ i,
    trace_of_triple_product (cast_to_complex τ) (continuous_linear_map_pi_proj ℝ c (gl_int_to_matrix_R ℝ γ *ᵥ Pi.single i 1)) (continuous_linear_map_pi_proj ℝ c (gl_int_to_matrix_R ℝ γ *ᵥ Pi.single i 1)) ≤ C := by
  obtain ⟨C, H⟩ := le_iff_gen_mem p.2
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n) ℝ, ∀ u v, u ⬝ᵥ T *ᵥ v = (continuous_linear_map_pi_proj ℝ c u * continuous_linear_map_pi_proj ℝ c v).trace :=
    ⟨of fun i j => (toR (c.ρ i) * toR (c.ρ j)).trace, fun u v => by
      rw [rho_linear_map_apply, rho_linear_map_apply, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec,
        Finset.mul_sum, of_apply, smul_eq_mul, toR, mul_assoc, mul_comm (v _)]⟩
  have witt_trunc_lift := (conjTranspose_eq_transpose_of_trivial _).symm.trans p.2.1
  refine ⟨C * ((transpose_relation L ℝ)⁻¹ * T).trace, fun γ a τ o i => ?_⟩
  have k : ∀ u v, u ⬝ᵥ (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) * (gl_int_to_matrix_R ℝ γ⁻¹ * ((transpose_relation L ℝ)⁻¹ * T * gl_int_to_matrix_R ℝ γ))) *ᵥ v =
      trace_of_triple_product (cast_to_complex τ) (continuous_linear_map_pi_proj ℝ c (gl_int_to_matrix_R ℝ γ *ᵥ u)) (continuous_linear_map_pi_proj ℝ c (gl_int_to_matrix_R ℝ γ *ᵥ v)) := fun u v => by
    rw [trace_of_triple_product, coefficient_true_branch l1 o, neg_mul (continuous_linear_map_pi_proj ℝ c _), trace_neg, ← hT, mulVec_mulVec u, commute_polynomial_with_gamma a, ← witt_trunc_lift,
      transpose_neg, transpose_mul, ad_trace_form_symmetric, neg_mul, neg_mulVec, dotProduct_neg, mul_assoc, ← mul_assoc (transpose_relation L ℝ),
      show transpose_relation L ℝ * gl_int_to_matrix_R ℝ γ⁻¹ = (gl_int_to_matrix_R ℝ γ)ᵀ * transpose_relation L ℝ by
        conv_lhs => rw [← M_invariant_under_int_symplectic a, mul_assoc, (gl_int_to_matrix_R_inv γ).1, mul_one], mul_assoc, mul_assoc _ T,
      mul_nonsing_inv_cancel_left _ _ (M_nonsingular p).isUnit, ← mul_assoc, ← transpose_mul, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec v]
  have := H _ (.of_dotProduct_mulVec_nonneg (matrix_bilinear_form_injective fun u v => by
    rw [conjTranspose_eq_transpose_of_trivial, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, k, k, trace_of_triple_product, trace_of_triple_product,
      mul_assoc, trace_mul_comm, ← mul_assoc]) fun u => (quadratic_form_nonneg_trace_quadratic_form_lattice l1 o.1.1 (by simpa using closure_transfer_across_spans (c := c) choice_cp_log_q_bound _ 0)).trans_eq
        (k u u).symm) i
  rw [trace_mul_comm, mul_assoc _ (gl_int_to_matrix_R ℝ γ), (gl_int_to_matrix_R_inv γ).1, mul_one] at this
  rw [← k, mulVec_single_one, single_one_dotProduct]
  exact this

theorem main_result_group_action_finite_index (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (red : self_referential_property) (existence_bound_nat_param : group_element_matrix_bound) (iterated_ack_right_bound : ring_hom_row_transfer) (pt : hodge_locus_property) : group_action_finiteness := by
  intro g n m L J₀ c p Γ a hΓ ha
  have o : ∀ γ : Γ, c.morphism_compatibility_structure (a γ c.τ₀) (gl_int_to_matrix_R ℝ γ.1 *ᵥ J₀) := fun γ => ha γ _ _ (tau_relation_holds c l1)
  have sg : ∀ (δ : multiplicative_submultiplicative g), ∀ τ ∈ symm_implies g, multiplicative_action_instance δ.1 τ ∈ symm_implies g := fun δ τ s => by
    rw [(choice_q_H_pi_bound g).1]; exact (((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 _).1).2 _ s).1
  refine ⟨?_, ?_⟩
  · obtain ⟨r, height_zero_real, red⟩ := red g
    obtain ⟨r', r1, existence_bound_nat_param⟩ := existence_bound_nat_param g r height_zero_real
    obtain ⟨B, iterated_ack_right_bound⟩ := iterated_ack_right_bound (fin_g_coproduct g) r' r1
    obtain ⟨D, C, zero_pos_def, hC⟩ := den (Sum.elim c.ρ c.z)
    obtain ⟨N, hN⟩ := norm (c := c) l1 choice_cp_log_q_bound p
    choose δ hδ using fun γ => red _ (o γ).1.1
    obtain ⟨F, f1, f2⟩ : ∃ F : Γ → Fin n ⊕ Fin m → matrix_over g ℤ,
        (∀ γ i, int_matrix_to_real_matrix_quadratic_form_bounds (F γ (.inl i)) = (D : ℝ) • matrix_conjugate (δ γ) (continuous_linear_map_pi_proj ℝ c (gl_int_to_matrix_R ℝ γ.1 *ᵥ Pi.single i 1))) ∧
          ∀ γ k, int_matrix_to_real_matrix_quadratic_form_bounds (F γ (.inr k)) = (D : ℝ) • matrix_conjugate (δ γ) (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c (Pi.single k 1)) :=
      ⟨fun γ k => (δ γ).1 * Sum.elim (fun i => ∑ j, γ.1.1 j i • C (.inl j)) (fun k => C (.inr k)) k * (δ γ)⁻¹.1,
        fun γ i => by
          rw [← map_smul, ad_map_apply, mulVec_single_one, rho_linear_map_apply, Finset.smul_sum]
          refine (map_mul int_to_real_matrix_map _ _).trans (congrArg (· * _) ((map_mul int_to_real_matrix_map _ _).trans (congrArg _
            ((map_sum int_to_real_matrix_map _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))))
          rw [map_zsmul, hC, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
          rfl, fun γ k => by
          rw [← map_smul, ad_map_apply, low_level_map_evaluation_maps_and_complement_decomposition_3, Fintype.linearCombination_apply_single, one_smul]
          exact (map_mul int_to_real_matrix_map _ _).trans (congrArg (· * _) ((map_mul int_to_real_matrix_map _ _).trans (congrArg _ (hC (.inr k)))))⟩
    have g1 : ∀ γ v, matrix_conjugate (δ γ) (continuous_linear_map_pi_proj ℝ c (gl_int_to_matrix_R ℝ γ.1 *ᵥ v)) = ∑ i, (v i / D) • int_matrix_to_real_matrix_quadratic_form_bounds (F γ (.inl i)) := fun γ v => by
      simp only [f1, smul_smul, div_mul_cancel₀ _ zero_pos_def, ← map_smul, ← mulVec_smul, ← map_sum, ← mulVec_sum,
        ← pi_eq_sum_univ']
    have g2 : ∀ γ w, matrix_conjugate (δ γ) (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w) = ∑ i, (w i / D) • int_matrix_to_real_matrix_quadratic_form_bounds (F γ (.inr i)) := fun γ v => by
      simp only [f2, smul_smul, div_mul_cancel₀ _ zero_pos_def, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
    have s1 : ∀ x, anti_commutes_with_J (continuous_linear_map_pi_proj ℝ c x) := fun x => by simpa using closure_transfer_across_spans (c := c) choice_cp_log_q_bound x 0
    have s2 : ∀ w, anti_commutes_with_J (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w) := fun w => by simpa using closure_transfer_across_spans (c := c) choice_cp_log_q_bound 0 w
    obtain ⟨ν, hν⟩ := ((Set.finite_range fun k => (-low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c (Pi.single k 1) * low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c (Pi.single k 1)).trace).insert
      N).insert 1 |>.bddAbove
    have extract_witness_from_existential_bounded_field_degree_framework : ∀ γ k i j, |(F γ k i j : ℝ)| ≤ B * (D * (D * ν)) := fun γ k => by
      have s := (o γ).1.1
      have d := mul_self_pos.2 zero_pos_def
      refine iterated_ack_right_bound _ _ _ (Set.range (F γ)) (existence_bound_nat_param _ (hδ γ)).1 (mul_assoc (D : ℝ) _ _ ▸ mul_pos d
        (one_pos.trans_le (hν (.inl rfl)))) ?_ _ ⟨k, rfl⟩ ?_
      · rintro _ ⟨j | j, rfl⟩ <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul,
          smul_eq_mul, ← mul_assoc (D : ℝ)] <;> refine mul_le_mul_of_nonneg_left ?_ d.le
        · rw [trace_conjugation_equals_trace_form l1 (sg _ _ s) (ad_preserves_lattice _ (s1 _)), complex_lift_adjoint_compat choice_q_H_pi_bound _ s, quadratic_form_ad_invariant]
          exact (hN _ (hΓ _ γ.2) _ (o γ) j).trans (hν (.inr (.inl rfl)))
        · rw [trace_conjugation_equals_trace_form l1 (sg _ _ s) (ad_preserves_lattice _ (s2 _)), complex_lift_adjoint_compat choice_q_H_pi_bound _ s, quadratic_form_ad_invariant, trace_of_triple_product, poly_size_bound l1 (o γ)]
          exact hν (.inr (.inr ⟨j, rfl⟩))
      · obtain k | k := k <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm] <;>
          refine Submodule.smul_mem _ _ ?_
        · rw [ring_equiv_agree_on_adjoin l1 (sg _ _ s) (ad_preserves_lattice _ (s1 _)), complex_lift_adjoint_compat choice_q_H_pi_bound _ s, ← map_mul, ← map_mul, coefficient_true_branch l1 (o γ), map_neg,
            mulVec_mulVec, show _ * gl_int_to_matrix_R ℝ γ.1 = _ from commute_polynomial_with_gamma (hΓ _ γ.2) J₀, ← mulVec_mulVec, g1]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
        · rw [ring_equiv_agree_on_adjoin l1 (sg _ _ s) (ad_preserves_lattice _ (s2 _)), complex_lift_adjoint_compat choice_q_H_pi_bound _ s, ← map_mul, ← map_mul, poly_size_bound l1 (o γ), map_neg, g2]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
    obtain ⟨b, hb⟩ := exists_nat_ge (B * (D * (D * ν)))
    have inv_apply_2 : ∀ (ε : multiplicative_submultiplicative g) Y, matrix_conjugate ε⁻¹ (matrix_conjugate ε Y) = Y := fun ε Y => by rw [← conj_map_sylvester, inv_mul_cancel, ad_action_one_eq_id]
    let H : Subgroup Γ :=
      { carrier := {γ | ∃ ε, (∀ v, matrix_conjugate ε (continuous_linear_map_pi_proj ℝ c v) = continuous_linear_map_pi_proj ℝ c (gl_int_to_matrix_R ℝ γ.1 *ᵥ v)) ∧ ∀ w, matrix_conjugate ε (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w) = low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w}
        one_mem' := ⟨1, fun v => by rw [ad_action_one_eq_id, Subgroup.coe_one, gl_int_to_matrix_R_one, one_mulVec], fun _ => ad_action_one_eq_id _⟩
        mul_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨ε * ε', fun v => by
          rw [conj_map_sylvester, a', a, Subgroup.coe_mul, gl_int_to_matrix_R_mul, mulVec_mulVec], fun w => by rw [conj_map_sylvester, b', b]⟩
        inv_mem' := fun {γ} ⟨ε, a, b⟩ => ⟨ε⁻¹, fun v => by
          rw [← inv_apply_2 ε (continuous_linear_map_pi_proj ℝ c (_ *ᵥ _)), a, mulVec_mulVec, Subgroup.coe_inv, (gl_int_to_matrix_R_inv γ.1).1, one_mulVec],
          fun w => (congrArg _ (b w).symm).trans (inv_apply_2 _ _)⟩ }
    refine ⟨H, index H F ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.finite_Icc (-b : ℤ) b).subset (by
        rintro _ ⟨γ, rfl⟩ k i j
        exact abs_le.1 (by exact_mod_cast (extract_witness_from_existential_bounded_field_degree_framework γ k i j).trans hb))) fun γ γ' e => ⟨(δ γ)⁻¹ * δ γ', fun v => ?_,
          fun w => by rw [conj_map_sylvester, g2, ← e, ← g2, inv_apply_2]⟩, fun γ ⟨ε, e1, e2⟩ => ⟨ε, Subgroup.subset_closure fun A h => ?_,
            fun τ h => ?_⟩⟩
    · rw [Subgroup.coe_mul, gl_int_to_matrix_R_mul, ← mulVec_mulVec, ← inv_apply_2 (δ γ) (continuous_linear_map_pi_proj ℝ c (_ *ᵥ _)), g1, e, ← g1, mulVec_mulVec,
        Subgroup.coe_inv, (gl_int_to_matrix_R_inv γ'.1).1, one_mulVec, conj_map_sylvester]
    · obtain ⟨x, w, rfl⟩ := (rational_algebra_membership_characterization c A).1 h
      refine ⟨_, (rational_algebra_membership_characterization c _).2 ⟨gl_int_to_matrix_R ℚ γ.1 *ᵥ x, w, rfl⟩, ?_⟩
      change int_to_real_matrix_map _ * toR _ = toR _ * int_to_real_matrix_map _
      rw [toR_map_add, toR_map_add, embed_rational_commutes_with_toR, embed_rational_commutes_with_toR, embed_weight_rational_commutes_with_toR, show (fun i => ((gl_int_to_matrix_R ℚ γ.1 *ᵥ x) i : ℝ)) = gl_int_to_matrix_R ℝ γ.1 *ᵥ fun i => x i from
        funext fun i => by simp [mulVec, dotProduct], ← e1]
      conv_rhs => rw [← e2, ← map_add, ad_map_apply, mul_assoc, unit_inverse_product_is_one, mul_one]
    · obtain ⟨x, -, q⟩ := pt g n m L J₀ c p τ h
      refine (l1 g).2.1 (ha γ _ _ q).1.1 (sg _ _ h.1) ?_
      rw [(ha γ _ _ q).2, complex_lift_adjoint_compat choice_q_H_pi_bound _ h.1, q.2, card_eq_double, card_eq_double, map_add, map_smul, e1, e2]
      rfl
  · obtain ⟨r, height_zero_real, H⟩ := matrix_quadratic_form_bounds.torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series p.2
    choose b hb using fun j => exists_nat_ge
      ((-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) : Matrix _ _ ℝ) j j / r)
    refine .of_finite_image (f := fun γ : Γ => γ.1.1) ((Set.Finite.pi' fun _ => Set.Finite.pi' fun j =>
      Set.finite_Icc (-b j : ℤ) (b j)).subset ?_) fun _ _ _ _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, h, rfl⟩ i j
    have e : gl_int_to_matrix_R ℝ γ.1 *ᵥ J₀ = J₀ := embed_injective_lie_algebra_adjoint_properties c ((o γ).2.symm.trans ((congrArg cast_to_complex (h _ (tau_relation_holds c l1).1)).trans (tau_relation_holds c l1).2))
    have t := commute_polynomial_with_gamma (hΓ _ γ.2) J₀
    have := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)) height_zero_real.le).trans
      (H (gl_int_to_matrix_R ℝ γ.1 *ᵥ Pi.single j 1))
    rw [e] at t
    rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← mul_assoc, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, M_invariant_under_int_symplectic (hΓ _ γ.2), mulVec_single_one, mulVec_single_one,
      dotProduct_single_one, ← le_div_iff₀' height_zero_real] at this
    have k : γ.1.1 i j ^ 2 ≤ b j := by exact_mod_cast show ((γ.1.1 i j : ℤ) : ℝ) ^ 2 ≤ b j from this.trans (hb j)
    exact abs_le.1 ((Int.le_self_sq _).trans ((sq_abs _).trans_le k))

end automorphic_forms_lie_algebra.U
