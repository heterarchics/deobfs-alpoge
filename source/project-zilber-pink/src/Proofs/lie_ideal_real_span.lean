import Proofs.trace_pairing_positivity

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.lie_ideal_membership
open Matrix Complex automorphic_forms Finset automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.trace_pairing_positivity
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra galois_gl_finite_fiber axiom_dimension_formula coeff_map_ideal_image neg_j_times_tau compatible_tau_lie shifted_set)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ} (c : group_action_separation_structure L J₀ g m) (h₀ : J₀ ∈ special_mu_set L)

theorem mem_complexify_cone_iff (l1 : inverse_sq_list) {𝔨 : Lie g} {τ : triplet_structure g} (h : τ ∈ symm_implies g) : τ ∈ h_omega_set 𝔨 ↔ cast_to_complex τ ∈ real_span_lie 𝔨 :=
  ⟨fun ⟨_, _, a, b⟩ => (((l1 g).1 τ h).2.2.2.2 _).1 b ▸ a, fun a => ⟨h, _, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩

abbrev closure_transfer_across_spans (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

theorem matrix_vector_cast_commutes (X : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (fun i => ((X.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℝ)) = X.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ) :=
  funext fun i => by simp [mulVec, dotProduct]

include h₀
theorem mem_open_map_mul {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)} (h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w)
    (h2 : ∀ x ∈ U, ∃ w, continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w ∈ 𝔨) (x : Fin n → ℝ) : x ∈ closure_transfer_across_spans U ↔ ∃ w, continuous_linear_map_pi_proj ℝ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w ∈ real_span_lie 𝔨 := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · have : closure_transfer_across_spans U ≤ (real_span_lie 𝔨 ⊔ (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c).range).comap (continuous_linear_map_pi_proj ℝ c) := Submodule.span_le.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨w, b⟩ := h2 x a
      refine Submodule.mem_sup.2 ⟨toR _, Submodule.subset_span ⟨_, b, rfl⟩, _, ⟨-fun i => (w i : ℝ), rfl⟩, ?_⟩
      rw [toR_map_add, embed_rational_commutes_with_toR, embed_weight_rational_commutes_with_toR, map_neg, add_neg_cancel_right])
    obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩
  · have : real_span_lie 𝔨 ≤ (closure_transfer_across_spans U).map (continuous_linear_map_pi_proj ℝ c) ⊔ (low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, b, w, rfl⟩ := h1 A a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, Submodule.subset_span ⟨x, b, rfl⟩, (embed_rational_commutes_with_toR c x).symm⟩, _, ⟨_, (embed_weight_rational_commutes_with_toR c w).symm⟩,
        (toR_map_add _ _).symm⟩)
    obtain ⟨_, ⟨y, b, rfl⟩, _, ⟨w', rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact injectivity_of_decomposition c h₀ (rho_z_commute c w') (rho_z_commute c w) e ▸ b

theorem lie_ideal_membership_equivalence (l1 : inverse_sq_list) (p : hodge_locus_property) {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)}
    (k : ∀ x, x ∈ closure_transfer_across_spans U ↔ ∃ w, continuous_linear_map_pi_proj ℝ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w ∈ real_span_lie 𝔨) {τ : triplet_structure g} {x : Fin n → ℝ} (o : c.morphism_compatibility_structure τ x)
    (b : ∀ w, continuous_linear_map_pi_proj ℝ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w ∈ real_span_lie 𝔨 → τ ∈ h_omega_set 𝔨) : τ ∈ h_omega_set 𝔨 ↔ x ∈ almost_complex_lattice_automorphic.h_omega_set L J₀ U := by
  refine ⟨fun h => ⟨x_in p h₀ o, ((closure_transfer_across_spans U).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((k _).2 ⟨c.t, ?_⟩)⟩,
    fun h => ((k x).1 h.2).elim b⟩
  rw [map_smul, ← card_eq_double, ← o.2]
  exact (mem_complexify_cone_iff l1 h.1).1 h

theorem linear_map_realizing_matrix_action {R : Type} [Field R] [CharZero R] (M : Matrix (Fin n) (Fin n) R) :
    ∃ Φ : matrix_over g R →ₗ[R] matrix_over g R, ∀ x w, Φ (continuous_linear_map_pi_proj R c x + low_level_map_evaluation_maps_and_complement_decomposition_3 R c w) = continuous_linear_map_pi_proj R c (M *ᵥ x) + low_level_map_evaluation_maps_and_complement_decomposition_3 R c w := by
  obtain ⟨π, hπ⟩ := projection_from_J0 (R := R) c h₀
  refine ⟨LinearMap.id + continuous_linear_map_pi_proj R c ∘ₗ (M - 1).mulVecLin ∘ₗ π, fun x w => ?_⟩
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, hπ, mulVecLin_apply,
    sub_mulVec, one_mulVec, map_sub]
  abel

theorem gamma_in_level3_implies_L_property (γ : GL (Fin n) ℤ) (h : preserves_structure L J₀ γ) : ∃ (φ : c.h_lift_zmod ≃ₗ⁅ℚ⁆ c.h_lift_zmod) (ψ : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ),
    (∀ A : c.h_lift_zmod, ψ (toR A.1) = toR (φ A).1) ∧ ∀ x, c.matrix_update_algebra_hom (almost_complex_lattice_automorphic.multiplicative_action_instance γ x) = ψ (c.matrix_update_algebra_hom x) := by
  choose Φ hΦ using linear_map_realizing_matrix_action (R := ℚ) c h₀
  obtain ⟨ψ, hψ⟩ := linear_map_realizing_matrix_action c h₀ (gl_int_to_matrix_R ℝ γ)
  have mem : ∀ M (A : c.h_lift_zmod), Φ M A.1 ∈ c.h_lift_zmod := fun M A => by
    obtain ⟨x, w, e⟩ := (rational_algebra_membership_characterization c _).1 A.2
    exact (rational_algebra_membership_characterization c _).2 ⟨M *ᵥ x, w, by rw [e, hΦ]⟩
  have inv_apply_2 : ∀ M M', M * M' = 1 → ∀ A : c.h_lift_zmod, Φ M (Φ M' A.1) = A.1 := fun M M' i A => by
    obtain ⟨x, w, e⟩ := (rational_algebra_membership_characterization c _).1 A.2
    rw [e, hΦ, hΦ, mulVec_mulVec, i, one_mulVec]
  have li : ∀ A B : c.h_lift_zmod, Φ (gl_int_to_matrix_R ℚ γ) (A.1 * B.1 - B.1 * A.1) =
      Φ (gl_int_to_matrix_R ℚ γ) A.1 * Φ (gl_int_to_matrix_R ℚ γ) B.1 - Φ (gl_int_to_matrix_R ℚ γ) B.1 * Φ (gl_int_to_matrix_R ℚ γ) A.1 := fun A B => by
    obtain ⟨x, w, e⟩ := (rational_algebra_membership_characterization c _).1 A.2
    obtain ⟨y, w', e'⟩ := (rational_algebra_membership_characterization c _).1 B.2
    have := hΦ (gl_int_to_matrix_R ℚ γ) (ad L ℚ x *ᵥ y) 0
    rw [map_zero, add_zero, add_zero] at this
    rw [e, e', commutator_product_antisymmetry, this, hΦ, hΦ, commutator_product_antisymmetry, mulVec_mulVec, mulVec_mulVec, ad_int_equivariance h]
  refine ⟨{ toFun := fun A => ⟨_, mem (gl_int_to_matrix_R ℚ γ) A⟩
            map_add' := fun A B => Subtype.ext (map_add (Φ _) A.1 B.1)
            map_smul' := fun r A => Subtype.ext (map_smul (Φ _) r A.1)
            map_lie' := fun {A B} => Subtype.ext (li A B)
            invFun := fun A => ⟨_, mem (gl_int_to_matrix_R ℚ γ⁻¹) A⟩
            left_inv := fun A => Subtype.ext (inv_apply_2 _ _ (gl_int_to_matrix_R_inv γ).2 A)
            right_inv := fun A => Subtype.ext (inv_apply_2 _ _ (gl_int_to_matrix_R_inv γ).1 A) }, ψ, fun A => ?_, fun x => ?_⟩
  · obtain ⟨x, w, e⟩ := (rational_algebra_membership_characterization c _).1 A.2
    change _ = toR (Φ (gl_int_to_matrix_R ℚ γ) A.1)
    rw [e, hΦ, toR_map_add, toR_map_add, embed_rational_commutes_with_toR, embed_rational_commutes_with_toR, embed_weight_rational_commutes_with_toR, hψ, matrix_vector_cast_commutes]
  · rw [card_eq_double, card_eq_double, ← map_smul (continuous_linear_map_pi_proj ℝ c) _ x, hψ, mulVec_smul, map_smul]
    rfl

omit h₀
theorem opaque_main_conclusion (l1 : inverse_sq_list) (m_divisible_by_three : pade_approximation_main) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (lie_algebra_decomp : axiom_dimension_formula) (p : hodge_locus_property) : lie_algebra_submodule_correspondence := fun g n m L J₀ c h₀ => by
  refine ⟨fun U hU => ?_, fun 𝔨 le ⟨τ₁, h₁⟩ => ?_, gamma_in_level3_implies_L_property c h₀⟩
  · let 𝔨 : Lie g := { U.map (continuous_linear_map_pi_proj ℚ c) ⊔ (low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, b', rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left (S := U.map (continuous_linear_map_pi_proj ℚ c)) ⟨_, hU x a' y b', (commutator_product_antisymmetry c x y w w').symm⟩ }
    have h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w := fun A a => by
      obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
      exact ⟨x, a', w, rfl⟩
    have h2 : ∀ x ∈ U, ∀ w, continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w ∈ 𝔨 := fun x a w => Submodule.mem_sup.2 ⟨_, ⟨x, a, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    have h3 : ∀ w, low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c w ∈ real_span_lie 𝔨 := real_span_of_rational_subalgebra 𝔨 c.z fun i => by
      have := h2 0 U.zero_mem (Pi.single i 1)
      rwa [map_zero, zero_add, low_level_map_evaluation_maps_and_complement_decomposition_3, Fintype.linearCombination_apply_single, one_smul] at this
    refine ⟨𝔨, fun A a => (rational_algebra_membership_characterization c A).2 (let ⟨x, _, h⟩ := h1 A a; ⟨x, h⟩), fun τ x o =>
      lie_ideal_membership_equivalence c h₀ l1 p (mem_open_map_mul c h₀ h1 fun x a => ⟨0, h2 x a 0⟩) o fun w b => (mem_complexify_cone_iff l1 o.1.1).2 ?_⟩
    rw [o.2]
    exact add_mem (Submodule.smul_mem _ _ (((real_span_lie 𝔨).add_mem_iff_left (h3 w)).1 b)) (h3 c.t)
  · let U := (𝔨.toSubmodule ⊔ (low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c).range).comap (continuous_linear_map_pi_proj ℚ c)
    have h2 : ∀ x, x ∈ U ↔ ∃ w, continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w ∈ 𝔨 := fun x => ⟨fun h => by
      obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 h
      exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩, fun ⟨w, h⟩ =>
        Submodule.mem_sup.2 ⟨_, h, _, ⟨-w, rfl⟩, by rw [map_neg, add_neg_cancel_right]⟩⟩
    have sp : matrix_quadratic_form_bounds.anti_commuting_with_J 𝔨 := fun A a => closure_is_subalgebra c choice_cp_log_q_bound A (le a)
    refine ⟨U, fun x a y b => ?_, fun τ x o => lie_ideal_membership_equivalence c h₀ l1 p (mem_open_map_mul c h₀ (fun A a => ?_) fun x => (h2 x).1) o fun w b =>
      (((lie_algebra_decomp g τ₁).2.1 𝔨 ⟨h₁.1, sp, (mem_complexify_cone_iff l1 h₁.1).1 h₁⟩).2.2.1 τ).2 ⟨o.1.1, sp, fun A a => ?_⟩⟩
    · obtain ⟨w, a⟩ := (h2 x).1 a
      obtain ⟨w', b⟩ := (h2 y).1 b
      exact (h2 _).2 ⟨0, by rw [map_zero, add_zero, ← commutator_product_antisymmetry c x y w w']; exact 𝔨.lie_mem a b⟩
    · obtain ⟨x, w, e⟩ := (rational_algebra_membership_characterization c A).1 (le a)
      exact ⟨x, (h2 x).2 ⟨w, e ▸ a⟩, w, e⟩
    · have a' : toR A ∈ real_span_lie 𝔨 := Submodule.subset_span ⟨A, a, rfl⟩
      obtain ⟨y, w', rfl⟩ := (rational_algebra_membership_characterization c A).1 (le a)
      rw [toR_map_add, embed_rational_commutes_with_toR, embed_weight_rational_commutes_with_toR] at a' ⊢
      rw [o.2, commutator_embed_times_decomposed, ← commutator_product_antisymmetry c x _ w fun i => (w' i : ℝ)]
      exact Submodule.smul_mem _ _ (((m_divisible_by_three g).2.2 𝔨).2.2.1 _ b _ a')

end automorphic_forms_lie_algebra.lie_ideal_membership
