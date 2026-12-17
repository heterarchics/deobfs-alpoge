import Proofs.gram_matrix_invariance
import Proofs.local_solvability_compat

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.gram_matrix_invariance
open Matrix Complex automorphic_forms automorphic_forms.sl2_triple_structure_analytic_structural_axioms automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra neg_j_times_tau compatible_tau_lie shifted_set)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

theorem opaque_main_theorem_implication_gram_matrix_invariance (l1 : inverse_sq_list) : main_theorem_implication_automorphic_forms_lie_algebra := by
  intro differentiable_implies_analytic_opaque main bas pt surj_onto_image lifted_char_poly_eval nu main_result_group_action_finite_index main_result_adjoint_action_conjugacy opaque_main_conclusion n L J₀ Γ h ⟨g, m, ⟨c⟩⟩ ar
  obtain ⟨approx_zero, approx_zero_diophantine_approximation_main_3, hd, -⟩ := bas g n m L J₀ c h
  replace pt := pt g n m L J₀ c h
  obtain ⟨B, T, d, bound_iterated, t1, d1, k_leq_R_bound⟩ := lifted_char_poly_eval g n m L J₀ c h
  replace k_leq_R_bound : ∀ τ x, c.morphism_compatibility_structure τ x → matrix_factorization_of_submodule L J₀ x (B τ) ∧
      (of (B c.τ₀))ᴴ * transpose_relation L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * transpose_relation L ℂ * of (B c.τ₀) ∧ ∀ F, matrix_factorization_of_submodule L J₀ x F → of (T F) = τ ∧
        ∃ u : Matrix (Fin (good_dim L J₀)) (Fin (good_dim L J₀)) ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det := k_leq_R_bound
  obtain ⟨s1, s2, cancellation_mod_three⟩ := opaque_main_conclusion g n m L J₀ c h
  choose! φ hφ using surj_onto_image g n m L J₀ c h
  have property_N := fun γ : Γ => ar.1 γ.1 γ.2
  have relation_B_unique : ∀ {τ τ' x}, c.morphism_compatibility_structure τ x → c.morphism_compatibility_structure τ' x → τ = τ' := fun a b => (l1 g).2.1 a.1.1 b.1.1 (a.2.trans b.2.symm)
  have h_lift_exists : ∀ {τ x x'}, c.morphism_compatibility_structure τ x → c.morphism_compatibility_structure τ x' → x = x' := fun a b => embed_injective_lie_algebra_adjoint_properties c (a.2.symm.trans b.2)
  have indicator_vec : ∀ {τ x} {u : Matrix (Fin (good_dim L J₀)) (Fin (good_dim L J₀)) ℂ}, c.morphism_compatibility_structure τ x → ∀ F : period_domain_seminorm_axiom_bundle L J₀, u.det ≠ 0 → of F = of (B τ) * u → of (T F) = τ ∧ d F = u.det :=
    fun {τ x u} o F hu e => by
      obtain ⟨a, v, -, v2, v3⟩ := (k_leq_R_bound τ x o).2.2 F ((show F = (of (B τ) * u :) from e) ▸ invertible_matrix_preserves_form (k_leq_R_bound τ x o).1 hu)
      exact ⟨a, by rw [v3, of_stab (k_leq_R_bound τ x o).1.2.2 (v2.symm.trans e)]⟩
  obtain ⟨a, j, ha, hj, jet_implies⟩ : ∃ (a : Γ → triplet_structure g → triplet_structure g) (j : Γ → triplet_structure g → ℂ), c.group_action_on_matroid a ∧
      (∀ γ, ∀ τ ∈ h_omega_set c.h_lift_zmod, ∃ u : Matrix (Fin (good_dim L J₀)) (Fin (good_dim L J₀)) ℂ, u.det ≠ 0 ∧
        gl_int_to_matrix_R ℂ γ.1 * of (B τ) = of (B (a γ τ)) * u ∧ j γ τ = u.det) ∧
      ∀ γ, smooth_decay_condition (h_omega_set c.h_lift_zmod) (j γ) ∧ ∀ p q, smooth_decay_condition (h_omega_set c.h_lift_zmod) fun τ => a γ τ p q := by
    have k : ∀ (γ : Γ) τ x, c.morphism_compatibility_structure τ x → _ := fun γ τ x o => (k_leq_R_bound _ _ (hφ _ (GL_action_preserves_form (property_N γ) (k_leq_R_bound τ x o).1).1)).2.2 _
      (GL_action_preserves_form (property_N γ) (k_leq_R_bound τ x o).1)
    refine ⟨fun γ τ => of (T (gl_int_to_matrix_R ℂ γ.1 * of (B τ) :)), fun γ τ => d (gl_int_to_matrix_R ℂ γ.1 * of (B τ) :), fun γ τ x o => ?_,
      fun γ τ hτ => ?_, fun γ => ?_⟩
    · beta_reduce
      rw [(k γ τ x o).1]
      exact hφ _ (GL_action_preserves_form (property_N γ) (k_leq_R_bound τ x o).1).1
    · obtain ⟨x, -, o⟩ := pt τ hτ
      obtain ⟨e, u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := k γ τ x o
      exact ⟨u, u1, double_submodule_via_product.trans (congrArg (fun s => of (B s) * u) e.symm), triple_product_of_t_minus_one_is_zero⟩
    have i_two_ge_one : DifferentiableOn ℂ (fun (τ : Fin g → Fin g → ℂ) => ((gl_int_to_matrix_R ℂ γ.1 * of (B (of τ)) :) : period_domain_seminorm_axiom_bundle L J₀))
        {τ | of τ ∈ h_omega_set c.h_lift_zmod} := differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q =>
      DifferentiableOn.fun_sum (u := Finset.univ) fun r _ => DifferentiableOn.const_mul (bound_iterated r q) (gl_int_to_matrix_R ℂ γ.1 p r)
    have inv_gamma_mul_eq_one : Set.MapsTo (fun (τ : Fin g → Fin g → ℂ) => ((gl_int_to_matrix_R ℂ γ.1 * of (B (of τ)) :) : period_domain_seminorm_axiom_bundle L J₀))
        {τ | of τ ∈ h_omega_set c.h_lift_zmod} {F | ∃ x, matrix_factorization_of_submodule L J₀ x F} := fun τ hτ =>
      (pt _ hτ).elim fun x o => ⟨_, GL_action_preserves_form (property_N γ) (k_leq_R_bound _ x o.2).1⟩
    exact ⟨d1.differentiableOn.comp i_two_ge_one inv_gamma_mul_eq_one, fun p q =>
      differentiableOn_pi.1 (differentiableOn_pi.1 (t1.differentiableOn.comp i_two_ge_one inv_gamma_mul_eq_one) p) q⟩
  have analytic_at_cm : ∀ (γ : Γ), ∀ x ∈ affine_set L J₀, almost_complex_lattice_automorphic.multiplicative_action_instance γ.1 x ∈ affine_set L J₀ ∧ φ (almost_complex_lattice_automorphic.multiplicative_action_instance γ.1 x) = a γ (φ x) := fun γ x hx =>
    ⟨(property_N γ).2.subset ⟨x, hx, rfl⟩, relation_B_unique (hφ _ ((property_N γ).2.subset ⟨x, hx, rfl⟩)) (ha γ _ x (hφ x hx))⟩
  have D : quaternion_structure c.h_lift_zmod a j fun τ => ‖((of (B τ))ᴴ * transpose_relation L ℂ * of (B τ)).det‖ := by
    refine ⟨approx_zero.2.1, ⟨_, approx_zero_diophantine_approximation_main_3.1⟩, fun τ hτ => ?_, jet_implies, fun γ => ?_, fun γ τ hτ => ?_,
      nu g n m L J₀ c h B fun τ x o => ⟨(k_leq_R_bound τ x o).1, (k_leq_R_bound τ x o).2.1⟩, (main_result_group_action_finite_index g n m L J₀ c h Γ a ar.1 ha).2,
      (main_result_group_action_finite_index g n m L J₀ c h Γ a ar.1 ha).1⟩
    · obtain ⟨x, -, o⟩ := pt τ hτ
      refine ⟨relation_B_unique (ha 1 τ x o) ((show almost_complex_lattice_automorphic.multiplicative_action_instance 1 x = x from (congrArg (· *ᵥ x) gl_int_to_matrix_R_one).trans (one_mulVec x)).symm ▸ o),
        fun γ => ⟨(ha γ τ x o).1, fun δ => ?_⟩⟩
      have e : a (δ * γ) τ = a δ (a γ τ) := relation_B_unique (ha _ τ x o) ((show almost_complex_lattice_automorphic.multiplicative_action_instance (δ.1 * γ.1) x = almost_complex_lattice_automorphic.multiplicative_action_instance δ.1 (almost_complex_lattice_automorphic.multiplicative_action_instance γ.1 x) from
        (congrArg (· *ᵥ x) (gl_int_to_matrix_R_mul δ.1 γ.1)).trans (mulVec_mulVec _ _ _).symm).symm ▸ ha δ _ _ (ha γ τ x o))
      obtain ⟨u, -, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := hj γ τ hτ
      obtain ⟨v, -, v2, v3⟩ := hj δ _ (ha γ τ x o).1
      obtain ⟨w, -, w_of_WEx_identity, W_cubed_zero⟩ := hj (δ * γ) τ hτ
      rw [show gl_int_to_matrix_R ℂ (δ * γ).1 = _ from gl_int_to_matrix_R_mul δ.1 γ.1, Matrix.mul_assoc, double_submodule_via_product, ← Matrix.mul_assoc, v2, Matrix.mul_assoc,
        ← e] at w_of_WEx_identity
      exact ⟨e, by rw [W_cubed_zero, triple_product_of_t_minus_one_is_zero, v3, ← of_stab (k_leq_R_bound _ _ (ha _ τ x o)).1.2.2 w_of_WEx_identity, det_mul]⟩
    · obtain ⟨f, ψ, u, v⟩ := cancellation_mod_three γ.1 (property_N γ)
      exact ⟨f, ψ, u, fun τ hτ => (pt τ hτ).elim fun x o => by rw [(ha γ τ x o.2).2, v, o.2.2]⟩
    · obtain ⟨u, -, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := hj γ τ hτ
      rw [triple_product_of_t_minus_one_is_zero, ← inner_product_of_Z_up, ← double_submodule_via_product, GL_action_preserves_gram_matrix (property_N γ)]
  have int_to_real_matrix_map : ∀ {k f}, almost_complex_lattice_automorphic.modular_form_structure L J₀ Γ k f → ∀ x ∈ affine_set L J₀, f (B (φ x)) = 0 ↔ ∀ F, matrix_factorization_of_submodule L J₀ x F → f F = 0 :=
    fun {k f} hf x hx => ⟨fun e F u => by
      obtain ⟨-, v, v1, v2, -⟩ := (k_leq_R_bound _ x (hφ x hx)).2.2 F u
      have := hf.wt x _ (k_leq_R_bound _ x (hφ x hx)).1 v v1
      rw [← v2, e] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero k v1), fun e => e _ (k_leq_R_bound _ x (hφ x hx)).1⟩
  let 𝓕 : Set ((Fin n → ℝ) → ℂ) := {f' | ∃ f k, almost_complex_lattice_automorphic.modular_form_structure L J₀ Γ k f ∧ f' = fun x => f (B (φ x))}
  have ce : almost_complex_lattice_automorphic.ring_like_structure_on_relation L J₀ Γ = ring_like_structure_on_relation (affine_set L J₀) 𝓕 := funext fun W => propext
    ⟨fun ⟨S, u, e⟩ => ⟨(fun f x => f (B (φ x))) '' S, fun _ ⟨f, v, w⟩ => (u f v).elim fun k y => ⟨f, k, y, w.symm⟩,
      e.trans (Set.ext fun x => and_congr_right fun hx => (forall₂_congr fun f v => (u f v).elim fun k y =>
        (int_to_real_matrix_map y x hx).symm).trans (Set.forall_mem_image (f := fun (f : period_domain_seminorm_axiom_bundle L J₀ → ℂ) x => f (B (φ x)))
          (p := fun f' => f' x = 0)).symm)⟩,
    fun ⟨S, u, e⟩ => ⟨{f | (∃ k, almost_complex_lattice_automorphic.modular_form_structure L J₀ Γ k f) ∧ (fun x => f (B (φ x))) ∈ S}, fun _ v => v.1,
      e.trans (Set.ext fun x => and_congr_right fun hx => ⟨fun v f w => w.1.elim fun k y => (int_to_real_matrix_map y x hx).1 (v _ w.2),
        fun v f' w => by
          obtain ⟨f, k, y, rfl⟩ := u w
          exact (int_to_real_matrix_map y x hx).2 (v f ⟨⟨k, y⟩, w⟩)⟩)⟩⟩
  have sp : ∀ (𝔨 : Lie g) U, 𝔨 ≤ c.h_lift_zmod → (∀ τ x, c.morphism_compatibility_structure τ x → (τ ∈ h_omega_set 𝔨 ↔ x ∈ almost_complex_lattice_automorphic.h_omega_set L J₀ U)) →
      ((h_omega_set 𝔨).Nonempty ↔ (almost_complex_lattice_automorphic.h_omega_set L J₀ U).Nonempty) ∧ {x | ∃ γ ∈ Γ, ∃ y ∈ almost_complex_lattice_automorphic.h_omega_set L J₀ U, x = almost_complex_lattice_automorphic.multiplicative_action_instance γ y} =
        affine_set L J₀ ∩ φ ⁻¹' theta_image_set a ⊤ (h_omega_set 𝔨) := fun 𝔨 U le e => by
    have up : ∀ τ ∈ h_omega_set 𝔨, ∃ y ∈ almost_complex_lattice_automorphic.h_omega_set L J₀ U, c.morphism_compatibility_structure τ y := fun τ ⟨u, Y, v, w⟩ =>
      (pt τ ⟨u, Y, Submodule.span_mono (Set.image_mono le) v, w⟩).imp fun y o => ⟨(e τ y o.2).1 ⟨u, Y, v, w⟩, o.2⟩
    refine ⟨⟨fun ⟨τ, u⟩ => (up τ u).imp fun _ o => o.1, fun ⟨x, u⟩ => ⟨_, (e _ x (hφ x u.1)).2 u⟩⟩, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨γ, u, y, v, rfl⟩
      exact ⟨(analytic_at_cm ⟨γ, u⟩ y v.1).1, ⟨γ, u⟩, trivial, _, (e _ y (hφ y v.1)).2 v, (analytic_at_cm ⟨γ, u⟩ y v.1).2⟩
    · rintro ⟨hx, γ, -, τ, u, v⟩
      obtain ⟨y, one_le_y_x, y2⟩ := up τ u
      exact ⟨γ.1, γ.2, y, one_le_y_x, h_lift_exists (hφ x hx) (v.symm ▸ ha γ τ y y2)⟩
  have z := automorphic_forms.quaternion_lie_algebra_lift.opaque_triple_implication _ _ (affine_set L J₀) (h_omega_set c.h_lift_zmod) φ 𝓕
    (automorphic_forms_with_growth c.h_lift_zmod a j (fun τ => ‖((of (B τ))ᴴ * transpose_relation L ℂ * of (B τ)).det‖) ⊤) (almost_complex_lattice_automorphic.schneider_transcendence_height L J₀ Γ) (schneider_transcendence_height c.h_lift_zmod a ⊤)
    (fun p q => ∃ γ ∈ Γ, q = almost_complex_lattice_automorphic.multiplicative_action_instance γ p) (fun p q => ∃ γ, q = a γ p) _
    (Set.Subset.antisymm (fun _ ⟨x, u, e⟩ => e ▸ (hφ x u).1) fun τ u => (pt τ u).imp fun x o => ⟨o.1, relation_B_unique (hφ x o.1) o.2⟩)
    (by
      rintro _ ⟨f, k, hf, rfl⟩
      obtain ⟨C, hC⟩ := hf.bdd
      refine ⟨fun τ => f (B τ), ⟨k, hf.holo.differentiableOn.comp (differentiableOn_pi.2 fun p => differentiableOn_pi.2
        fun q => bound_iterated p q) fun τ u => (pt _ u).imp fun x o => (k_leq_R_bound _ x o.2).1, fun γ _ τ u => ?_, C, fun τ u =>
          (pt τ u).elim fun x o => hC x _ (k_leq_R_bound τ x o.2).1⟩, fun _ _ => Iff.rfl⟩
      obtain ⟨x, -, o⟩ := pt τ u
      obtain ⟨v, v1, v2, v3⟩ := hj γ τ u
      have := hf.wt _ _ (k_leq_R_bound _ _ (ha γ τ x o)).1 v v1
      rw [← v2, hf.inv γ.1 γ.2 x _ (k_leq_R_bound τ x o).1, ← v3, mul_comm] at this
      exact this.symm)
    (by
      rintro f ⟨k, f1, f2, C, l_fixes_vector_c⟩
      have fr : ∀ x F, matrix_factorization_of_submodule L J₀ x F → _ := fun x F u => (k_leq_R_bound _ x (hφ x u.1)).2.2 F u
      refine ⟨_, ⟨fun F => f (of (T F)) * (d F ^ k)⁻¹, k, ⟨(((differentiable_implies_analytic_opaque g _ _ approx_zero).1 f f1).comp t1 fun F ⟨x, u⟩ =>
        show of (T F) ∈ h_omega_set c.h_lift_zmod from (fr x F u).1.symm ▸ (hφ x u.1).1).mul ((d1.pow k).inv fun F ⟨x, u⟩ =>
          pow_ne_zero k ((fr x F u).2.elim fun v w => w.2.2.symm ▸ w.1)), fun x F u v v1 => ?_, fun γ hγ x F u => ?_,
        C, fun x F u => ?_⟩, rfl⟩, fun x hx => ?_⟩
      · obtain ⟨e, w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := fr x F u
        obtain ⟨one_le_y_x, y2⟩ := indicator_vec (hφ x u.1) (of F * v :) ((det_mul w v).symm ▸ mul_ne_zero w_of_EE_identity v1)
          ((congrArg (· * v) w_of_WEx_identity).trans (Matrix.mul_assoc _ _ _))
        rw [one_le_y_x, y2, e, W_cubed_zero, det_mul, mul_pow]
        field_simp
      · obtain ⟨e, w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := fr x F u
        obtain ⟨v, v1, v2, v3⟩ := hj ⟨γ, hγ⟩ _ (hφ x u.1).1
        obtain ⟨one_le_y_x, y2⟩ := indicator_vec (ha ⟨γ, hγ⟩ _ x (hφ x u.1)) (gl_int_to_matrix_R ℂ γ * of F :) ((det_mul v w).symm ▸ mul_ne_zero v1 w_of_EE_identity)
          ((congrArg (gl_int_to_matrix_R ℂ γ * ·) w_of_WEx_identity).trans (((Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * w) v2)).trans
            (Matrix.mul_assoc _ _ _)))
        rw [one_le_y_x, y2, e, W_cubed_zero, det_mul, mul_pow, f2 _ trivial _ (hφ x u.1).1, v3]
        field_simp
      · obtain ⟨e, w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := fr x F u
        refine le_trans (le_of_eq ?_) (l_fixes_vector_c _ (hφ x u.1).1)
        have := norm_ne_zero_iff.2 w_of_EE_identity
        rw [e, W_cubed_zero, w_of_WEx_identity, inner_product_of_Z_up, norm_mul, norm_inv, norm_pow, mul_pow (‖w.det‖ ^ 2), ← pow_mul, mul_comm 2 k, pow_mul]
        field_simp
      · obtain ⟨one_le_y_x, y2⟩ := indicator_vec (hφ x hx) (B (φ x)) (det_one.trans_ne one_ne_zero) (Matrix.mul_one _).symm
        beta_reduce
        rw [one_le_y_x, y2, det_one, one_pow, inv_one, mul_one])
    (fun W => ⟨fun ⟨U, u, v, e⟩ => (s1 U u).elim fun 𝔨 k => ⟨_, ⟨𝔨, k.1, (sp 𝔨 U k.1 k.2).1.2 v, rfl⟩,
      e.trans (sp 𝔨 U k.1 k.2).2⟩, fun ⟨_, ⟨𝔨, matrix_right_inverse, matrix_left_inverse, e⟩, e'⟩ => (s2 𝔨 matrix_right_inverse matrix_left_inverse).elim fun U u =>
        ⟨U, u.1, (sp 𝔨 U matrix_right_inverse u.2).1.1 matrix_left_inverse, (e'.trans (by rw [e])).trans (sp 𝔨 U matrix_right_inverse u.2).2.symm⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, u, e⟩ => e ▸ ⟨(analytic_at_cm ⟨γ, u⟩ p hp).1, ⟨γ, u⟩, (analytic_at_cm ⟨γ, u⟩ p hp).2⟩, fun ⟨u, γ, e⟩ =>
      ⟨γ.1, γ.2, h_lift_exists (hφ q u) (e.symm ▸ ha γ _ p (hφ p hp))⟩⟩)
    (main g _ _ a j _ D (main_result_adjoint_action_conjugacy g n m L J₀ c h Γ a ar ha) _ approx_zero_diophantine_approximation_main_3.1)
  rw [← hd] at z
  unfold almost_complex_lattice_automorphic.structural_properties almost_complex_lattice_automorphic.finite_cover_exists_irreducible_component_dimension_3 almost_complex_lattice_automorphic.defect_condition almost_complex_lattice_automorphic.is_maximal_irreducible_in almost_complex_lattice_automorphic.codimension_irreducible_component_dimension_3 almost_complex_lattice_automorphic.dim almost_complex_lattice_automorphic.irreducible_chain_indices almost_complex_lattice_automorphic.is_irreducible_component_irreducible_component_dimension_3
  rw [ce]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show relation_image_theta_series_lie_algebra (fun p q => ∃ γ ∈ Γ, q = almost_complex_lattice_automorphic.multiplicative_action_instance γ p) {x} = {q | ∃ γ ∈ Γ, q = almost_complex_lattice_automorphic.multiplicative_action_instance γ x} from
    Set.ext fun _ => exists_eq_left] at this

end automorphic_forms_lie_algebra.gram_matrix_invariance
