import Proofs.adjoint_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.trace_pairing_positivity
open Matrix Complex automorphic_forms Finset automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra galois_gl_finite_fiber axiom_dimension_formula coeff_map_ideal_image neg_j_times_tau compatible_tau_lie shifted_set)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

theorem zero_from_trace_condition {κ : Type} [Fintype κ] [DecidableEq κ] {G A A' : Matrix κ κ ℝ} (p : G.PosDef) (e : Aᵀ * G = G * A')
    (n : A ≠ 0) : 0 < (A * A').trace := by
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := A.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, trace_mul_comm, ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mul,
    trace_mul_comm] at this

theorem trace_conjugate_product_positive (l1 : inverse_sq_list) {τ : triplet_structure g} (h : τ ∈ symm_implies g) {A : matrix_over g ℝ} (a : anti_commutes_with_J A) (n : A ≠ 0) :
    0 < (A * (cast_to_complex τ * A * cast_to_complex τ)).trace := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  refine zero_from_trace_condition p ?_ n
  unfold anti_commutes_with_J at a
  unfold neg_j_times_tau
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * s * A * cast_to_complex τ - a * cast_to_complex τ

variable (L) in
abbrev coefficient_true_branch (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • ad L ℝ x ^ 2

theorem is_K {T : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (s : Tᵀ = T) (i : (ad L ℝ x)ᵀ * T + T * ad L ℝ x = 0) :
    (-(T * coefficient_true_branch L x)).IsHermitian := by
  refine IsHermitian.neg ?_
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, s, transpose_add, transpose_one, transpose_smul,
    pow_two, transpose_mul, coefficient_true_branch, pow_two, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) (ad L ℝ x)ᵀ * i + (ad L ℝ x)ᵀ * i - i * ad L ℝ x - i * ad L ℝ x

variable (c : group_action_separation_structure L J₀ g m)

theorem projection_from_J0 {R : Type} [Field R] [CharZero R] (h₀ : J₀ ∈ special_mu_set L) :
    ∃ π : matrix_over g R →ₗ[R] Fin n → R, ∀ x w, π (continuous_linear_map_pi_proj R c x + low_level_map_evaluation_maps_and_complement_decomposition_3 R c w) = x := by
  obtain ⟨p, hp⟩ := ((low_level_map_evaluation_maps_and_complement_decomposition_3 R c).range.mkQ ∘ₗ continuous_linear_map_pi_proj R c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact injectivity_of_decomposition c h₀ (fun _ => Commute.zero_left _) (rho_z_commute c w) (by rw [map_zero, add_zero, zero_add, hw]))
  refine ⟨p ∘ₗ (low_level_map_evaluation_maps_and_complement_decomposition_3 R c).range.mkQ, fun x w => ?_⟩
  have : (low_level_map_evaluation_maps_and_complement_decomposition_3 R c).range.mkQ (low_level_map_evaluation_maps_and_complement_decomposition_3 R c w) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
  rw [LinearMap.comp_apply, map_add, this, add_zero]
  exact LinearMap.congr_fun hp x

theorem element_is_positive (choice_cp_log_q_bound : analytic_coordinate_subalgebra) {𝔥 : Lie g} (h : matrix_quadratic_form_bounds.anti_commuting_with_J 𝔥) {Y : matrix_over g ℝ} (y : Y ∈ real_span_lie 𝔥) : anti_commutes_with_J Y := by
  obtain ⟨𝔰, h1, h2⟩ := (choice_cp_log_q_bound g).2.1
  exact (h2 Y).1 (Submodule.span_mono (Set.image_mono fun A a => (h1 A).2 (h A a)) y)

theorem outer_product_property (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (y : Fin n → ℝ) : anti_commutes_with_J (continuous_linear_map_pi_proj ℝ c y) :=
  element_is_positive choice_cp_log_q_bound (closure_is_subalgebra c choice_cp_log_q_bound) ((toR_mem_span_toR c _).2 ⟨y, 0, by rw [map_zero, add_zero]⟩)

def list_to_fin_function (R : Type) [Field R] : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((c.ρ i).map (Rat.cast : ℚ → R) * (c.ρ j).map (Rat.cast : ℚ → R)).trace

section
variable {R : Type} [Field R] [CharZero R]
theorem pairing_via_trace_product (x y : Fin n → R) : x ⬝ᵥ list_to_fin_function c R *ᵥ y = (continuous_linear_map_pi_proj R c x * continuous_linear_map_pi_proj R c y).trace := by
  rw [continuous_linear_map_pi_proj, Fintype.linearCombination_apply, Fintype.linearCombination_apply, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, mul_sum, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
theorem c_is_symmetric : (list_to_fin_function c R)ᵀ = list_to_fin_function c R := Matrix.ext fun i j => by
  rw [transpose_apply, list_to_fin_function, of_apply, of_apply, trace_mul_comm]
theorem ad_L_antisymmetry (x : Fin n → R) : (ad L R x)ᵀ * list_to_fin_function c R + list_to_fin_function c R * ad L R x = 0 := matrix_bilinear_form_injective fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, pairing_via_trace_product, pairing_via_trace_product,
    rho_map_preserves_commutator, rho_map_preserves_commutator, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
    trace_mul_comm (continuous_linear_map_pi_proj R c x), mul_assoc, mul_assoc]
  ring
end

section
variable {x : Fin n → ℝ} (s : c.matrix_update_algebra_hom x * c.matrix_update_algebra_hom x = -1)
include s
theorem eval_monomial_eq_theta (y : Fin n → ℝ) : continuous_linear_map_pi_proj ℝ c (coefficient_true_branch L x *ᵥ y) = -(c.matrix_update_algebra_hom x * continuous_linear_map_pi_proj ℝ c y * c.matrix_update_algebra_hom x) := by
  have e := commutator_embed_embed c x y
  rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, ← commutator_embed_embed]
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul] at e ⊢
  linear_combination (norm := noncomm_ring) e * c.matrix_update_algebra_hom x - c.matrix_update_algebra_hom x * e + s * continuous_linear_map_pi_proj ℝ c y + continuous_linear_map_pi_proj ℝ c y * s

theorem uniform_ball : ad L ℝ x ^ 3 = -ad L ℝ x := by
  have : coefficient_true_branch L x * ad L ℝ x = -ad L ℝ x := matrix_bilinear_form_injective fun u y => congrArg _ (rho_linear_map_injective c (by
    have e := commutator_embed_embed c x y
    rw [← mulVec_mulVec, eval_monomial_eq_theta c s, neg_mulVec, map_neg]
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [two_smul] at e ⊢
    linear_combination (norm := noncomm_ring) c.matrix_update_algebra_hom x * e * c.matrix_update_algebra_hom x - e - s * continuous_linear_map_pi_proj ℝ c y * c.matrix_update_algebra_hom x + c.matrix_update_algebra_hom x * continuous_linear_map_pi_proj ℝ c y * s))
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [coefficient_true_branch, two_smul] at this ⊢
  linear_combination (norm := noncomm_ring) this

theorem ad_L_commute_with_J (y : Fin n → ℝ) : ad L ℝ y * coefficient_true_branch L x = coefficient_true_branch L x * ad L ℝ (coefficient_true_branch L x *ᵥ y) :=
  matrix_bilinear_form_injective fun u v => congrArg _ (rho_linear_map_injective c (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, rho_map_preserves_commutator, eval_monomial_eq_theta c s, eval_monomial_eq_theta c s, rho_map_preserves_commutator, eval_monomial_eq_theta c s]
    linear_combination (norm := noncomm_ring) c.matrix_update_algebra_hom x * continuous_linear_map_pi_proj ℝ c v * c.matrix_update_algebra_hom x * continuous_linear_map_pi_proj ℝ c y * s
      - s * continuous_linear_map_pi_proj ℝ c y * c.matrix_update_algebra_hom x * continuous_linear_map_pi_proj ℝ c v * c.matrix_update_algebra_hom x))
end

variable {c}
theorem norm_x_equals_neg_one (l1 : inverse_sq_list) {τ : triplet_structure g} {x : Fin n → ℝ} (h : c.morphism_compatibility_structure τ x) : c.matrix_update_algebra_hom x * c.matrix_update_algebra_hom x = -1 :=
  h.2 ▸ ((l1 g).1 τ h.1.1).1

theorem negative_c_times_J_posdef (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) {τ : triplet_structure g} {x : Fin n → ℝ} (h : c.morphism_compatibility_structure τ x) : (-(list_to_fin_function c ℝ * coefficient_true_branch L x)).PosDef :=
  .of_dotProduct_mulVec_pos (is_K (c_is_symmetric c) (ad_L_antisymmetry c x)) fun y y0_in_domain_X => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, pairing_via_trace_product, eval_monomial_eq_theta c (norm_x_equals_neg_one l1 h), mul_neg, trace_neg, neg_neg,
      ← h.2]
    exact trace_conjugate_product_positive l1 h.1.1 (outer_product_property c choice_cp_log_q_bound y) fun e => y0_in_domain_X (rho_linear_map_injective c (e.trans (map_zero _).symm))

theorem x_in_eigenspace (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (h₀ : J₀ ∈ special_mu_set L) {τ : triplet_structure g} {x : Fin n → ℝ} (h : c.morphism_compatibility_structure τ x) : x ∈ special_mu_set L :=
  ⟨uniform_ball c (norm_x_equals_neg_one l1 h), .of_dotProduct_mulVec_pos (is_K ad_trace_form_symmetric (ad_antisymmetry_simultaneous_diagonalization_lie x)) fun y y0_in_domain_X => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ad_trace_bilinear_form, ← trace_neg, ← mul_neg]
    refine zero_from_trace_condition (negative_c_times_J_posdef l1 choice_cp_log_q_bound h) ?_ fun e => y0_in_domain_X (ad_trivial_kernel h₀ e)
    have a := ad_L_antisymmetry c y
    have b := ad_L_commute_with_J c (norm_x_equals_neg_one l1 h) y
    change _ = _ * -ad L ℝ (coefficient_true_branch L x *ᵥ y)
    generalize ad L ℝ (coefficient_true_branch L x *ᵥ y) = E at *
    generalize coefficient_true_branch L x = θ at *
    linear_combination (norm := noncomm_ring) list_to_fin_function c ℝ * b - a * θ⟩

variable (c)
def height_of_nat_inv_le_two : Lie g := { (continuous_linear_map_pi_proj ℚ c).range with
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, rho_map_preserves_commutator c x y⟩ }

theorem real_span_of_rational_subalgebra {k : ℕ} (𝔨 : Lie g) (v : Fin k → matrix_over g ℚ) (h : ∀ i, v i ∈ 𝔨) (x : Fin k → ℝ) :
    Fintype.linearCombination ℝ (fun i => (v i).map (Rat.cast : ℚ → ℝ)) x ∈ real_span_lie 𝔨 := by
  rw [Fintype.linearCombination_apply]
  exact (real_span_lie 𝔨).sum_mem fun i _ => (real_span_lie 𝔨).smul_mem _ (Submodule.subset_span ⟨_, h i, rfl⟩)

theorem mem_real_span_iff_c_image (Y : matrix_over g ℝ) : Y ∈ real_span_lie (height_of_nat_inv_le_two c) ↔ ∃ x, continuous_linear_map_pi_proj ℝ c x = Y := by
  refine ⟨fun h => (Submodule.span_le (p := (continuous_linear_map_pi_proj ℝ c).range)).2 ?_ h, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (embed_rational_commutes_with_toR c x).symm⟩
  · rintro ⟨x, rfl⟩
    exact real_span_of_rational_subalgebra (height_of_nat_inv_le_two c) c.ρ (fun i => ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩) x

theorem tau_in_image_implies_exists_x (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) {τ : triplet_structure g} (h : τ ∈ h_omega_set c.h_lift_zmod) : ∃ x, c.morphism_compatibility_structure τ x := by
  have o := tau_relation_holds c l1
  obtain ⟨N, e, -⟩ := (lie_algebra_decomp g c.τ₀).2.1 _ (good_filter choice_cp_log_q_bound o)
  have N' : compatible_tau_lie (height_of_nat_inv_le_two c) c.τ₀ := ⟨c.mem, fun A ⟨x, a⟩ => closure_is_subalgebra c choice_cp_log_q_bound A ((rational_algebra_membership_characterization c A).2 ⟨x, 0, by rw [map_zero, add_zero, a]⟩),
    fun A ⟨x, a⟩ => (mem_real_span_iff_c_image c _).2 (by rw [o.2, ← a, embed_rational_commutes_with_toR, commutator_embed_embed, ← map_smul]; exact ⟨_, rfl⟩)⟩
  obtain ⟨y, hy⟩ := (mem_real_span_iff_c_image c _).1 (((galois_gl_finite_fiber_3 g _ _ N).2.2.2.1 _ N').1.2 (by
    rw [intersection_equals_adjoint_range l1 o]
    rintro _ ⟨y, -, rfl⟩
    exact (mem_real_span_iff_c_image c _).2 ⟨y, rfl⟩) (e ▸ h)).2
  refine ⟨J₀ + (1 / 2 : ℝ) • y, h, ?_⟩
  rw [card_eq_double, map_add, map_smul, hy, o.2, card_eq_double]
  module

theorem cartan_element_in_center (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) (a3 : coeff_map_ideal_image) : hodge_locus_property := fun g n m L J₀ c h₀ τ h => by
  obtain ⟨π, hπ⟩ := projection_from_J0 (R := ℝ) c h₀
  have orthogonal_pair_l := tau_relation_holds c l1
  have e : ∀ τ x, c.morphism_compatibility_structure τ x → (1 / 2 : ℝ) • π (cast_to_complex τ) = x := fun τ x o => by
    rw [o.2, card_eq_double, ← map_smul (continuous_linear_map_pi_proj ℝ c), hπ, smul_smul]
    simp
  have d : IsPreconnected (h_omega_set c.h_lift_zmod) := by
    obtain ⟨N, e, -⟩ := (lie_algebra_decomp g c.τ₀).2.1 _ (good_filter choice_cp_log_q_bound orthogonal_pair_l)
    obtain ⟨D, Φ, ch⟩ := a3 g _ _ N
    rw [e, ← ch.g_S_bound]
    exact ch.conv.isPreconnected.image _ ch.jet_implies.continuousOn
  obtain ⟨x, o⟩ := tau_in_image_implies_exists_x c l1 choice_cp_log_q_bound galois_gl_finite_fiber_3 lie_algebra_decomp h
  refine ⟨x, (d.image (fun τ => (1 / 2 : ℝ) • π (cast_to_complex τ)) ((π.continuous_of_finiteDimensional.comp_continuousOn
    ((l1 g).2.2.1.mono (t := h_omega_set c.h_lift_zmod) fun _ h => h.1)).const_smul (1 / 2 : ℝ))).subset_connectedComponentIn ⟨_, orthogonal_pair_l.1, e _ _ orthogonal_pair_l⟩ ?_ ⟨τ, h, e _ _ o⟩, o⟩
  rintro _ ⟨τ, h, rfl⟩
  obtain ⟨x, o⟩ := tau_in_image_implies_exists_x c l1 choice_cp_log_q_bound galois_gl_finite_fiber_3 lie_algebra_decomp h
  exact (congrArg (· ∈ special_mu_set L) (e _ _ o)).mpr (x_in_eigenspace l1 choice_cp_log_q_bound h₀ o)

variable {c}
theorem x_in (p : hodge_locus_property) (h₀ : J₀ ∈ special_mu_set L) {τ : triplet_structure g} {x : Fin n → ℝ} (h : c.morphism_compatibility_structure τ x) : x ∈ affine_set L J₀ :=
  let ⟨_, d, o⟩ := p g n m L J₀ c h₀ τ h.1
  embed_injective_lie_algebra_adjoint_properties c (o.2.symm.trans h.2) ▸ d

end automorphic_forms_lie_algebra.trace_pairing_positivity
