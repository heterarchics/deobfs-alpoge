import Proofs.gram_matrix_invariance
import Proofs.torus_norm_determinant
import Proofs.hermitian_matrix_properties
import Proofs.slice_lie_algebra
import Proofs.anticommuting_matrix_identities
import Proofs.matrix_tor_preserves
import Proofs.compact_lie_projection

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.complex_structure_analytic_matrices
open Matrix Complex automorphic_forms Finset automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height real_span_lie mono_order anti_commutes_with_J inverse_sq_list symplectic_action_axiom pade_approximation_main analytic_coordinate_subalgebra neg_j_times_tau compatible_tau_lie shifted_set)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

open matrix_quadratic_form_bounds (toC evaluated_family_in_kernel real_part_scaled_conjugate co inverse_cayley_shift conjugate_tau slice extract_row_from_torus tau_matrix)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y Y₀ A A' ξ index_map_2 y : Matrix κ κ ℂ}
def transcendental_witness (Y A : Matrix κ κ ℂ) : Prop := Y * A = I • A ∧ A * Y = -(I • A)

theorem two_I_squared_is_neg_four {V : Type} [AddCommGroup V] [Module ℂ V] {v : V} (h : I • v = -(I • v)) : v = 0 :=
  (smul_eq_zero.1 ((add_smul I I v).trans (add_eq_zero_iff_eq_neg.2 h))).resolve_left
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem complex_structure_commutator (s : Y * Y = -1) : transcendental_witness Y A ↔ Y * A - A * Y = (2 : ℂ) • I • A := by
  refine ⟨fun h => by rw [h.1, h.2, sub_neg_eq_add, two_smul], fun h => ?_⟩
  have e : (2 * I) • (Y * A + A * Y) = 0 := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, mul_smul, ← h, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s,
      mul_assoc A, s, neg_one_mul, mul_neg_one]
    abel
  have e' := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  rw [e', sub_neg_eq_add, ← two_smul ℂ] at h
  have e'' := smul_right_injective _ two_ne_zero h
  exact ⟨e'', e'.trans (congrArg Neg.neg e'')⟩

omit [DecidableEq κ] in
theorem transcendental_witness.mul (h : transcendental_witness Y A) (h' : transcendental_witness Y A') : A * A' = 0 := two_I_squared_is_neg_four ((show A * (Y * A') = _ by
  rw [h'.1, Matrix.mul_smul]).symm.trans (by rw [← Matrix.mul_assoc, h.2, Matrix.neg_mul, Matrix.smul_mul]))

theorem move (e : ξ + index_map_2 = y) (p : transcendental_witness Y₀ index_map_2) (q : transcendental_witness (-Y₀) ξ) (h : Y * (1 + y) = (1 + y) * Y₀) (u : IsUnit (1 - y * y)) :
    transcendental_witness Y₀ A ↔ transcendental_witness Y ((1 + ξ) * A * (1 - ξ)) := by
  have q_bracket_bound : Y₀ * ξ = -(I • ξ) := by rw [← q.1, neg_mul, neg_neg]
  have pm_identity : ξ * Y₀ = I • ξ := neg_injective (by rw [← q.2, mul_neg])
  have analytic : y * Y₀ = -(Y₀ * y) := by rw [← e, add_mul, mul_add, q_bracket_bound, pm_identity, p.1, p.2, neg_add, neg_neg]
  rw [show 1 - y * y = (1 + y) * (1 - y) by noncomm_ring] at u
  have u1 := isUnit_of_mul_isUnit_left u
  have double_submodule_via_product := isUnit_of_mul_isUnit_right u
  have h' : (1 - y) * Y = Y₀ * (1 - y) := u1.mul_right_cancel (by
    have : y * (y * Y₀) = Y₀ * y * y := by rw [analytic, mul_neg, ← mul_assoc, analytic, neg_mul, neg_neg]
    rw [mul_assoc, h]
    linear_combination (norm := noncomm_ring) -this)
  have a : ∀ A, transcendental_witness Y₀ A ↔ transcendental_witness Y ((1 + y) * A * (1 - y)) := fun A => and_congr
    (by rw [← mul_assoc, ← mul_assoc, h, ← smul_mul_assoc, double_submodule_via_product.mul_left_inj, ← mul_smul_comm, mul_assoc, u1.mul_right_inj])
    (by rw [mul_assoc _ _ Y, h', ← mul_assoc, ← smul_mul_assoc, ← neg_mul, double_submodule_via_product.mul_left_inj, ← mul_smul_comm, ← mul_neg,
      mul_assoc, u1.mul_right_inj])
  have b : ∀ A, transcendental_witness Y₀ A → (1 + y) * A * (1 - y) = (1 + ξ) * A * (1 - ξ) := fun A v => by
    rw [← e, ← add_assoc, add_mul _ index_map_2, p.mul v, add_zero, mul_assoc, mul_assoc, ← sub_sub, mul_sub _ _ index_map_2, v.mul p, sub_zero]
  refine ⟨fun v => b A v ▸ (a A).1 v, fun v => ?_⟩
  obtain ⟨w, hw⟩ := u1.exists_right_inv
  obtain ⟨w', hw'⟩ := double_submodule_via_product.exists_left_inv
  obtain ⟨A₁, e1⟩ : ∃ A₁, (1 + y) * A₁ * (1 - y) = (1 + ξ) * A * (1 - ξ) :=
    ⟨w * ((1 + ξ) * A * (1 - ξ) * w'), by rw [← mul_assoc _ w, hw, one_mul, mul_assoc _ w', hw', mul_one]⟩
  have v1 := (a A₁).2 (e1 ▸ v)
  have i_two_ge_one : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -q.mul q
  rw [b A₁ v1, (IsUnit.of_mul_eq_one_right _ i_two_ge_one).mul_left_inj, (IsUnit.of_mul_eq_one _ i_two_ge_one).mul_right_inj] at e1
  exact e1 ▸ v1
end

theorem toC_mul_real_matrices (A B : matrix_over g ℝ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := ofRealHom)
abbrev unitary_embedding (L : structure_alt_jac n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := ad L ℂ fun i => x i
variable (c : group_action_separation_structure L J₀ g m)
theorem toC_commutes_with (x : Fin n → ℝ) : toC (continuous_linear_map_pi_proj ℝ c x) = continuous_linear_map_pi_proj ℂ c fun i => x i := by
  ext p q; simp [toC, rho_linear_map_apply, Matrix.sum_apply]
theorem commute_distinct_index_homomorphisms (x : Fin n → ℝ) (v : Fin n → ℂ) :
    toC (c.matrix_update_algebra_hom x) * continuous_linear_map_pi_proj ℂ c v - continuous_linear_map_pi_proj ℂ c v * toC (c.matrix_update_algebra_hom x) = (2 : ℂ) • continuous_linear_map_pi_proj ℂ c (unitary_embedding L x *ᵥ v) := by
  have e : toC (c.matrix_update_algebra_hom x) = continuous_linear_map_pi_proj ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℂ c fun i => c.t i := by
    ext p q; simp [toC, card_eq_double, rho_linear_map_apply, z_linear_map_apply, Matrix.sum_apply, mul_sum, mul_assoc]
  have := commutator_product_antisymmetry c ((2 : ℂ) • fun i => (x i : ℂ)) v (fun i => c.t i) 0
  rw [map_zero, add_zero, ad_eq_linear_map, map_smul (ad_linear_map_simultaneous_diagonalization_lie L ℂ), smul_mulVec, map_smul _ _ (_ *ᵥ _)] at this
  rw [e]
  exact this
variable {c}
theorem toC_tau_squared_neg_one {τ : triplet_structure g} (h : τ ∈ symm_implies g) : toC (cast_to_complex τ) * toC (cast_to_complex τ) = -1 := by
  rw [← toC_mul_real_matrices, ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h).1]
  exact (map_neg ofRealHom.mapMatrix 1).trans (by rw [map_one])
theorem complex_structure_eigenvector_equiv {τ : triplet_structure g} {x : Fin n → ℝ} (o : c.morphism_compatibility_structure τ x) (v : Fin n → ℂ) :
    transcendental_witness (toC (cast_to_complex τ)) (continuous_linear_map_pi_proj ℂ c v) ↔ unitary_embedding L x *ᵥ v = I • v := by
  rw [complex_structure_commutator (toC_tau_squared_neg_one o.1.1), o.2, commute_distinct_index_homomorphisms, (smul_right_injective _ two_ne_zero).eq_iff, ← map_smul, (rho_linear_map_injective c).eq_iff]

def denominator_bound_bound_expression_positivity (L : structure_alt_jac n) (ζ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ ζ + (2 : ℂ)⁻¹ • (ad L ℂ ζ * ad L ℂ ζ)
theorem cayley_transform_action_identity {ζ : Fin n → ℂ} (h : continuous_linear_map_pi_proj ℂ c ζ * continuous_linear_map_pi_proj ℂ c ζ = 0) (v : Fin n → ℂ) :
    continuous_linear_map_pi_proj ℂ c (denominator_bound_bound_expression_positivity L ζ *ᵥ v) = (1 + continuous_linear_map_pi_proj ℂ c ζ) * continuous_linear_map_pi_proj ℂ c v * (1 - continuous_linear_map_pi_proj ℂ c ζ) := by
  rw [denominator_bound_bound_expression_positivity, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, map_add, map_add, map_smul, rho_map_preserves_commutator c ζ (_ *ᵥ _),
    rho_map_preserves_commutator]
  generalize continuous_linear_map_pi_proj ℂ c ζ = ξ at h
  generalize continuous_linear_map_pi_proj ℂ c v = A
  rw [show ξ * (ξ * A - A * ξ) - (ξ * A - A * ξ) * ξ = (2 : ℂ) • -(ξ * A * ξ) by
    rw [two_smul]; linear_combination (norm := noncomm_ring) h * A + A * h, inv_smul_smul₀ two_ne_zero]
  noncomm_ring

variable (c) in
theorem split {s : triplet_structure g} (hs : s ∈ slice c.h_lift_zmod c.τ₀) : s.IsSymm ∧ ∃ ζ index_map_2, continuous_linear_map_pi_proj ℂ c ζ = evaluated_family_in_kernel c.τ₀ s ∧
    evaluated_family_in_kernel c.τ₀ s + index_map_2 = toC (real_part_scaled_conjugate c.τ₀ s) ∧ transcendental_witness (toC (cast_to_complex c.τ₀)) index_map_2 ∧ transcendental_witness (-toC (cast_to_complex c.τ₀)) (evaluated_family_in_kernel c.τ₀ s) ∧
      unitary_embedding L J₀ *ᵥ ζ = -(I • ζ) := by
  have o := tau_relation_holds c matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds
  obtain ⟨a1, -, -, a2⟩ := matrix_quadratic_form_bounds.slice_lie_algebra_structure_instance g _ c.mem
  obtain ⟨s1, s2⟩ := ((a2 _ ((matrix_quadratic_form_bounds.maximal_lie_algebra_slice_properties_hold g _).2.1 _ (good_filter matrix_quadratic_form_bounds.gl_secondary_theorem o)).1).1 s).1 hs
  obtain ⟨η, -, e⟩ := (intersection_equals_adjoint_range matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds o).le ⟨s2, (a1 s s1).2⟩
  have analytic : toC (cast_to_complex c.τ₀) * toC (real_part_scaled_conjugate c.τ₀ s) + toC (real_part_scaled_conjugate c.τ₀ s) * toC (cast_to_complex c.τ₀) = 0 := by
    rw [← toC_mul_real_matrices, ← toC_mul_real_matrices]
    exact ((map_add ofRealHom.mapMatrix _ _).symm.trans (congrArg _ (a1 s s1).2)).trans (map_zero _)
  have q_bracket_bound : toC (cast_to_complex c.τ₀) * evaluated_family_in_kernel c.τ₀ s = -(I • evaluated_family_in_kernel c.τ₀ s) := by
    rw [evaluated_family_in_kernel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (integer_matrix_properties.eigenvalue_and_symmetry_properties c.mem).2.1, Matrix.smul_mul, Matrix.smul_mul, neg_smul]
  have p1 : toC (cast_to_complex c.τ₀) * (evaluated_family_in_kernel c.τ₀ s).map (starRingEnd ℂ) = I • (evaluated_family_in_kernel c.τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M : matrix_over g ℂ => M.map (starRingEnd ℂ)) q_bracket_bound
    simp only [Matrix.map_mul] at this
    exact (congrArg (· * _) (Matrix.ext fun _ _ => (conj_ofReal _).symm)).trans (this.trans (Matrix.ext fun _ _ => by simp))
  have e1 : evaluated_family_in_kernel c.τ₀ s + (evaluated_family_in_kernel c.τ₀ s).map (starRingEnd ℂ) = toC (real_part_scaled_conjugate c.τ₀ s) := Matrix.ext fun _ _ => add_conj _
  have b := commute_distinct_index_homomorphisms c J₀ fun i => η i
  rw [← toC_commutes_with, e, ← o.2, ← e1] at b
  have e2 := (toC_commutes_with c η).symm.trans ((congrArg toC e).trans e1.symm)
  have io := commute_distinct_index_homomorphisms c J₀
  rw [← e1] at analytic ⊢
  rw [← o.2] at io
  generalize (evaluated_family_in_kernel c.τ₀ s).map (starRingEnd ℂ) = index_map_2 at *
  generalize evaluated_family_in_kernel c.τ₀ s = ξ at *
  generalize toC (cast_to_complex c.τ₀) = Y at *
  have z : ξ * Y - I • ξ = -(index_map_2 * Y + I • index_map_2) := by
    rw [mul_add, add_mul, q_bracket_bound, p1] at analytic
    exact eq_neg_of_add_eq_zero_left ((by abel : _ = _).trans analytic)
  have z0 : ξ * Y - I • ξ = 0 := two_I_squared_is_neg_four ((show Y * (ξ * Y - I • ξ) = _ by
    rw [z, mul_neg, smul_neg, mul_add, ← mul_assoc, mul_smul_comm, p1, smul_mul_assoc, smul_add]).symm.trans (by
      rw [mul_sub, ← mul_assoc, mul_smul_comm, q_bracket_bound, neg_mul, smul_mul_assoc, smul_neg, smul_sub, neg_sub']))
  have pm_identity := sub_eq_zero.1 z0
  have p2 := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (z.symm.trans z0))
  have r : continuous_linear_map_pi_proj ℂ c ((2 : ℂ)⁻¹ • (fun i => (η i : ℂ)) + (I / 4) • (2 : ℂ) • unitary_embedding L J₀ *ᵥ fun i => (η i : ℂ)) = ξ := by
    rw [map_add, map_smul, map_smul, map_smul, ← b, e2, mul_add, add_mul, q_bracket_bound, pm_identity, p1, p2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (2⁻¹ * (index_map_2 p q - ξ p q)) * I_mul_I
  refine ⟨s1, _, index_map_2, r, rfl, ⟨p1, p2⟩, ⟨by rw [neg_mul, q_bracket_bound, neg_neg], by rw [mul_neg, pm_identity]⟩, rho_linear_map_injective c
    (smul_right_injective _ (two_ne_zero (α := ℂ)) ?_)⟩
  beta_reduce
  rw [← io, map_neg, map_smul, r, q_bracket_bound, pm_identity, two_smul, sub_eq_add_neg]

theorem p_adic_lift_bound {τ : triplet_structure g} {x : Fin n → ℝ} (o : c.morphism_compatibility_structure τ x) : co c.τ₀ τ ∈ slice c.h_lift_zmod c.τ₀ ∧ ∀ ζ, continuous_linear_map_pi_proj ℂ c ζ = evaluated_family_in_kernel c.τ₀ (co c.τ₀ τ) →
    denominator_bound_bound_expression_positivity L ζ * denominator_bound_bound_expression_positivity L (-ζ) = 1 ∧ ∀ v, unitary_embedding L J₀ *ᵥ v = I • v ↔ unitary_embedding L x *ᵥ denominator_bound_bound_expression_positivity L ζ *ᵥ v = I • denominator_bound_bound_expression_positivity L ζ *ᵥ v := by
  have approx_zero_diophantine_approximation_main_3 := tau_relation_holds c matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds
  obtain ⟨fiber_norm_scaling, e, -⟩ := (matrix_quadratic_form_bounds.maximal_lie_algebra_slice_properties_hold g _).2.1 _ (good_filter matrix_quadratic_form_bounds.gl_secondary_theorem approx_zero_diophantine_approximation_main_3)
  have hs := (matrix_quadratic_form_bounds.slice_membership_via_cayley_transform g _ _ fiber_norm_scaling τ o.1.1).1 (e ▸ o.1)
  obtain ⟨-, -, index_map_2, -, e1, p, q, -⟩ := split c hs
  obtain ⟨d1, d2⟩ := (matrix_quadratic_form_bounds.cayley_transform_continuity_main g _ c.mem).1 τ o.1.1
  obtain ⟨a1, a2⟩ := (matrix_quadratic_form_bounds.slice_lie_algebra_structure_instance g _ c.mem).2.2.1 _ d1
  rw [d2] at a1
  replace a1 := congrArg ofRealHom.mapMatrix a1
  replace a2 := (isUnit_of_mul_isUnit_right a2.isUnit).map ofRealHom.mapMatrix
  rw [map_mul, map_mul, map_add, map_one] at a1
  rw [map_sub, map_one, map_mul] at a2
  refine ⟨hs, fun ζ r => ?_⟩
  have z := q.mul q
  rw [← r] at z
  refine ⟨matrix_bilinear_form_injective fun u v => congrArg _ (rho_linear_map_injective c ?_), fun v => ?_⟩
  · rw [← mulVec_mulVec, cayley_transform_action_identity z, cayley_transform_action_identity (by rw [map_neg, neg_mul_neg, z]), map_neg, one_mulVec]
    generalize continuous_linear_map_pi_proj ℂ c ζ = ξ at z
    have i_two_ge_one : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -z
    rw [← sub_eq_add_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, i_two_ge_one, one_mul, mul_assoc, i_two_ge_one, mul_one]
  · rw [← complex_structure_eigenvector_equiv approx_zero_diophantine_approximation_main_3, ← complex_structure_eigenvector_equiv o, cayley_transform_action_identity z, r]
    exact move e1 p q a1 a2

end automorphic_forms_lie_algebra.complex_structure_analytic_matrices
