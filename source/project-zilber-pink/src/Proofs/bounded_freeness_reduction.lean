import Proofs.isotropic_matrix_det_bounds
import Proofs.finite_approximation_bound
import Proofs.level3_conjugation_embedding
import Proofs.local_shrink_implication
import Proofs.matrix_quadratic_form_bounds

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3
set_option pp.maxSteps 90
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix Complex
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix toR anti_commutes_with_J period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma neg_j_times_tau rational_theta_series)
open W (over_morphism_component_properties integrality_conditions_main symplectic_structure p_adic_norm_formula irreducibility_and_nonzero)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (gamma_decomposition_galois_analytic_approximation)
open R (continuous_linear_map_pi_proj rho_linear_map_apply)
open H (property_N local_index_type G normalized_ratio_power exp_quadratic_approx weight_positive_phragmen_lindelof_decay weight_at_most_one)
open N (is_fixed_point_condition)
open descent_approximation_framework.filtered_ring_approximation (equivariant_function_characterization_filtered_ring_approximation gamma_in_level3_implies_L_property)
open scoped N.special_point_condition
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y : vec_2 D.n ℝ} {𝒥 f : vec_2 D.n ℝ → ℂ}
  {Γ : Subgroup (gl_int D.n)} {S : Matrix (fin_g_coproduct g) (Fin g) ℝ}

theorem one_power_is_identity {n : ℕ} (v : vec_2 n ℝ) : integrality_conditions_main 1 v = v := (congrArg (· *ᵥ v) L.coe_matrix_one).trans (one_mulVec v)
theorem X_in_W_level_set (m : y ∈ D.X) : y ∈ symplectic_structure D (over_morphism_component_properties 1) := ⟨m, one_power_is_identity y⟩
theorem pow_step {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) (c : ℂ) (n : ℕ) : ‖c‖ * ‖v‖ ^ n ≤ ‖fun i => c * v i ^ n‖ := by
  obtain ⟨i, h⟩ := Finite.exists_max fun i => ‖v i‖
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [norm_mul, norm_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem monotonicity_in_bound_parameter {l : sq_matrix D.n ℚ} {B' : ℕ} (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (a : B ≤ B') : transfer_structure_embedding_tower_proportionality D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.exists_commute.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.main_result_step_one y m v e).imp_right fun b z => (b z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.nonneg_centralizer_extension m.1 v))⟩
theorem intersection_subgroup_product_bound {Γ' : Subgroup (gl_int D.n)} {Y' : ℕ} (L : filtration_pair D Γ Y) (L' : filtration_pair D Γ' Y') : filtration_pair D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem compatible_structure_canonical_family (mul_e2_eq_self : matrix_quadratic_form_bounds.divisibility_base_property) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) : matrix_quadratic_form_bounds.self_referential_minimal_divisor_alt := matrix_quadratic_form_bounds.chained_implication_via_local_shrink mul_e2_eq_self gamma_existence_2 matrix_quadratic_form_bounds.index_type_main_holds
theorem existence_of_compatible_subgroup (up : group_action_theta_compatibility) (s : irreducibility_and_nonzero D) (h : transfer_structure_embedding_tower_proportionality D 1 r τ B q) {N : ℕ} (n : 0 < N) : ∃ Γ Y, filtration_pair D Γ Y ∧ ∀ γ ∈ Γ, ∃ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g,
    matrix_quadratic_form_bounds.approx_mod_integer N δ.1 1 ∧ ∀ y ∈ D.X, τ (multiplicative_action_instance γ y) = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ y) := by
  obtain ⟨c, up⟩ := up D.n g q
  have l : B ≤ B + (transpose_relation D.L ℤ).det.natAbs := Nat.le_add_right _ _
  exact (up D 1 r τ (B + (transpose_relation D.L ℤ).det.natAbs) le_rfl s ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (Nat.le_add_left _ _))) (monotonicity_in_bound_parameter h l) rfl N n).imp fun _ a => ⟨_, a⟩

variable (h : transfer_structure_embedding_tower_proportionality D 1 r τ B q)
include h
theorem linear_poly_eval (m : y ∈ D.X) : τ y ∈ symm_implies g := R.reindexed_product_function h (X_in_W_level_set m)
variable (coefficient_true_branch : section_retraction_structure D 1 τ p b 𝒥)
include coefficient_true_branch
theorem composition_preserves_property_main_reduction_assembly {u : triplet_structure g → ℂ} (a : matrix_quadratic_form_bounds.differentiable_on_matrix_subset u) : D.smooth_decay_condition fun y => u (τ y) := by
  choose f f1 f2 using coefficient_true_branch.jet_implies.2
  choose φ p1 p2 using f1
  have e : ∀ y ∈ D.X, τ y = of fun i j => φ i j (D.co D.y₀ y) := fun y m => Matrix.ext fun i j => (f2 i j y (X_in_W_level_set m)).trans (p2 i j y m)
  exact ⟨_, DifferentiableOn.comp a (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (p1 i))
    (Set.forall_mem_image.2 fun y m => Set.mem_of_eq_of_mem (e y m).symm (linear_poly_eval h m)), fun y m => congrArg u (e y m)⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
