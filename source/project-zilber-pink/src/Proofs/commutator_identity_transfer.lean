import Proofs.bounded_real_approximation
import Proofs.representation_denominator_bound
import Proofs.diophantine_transfer_bounds
import Proofs.analytic_bound_properties
import Proofs.diophantine_approx_statement
import Proofs.annihilator_ratio_existence
import Proofs.scaled_eigenvalue_bounds
import Proofs.bounded_family_coincidence
import Proofs.polynomial_endo_projection
import Proofs.exp_growth_bounds_2
import Proofs.group_action_estimates
import Proofs.sym_transfer_bounds
set_option autoImplicit false
noncomputable section
section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def commutator_identity_prop : Prop := ∃ r₀ r₁ : ℂ, |‖r₀‖| ≤ 65536 ∧ |‖r₁‖| ≤ 65536 ∧ ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A),
  b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 → b * (a - b) - (a - b) * b = (2 * I) • (a - b) →
    cubic_annihilator a = cubic_annihilator a * (r₀ • 1 + r₁ • b) * cubic_annihilator b
open Polynomial in
theorem commutator_identity_holds : commutator_identity_prop := by
  refine ⟨-7 * I / 192, -1 / 128, by norm_num [abs_le], by norm_num [abs_le], fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have g_inverse_lipschitz := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have eventually_property_c_at_top := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at g_inverse_lipschitz
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at eventually_property_c_at_top
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 eventually_property_c_at_top
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 g_inverse_lipschitz eventually_property_c_at_top
  rw [hq] at e2 g_inverse_lipschitz
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) g_inverse_lipschitz
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 eventually_property_c_at_top
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : cubic_annihilator a * u = 0 := by rw [cubic_annihilator, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => cubic_annihilator a * z) eventually_property_c_at_top
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (cubic_annihilator a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5
end matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem x_25_property : inverse_sq_list → equivariance_and_bound_property → ring_homomorphism_properties → commutator_identity_prop → analytic_bound_property := by
  intro l1 equiv_preserves_unit_coordinate _ ⟨r₀, r₁, b₁, b₂, ops⟩ g R₀ hR hg₀
  obtain ⟨C, b₀, hC, hE⟩ := equiv_preserves_unit_coordinate g R₀ hR hg₀
  set m : ℝ := (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 1 hg₀)
    have bound_iterated := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (zero_le_one.trans hC) (approximation_growth_bounds.le_E_up_real (k := 1) b₀)
    have k_leq_R_bound := fun j => approximation_growth_bounds.abs_le_iterated_F.self_2 (j := j) (R := approximation_growth_bounds.E 1 R₀) (b₁)
    have card_le_two_pow_T := fun j => approximation_growth_bounds.abs_le_iterated_F.self_2 (j := j) (R := approximation_growth_bounds.E 1 R₀) (b₂)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hR ?_)
    rw [e₁, hm]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun y => ⟨fun w => cubic_annihilator (diophantine_approx_class (multiplicative_map_structure (sym w)) (multiplicative_map_structure (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : class_bounded_equivalence fun _ : upper_triangle_function g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.approximate_function (4 * I)).approximate_function (2 * I)
    exact fun p q => (tau_matrix_sym_differentiable.mul h1 p q).sub (h1.mul tau_matrix_sym_differentiable p q)
  change (diophantine_approx_class (cast_to_complex (sym w)) (cast_to_complex (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → shift_le_out B (cast_to_complex (sym w)) →
    _ ∧ (_ → shift_le_out _ ((diophantine_approx_class (cast_to_complex (sym w)) (cast_to_complex (sym w)) ^ 2) y))
  have hτ : sym w ∈ symm_implies g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (cast_to_complex τ) * toC (cast_to_complex τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := commutator_sq_identity (multiplicative_map_structure τ) (toC (cast_to_complex τ))
  rw [tau_matrix_commutator_relation l1 hτ, commutator_sq_smul, bracket_sub_bilinear] at hb
  have hr := commutator_sq_map_ofReal (cast_to_complex τ)
  have one_le_I_one : ∀ B, shift_le_out B (cast_to_complex τ) → with_gamma_bound (4 * m * B) (diophantine_approx_class (toC (cast_to_complex τ)) (toC (cast_to_complex τ))) := fun B h => norm_bound_commutator_sq (entrywise_bound_ofReal_iff.2 h)
  have q_bracket_bound := bracket_aa_polynomial_annihilator _ hsq
  have pm_identity := bracket_aa_polynomial_annihilator _ (tau_matrix_squared_is_neg_one τ)
  have one_le_two_pow_nat : ∀ B, shift_le_out B (multiplicative_map_structure τ) → with_gamma_bound (4 * m * B) (diophantine_approx_class (multiplicative_map_structure τ) (multiplicative_map_structure τ)) := fun B h => norm_bound_commutator_sq h
  generalize diophantine_approx_class (toC (cast_to_complex τ)) (toC (cast_to_complex τ)) = D at *
  generalize diophantine_approx_class (multiplicative_map_structure τ) (multiplicative_map_structure τ) = E at *
  generalize diophantine_approx_class (cast_to_complex τ) (cast_to_complex τ) = D₀ at *
  have matrix_right_inverse := ops _ E D q_bracket_bound (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have matrix_left_inverse := ops _ D E pm_identity (by rw [← hb]; noncomm_ring)
  have unit_shift_lemma : cubic_annihilator D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [cubic_annihilator, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB left_kernel_of_one_minus_eps => ?_⟩
  · have z : (0 : indexed_function g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [matrix_right_inverse, Module.End.mul_apply, unit_shift_lemma, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have etale_lifting_3 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have h_left_kernel := (hE τ hτ).2.1 B (by linarith) left_kernel_of_one_minus_eps
  have h_shift_le_out_2 : shift_le_out (2 * (C * B ^ 2)) (multiplicative_map_structure τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : triplet_structure g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (norm_bound_identity i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [h_left_kernel i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h_gamma_bound_9 : with_gamma_bound K E := one_le_two_pow_nat _ h_shift_le_out_2
  have h_gamma_bound_8 : with_gamma_bound K D := one_le_I_one _ (bound_mono_real left_kernel_of_one_minus_eps (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have h_one_le_pow : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((norm_bound_cubic_shift h_gamma_bound_9).mono (le_trans ?_ hK1)) μ _ (entrywise_bound_ofReal_iff.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right h_one_le_pow (by nlinarith)
  · have positive_definite_preserved_by := ((norm_bound_cubic_shift h_gamma_bound_8).mul ((norm_bound_one.smul r₀).add (h_gamma_bound_9.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h_one_le_pow) hK1)
    have h1 := positive_definite_preserved_by μ _ hF p q
    rw [← Module.End.mul_apply, ← matrix_left_inverse, unit_shift_lemma] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]
end matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
end

section
set_option linter.deprecated false
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
theorem exponential_bound_witness (A B : ℕ) : ∃ m, m = 2 * (2 * A + B) ∧ A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), rfl, ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]
theorem main_implication_a_number_theoretic_transfer : gram_matrix_determinant → axiom_dimension_formula → equiv_ratio_beta → group_action_bounds → lie_algebra_invariant_vector_bound → group_representation_exp_bound := by
  intro le_H_plus_one_times_pi lie_algebra_decomp main_implication_one_holds_number_theoretic_transfer equiv_preserves_unit_coordinate bounded_communicator_implication_group_action_estimates g c₀ R₀ hR hg₀ h_flat_case
  obtain ⟨C0, -, hE⟩ := equiv_preserves_unit_coordinate g
  obtain ⟨C, b₀, hC, hT⟩ := bounded_communicator_implication_group_action_estimates g R₀ hR hg₀
  obtain ⟨c1, e₁, h1⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power (16 * C) 4
  set n := Fintype.card (fin_g_coproduct g × fin_g_coproduct g) * Fintype.card (fin_g_coproduct g × fin_g_coproduct g) with hn
  obtain ⟨m, e₀, hm⟩ := exponential_bound_witness (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have h_sum_le_height : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, e₂, h2⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power p 1
  obtain ⟨abs_le_one_cases, e₃, h3⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power ((D + 6) ^ c₀) c₀
  refine ⟨c2 + abs_le_one_cases, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 2 hg₀)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 2 h_flat_case)
    have k_leq_R_bound := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (zero_le_one.trans hC) (approximation_growth_bounds.le_E_up_real (k := 2) b₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 2) hR ?_)
    rw [e₂, e₃, hD, hp, e₀, e₁, hn]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ map_eq_target => ?_⟩
  clear e₀ e₁ e₂ e₃
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := hG.base
  have hY := hG.two
  have hR := bound_iterated.1
  have jac_det_field : 1 ≤ Z := by linarith
  set E := Real.exp Z with h_k_exists_3
  have h_pow_le_e : Z + 1 ≤ E := Real.add_one_le_exp Z
  have fourier_parity : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 map_eq_target
  have h_r_bound_le_qy : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with left_kernel_of_one_minus_eps
  have q_bracket_bound : 18 * E ≤ q := Nat.le_ceil _
  have galois_sum_bound : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have eisenstein_lambert_series : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_log_height_nonneg_2 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 eisenstein_lambert_series
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have pm_identity : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have s_unit_equation_bound : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ fourier_parity
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_log_height_nonneg_2, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul pm_identity s_unit_equation_bound (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul card_le_two_pow_T hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_log_height_nonneg_2, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [k_leq_R_bound, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : indexed_function g ℤ, j < J → shift_le_out (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, unimodular_closure_property 𝔥 (τ false) ∧ projection_structure_step_filtration_projection 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + abs_le_one_cases) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.modular_form_norm_estimates j (q * J) (mul_pos q0 eisenstein_lambert_series)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((lie_algebra_decomp g _).2.1 𝔥 a1.1).1
    obtain ⟨v, boolean_component_weight⟩ := ((le_H_plus_one_times_pi g 𝔥 _ hN).2.2.2.1 N).1 a2
    have a_le_t_minus_invR_times_J_with_Q : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := main_implication_one_holds_number_theoretic_transfer g a bound_iterated (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, k_leq_R_bound, ← le_two_pow_T] at e1
    have e2 := ((hE _ (hG.height_bind_le.mem _ block_matrix_assembly false)).2.2.2 _ a1.1.1).2
    have g_inverse_lipschitz := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨bound_mono_real ((hT 𝔥 _ N v hN boolean_component_weight).2.2.1 _ (by linarith) g_inverse_lipschitz) ?_, τ, hτ1, hτ2, 𝔥, N, a1, boolean_component_weight, ?_⟩⟩
    · have ackermann_bound_by_A : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := a_le_t_minus_invR_times_J_with_Q.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (h_sum_le_height.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) ackermann_bound_by_A (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at a_le_t_minus_invR_times_J_with_Q
      exact (a_le_t_minus_invR_times_J_with_Q.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ jac_det_field (by omega))
  choose v boolean_component_weight using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : indexed_function g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    bounded_family_coincidence J v (E ^ p) E (one_le_pow₀ fourier_parity) (by linarith) (fun j hj => (boolean_component_weight j hj).1) (by
    refine le_trans ?_ galois_sum_bound
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨ring_int_embedding, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 eisenstein_lambert_series).ne')).1 h
  · refine bound_mono_real ((p2 ring_int_embedding hj0).2 ▸ (boolean_component_weight ring_int_embedding (p2 ring_int_embedding hj0).1).1) ?_
    rw [h_k_exists_3, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ jac_det_field (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (boolean_component_weight j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Pointwise in
theorem at_25 : inverse_sq_list → symplectic_action_axiom → bounded_linear_independence_and_denominators → ring_homomorphism_properties → conjugation_span_bound_number_theoretic_transfer_3 → injective_indexing_and_centralizer_stability → submonoid_closure_vanishing := by
  intro l1 choice_q_H_pi_bound gram _ scaled_sum_in_span group_property_b_holds g R₀ hR hg₀
  obtain ⟨c₁, b₁, hs⟩ := scaled_sum_in_span g R₀ hR hg₀
  obtain ⟨c₂, b₂, hg⟩ := gram ((fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g)) (approximation_growth_bounds.E 1 R₀) (hR.E 1) (approximation_growth_bounds.le_one_of_le_enum hR (approximation_growth_bounds.Le.le_step_three_product_cardinality (approximation_growth_bounds.Le.le_of_le_R hg₀)))
  rw [approximation_growth_bounds.E_add_cancel] at b₂
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (fin_g_coproduct g × fin_g_coproduct g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, e₁, h₃⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 2 hg₀)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) b₁)
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) b₂)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 2) hR ?_)
    rw [e₁, hm, he]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A B η v F hA hB h_intro_126 boolean_component_weight τ hτ left_kernel_of_one_minus_eps h0 hη hw
  obtain ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure, n, w, hn, h_wd_eq, hli, exists_integer_valued_element_sharing_kernel⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB boolean_component_weight fun a ha => by
    have h := h_intro_126 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → indexed_function g ℤ := fun γ => kronecker_conjugation_matrix (ρ false γ) * v * kronecker_conjugation_matrix (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, matrix_rep_one_group_action_estimates, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, kronecker_conjugation_matrix (ρ false γ) * z * kronecker_conjugation_matrix (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, matrix_rep_mul_group_action_estimates, mul_assoc]⟩
  have hW : span_of_integer_set (Set.range y) = Submodule.span ℝ (Set.range fun i => int_to_real_matrix (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := exists_integer_valued_element_sharing_kernel γ (hA' γ)
      rwa [span_of_integer_set, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (diophantine_approx_class (cast_to_complex (τ false)) (cast_to_complex (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (span_of_integer_set (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((group_property_b_holds g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (span_of_integer_set (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [bracket_sub_bilinear, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have etale_lifting_3 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have h_bound_product := coefficient_bound_from_integer_independence ((hg _ etale_lifting_3).1 n) (fun i => y (w i)) (fun i => bound_mono_real (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ _ (h_wd_eq i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at h_bound_product
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => polynomial_endo_idempotent _ (bracket_aa_polynomial_annihilator _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, shift_le_out ε (polynomial_endomorphism (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (int_to_real_matrix (y (w i))))) →
      ∀ i, polynomial_endomorphism (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (int_to_real_matrix (y (w i))) = 0 := by
    intro τ' hτ'
    refine projection_vanishing _ _ (hq τ' hτ').1 (fun i => ?_) K ε h_bound_product ?_
    · rw [← hW, polynomial_endo_eval]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have g_nonzero_tau := hz τ hτ fun i p q => by
    obtain ⟨L, complexification_tensor_lift_2, hL2, pade_approx_main⟩ := h_wd_eq i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact complexification_tensor_lift_2.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← pade_approx_main, List.prod_inv_reverse]⟩
    rw [map_inv, (equivariance_of_embedding choice_q_H_pi_bound _ (F.mem τ hτ false)).2] at h1
    have h_cc_nonzero : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ _ (h_wd_eq i)
    refine le_trans (conjugated_polynomial_endo_bound _ _ v hm hB left_kernel_of_one_minus_eps (bound_mono_real bound_iterated hBe) (bound_mono_real k_leq_R_bound hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) h_cc_nonzero).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → triplet_structure g => cast_to_complex (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have cubic_diophantine_bound_for_helper_fn := preconnected_vanishing_propagation F.conn (fun τ' i => polynomial_endomorphism (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (int_to_real_matrix (y (w i))))
    (fun i => (continuous_polynomial_endo (int_to_real_matrix (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ g_nonzero_tau
  intro τ' hτ'
  have h2 : polynomial_endomorphism (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (int_to_real_matrix v) = 0 := by
    have h3 : int_to_real_matrix v ∈ span_of_integer_set (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (cubic_diophantine_bound_for_helper_fn τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]
end matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem exp_growth_bound_lie_algebra_norm_bounds (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ,
    c = ⌈(K * (1 + L) + 1) * (2 ^ (c₁ + 1 + 1) * (c₁ + 1 + 1).factorial) + 2 * M + 1⌉₊ + 1 ∧ ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have h_w_nonneg : 0 ≤ W := by positivity
  obtain ⟨c, e₁, hc⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power (W + 2 * M + 1) 1
  refine ⟨c, e₁, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ one_point_weighted_sum_probabilistic_independence_bounds (Nat.succ_ne_zero _)
  have reduction_coordinate_height_dichotomy : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (reduction_coordinate_height_dichotomy.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]
theorem main_implication_c_lie_algebra_norm_bounds : good_uniformization_hypotheses.s_unit_equation_bound → analytic_coordinate_subalgebra → axiom_dimension_formula → equivariance_and_bound_property → arc_relation_property → bounded_communicator_existence → transfer_carlson_bound → analytic_bound_property → group_representation_exp_bound → submonoid_closure_vanishing → lie_algebra_approximation := by
  intro delta_eq_difference choice_cp_log_q_bound lie_algebra_decomp equiv_preserves_unit_coordinate ch sum_bounded_by_next_growth prop paired_weight_bracket_h_e_op_o main_hypothesis_set_3_holds main_hypothesis_set_four_conjunction g c₀ R₀ hR hg₀ h_flat_case
  obtain ⟨C, b₀, hC, hE⟩ := equiv_preserves_unit_coordinate g R₀ hR hg₀
  obtain ⟨C₃, -, hT⟩ := sum_bounded_by_next_growth g
  obtain ⟨cF, b₃, hF⟩ := paired_weight_bracket_h_e_op_o g R₀ hR hg₀
  obtain ⟨c₁, b₁, h₁⟩ := main_hypothesis_set_3_holds g c₀ R₀ hR hg₀ h_flat_case
  obtain ⟨c₂, b₂, h₂⟩ := main_hypothesis_set_four_conjunction g R₀ hR hg₀
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := exp_growth_bound_lie_algebra_norm_bounds ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 3) b₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 3) b₂)
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 3) b₃)
    have card_le_two_pow_T := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (zero_le_one.trans hC) (approximation_growth_bounds.le_E_up_real (k := 3) b₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 3) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨map_eq_target, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, boolean_component_weight, cubic_diophantine_bound_for_helper_fn⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb map_eq_target
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, obtain_result, 𝔥, N, h_intro_96, hpr, hN⟩ := cubic_diophantine_bound_for_helper_fn t₁ ht₁
  have F := D.height_bind_le
  obtain ⟨h_theta_param, hc0, -, h_tau0_nonneg, h0⟩ := D.base
  rw [← hc0] at h0
  have h_regulator_bound := F.mem τ₀ h_tau0_nonneg false
  have hS := F.mem τ hτ false
  have top_divides_y0 : ∀ (t : triplet_structure g) (𝔩 : Lie g), unimodular_closure_property 𝔩 t → compatible_tau_lie 𝔩 t := fun t 𝔩 h => ((lie_algebra_decomp g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h_intro_96, ⟨hpr.1, fun X => ⟨primrec_fst_of_tuple v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have h_commutator_mem : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have two_pow_k_bound : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (two_pow_n_le_exp_n_algebraic_number_theory_minkowski k').trans (Real.exp_le_exp.2 h_commutator_mem)
  have h_bound_ratio_2 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have h_z_nonneg : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have extension_defect : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have etale_lifting_3 : 2 ≤ B := extension_defect.trans (le_exp_lie_algebra_norm_bounds U)
  have teichmuller_lift_one_teichmuller_lift_aggregation : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have bound_iterated : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact le_exp_lie_algebra_norm_bounds C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have k_leq_R_bound : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact le_exp_lie_algebra_norm_bounds 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have card_le_two_pow_T : shift_le_out B v := bound_mono_real boolean_component_weight (Real.exp_le_exp.2 (by nlinarith))
  have left_kernel_of_one_minus_eps : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ symm_implies g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → shift_le_out B (cast_to_complex t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine bound_mono_real ((((hE _ h_regulator_bound).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ k_leq_R_bound)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 two_pow_k_bound (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, field_element_property_2⟩ := hF (int_to_real_matrix v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen etale_lifting_3 (fun γ hγ => by
      have h := (((hE _ h_regulator_bound).2.2.2 _ (F.mem _ (F.lift_matrix_invariance γ τ₀ h_tau0_nonneg) false)).2 _ teichmuller_lift_one_teichmuller_lift_aggregation (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨bound_mono_real h.1 bound_iterated, bound_mono_real h.2 bound_iterated⟩) card_le_two_pow_T τ hτ
    (left_kernel_of_one_minus_eps 0 (Nat.zero_le _) _ hS (by
      rw [obtain_result]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ h_theta_param (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (top_divides_y0 _ _ h_intro_96) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a h_theta_param).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : multiplicative_action_instance (ρ false γ).1 (τ false) ∈ symm_implies g := F.mem _ (F.lift_matrix_invariance γ τ hτ) false
      have hw : sym (extend_action (ρ false γ) (a.β t₁)) = multiplicative_action_instance (ρ false γ).1 (τ false) := by
        rw [extend_action, ← obtain_result, (delta_eq_difference g).1 _ hS']
      have hw' : extend_action (ρ false γ) (a.β t₁) ∈ transcendence_flatness_framework g := by
        change sym _ ∈ symm_implies g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P h_theta_param (hΦ p q) hst
        (fun w hw he => ((field_element_property_2 w hw).2 B B etale_lifting_3 (left_kernel_of_one_minus_eps k' le_rfl _ hw he)).1 (entrywise_bound_int_cast_iff.2 card_le_two_pow_T) p q)
        (fun z hz => by
          obtain ⟨integer_matrix_one, t, ht, total_scale, 𝔩, N', power_p_minus_one_in_closure, four_vector_interleave, -⟩ := cubic_diophantine_bound_for_helper_fn z hz
          have h1 := (hT 𝔩 _ N' v (top_divides_y0 _ _ power_p_minus_one_in_closure) four_vector_interleave).1
          have h2 := F.mem t ht false
          rw [total_scale] at h1 h2
          exact ⟨integer_matrix_one, by rw [(field_element_property_2 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((field_element_property_2 _ hw').2 B _ etale_lifting_3 (left_kernel_of_one_minus_eps k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h_intro_96.1.2.1,
    ((choice_cp_log_q_bound g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (top_divides_y0 _ _ h_intro_96) hpr).2.2.2.1 _ (key τ' hτ'))⟩
end matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem group_cobound_existence (scaled_sum_in_span : conjugation_span_bound_number_theoretic_transfer_3) (gp : group_representation_denominator_bound) (g c₁ c₂ R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) (b₁ : c₁ ≤ approximation_growth_bounds.E 4 R₀)
    (b₂ : c₂ ≤ approximation_growth_bounds.E 4 R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧ ∀ (G : Type) [Group G] (σ σ' : G →* multiplicative_submultiplicative g) (A : Set G)
    (y : indexed_function g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, approx_mod_integer 4 (σ γ).1 1) → (∀ γ, approx_mod_integer 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → shift_le_out (Real.exp Y ^ c₁) y → approx_condition_A σ A (Real.exp Y ^ c₁) → approx_condition_A σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ sc_reaches_class → ∀ v v' : indexed_function g ℤ, ((∀ γ, p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹ * v - v' * (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹))) →
        l ∣ m) → fraction_ring_embedding K c fun γ => p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹ * v - v' * (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹)) := by
  obtain ⟨c₃, b₃, scaled_sum_in_span⟩ := scaled_sum_in_span g R₀ hR hg₀
  obtain ⟨c₄, b₄, gp⟩ := gp g R₀ hR hg₀
  obtain ⟨c, e₁, hc⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 4) b₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 4) b₂)
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 4) b₃)
    have card_le_two_pow_T := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 4) b₄)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible exact card_le_two_pow_T _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 double_poly_map => ?_⟩
  obtain ⟨b, -⟩ := scaled_sum_in_span G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (twisted_product_property σ σ' f f' y) (hB.trans (power_ge_self hB _))
    fun k γ hw => bound_mono_real (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * sc_reaches_class, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul double_poly_map shift_two (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (degree_triple l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (monotone_in_c_predicate (fun _ k => k) (by omega))
theorem core_element_bound_group_action_estimates_3 (en : rational_core_bound) (combined_gauge_map : lie_algebra_approximation) (g c₀ R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) (h_flat_case : c₀ ≤ R₀) :
    ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧ ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ),
    hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, unimodular_closure_property 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → choice_admissibility (s false) (Y ^ c) := by
  obtain ⟨c₁, b₁, en⟩ := en g R₀ hR hg₀
  obtain ⟨c₂, b₂, combined_gauge_map⟩ := combined_gauge_map g c₀ R₀ hR hg₀ h_flat_case
  refine ⟨(c₂ + 2) * c₁, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 4) b₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 4) b₂)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 4) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, witness_lie, N, h1, h2, h3, h4⟩ := combined_gauge_map G ρ 𝒯 A a τ₀ Y D hb
  refine monotone_in_Y_bound ?_ (en G ρ 𝒯 𝔥 witness_lie N D.height_bind_le s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have reduction_coordinate_height_dichotomy : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem polynomial_dominated_by_power_group_action_estimates_3 (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, c = ⌈C⌉₊ + 4 ∧ ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, e₁, hc⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power C 4
  refine ⟨c, e₁, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem main_implication_d_group_action_estimates : symplectic_action_axiom → axiom_dimension_formula → equivariance_and_bound_property → ring_homomorphism_properties → conjugation_span_bound_number_theoretic_transfer_3 → bounded_communicator_existence → group_representation_denominator_bound → unipotent_element_core_or_denominator → rational_core_bound → lie_algebra_approximation → inductive_step_and_transfer_properties → unipotent_element_divisibility := fun choice_q_H_pi_bound lie_algebra_decomp equiv_preserves_unit_coordinate _ scaled_sum_in_span sum_bounded_by_next_growth gp r2 en combined_gauge_map existence_of_transition_matrix g c₀ R₀ hR hg₀ h_flat_case => by
  obtain ⟨C, b₀, hC, equiv_preserves_unit_coordinate⟩ := equiv_preserves_unit_coordinate g R₀ hR hg₀
  obtain ⟨_, -, sum_bounded_by_next_growth⟩ := sum_bounded_by_next_growth g
  obtain ⟨c₁, e₁, sz⟩ := polynomial_dominated_by_power_group_action_estimates_3 C hC
  obtain ⟨c₂, b₂, r2⟩ := r2 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := group_cobound_existence scaled_sum_in_span gp g c₁ c₂ R₀ hR hg₀ (by
    have index_three := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (zero_le_one.trans hC) (approximation_growth_bounds.le_E_up_real (k := 1) b₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)) b₂
  obtain ⟨c₄, b₄, property_R_monotone⟩ := core_element_bound_group_action_estimates_3 en combined_gauge_map g c₀ R₀ hR hg₀ h_flat_case
  refine ⟨2 * (c₃ + c₄), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 5) b₃)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 5) b₄)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 5) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 h_bound_92 => ?_⟩
  have D' := (existence_of_transition_matrix g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (existence_of_transition_matrix g).2 α _ ha.1.1
  obtain ⟨witness_lie, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (sum_bounded_by_next_growth 𝔥 _ N v ((lie_algebra_decomp g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α witness_lie hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_lower_bound_group_action_estimates D'.two
  obtain ⟨integer_matrix_one, -, power_p_minus_one_in_closure, four_vector_interleave⟩ := sz _ hE
  have m0 := D.height_bind_le.mem _ D.base.2.2.2.1 false
  have m1 := (equivariance_of_embedding choice_q_H_pi_bound α m0).1
  have hb' := bound_mono_real hb le
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ γ : multiplicative_submultiplicative g, Eqv (Real.exp (Y + 1)) (multiplicative_action_instance α.1 (τ₀ false)) (multiplicative_action_instance γ.1 (multiplicative_action_instance α.1 (τ₀ false))) → _ := fun γ h =>
    (((equiv_preserves_unit_coordinate _ m1).2.2.2 _ (equivariance_of_embedding choice_q_H_pi_bound γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : approx_condition_A (conjugated_representation α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework _ (D'.eq x hx false)).1 power_p_minus_one_in_closure, bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework _ (D'.eq x hx false)).2 power_p_minus_one_in_closure⟩
  have e : ∀ γ, (conjugated_representation α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, inv_mul_cancel_left_2]; rfl
  have majorant_bound_xkt : shift_le_out (Real.exp (Y + 1) ^ c₁) (commutator_kronecker ((conjugated_representation α (ρ false) T).1 - 1)) := by
    refine bound_mono_real (entrywise_bound_triangle_ineq (entrywise_bound_sub_group_action_estimates (extract_witness_from_existential_bounded_field_degree_framework _ ?_).1 norm_bound_identity)) four_vector_interleave
    have k := (((equiv_preserves_unit_coordinate _ m0).2.2.2 _ (equivariance_of_embedding choice_q_H_pi_bound _ m0).1).2 _ (by linarith [exp_lower_bound_group_action_estimates hY]) hT).2.1 _ le
    have := (((equiv_preserves_unit_coordinate _ m0).2.2.2 _ (equivariance_of_embedding choice_q_H_pi_bound _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ m0, conjugation_formula_group_action_estimates, inv_mul_cancel_right, action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ m0]
  refine (r2 G _ _ A _ T witness_lie N _ D'.height_bind_le D.gen (hE.trans integer_matrix_one) sh majorant_bound_xkt (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((lie_algebra_decomp g _).2.1 witness_lie ha'.1).1 hp' (hN.trans (le.trans integer_matrix_one))).imp
    (fun h => g1 _ (monotone_in_Y_bound (up hY (by omega)) (property_R_monotone G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ witness_lie ha' h)))
    fun ⟨m, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ => ?_
  · simpa [conjugation_formula_group_action_estimates] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * mul_inv_cancel_left_2 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : multiplicative_submultiplicative g, coord_is_special ℤ γ = γ.1 := fun γ => by ext; simp [coord_is_special]
    have := action_preserves_isotropic α _ h_bound_92
    rwa [conjugate_by_gamma_group_action_analytic_solution, z, z] at this
  · obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := fin G _ _ A _ _ K m D.gen (D'.height_bind_le.four false) (D'.height_bind_le.four false) D'.two
      (hE.trans integer_matrix_one) majorant_bound_xkt sh sh matrix_right_inverse matrix_left_inverse
    refine ⟨sc_reaches_class, n1, shift_two.trans (Real.exp_le_exp.2 ?_), fun l hl hd => monotone_in_c_predicate (fun γ h => ?_) (by omega)
      (degree_triple l hl hd _ _ fun h => unit_shift_lemma l fun γ => by simpa only [conjugate_minus_one_identity] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [conjugate_minus_one_identity, e, ← conjugation_commutes_with_embedding]
      convert det_divisible_left_mul (det_divisible_right_mul (kronecker_conjugation_matrix α) h) (kronecker_conjugation_matrix α⁻¹) using 1
      generalize commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) kronecker_conjugation_matrix α * x * matrix_rep_inv_left α * v * kronecker_conjugation_matrix α⁻¹ - kronecker_conjugation_matrix α * v * matrix_rep_inv_left α * x * kronecker_conjugation_matrix α⁻¹
theorem main_implication_e_group_action_estimates : symplectic_action_axiom → axiom_dimension_formula → equivariance_and_bound_property → ring_homomorphism_properties → conjugation_span_bound_number_theoretic_transfer_3 → bounded_communicator_existence → group_representation_denominator_bound → injective_indexing_and_centralizer_stability → two_representation_core_or_denominator → rational_core_bound → lie_algebra_approximation → inductive_step_and_transfer_properties → equivalence_class_divisibility := fun choice_q_H_pi_bound lie_algebra_decomp equiv_preserves_unit_coordinate _ scaled_sum_in_span sum_bounded_by_next_growth gp A_factorial_bound r1 en combined_gauge_map existence_of_transition_matrix g c₀ R₀ hR hg₀ h_flat_case => by
  obtain ⟨C, b₀, hC, equiv_preserves_unit_coordinate⟩ := equiv_preserves_unit_coordinate g R₀ hR hg₀
  obtain ⟨_, -, sum_bounded_by_next_growth⟩ := sum_bounded_by_next_growth g
  obtain ⟨c₁, e₁, sz⟩ := polynomial_dominated_by_power_group_action_estimates_3 C hC
  obtain ⟨c₂, b₂, r1⟩ := r1 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := group_cobound_existence scaled_sum_in_span gp g c₁ c₂ R₀ hR hg₀ (by
    have index_three := fun j => approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (j := j) (zero_le_one.trans hC) (approximation_growth_bounds.le_E_up_real (k := 1) b₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)) b₂
  obtain ⟨c₄, b₄, property_R_monotone⟩ := core_element_bound_group_action_estimates_3 en combined_gauge_map g c₀ R₀ hR hg₀ h_flat_case
  refine ⟨2 * (c₃ + c₄), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 5) b₃)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 5) b₄)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 5) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN graded_alg_hom_iterated cl q0 q_bracket_bound ne => ?_⟩
  let β : Bool → multiplicative_submultiplicative g := fun j => cond j (α * κ⁻¹) α
  have D' := (existence_of_transition_matrix g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (existence_of_transition_matrix g).2 α _ ha.1.1
  obtain ⟨witness_lie, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (sum_bounded_by_next_growth 𝔥 _ N v ((lie_algebra_decomp g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α witness_lie hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_lower_bound_group_action_estimates D'.two
  have h_k_exists_3 : 1 ≤ Real.exp Y := by linarith [exp_lower_bound_group_action_estimates hY]
  obtain ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure, -⟩ := sz _ hE
  have m0 := D.height_bind_le.mem _ D.base.2.2.2.1
  have m1 := D'.height_bind_le.mem _ D'.base.2.2.2.1
  have mb' := (equivariance_of_embedding choice_q_H_pi_bound α graded_alg_hom_iterated).1
  have mk := (equivariance_of_embedding choice_q_H_pi_bound κ graded_alg_hom_iterated).1
  have prime_bound : multiplicative_action_instance (α * κ⁻¹).1 (multiplicative_action_instance κ.1 b) = multiplicative_action_instance α.1 b := by rw [← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ graded_alg_hom_iterated, inv_mul_cancel_right]
  have hb' := bound_mono_real hb le
  have bound_iterated := (((equiv_preserves_unit_coordinate _ (m1 false)).2.2.2 _ mb').2 _ h_k_exists_3 ((((equiv_preserves_unit_coordinate _ (m0 false)).2.2.2 _ graded_alg_hom_iterated).2 _ h_k_exists_3 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have pm_identity := (((equiv_preserves_unit_coordinate _ (m0 true)).2.2.2 _ mk).2 _ h_k_exists_3 q_bracket_bound).2.2.2.1 (α * κ⁻¹)
  rw [prime_bound] at pm_identity
  have k_leq_R_bound := bound_mono_real ((((equiv_preserves_unit_coordinate _ mb').2.2.2 _ (m1 true)).2 _ h_k_exists_3
    (((equiv_preserves_unit_coordinate _ (m1 true)).2.2.2 _ mb').2 _ h_k_exists_3 pm_identity).1).2.2.2.2.1 _ bound_iterated)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ j, ∀ x ∈ A, ∀ B, shift_le_out B (cast_to_complex (map_submodule_by_linear β τ₀ j)) → _ := fun j x hx B h =>
    (((equiv_preserves_unit_coordinate _ (m1 j)).2.2.2 _ (equivariance_of_embedding choice_q_H_pi_bound _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, approx_condition_A (conjugated_representation (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework false x hx _ hb').1 power_p_minus_one_in_closure, bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework false x hx _ hb').2 power_p_minus_one_in_closure⟩
    · exact ⟨bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework true x hx _ k_leq_R_bound).1 total_scale, bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework true x hx _ k_leq_R_bound).2 total_scale⟩
  have h_in_closure_2 : (fun _ => multiplicative_action_instance α.1 b) ∈ closure (map_submodule_by_linear β '' 𝒯) := by
    have co : ContinuousOn (map_submodule_by_linear β) {τ | ∀ j, τ j ∈ symm_implies g} := continuousOn_pi.2 fun j => by
      simp only [map_submodule_by_linear, (choice_q_H_pi_bound g).1]
      exact ((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (multiplicative_action_instance κ.1 b) b) (by rintro (_ | _); exacts [graded_alg_hom_iterated, mk])).mono
      D.height_bind_le.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact prime_bound.symm
  have hs' : map_submodule_by_linear β s ∈ map_submodule_by_linear β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ witness_lie N _ ((A_factorial_bound g).2 G _ _ D'.height_bind_le).1 D.gen (hE.trans integer_matrix_one) sh ⟨h_in_closure_2, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.height_bind_le.mem _ hs'⟩ ((lie_algebra_decomp g _).2.1 witness_lie ha'.1).1 hp' (hN.trans (le.trans integer_matrix_one)) fun h => ne ?_).imp
    (fun h => g1 _ (monotone_in_Y_bound (up hY (by omega)) (property_R_monotone G _ _ A _ _ _ D' hb' _ hs' witness_lie ha' h)))
    fun ⟨m, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ => ?_
  · have : multiplicative_action_instance (κ * α⁻¹).1 (multiplicative_action_instance (α * κ⁻¹).1 (s true)) = multiplicative_action_instance (κ * α⁻¹).1 (multiplicative_action_instance α.1 (s false)) := congrArg _ h
    rwa [← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ (D.height_bind_le.mem s hs _), ← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ (D.height_bind_le.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, gl_rep_one choice_q_H_pi_bound] at this
  · obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := fin G _ _ A 1 _ K m D.gen (D'.height_bind_le.four true) (D'.height_bind_le.four false) D'.two
      (hE.trans integer_matrix_one) (bound_mono_real norm_bound_identity (by linarith)) (sh true) (sh false) matrix_right_inverse matrix_left_inverse
    refine ⟨sc_reaches_class, n1, shift_two.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => monotone_in_c_predicate (fun γ h => ?_) (by omega)
      (degree_triple l hl hd _ (kronecker_conjugation_matrix (α * κ⁻¹) * v' * kronecker_conjugation_matrix (α * κ⁻¹)⁻¹) fun h => unit_shift_lemma l _ fun γ => by
        simpa only [mul_one, ← matrix_rep_mul_group_action_estimates] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : kronecker_conjugation_matrix (conjugated_representation (β true) (ρ true) γ) * 1 * kronecker_conjugation_matrix (conjugated_representation (β false) (ρ false) γ)⁻¹ =
          kronecker_conjugation_matrix (α * κ⁻¹) * kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹) * kronecker_conjugation_matrix α⁻¹ := by
        simp only [mul_one, ← matrix_rep_mul_group_action_estimates, conjugation_formula_group_action_estimates, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert det_divisible_left_mul (det_divisible_right_mul (kronecker_conjugation_matrix (α * κ⁻¹)) h) (kronecker_conjugation_matrix α⁻¹) using 1
      generalize kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) kronecker_conjugation_matrix δ * x * matrix_rep_inv_left α * v * kronecker_conjugation_matrix α⁻¹ - kronecker_conjugation_matrix δ * v' * matrix_rep_inv_left δ * x * kronecker_conjugation_matrix α⁻¹
end matrix_quadratic_form_bounds.number_theoretic_transfer.G
end

section
set_option linter.deprecated false
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}
theorem finiteness_transfer_to_fintype : good_uniformization_hypotheses.s_unit_equation_bound → pairing_axiom → connected_set_equivalence_property → equivalence_class_divisibility → unipotent_element_divisibility → main_statement_univ := by
  intro delta_eq_difference _ main_theorem_conjunction_fifteen_hypotheses trivial_intertwining_iff_identity main_valuation_existence g c₀ d _ R₀ hR hg₀ h_flat_case _
  obtain ⟨c1, b₁, h1⟩ := main_theorem_conjunction_fifteen_hypotheses g c₀ R₀ hR hg₀ h_flat_case
  obtain ⟨c2, b₂, h2⟩ := trivial_intertwining_iff_identity g c₀ R₀ hR hg₀ h_flat_case
  obtain ⟨abs_le_one_cases, b₃, h3⟩ := main_valuation_existence g c₀ R₀ hR hg₀ h_flat_case
  refine ⟨(c1 + 2) * (c2 + abs_le_one_cases) + 2, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 6) b₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 6) b₂)
    have k_leq_R_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 6) b₃)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 6) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible exact k_leq_R_bound _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun e _ X h S Γ ρ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r => ?_⟩
  obtain ⟨r, y, n, β, affine_transform, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r
  refine ⟨r, y, n, β, affine_transform, T, hP, fun s hs 𝔥 N v K κ bound_iterated k_leq_R_bound card_le_two_pow_T => ?_⟩
  by_cases P_holds_for_algebra_map : choice_admissibility (sym (extract_bool_block false s.2.1)) (X ^ ((c1 + 2) * (c2 + abs_le_one_cases) + 2))
  · exact Or.inl P_holds_for_algebra_map
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have implies_sum_bounds : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + abs_le_one_cases, ¬ choice_admissibility (sym (extract_bool_block false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => P_holds_for_algebra_map (predicate_monotone_upper_number_theoretic_transfer h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ implies_sum_bounds (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ implies_sum_bounds (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + abs_le_one_cases, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ implies_sum_bounds) hc))
  have hN := card_le_two_pow_T.trans (Real.exp_le_exp.2 hXY)
  have house_one_le_one_house_function_and_theta_polynomials : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((prime_avoidance_product_bound (B := (X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases))) _ _ (fun i => ?_) fun i => ?_).imp
    fun sc_reaches_class h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, structure_good_function (fun u => extract_bool_block false (β i u).1) b ∧ structure_good_function (fun u => extract_bool_block true (β i u).1) (extend_action (κ i) b)
    swap
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ h => absurd h hb⟩
    by_cases kernel_nonzero : extract_bool_block true s.2.1 = extend_action (κ i) (extract_bool_block false s.2.1)
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ _ h => absurd kernel_nonzero h⟩
    obtain ⟨b, l1, choice_q_H_pi_bound⟩ := hb
    have hk := sym_commutes_with_transform delta_eq_difference (κ i) l1.1
    obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := (h2 Γ ρ (projected_sym_set S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ bound_iterated k_leq_R_bound hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (extract_bool_block j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (sym_function_continuity.tendsto _).comp l1.2
          · rw [← hk]
            exact (sym_function_continuity.tendsto _).comp choice_q_H_pi_bound.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.commutator_x i).2 (t * I) (by simpa [bounded_coefficient_condition_bounded_growth_radical] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ choice_q_H_pi_bound)
      fun h => kernel_nonzero (((delta_eq_difference g).2.1 _).1.symm.trans (congrArg restrict_upper h))).resolve_left (hno _ (by omega))
    exact ⟨sc_reaches_class, n1, shift_two.trans (hB _ (by omega)), fun l hl hd _ _ v' => monotone_increasing_bound_number_theoretic_transfer (degree_triple l hl hd v') (by nlinarith)⟩
  · by_cases kernel_nonzero : ρ false (T i) = 1
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ h => absurd kernel_nonzero h⟩
    obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := (h3 Γ ρ (projected_sym_set S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ bound_iterated k_leq_R_bound hN (hE i false).1
      kernel_nonzero (hP.teichm_ller_lift i false).1 (hP.teichm_ller_lift i false).2).resolve_left (hno _ (by omega))
    exact ⟨sc_reaches_class, n1, shift_two.trans (hB _ (by omega)), fun l hl hd _ => monotone_increasing_bound_number_theoretic_transfer (degree_triple l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases))) := by gcongr <;> linarith
      _ = _ := by ring
end matrix_quadratic_form_bounds.number_theoretic_transfer
end
