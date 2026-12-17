import Proofs.integral_valuation_subring_3
import Proofs.congruence_subgroup_det
import Proofs.algebraic_elimination_height
import Proofs.matrix_det_nullspace
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.mu_prime_at_base
open Matrix Complex Asymptotics almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.schwarz_vanishing_approximation almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open frobenius_lift_framework (rule_entry map_int_to_rat matrix_reduction_relation)
open W (integrality_conditions_main nonvanishing_up_to_scalar structure_ambient_group_axioms embedding_data_automorphic_transfer_framework refined_local_solution_data)
open E (vector_field_and_frame_conditions)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {B B' : ℝ} {p E N : ℕ}
theorem monotonicity_in_bound {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : structure_ambient_group_axioms X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : structure_ambient_group_axioms X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩
theorem monotone_in_bound_schwarz_lemma_monotonicity_3 {z : κ → ℂ} (h : nonvanishing_up_to_scalar B z) (l : B ≤ B') : nonvanishing_up_to_scalar B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.matrix_determinant_and_nullspace.mono (a.2 i) l⟩)
theorem implies_nonvanishing_schwarz_lemma_monotonicity {r M w Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (h : embedding_data_automorphic_transfer_framework D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.uniform_bound_product_norm x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem monotone_in_bound_schwarz_lemma_monotonicity_4 {z : vec_2 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : refined_local_solution_data D z Ξ B s 𝔇) (l : B ≤ B') : refined_local_solution_data D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.matrix_determinant_and_nullspace.mono a.2.1 l,
    fun i => monotonicity_in_bound (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.matrix_determinant_and_nullspace.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem nat_plus_one_le_pow_of_two_le {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem matrix_product_composition_filtered_ring_approximation {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : vec_2 c ℝ) :
    integrality_conditions_main (α * β) y = integrality_conditions_main α (integrality_conditions_main β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem mapped_eval_equals_eigenvalue (γ : gl_int D.n) (y : vec_2 D.n ℝ) : integrality_conditions_main (map_int_to_rat γ.1) y = multiplicative_action_instance γ y := of_scalar_gamma γ y
theorem mul_integral_extension_automorphism_2 {n : ℕ} (γ δ : gl_int n) : map_int_to_rat (γ * δ).1 = map_int_to_rat γ.1 * map_int_to_rat δ.1 := map_mul (matrix_int_cast n) _ _
theorem inverse_property {n : ℕ} (γ : gl_int n) : map_int_to_rat γ⁻¹.1 * map_int_to_rat γ.1 = 1 := mul_eq_one_comm.1 (gamma_map_mul_inverse γ)
theorem weighted_sum_implies_E_positive {C : D.galois_descent_data_approximation_admissibility} {v : rule_entry p} {x y} (h : matrix_reduction_relation C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem bounded_growth_implies_nonvanishing {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y η} (m : y ∈ D.X) (h : C.bounded_growth_embeddings k y η) : nonvanishing_up_to_scalar η (C.θ 3 y) :=
  ⟨(card_le_two_pow_T C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem vector_bound_propagation {r : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : refined_local_solution_data D z Ξ B s 𝔇) : (∀ i, structure_ambient_group_axioms D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, nonvanishing_up_to_scalar η (z y) → nonvanishing_up_to_scalar (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, structure_ambient_group_axioms D.X (B + 2 * r) 1 (s · i) z := fun i => W.scaled_power_adjoin_integral.bounded_root_growth_condition _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.scaled_power_adjoin_integral.constant_integral_coeff (isIntegral_intCast _)) (W.scaled_power_adjoin_integral.approx_mul_X j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using le_implies_bound_relation (le_pointwise_from_family (k i) m) q⟩⟩
  have := (le_pointwise_from_family (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (good_dim D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.mu_prime_at_base
