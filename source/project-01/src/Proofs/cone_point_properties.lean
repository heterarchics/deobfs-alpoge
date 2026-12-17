import Proofs.smooth_jet_coupling
import Proofs.local_ring_stalk_subring
import Proofs.homogeneous_vanishing
import Proofs.nonvanishing_factorization
import Proofs.homogeneous_euler_cone

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties
open scoped Matrix

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : cone_data_transcendence_cone_existence k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem cone_point_properties (orbit_separation : homogeneous_fiber_properties) (hS : torsion_valuation_setup Y₀ Y g d n b₀) (D : IdealSheafDataStructure Y₀ Y g d b₀)
    (C₀ : Cone (Y.M + 1) n) (G : Fin C₀.count → MvPolynomial (Fin (Y.M + 1)) k)
    (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (scaled_denominator_result : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0)
    (hC₀ : cone_membership_condition_main_multivariable_approximation (k := k) Y.x C₀.matrix_factorization_consequence) (y : complex_vector_main_multivariable_approximation (Y.M + 1)) (hy : y ∈ C₀.matrix_factorization_consequence) :
    (∀ c, C₀.busemann_retraction_structure y (eval_polynomial_family (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))).rank = n + 1 ∧
    (∀ c, eval_polynomial_family (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c = 0 →
      eval_polynomial_family (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = 0) ∧
    (∃ c, eval_polynomial_family (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = y ∧
      eval_polynomial_family (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
        fun a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.u a))) ∧
    ((∀ V, C₀.busemann_retraction_structure y V → ∃ c, eval_polynomial_family (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = V) ↔
      ∃ l, MvPolynomial.eval y (map (algebraMap k ℂ) (D.B l)) ≠ 0) := by
  have : CharZero k := ⟨fun a c h => by
    have := congrArg (algebraMap k ℂ) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩
  obtain ⟨hy0, hcone⟩ := (hC₀ y).mp hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨A, Q, W, L, Q', hL, hQ, hσ, hθ, hu, h_w_nonneg, hind⟩ := matrix_factorization_with_linear_independence hS D hcone hb
  have htan : ∀ c, C₀.busemann_retraction_structure y (eval_polynomial_family (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c) :=
    cone_smooth_point_transfer C₀ G hG scaled_denominator_result hcone D.is_homogeneous D.witt_vector_eval_eq
  have h_derivation_eq : ∀ c, eval_polynomial_family (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c =
      y b ^ D.e • (c ᵥ* A ᵥ* W) := by
    intro c
    funext l
    simp only [eval_polynomial_family, eval_eq_aeval_over_complex, hσ, Matrix.vecMul_vecMul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have theta_eventually_lt : (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))) =
      y b ^ (D.e + D.kf) • (A * Q) := by
    ext i a
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, eval_eq_aeval_over_complex, hθ]
  have h_matrix_derivation : ∀ c, eval_polynomial_family (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
      c ᵥ* (y b ^ (D.e + D.kf) • (A * Q)) := by
    intro c
    rw [← theta_eventually_lt]
    funext a
    simp [eval_polynomial_family, Matrix.vecMul, dotProduct]
  have height_bound_bilinear : ∀ i : Fin (n + 1),
      ∃ c, eval_polynomial_family (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = W i := by
    intro i
    obtain ⟨c, hc⟩ := surjectivity_via_left_inverse hL ((y b ^ D.e)⁻¹ • Pi.single i 1)
    refine ⟨c, ?_⟩
    rw [h_derivation_eq, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
    funext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨htan, ?_, ?_, ?_, ?_⟩
  · rw [theta_eventually_lt]
    exact scaled_matrix_product_full_rank A Q hL hQ (pow_ne_zero _ hb)
  · intro c hc
    rw [h_matrix_derivation] at hc
    have h0 := left_inverse_cancellation_witt_vector_dual_submodule hQ (pow_ne_zero _ hb) hc
    rw [h_derivation_eq, h0, Matrix.zero_vecMul, smul_zero]
  · obtain ⟨c, hc⟩ := surjectivity_via_left_inverse hL ((y b ^ (D.e - 1))⁻¹ • Pi.single 0 1)
    have hs : y b ^ (D.e - 1) ≠ 0 := pow_ne_zero _ hb
    refine ⟨c, ?_, ?_⟩
    · rw [h_derivation_eq, hc]
      funext l
      have he : y b ^ D.e = y b ^ (D.e - 1) * y b := by
        rw [← pow_succ, Nat.sub_add_cancel D.e_at_least_one]
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        h_w_nonneg, he]
      field_simp
    · rw [h_matrix_derivation, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hc]
      funext a
      have he : y b ^ (D.e + D.kf) = y b ^ (D.e - 1) * y b ^ (D.kf + 1) := by
        rw [← pow_add]
        congr 1
        have := D.e_at_least_one
        omega
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        eval_eq_aeval_over_complex, hu, he]
      field_simp
  · obtain ⟨-, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := orbit_separation _ _ C₀
    obtain ⟨-, ⟨V₀, v_bound⟩, h_deformation, -⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat y hy
    have h_tendsto_4 : ∀ i, C₀.busemann_retraction_structure y (W i) := by
      intro i
      obtain ⟨c, hc⟩ := height_bound_bilinear i
      rw [← hc]
      exact htan c
    have key := spanning_set_linear_independence_equiv (T := C₀.busemann_retraction_structure y)
      ⟨_, v_bound.2.1, v_bound.2.2⟩ (fun B h_busemann_retraction_3 hBi V hV => h_deformation B ⟨hy, h_busemann_retraction_3, hBi⟩ V hV) h_tendsto_4
    simp only [eval_eq_aeval_over_complex]
    rw [← hind]
    refine Iff.trans ?_ key
    refine forall_congr' fun V => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨y b ^ D.e • (c ᵥ* A), ?_⟩
      rw [h_derivation_eq, ← Matrix.smul_vecMul]
      funext l
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    · rintro ⟨r, rfl⟩
      obtain ⟨c, hc⟩ := surjectivity_via_left_inverse hL ((y b ^ D.e)⁻¹ • r)
      refine ⟨c, ?_⟩
      rw [h_derivation_eq, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
