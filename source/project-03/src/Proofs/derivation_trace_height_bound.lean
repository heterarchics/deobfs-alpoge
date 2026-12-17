import Proofs.roth_theorem_height_bound
import Proofs.integrality_trace_bounds

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open NumberField Module bounded_height_framework.V.four_distinct_indices
open diophantine_approximation_height_bounds (ht)
open Fintype (card)
open scoped Pointwise

namespace linear_evaluation_bounds

variable {γ σ : Type} {s r : ℕ}

private theorem eval_poly_linear_in_z [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.ratio_mod_p c t ϑ z f = ∑ k, z k * 𝒮.ratio_mod_p c t ϑ (Pi.single k 1) f := by
  classical
  simp only [structure_submodule_embedding_data.ratio_mod_p, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem eval_linearity [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative c t ϑ z l = ∑ k, z k * 𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single k 1) l := by
  simp only [structure_submodule_embedding_data.mv_polynomial_log_derivative, eval_poly_linear_in_z 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem eval_additive_in_y [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.mv_polynomial_log_derivative c t ϑ (Pi.single (.inr j) 1) l := by
  rw [eval_linearity, Fintype.sum_sum_type]
  rfl

private theorem ht_bounded_by_log (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

private theorem log_exp_product_bound {N : ℕ} {b : ℝ} (hN : (1 : ℝ) ≤ N) (hb : 1 ≤ b) :
    Real.log (N * (Real.exp (N * b) * Real.exp b)) ≤ (2 * N + 1) * b := by
  rw [← Real.exp_add, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by linarith)
  nlinarith

end linear_evaluation_bounds

open linear_evaluation_bounds in
theorem schmidt_subspace_trace_construction_holds : linear_evaluation_bounds := by
  intro γ σ E _ _ _ _ _ s r N 𝒮 c z t₀ h_total_degree_bound_4 b hb hd hz homogeneous_submodule_as_span
  classical
  unfold integral_bounded_conjugate at hz ⊢
  have moller_column_decomposition : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast moller_column_decomposition.trans hd
  have hR1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  set Y : Set E := Set.range fun p : Fin (card σ) × γ => z p.1 p.2
  have hY : ∀ x ∈ Y, (∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b) ∧ IsIntegral ℤ (((1 : ℕ) : E) * x) := by
    rintro x ⟨p, rfl⟩
    exact ⟨(hz p.1 p.2).2, by simpa using (hz p.1 p.2).1⟩
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, h_j_def, hj⟩ := kaehler_trace_equivalence_heights_valuations_kahler.submodule_power_stabilizes M (Submodule.subset_span (Set.mem_insert _ _))
  have h_power_eq_2 : j ≤ N := h_j_def.trans hd
  set F := M ^ j with h_theta_zero_linear
  have adjoin_le_sup : F * M ≤ F := by rw [h_theta_zero_linear, ← pow_succ, hj]
  have h_le_hi : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    kaehler_trace_equivalence_heights_valuations_kahler.hundred_q_pow_i_le_q_pow_j adjoin_le_sup j (Submodule.mul_mem_mul ha hb)
  have h_one_mem : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have h_factorization_3 : ∀ i k, z i k ∈ F := fun i k => by
    have hmem : z i k ∈ Y := ⟨(i, k), rfl⟩
    simpa using adjoin_le_sup (Submodule.mul_mem_mul h_one_mem (Submodule.subset_span (Set.mem_insert_of_mem _ hmem)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => h_le_hi _ ha _ hb
        one_mem' := h_one_mem
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a h_one_mem }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, trace_decomp_witness, hrec⟩ := kaehler_trace_equivalence_heights_valuations_kahler.trace_decomposition_of_invertible_submodule F _ (Submodule.span_pow _ j).symm hinv
  have hω : ∀ i, IsIntegral ℤ (ω i) ∧ ∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ Real.exp (N * b) := by
    intro i
    obtain ⟨h_coeff_eq_9, h2'⟩ := kaehler_trace_equivalence_heights_valuations_kahler.power_of_set_norm_and_integrality Y 1 hR1 hY j (ω i) (trace_decomp_witness i)
    refine ⟨by simpa using h2', fun τ => (h_coeff_eq_9 τ).trans ?_⟩
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_power_eq_2) (by linarith))
  let φ : ℚ →+* E := algebraMap ℚ E
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have z_in_span : ∀ i, z i ∈ Submodule.span E (Set.range U) := by
    intro i
    have e : z i = ∑ l, β l • U (l, i) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (h_factorization_3 i k)]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, i), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.mv_polynomial_log_derivative c t₀ h_total_degree_bound_4 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.mv_polynomial_log_derivative c t₀ h_total_degree_bound_4 (Pi.single (.inr j) 1) (.inl i)
  have h_transpose_eq : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.mv_polynomial_log_derivative c t₀ h_total_degree_bound_4 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [eval_additive_in_y]
    rfl
  obtain ⟨e, he⟩ := kaehler_trace_equivalence_heights_valuations_kahler.matrix_span_decomposition A T U z z_in_span fun v => by
    obtain ⟨evaluate_y_over_D, y', boolean_component_weight⟩ := homogeneous_submodule_as_span v
    exact ⟨evaluate_y_over_D, y', funext fun i => by rw [boolean_component_weight i, h_transpose_eq, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun p => (e p).elim 0 fun q => ω q.1
  let i' : Fin (card σ) → Fin (card σ) := fun p => (e p).elim p fun q => q.2
  have h_analytic_at_5 : ∀ p, (e p).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' p * z (i' p) k)) := by
    intro p
    simp only [U, ω', i']
    cases e p <;> funext k <;> simp
  have h_omega_ge_half : ∀ p, IsIntegral ℤ (ω' p) ∧ ∀ τ : E →+* ℂ, ‖τ (ω' p)‖ ≤ Real.exp (N * b) := by
    intro p
    cases hp : e p with
    | none => simp [ω', hp, isIntegral_zero, (Real.exp_pos _).le]
    | some q => simpa [ω', hp] using hω q.1
  have hint : ∀ p k, ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ E (ω' p * z (i' p) k) := fun p k =>
    kaehler_trace_equivalence_heights_valuations_kahler.trace_is_integer_trace_norm_and_integrality_bounds ((h_omega_ge_half p).1.mul (hz _ k).1)
  choose z' hz' using hint
  refine ⟨ω', i', z', fun p => ⟨h_omega_ge_half p, fun k => ⟨hz' p k, ?_⟩⟩, ?_⟩
  ·
    have pred_trace : |((Algebra.trace ℚ E (ω' p * z (i' p) k) : ℚ) : ℝ)| ≤ N * (Real.exp (N * b) * Real.exp b) := by
      refine (kaehler_trace_equivalence_heights_valuations_kahler.trace_bounded_by_mul_height _).trans ?_
      calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (ω' p * z (i' p) k)‖ ≤ ∑ alg_hom_2 : E →ₐ[ℚ] ℂ, Real.exp (N * b) * Real.exp b :=
            Finset.sum_le_sum fun τ _ => by
              rw [map_mul, norm_mul]
              exact mul_le_mul ((h_omega_ge_half p).2 (τ : E →+* ℂ)) ((hz _ k).2 (τ : E →+* ℂ)) (norm_nonneg _)
                (Real.exp_pos _).le
        _ = finrank ℚ E * (Real.exp (N * b) * Real.exp b) := by
          rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
        _ ≤ N * (Real.exp (N * b) * Real.exp b) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    have hB : |((z' p k : ℤ) : ℝ)| ≤ N * (Real.exp (N * b) * Real.exp b) := by
      have h := congrArg (fun x : ℚ => (x : ℝ)) (hz' p k)
      push_cast at h
      rw [h]
      exact pred_trace
    have hB1 : 1 ≤ (N : ℝ) * (Real.exp (N * b) * Real.exp b) :=
      one_le_mul_of_one_le_of_one_le hN1 (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hR1)
    exact (ht_bounded_by_log _ hB1 hB).trans (log_exp_product_bound hN1 hb)
  ·
    intro v
    obtain ⟨evaluate_y_over_D, y', boolean_component_weight⟩ := he v
    refine ⟨evaluate_y_over_D, y', fun i => ?_⟩
    have hsum : (∑ p, y' p • (e p).elim 0 U) = ∑ p, y' p • fun k => ((z' p k : ℤ) : E) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [h_analytic_at_5]
      congr 1
      funext k
      rw [← hz' p k]
      simp [φ]
    rw [boolean_component_weight, h_transpose_eq, ← hsum]
    rfl

end bounded_height_framework.V.height_bound_roth_theorem
