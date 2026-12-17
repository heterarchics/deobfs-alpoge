import Proofs.roth_theorem_height_bound

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open NumberField Module bounded_height_framework.V.four_distinct_indices
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

namespace diophantine_approximation_chain

theorem scaling_preserves_condition_scaling_and_polynomial_inequalities {γ σ E : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [CharZero E]
    {s r r' : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) {c : γ → E} {t : Fin s → E} {ϑ : E} {z : Fin r' → γ → E} {D : ℕ}
    (hD : 0 < D) (h : 𝒮.basis_decomposition_data c t ϑ z) : 𝒮.basis_decomposition_data c t ϑ fun b k => (D : E) * z b k := by
  intro v
  obtain ⟨y, y', frame_derivative_formula⟩ := h v
  have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨y, fun b => y' b / D, fun i => ?_⟩
  have hsum : (∑ b, (y' b / D) • fun k => (D : E) * z b k) = ∑ b, y' b • z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    funext k
    show y' b / D * (D * z b k) = y' b * z b k
    field_simp
  rw [hsum]
  exact frame_derivative_formula i

theorem zero_satisfies_predicate_scaling_and_polynomial_inequalities {E : Type} [Field E] (b : ℝ) : integral_bounded_conjugate b (0 : E) :=
  ⟨isIntegral_zero, fun τ => by simpa using (Real.exp_pos b).le⟩

theorem monotone_in_upper_bound_scaling_and_polynomial_inequalities {F γ σ : Type} [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
    {s r : ℕ} {𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {c : γ → F} {t : Fin s → F}
    {ϑ : F} {z : γ → F} {Λ Λ' : ℝ} (h : minimal_denominator_place_bound 𝒮 ρ c t ϑ z Λ) (hΛ : Λ ≤ Λ') :
    minimal_denominator_place_bound 𝒮 ρ c t ϑ z Λ' :=
  ⟨h.1, fun I v hI frame_derivative_formula l => ⟨(h.2 I v hI frame_derivative_formula l).1,
    fun w hw => ((h.2 I v hI frame_derivative_formula l).2 w hw).trans (Real.exp_le_exp.2 hΛ)⟩⟩

theorem poly_inequality_two_n_plus_one (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (2 * (N : ℝ) + 1) ≤ 3 * (N + 2) := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem poly_inequality_three_n_plus_three (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (3 * (N : ℝ) + 3) ≤ 3 * (N + 2) := by linarith
  calc (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem size_L_at_least_one (N : ℕ) {h : ℝ} (hh : 1 ≤ h) : 1 ≤ ((N : ℝ) + 2) ^ 4 * h := by
  have h2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hh

end diophantine_approximation_chain

open diophantine_approximation_chain in
theorem main_assembly_theorem_height_bound_roth_theorem : diophantine_approximation_chain := by
  intro h_aeval_nonzero_2 h_intro_10 twisted_period_equiv γ σ _ _ _ s r N 𝒮 ρ c h hh h_intro_131
  obtain ⟨E, _, _, n, y, z, q, t₀, h_total_degree_bound_4, hW, hE, hy, hn, hyh, hzy, hq⟩ := h_intro_131
  obtain ⟨D, hD, h_log_nonneg_14, h_d_eq_eval⟩ := h_aeval_nonzero_2 E N h y hE hy hh hyh
  have hb := size_L_at_least_one N hh
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by linarith
  obtain ⟨ω, i, z', hz', h_deformation⟩ := h_intro_10 γ σ E s r N 𝒮 (algebraMap ℚ E ∘ c) (fun i k => (D : E) * z i k) t₀ h_total_degree_bound_4
    _ hb hE (fun i k => h_d_eq_eval _ (hzy i k)) (scaling_preserves_condition_scaling_and_polynomial_inequalities 𝒮 hD hW.2.2.1)
  refine ⟨z', fun p k => ((hz' p).2 k).2.trans (poly_inequality_two_n_plus_one N height_bound_with_discriminant_height_and_lattice_definitions), ⟨E, inferInstance, inferInstance, t₀, h_total_degree_bound_4,
    hW.2.1, h_deformation⟩, fun F _ _ t ϑ hreg p => ?_⟩
  have hcoeff : ∀ I l k α, integral_bounded_conjugate (((N : ℝ) + 2) ^ 4 * h) ((D : E) * (q (i p) I l k).coeff α) := by
    intro I l k α
    rcases Set.mem_insert_iff.1 (hq (i p) I l k α) with h0 | hmem
    · rw [h0, mul_zero]
      exact zero_satisfies_predicate_scaling_and_polynomial_inequalities _
    · exact h_d_eq_eval _ hmem
  exact monotone_in_upper_bound_scaling_and_polynomial_inequalities (twisted_period_equiv F γ σ E s r n N D 𝒮 ρ c z q t₀ h_total_degree_bound_4 _ (ω p) (i p) (z' p) t ϑ hW hE hn hb hD h_log_nonneg_14
    hcoeff (hz' p).1 (fun k => ((hz' p).2 k).1) hreg) (poly_inequality_three_n_plus_three N height_bound_with_discriminant_height_and_lattice_definitions)

end bounded_height_framework.V.height_bound_roth_theorem
