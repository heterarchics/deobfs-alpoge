import Proofs.degree_bound_computation
import Proofs.height_bound_nonnegativity

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}

theorem good_polynomial_data.mono {Λ Λ' : ℝ} (hG : good_polynomial_data a N Λ G) (hΛ : Λ ≤ Λ') : good_polynomial_data a N Λ' G :=
  ⟨hG.nonneg.trans hΛ, hG.form, fun i m => (hG.size i m).trans hΛ, hG.lead⟩

theorem wt_nonneg_algebraic_number_theory_minkowski (a : ℕ) (l : Fin 5) : 0 ≤ wt a l := by
  fin_cases l <;> simp [wt]

theorem wt_le_a (ha : 1 ≤ a) (l : Fin 5) : wt a l ≤ a := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases l <;> simp [wt, h]

theorem auxiliary_solution_data.mono {Λ Λ' h : ℝ} {m₀ : 𝓞 F} {z : Fin 5 → 𝓞 F} (hz : auxiliary_solution_data a N Λ G h m₀ z)
    (hΛ : Λ ≤ Λ') : auxiliary_solution_data a N Λ' G h m₀ z where
  rel i := ⟨(hz.rel i).1, fun m => ((hz.rel i).2.1 m).trans hΛ, (hz.rel i).2.2⟩
  from_good := hz.from_good.trans hΛ
  size l := (hz.size l).trans (mul_le_mul_of_nonneg_left (by linarith) (wt_nonneg_algebraic_number_theory_minkowski a l))
  norm := le_trans (by linarith) hz.norm
  ne := hz.ne
  off := hz.off

omit [NumberField F] in
theorem mv_poly_eval_commutes_with_ring_hom_algebraic_number_theory_minkowski {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_over_Zp p) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) (q : Fin 2)
    (h : MvPolynomial.eval z (density_x G m₀ q) = 0) :
    MvPolynomial.eval (fun l => σ (z l)) (density_x (G.map (MvPolynomial.map σ)) (σ m₀) q) = 0 := by
  have e := MvPolynomial.eval₂_comp_left σ (RingHom.id _) z (density_x G m₀ q)
  rw [coefficient_map_commutes, MvPolynomial.eval_map]
  simpa [h, Function.comp_def] using e.symm

theorem p_in_witt_vector_membership {p : ℕ} [Fact p.Prime] {n k : ℕ} {ρ : Fin 2 → MvPolynomial (Fin 5) (witt_vector_over_Zp p)} {u : ℕ → Fin 5}
    {g : ℕ → ℕ} {τ : Fin 5 → ℝ} {γ : ℕ → ℝ} {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 5 => n}
    (h₁ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) (h₂ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (γ 0))
    (h₃ : P ∈ (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p _ _ (MvPolynomial.X (u 0)) ^ g 0} ⊔
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k fun i => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (teichm_ller_lift p (fun _ : Fin 5 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) :
    P ∈ Witt_null_submodule_construction p n k ρ u g τ γ 1 := by
  simp only [Witt_null_submodule_construction, bounded_height_framework.null, bot_sup_eq, sup_bot_eq, Submodule.mem_inf, Submodule.mem_iInf]
  exact ⟨⟨h₁, h₂⟩, fun _ => h₃⟩

theorem norm_le_sup_norm (x : 𝓞 F) : local_height_weight x ≤ log_house x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [local_height_weight, div_le_iff₀ hd, mul_comm]
  exact norm_le_finrank_mul_height x

end bounded_height_framework.algebraic_number_theory_minkowski
