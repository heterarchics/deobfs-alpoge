module
public import Proofs.padic_norm_bounds
public import Proofs.iterate_bound_computability

@[expose] public section

noncomputable section

open NumberField Module
open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

private theorem base_case_bound_quotient_norm_decomposition {d c : ℕ} (hc : 1 ≤ c) : bounded_reduction_property_quotient_norm_decomposition 0 d c := by
  intro K _ _ _ E _ _ _ _ _ hE N M _ _
  have hD := discriminant_natAbs_at_least_one K
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hp : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) ^ c := one_le_pow₀ hD
  have h1 : (1 : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c := by nlinarith
  refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
    ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
      fun a => a.elim0⟩, le_rfl, ?_, h1⟩
  simpa using h1

private theorem inductive_step_bound_quotient_norm_decomposition {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b d : ℕ} (hd : d ≤ b) :
    ∀ m, m ≤ b → bounded_reduction_property_quotient_norm_decomposition m d (G^[18 * m + 1] b) := by
  intro m
  induction m with
  | zero => intro _; exact base_case_bound_quotient_norm_decomposition (hG.lam_ge_1 (i := 0))
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have h' := h.computable_succ_computable_function_closure_5 hG (hG.weight_dominate _ (by omega)) (hG.weight_dominate _ hd)
    have he : 18 * (m + 1) + 1 = 18 + (18 * m + 1) := by ring
    rwa [he, Function.iterate_add_apply]

private theorem monotone_power_times_linear {D : ℝ} (hD : 1 ≤ D) {a c : ℕ} (h : a ≤ c) :
    (a : ℝ) * D ^ a ≤ (c : ℝ) * D ^ c :=
  mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ hD h) (by positivity) (by positivity)

private theorem iterate_quadratic_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b m : ℕ} (hm : m ≤ b) :
    (G^[18 * m + 1] b) ^ 2 + 2 * G^[18 * m + 1] b ≤ iterated_99_composition G b := by
  set c₀ := G^[18 * m + 1] b
  have h1 : (c₀ + 1) ^ 2 ≤ G^[0 + 1] c₀ :=
    hG.iterate_grow_power_bound (by simp) (by simp)
  have h2 : (c₀ + 1) ^ 2 ≤ G^[18 * m + 2] b := by
    have := hG.iterate_composition_bound_fast_growing_iterate_bounds_2 (j := 1) (i := 18 * m + 1) (b := b) h1
    rwa [show 1 + (18 * m + 1) = 18 * m + 2 by ring] at this
  have one_le_pow_eighteen : 18 ≤ G^[2] b := hG.iterate_bound_1000 (i := 0) (by norm_num)
  have exponential_inverse_for_level_two : m ≤ G^[2] b := hG.weight_dominate 2 hm
  have h3 : 18 * m ≤ G^[3] b := hG.dual_scalar_mul_le one_le_pow_eighteen exponential_inverse_for_level_two
  have h4 : 18 * m + 2 ≤ G^[4] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up h3 (by omega)) (hG.iterate_bound_1000 (i := 1) (by norm_num))
  have h5 : G^[18 * m + 2] b ≤ iterated_99_composition G b := hG.iterate_le_bounded_iterate (hG.up h4 (by omega))
  nlinarith
theorem existence_integral_basis_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b : ℕ} {K : Type} [Field K] [NumberField K] {E : Type}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (hd : finrank ℚ K ≤ b) (hm : finrank K E ≤ b) (N : norm_structure_quotient_norm_decomposition K E) {M : Submodule (𝓞 K) E} (hM : M.FG)
    (h_deformation : Submodule.span K (M : Set E) = ⊤) :
    ∃ (u : Basis (Fin (finrank K E)) K E) (lam : Fin (finrank K E) → ℝ) (N₀ : ℕ) (C : ℝ),
      (∀ a, u a ∈ M) ∧ 0 < N₀ ∧ (∀ s ∈ M, ∀ a, IsIntegral ℤ ((N₀ : K) * u.repr s a)) ∧
      (∀ a w, N.toFun w (u a) ≤ lam a) ∧ (∀ a w s, w (u.repr s a) * lam a ≤ C * N.toFun w s) ∧
      (N₀ : ℝ) ≤ (iterated_99_composition G b : ℕ) * ((discr K).natAbs : ℝ) ^ iterated_99_composition G b ∧
      C ≤ (iterated_99_composition G b : ℕ) * ((discr K).natAbs : ℝ) ^ iterated_99_composition G b := by
  have hD := discriminant_natAbs_at_least_one K
  obtain ⟨ι, hι, v, lam, N₀, C, h_main_bound_3, spectrum_map_comp, hN₀, hC⟩ :=
    inductive_step_bound_quotient_norm_decomposition hG hd (finrank K E) hm K rfl E rfl N M hM h_deformation
  obtain ⟨norm_bound_3, is_homogeneous_3, h_one_le_rpow, hint, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_matrix_identity_2⟩ := h_main_bound_3
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis v).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := G^[18 * finrank K E + 1] b
  set D : ℝ := ((discr K).natAbs : ℝ)
  have left_kernel_of_one_minus_eps := iterate_quadratic_bound hG hm
  have h_det_norm_lower_bound : ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) ≤ (iterated_99_composition G b : ℕ) * D ^ iterated_99_composition G b :=
    monotone_power_times_linear hD left_kernel_of_one_minus_eps
  have h_j_bound_2 : (c₀ : ℝ) * D ^ c₀ ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) :=
    monotone_power_times_linear hD (by nlinarith)
  have valuation_compat_3 : (0 : ℝ) ≤ C := by linarith
  refine ⟨v.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, by omega, fun s hs a => ?_,
    fun a w => ?_, fun a w s => ?_, le_trans hN₀ (h_j_bound_2.trans h_det_norm_lower_bound), ?_⟩
  · rw [Basis.reindex_apply]; exact norm_bound_3 _
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := h_matrix_identity_2 (e.symm a) w s
    rw [le_div_iff₀ (is_homogeneous_3 (e.symm a))] at h
    calc w (v.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (v.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h valuation_compat_3
      _ = C ^ 2 * N.toFun w s := by ring
  · have h1 : C ^ 2 ≤ ((c₀ : ℝ) * D ^ c₀) ^ 2 := pow_le_pow_left₀ valuation_compat_3 hC 2
    have h2 : ((c₀ : ℝ) * D ^ c₀) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : (c₀ : ℝ) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : D ^ (c₀ * 2) ≤ D ^ (c₀ ^ 2 + 2 * c₀) := pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact h1.trans (h2.trans h_det_norm_lower_bound)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
