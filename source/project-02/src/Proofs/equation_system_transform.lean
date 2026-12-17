module
public import Proofs.directional_derivative_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.conditional_derivative_property
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

variable (S) in
def eqns_step_construction (ω : gluing_data_structure_derivation_height_main ρ) : gluing_data_structure_derivation_height_main (eqns (S := S) ρ) where
  M := ω.M + 1
  g := ω.g + Fintype.card (S × Fin 2)
  c := coeff ω
  Λ := neighborhood_filter_valuation_decomposition_conditions ω.Λ
  homogeneous := coefficient_homogeneity_degree_bound ω
  unit := nonvanishing_on_support_valuation_decomposition_conditions ω
  kind_one_indicator := divided_diff_self_vanishes ω
  glue := divided_diff_base_independent ω

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem eqns_preserves_validity (hρ : abelian_function_data ρ) : abelian_function_data (eqns (S := S) ρ) := by
  rintro (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩
  · obtain ⟨e, he⟩ := hρ i
    exact ⟨e, he.rename_isHomogeneous⟩
  · fin_cases t
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩
    · exact ⟨1, ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)⟩
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩

@[simp] theorem aeval_Y_evaluation {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (c : S → F)
    (p : Fin (r + 1) × cell_type_valuation_decomposition_conditions S) : aeval (evaluate_point z c) (Y p : MvPolynomial _ k) = z p.1 * evaluate_tag c p.2 := by
  simp [Y, evaluate_point]

theorem aeval_eqns_zero_under_transform {F : Type} [Field F] [Algebra k F] (hρ : abelian_function_data ρ) {z : Fin (r + 1) → F}
    (hz : ∀ i, aeval z (ρ i) = 0) {c : S → F} (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) (i : monic_kernel_generator_structure S r ι) :
    aeval (evaluate_point z c) (eqns ρ i) = 0 := by
  rcases i with (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · simp only [eqns, map_sub, map_mul, aeval_Y_evaluation]
    ring
  · obtain ⟨e, he⟩ := hρ i
    simp only [eqns, aeval_rename]
    have hf : evaluate_point z c ∘ (fun m => stab_sup_pi S r (m, κ)) = evaluate_tag c κ • z := by
      funext m
      simp [evaluate_point, mul_comm]
    rw [hf, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, hz i, mul_zero]
  · have h1 : (1 : F) - c s ≠ 0 := sub_ne_zero.2 (hc1 s).symm
    have h0 := hc0 s
    fin_cases t
    · simp [eqns, constraint_vector, evaluate_tag]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h0
    · simp [eqns, constraint_vector, evaluate_tag]
      ring
    · simp [eqns, constraint_vector, evaluate_tag]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h1

theorem preserves_independent_set {F : Type} [Field F] {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {z : Fin (r + 1) → F}
    (hz : has_empty_index Λ z) (c : S → F) : has_empty_index (neighborhood_filter_valuation_decomposition_conditions Λ) (evaluate_point z c) := by
  obtain ⟨o, hΛ, ho⟩ := hz
  refine ⟨stab_sup_pi S r (o, none), ?_, by simpa [evaluate_point, evaluate_tag] using ho⟩
  ext j
  simp [neighborhood_filter_valuation_decomposition_conditions, hΛ]

end valuation_height_bounds_3.derivation_height_main.conditional_derivative_property
