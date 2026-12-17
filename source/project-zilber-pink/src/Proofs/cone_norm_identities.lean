module

public import Proofs.cone_construction_error_bound
public import Proofs.cone_max_gaussian_bounds
public import Proofs.quadratic_eval_decomposition
public import Proofs.cone_decomposition_slices
public import Proofs.entropy_independent_families
public import Proofs.gaussian_factor_summation
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction
public import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.cone_defect_entropy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T poly_bounded_at lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem cone_norm_invariance {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : p_adic_norm_formula (fibonacci_map_zmod_p p N z r) = p_adic_norm_formula (Cone.cone_element_from_finset N z) := by
  unfold fibonacci_map_zmod_p Cone.cone_element_from_finset
  rw [circumcenter_eq_via_one_point p _ _ (proportional_entries_from p r)]


open Classical in
theorem cone_norm_approximation_bound (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at) (h_approx_nonneg : 0 ≤ poly_bounded_at)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (E E'' : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω)
    (h_inclusion_matrix : proper_analytic_action_data fun ω α => E'' α ω)
    (h_approx_cond_3 : ∀ (s : ZMod (p ^ n)) α, probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) s α ω ≠
      update_add_multiple_additive_combinatorics_sieve E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ)
    (N' : Finset (OnePoint (ZMod p))) (u : W.M.F) (hu : p_adic_norm_formula u ≤ 2 * poly_bounded_at * T) :
    p_adic_norm_formula (Cone.cone_element_from_finset N' (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)))) OnePoint.infty u)) ^ 2 ≤
      p_adic_norm_formula (Cone.cone_element_from_finset N' (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E'' none (some (.inr j)))) OnePoint.infty u))
                          ^ 2 + 16 * N'.card ^ 2 * poly_bounded_at ^ 2 * T ^ 2 * mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * τ with hε
  set φ := mutual_info_fano_fintype ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have phi_bound : 0 ≤ φ := Real.sqrt_nonneg _
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_kernel_cond : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, b α 0 μ ≤ poly_bounded_at.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h_approx_nonneg]; exact b_le_approximation α 0 μ
  have third_component_5 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * mutual_info_fano_fintype ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T := by
      rw [Real.sqrt_le_left valuation_subring_integral]; nlinarith
    have h2 : mutual_info_fano_fintype ε (n * Real.log p) ≤ φ := by
      simp only [hφ, mutual_info_fano_fintype]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) valuation_subring_integral
  have hdist : ∀ s : ℤ, dist (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)) s) (cone_construction_additive_combinatorics_sieve S n b E'' none (some (.inr j)) s) ≤
      4 * poly_bounded_at * T * φ := by
    intro s
    have := distance_bound_independent_families S b hb h_kernel_cond (i := none) (j := some (.inr j)) (by simp) hE h_inclusion_matrix hε0 (by linarith) h_approx_cond_3 s
    rw [Real.coe_toNNReal _ h_approx_nonneg] at this
    calc _ ≤ _ := this
      _ ≤ 4 * poly_bounded_at * (T * φ) := by gcongr
      _ = _ := by ring
  have h_red : ∀ (E₀ : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)), (proper_analytic_action_data fun ω α => E₀ α ω) → ∀ s : ℤ,
      p_adic_norm_formula (cone_construction_additive_combinatorics_sieve S n b E₀ none (some (.inr j)) s) ≤ poly_bounded_at * T := by
    intro E₀ h_disjoint_surj_3 s
    have hu := shifted_family_is_smooth (i := none) (j := some (.inr j)) (by simp) h_disjoint_surj_3 (s : ZMod (p ^ n))
    have := Cone.cone_norm_bound S hb h_kernel_cond hu
    rw [Real.coe_toNNReal _ h_approx_nonneg] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ h_approx_nonneg)
    rw [Real.sqrt_le_left valuation_subring_integral]
    have : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) valuation_subring_integral
    nlinarith
  set z := Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)))) OnePoint.infty u with hz
  set h_inductive_2 := Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E'' none (some (.inr j)))) OnePoint.infty u with h_trace_eq_3
  have h_extra_45 : ∀ v, dist (z v) (h_inductive_2 v) ≤ 4 * poly_bounded_at * T * φ := by
    intro v
    cases v with
    | infty => simp [hz, h_trace_eq_3]; positivity
    | coe w =>
      simp only [hz, h_trace_eq_3, Function.update_of_ne (OnePoint.coe_ne_infty w), one_point_elim_weight]
      exact hdist _
  have h_z_eq_neg_sum : ∀ v, p_adic_norm_formula (z v) + p_adic_norm_formula (h_inductive_2 v) ≤ 4 * poly_bounded_at * T := by
    intro v
    cases v with
    | infty => simp [hz, h_trace_eq_3]; linarith
    | coe w =>
      simp only [hz, h_trace_eq_3, Function.update_of_ne (OnePoint.coe_ne_infty w), one_point_elim_weight]
      change p_adic_norm_formula (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)) (w.val : ℤ)) +
        p_adic_norm_formula (cone_construction_additive_combinatorics_sieve S n b E'' none (some (.inr j)) (w.val : ℤ)) ≤ _
      have := h_red E hE (w.val : ℤ)
      have := h_red E'' h_inclusion_matrix (w.val : ℤ)
      have : 0 ≤ poly_bounded_at * T := mul_nonneg h_approx_nonneg valuation_subring_integral
      linarith
  have key := norm_difference_bound_additive_combinatorics_sieve N' z h_inductive_2 OnePoint.infty
  rw [cone_norm_invariance, cone_norm_invariance] at key
  have hs1 : ∑ v ∈ N', dist (z v) (h_inductive_2 v) ≤ N'.card * (4 * poly_bounded_at * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_extra_45 v
  have pfaffian_as_determinant_of_submatrix : ∑ v ∈ N', (p_adic_norm_formula (z v) + p_adic_norm_formula (h_inductive_2 v)) ≤ N'.card * (4 * poly_bounded_at * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_z_eq_neg_sum v
  have h_nonzero_action : 0 ≤ ∑ v ∈ N', dist (z v) (h_inductive_2 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have H_product_rule := mul_le_mul hs1 pfaffian_as_determinant_of_submatrix (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [H_product_rule, key]

open Classical in
theorem cone_norm_parallelotope_law {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : saturation_set → Γ₁} {R : saturation_set → Γ} {Z₀ : saturation_set → Θ}
    (hT : Loc T) (h_galois_scaling : proper_analytic_action_data R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, stabilizer_of_coloring Z₀ (z v))
    (h_torus : measurable_wrt T Z₀) (t : ℝ≥0) :
    p_adic_norm_formula (Cone.cone_element_from_finset (insert w N) (Function.update z w (t • gamma_condition W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      p_adic_norm_formula (Cone.cone_element_from_finset (insert w N) (Function.update z w (t • gamma_condition W (pair_height_add T R)))) ^ 2 := by
  rw [← cone_norm_invariance _ _ w, ← cone_norm_invariance _ _ w]
  unfold fibonacci_map_zmod_p
  have h_eval_eq_one : proportional_entries_from (K := positive_valuation_set p) p w ∉ N.map (proportional_entries_from p) := by rw [Finset.mem_map']; exact hw
  have numerator_block_neg : ∀ v ∈ N.map (proportional_entries_from (K := positive_valuation_set p) p), stabilizer_of_coloring Z₀ (z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) := by
    intro v boolean_component_weight
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]; exact hfix v' hv'
  have key := quadratic_decomposition_with_update p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))
    h_eval_eq_one hT h_galois_scaling hi numerator_block_neg h_torus t (proportional_entries_from p w)
  have is_unit_preserved_under_ring_map : (insert w N).map (proportional_entries_from (K := positive_valuation_set p) p) = insert (proportional_entries_from p w) (N.map (proportional_entries_from p)) := Finset.map_insert _ w N
  have almost_every : ∀ u : W.M.F, ∀ v ∈ insert (proportional_entries_from (K := positive_valuation_set p) p w) (N.map (proportional_entries_from p)),
      Function.update z w u (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) =
        Function.update (fun v => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (proportional_entries_from p w) u v := by
    intro u v boolean_component_weight
    rcases Finset.mem_insert.1 boolean_component_weight with rfl | boolean_component_weight
    · simp [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 boolean_component_weight
      have kernel_nonzero : v' ≠ w := by rintro rfl; exact hw hv'
      rw [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point, Function.update_of_ne kernel_nonzero, Function.update_of_ne, lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
      exact fun h => kernel_nonzero ((proportional_entries_from (K := positive_valuation_set p) p).injective h)
  rw [is_unit_preserved_under_ring_map, sum_congr_probabilistic_independence_bounds p _ _ _ _ (almost_every _), sum_congr_probabilistic_independence_bounds p _ _ _ _ (almost_every _), ← key]
  rw [(indep_pair_map_add_and_orthogonal (W := W) hTR).1, box_equivariant]

end additive_combinatorics_sieve.cone_defect_entropy_bounds
