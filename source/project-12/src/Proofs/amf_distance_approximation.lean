module

public import Proofs.mass_approximation_construction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {A : adelic_structure} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev amf_construction (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := frobenius_power_apply ρ (triple_index_construction A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v)

theorem dist_bound_two_plus_log (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (amf_construction A l q l₁ l₂ ρ v) (triple_index_construction A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  approximation_distance_bound_measure_minkowski_constructions _ hq h hρ v

theorem squared_dist_bound {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (mass_construction A (amf_construction A l q l₁ l₂ ρ)) (combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, boolean_component_weight⟩ := norm_and_inner_product_identities A.toadmissible_structure_entropy_decomposition_determinant l (by omega : 2 ≤ q) h
  set u := combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂
  have up : normed_smul_metric_space.norm_from_origin (mass_construction A (amf_construction A l q l₁ l₂ ρ)) ≤ normed_smul_metric_space.norm_from_origin u + 3 * δ := by
    have := mass_norm_upper_bound_measure_minkowski_constructions_2 hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - normed_smul_metric_space.norm_from_origin u * δ ≤ normed_smul_metric_space.inner_product_form (amf_construction A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := bregman_one_sided_lipschitz u (triple_index_construction A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v) (amf_construction A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((dist_bound_two_plus_log (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (norm_nonneg_normed_cone_structure_2 u)
    rw [normed_smul_metric_space.dist_symm_normed_cone_structure u, normed_smul_metric_space.dist_symm_normed_cone_structure u, (boolean_component_weight v).2, dist_comm] at h₁
    linarith
  have low := sum_le_measure_minkowski_constructions (f := amf_construction A l q l₁ l₂ ρ) (fun v => exists_rho_for_element ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 u), dist_sq_formula_geodesic_square_embedding]
  have := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) up 2
  nlinarith [one 0, one 1, one 2]

theorem dist_sum_approximation_bound (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : mass_construction A (fun v => y v ⊞₂ f v) = mass_construction A y ⊞₂ mass_construction A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.res_functorial_map P (y v ⊞₂ f v)) (A.res_functorial_map P (y v) ⊞₂ A.res_functorial_map P (f v)) ≤ 1)
    (h₂ : dist (A.res_functorial_map P (mass_construction A fun v => y v ⊞₂ f v)) (reduction_mod_p_construction A P fun v => A.res_functorial_map P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.res_functorial_map P (mass_construction A y ⊞₂ mass_construction A f)) (A.res_functorial_map P (mass_construction A y) ⊞₂ A.res_functorial_map P (mass_construction A f)) ≤ 1)
    (h₄ : dist (A.res_functorial_map P (mass_construction A y)) (reduction_mod_p_construction A P fun v => A.res_functorial_map P (y v)) ≤ 1) :
    dist (reduction_mod_p_construction A P fun v => w v ⊞₂ A.res_functorial_map P (f' v)) (reduction_mod_p_construction A P w ⊞₂ A.res_functorial_map P u) ≤
      2 * ∑ v, dist (A.res_functorial_map P (y v)) (w v) + (6 + 3 * δ + dist (mass_construction A f) u) := by
  have red : ∀ x x', dist (A.res_functorial_map P x) (A.res_functorial_map P x') ≤ dist x x' := fun x x' => by
    simpa using (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul x x'
  have realized_L_lipschitz : ∀ z z', dist (reduction_mod_p_construction A P z) (reduction_mod_p_construction A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (dist_and_weight_bound (A.res P).mass P injective_of_embedding z z' _).1
  have approximation_step_frobenius_approximation_convergence : ∀ v, dist (A.res_functorial_map P (y v ⊞₂ f v)) (w v ⊞₂ A.res_functorial_map P (f' v)) ≤
      dist (A.res_functorial_map P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.res_functorial_map P (y v ⊞₂ f v)) (A.res_functorial_map P (y v) ⊞₂ A.res_functorial_map P (f v)) (w v ⊞₂ A.res_functorial_map P (f' v))
    linarith [shift_isometry (A.res_functorial_map P (y v)) (A.res_functorial_map P (f v)) (w v) (A.res_functorial_map P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := realized_L_lipschitz (fun v => A.res_functorial_map P (y v ⊞₂ f v)) fun v => w v ⊞₂ A.res_functorial_map P (f' v)
  have s₂ := realized_L_lipschitz (fun v => A.res_functorial_map P (y v)) w
  have s₃ := shift_isometry (A.res_functorial_map P (mass_construction A y)) (A.res_functorial_map P (mass_construction A f)) (reduction_mod_p_construction A P w) (A.res_functorial_map P u)
  have s₄ := dist_triangle (A.res_functorial_map P (mass_construction A y)) (reduction_mod_p_construction A P fun v => A.res_functorial_map P (y v)) (reduction_mod_p_construction A P w)
  have s₅ := dist_triangle4 (reduction_mod_p_construction A P fun v => w v ⊞₂ A.res_functorial_map P (f' v)) (A.res_functorial_map P (mass_construction A y ⊞₂ mass_construction A f))
    (A.res_functorial_map P (mass_construction A y) ⊞₂ A.res_functorial_map P (mass_construction A f)) (reduction_mod_p_construction A P w ⊞₂ A.res_functorial_map P u)
  have s₆ := dist_triangle_left (reduction_mod_p_construction A P fun v => w v ⊞₂ A.res_functorial_map P (f' v)) (A.res_functorial_map P (mass_construction A y ⊞₂ mass_construction A f))
    (reduction_mod_p_construction A P fun v => A.res_functorial_map P (y v ⊞₂ f v))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [approximation_step_frobenius_approximation_convergence 0, approximation_step_frobenius_approximation_convergence 1, approximation_step_frobenius_approximation_convergence 2, red (mass_construction A f) u]

end entropy_decomposition_determinant.measure_minkowski_constructions
