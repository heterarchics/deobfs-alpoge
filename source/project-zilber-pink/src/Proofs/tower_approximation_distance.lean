module
public import Proofs.diagonal_approximation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev amf_construction (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := real_cast_bound_at_level ρ (shifted_value A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v)

theorem tower_approximation_distance_bound_measure_minkowski_constructions (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (amf_construction A l q l₁ l₂ ρ v) (shifted_value A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  rounding_distance_bound_measure_minkowski_constructions A.toadmissible_structure_entropy_decomposition_determinant hq h hρ v

theorem squared_distance_bound_measure_minkowski_constructions {d : entropy_structure A} {C : ℝ} (hA : d.good_curve_structure C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (mass_construction A (amf_construction A l q l₁ l₂ ρ)) (combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨h_finite_place_log, approx_norm⟩ := construction_squared_norm_and_inner_product A.toadmissible_structure_entropy_decomposition_determinant l (q := q) (by omega) h
  obtain ⟨S, hS⟩ : ∃ S, 9 / 2 * (l ^ 2 * Real.log q : ℝ) = S := ⟨_, rfl⟩
  rw [hS] at h_finite_place_log ⊢
  have S0 : 0 ≤ S := h_finite_place_log ▸ sq_nonneg _
  have hF : entropy_decomposition_determinant.normed_smul_metric_space.p_adic_norm_formula (combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂) = √S := by
    rw [← h_finite_place_log, Real.sqrt_sq (entropy_decomposition_determinant.normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)]
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hx := (mass_norm_upper_bound_measure_minkowski_constructions_3 hA l hq ho h hρ).trans (show _ ≤ √S + 3 * δ by rw [hS]; linarith)
  have hx2 := pow_le_pow_left₀ (entropy_decomposition_determinant.normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hx 2
  have reindex_valuation : ∀ v, S / 3 - √S * δ ≤ entropy_decomposition_determinant.normed_smul_metric_space.fin_sum_inclusion (amf_construction A l q l₁ l₂ ρ v) (combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂) :=
      fun v => by
    have e := entropy_decomposition_determinant.normed_smul_metric_space.cross_inner_product_approx (combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂) (shifted_value A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂ v)
      (amf_construction A l q l₁ l₂ ρ v)
    rw [dist_comm, hF, entropy_decomposition_determinant.normed_smul_metric_space.hermitian_trace_form_symmetric (combined_index_element _ _ _ _ _), entropy_decomposition_determinant.normed_smul_metric_space.hermitian_trace_form_symmetric (combined_index_element _ _ _ _ _), (approx_norm v).2] at e
    have d := mul_le_mul_of_nonneg_left ((tower_approximation_distance_bound_measure_minkowski_constructions (A := A) (by omega) h hρ v).trans hδ) (Real.sqrt_nonneg S)
    have := (abs_le.1 e).2
    linarith
  have sum := (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => reindex_valuation v).trans
    (sum_pairing_le_sum_of_three (fun v => exists_rho_for_element ρ _) (combined_index_element A.toadmissible_structure_entropy_decomposition_determinant l q l₁ l₂))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [entropy_decomposition_determinant.normed_smul_metric_space.fin_sum_inclusion, h_finite_place_log] at sum
  have sq := Real.sq_sqrt S0
  nlinarith

theorem reduction_distance_inequality (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : mass_construction A (fun v => y v ⊞₂ f v) = mass_construction A y ⊞₂ mass_construction A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.field_map P (y v ⊞₂ f v)) (A.field_map P (y v) ⊞₂ A.field_map P (f v)) ≤ 1)
    (h₂ : dist (A.field_map P (mass_construction A fun v => y v ⊞₂ f v)) (reduction_mod_p_construction A P fun v => A.field_map P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.field_map P (mass_construction A y ⊞₂ mass_construction A f)) (A.field_map P (mass_construction A y) ⊞₂ A.field_map P (mass_construction A f)) ≤ 1)
    (h₄ : dist (A.field_map P (mass_construction A y)) (reduction_mod_p_construction A P fun v => A.field_map P (y v)) ≤ 1) :
    dist (reduction_mod_p_construction A P fun v => w v ⊞₂ A.field_map P (f' v)) (reduction_mod_p_construction A P w ⊞₂ A.field_map P u) ≤
      2 * ∑ v, dist (A.field_map P (y v)) (w v) + (6 + 3 * δ + dist (mass_construction A f) u) := by
  have red : ∀ a b, dist (A.field_map P a) (A.field_map P b) ≤ dist a b := fun a b => by
    simpa using (A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul a b
  have minimizer_stability := fun z z' => (lipschitz_and_norm_bound_measure_minkowski_constructions_3 (A.res P).mass P injective_of_embedding z z' (0 : AlgebraicClosure (ZMod P))).1
  have Z_satisfies_relation : ∀ v, dist (w v ⊞₂ A.field_map P (f' v)) (A.field_map P (y v ⊞₂ f v)) ≤
      dist (A.field_map P (y v)) (w v) + δ + 1 := fun v => by
    have b := entropy_decomposition_determinant.normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (w v) (A.field_map P (f' v)) (A.field_map P (y v)) (A.field_map P (f v))
    have := (red (f' v) (f v)).trans (dist_comm (f' v) (f v) ▸ hδ v)
    have := dist_triangle (w v ⊞₂ A.field_map P (f' v)) (A.field_map P (y v) ⊞₂ A.field_map P (f v)) (A.field_map P (y v ⊞₂ f v))
    rw [dist_comm (w v)] at b
    linarith [h₁ v, dist_comm (A.field_map P (y v ⊞₂ f v)) (A.field_map P (y v) ⊞₂ A.field_map P (f v))]
  have s₁ : dist (reduction_mod_p_construction A P fun v => w v ⊞₂ A.field_map P (f' v)) (reduction_mod_p_construction A P fun v => A.field_map P (y v ⊞₂ f v)) ≤
      ∑ v, dist (w v ⊞₂ A.field_map P (f' v)) (A.field_map P (y v ⊞₂ f v)) := minimizer_stability _ _
  have s₂ : dist (reduction_mod_p_construction A P fun v => A.field_map P (y v)) (reduction_mod_p_construction A P w) ≤ ∑ v, dist (A.field_map P (y v)) (w v) := minimizer_stability _ _
  have b₂ := entropy_decomposition_determinant.normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (A.field_map P (mass_construction A y)) (A.field_map P (mass_construction A f)) (reduction_mod_p_construction A P w) (A.field_map P u)
  have t₁ := dist_triangle (A.field_map P (mass_construction A y)) (reduction_mod_p_construction A P fun v => A.field_map P (y v)) (reduction_mod_p_construction A P w)
  have t₂ := dist_triangle (A.field_map P (mass_construction A y ⊞₂ mass_construction A f)) (A.field_map P (mass_construction A y) ⊞₂ A.field_map P (mass_construction A f))
    (reduction_mod_p_construction A P w ⊞₂ A.field_map P u)
  have t₃ := dist_triangle (reduction_mod_p_construction A P fun v => A.field_map P (y v ⊞₂ f v)) (A.field_map P (mass_construction A fun v => y v ⊞₂ f v))
    (reduction_mod_p_construction A P w ⊞₂ A.field_map P u)
  have t₄ := dist_triangle (reduction_mod_p_construction A P fun v => w v ⊞₂ A.field_map P (f' v)) (reduction_mod_p_construction A P fun v => A.field_map P (y v ⊞₂ f v))
    (reduction_mod_p_construction A P w ⊞₂ A.field_map P u)
  rw [add] at t₃ h₂
  rw [dist_comm] at h₂
  simp only [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [Z_satisfies_relation 0, Z_satisfies_relation 1, Z_satisfies_relation 2, red (mass_construction A f) u]

end entropy_decomposition_determinant.measure_minkowski_constructions
