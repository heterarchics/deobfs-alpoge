module
public import Proofs.height_bounds_constructions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.dist_bound_local_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {p : place_type_measure_minkowski_constructions L}

theorem dist_bound_via_local_conditions (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p) (m : 𝓞 L) (isderm_implies_homogeneity : D.theta_automorphic_forms.τ • m ∈ D.F)
    (hm0 : p.1.ι (D.theta_automorphic_forms.τ • m) = 0) (hh : Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2)
    (V₀ V₁ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀) (hV₁ : Loc V₁)
    (h₀ : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o) ≤ sc.τ / 4)
    (h₁ : probability_x (fun o => V₁ o ≠ D.theta_automorphic_forms.V none o + m * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x x' : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x)
    (hx' : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₁ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x') :
    dist (w.field_map p x') (w.field_map p x) ≤ 2 * D.tolerance_epsilon := by
  have hz : p.1.ι (D.theta_automorphic_forms.τ • m) = p.1.ι (D.theta_automorphic_forms.τ • D.ul D.c₀) := by
    rw [hm0, D.ul_c0_eq_zero, _root_.smul_zero, map_zero]
  have norm_nonneg_z : p.1.ι (D.theta_automorphic_forms.τ • (0 : 𝓞 L)) = p.1.ι (D.theta_automorphic_forms.τ • D.ul D.c₀) := by
    rw [D.ul_c0_eq_zero]
  have hum : ∀ v', D.theta_automorphic_forms.τ • m ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    exact D.cur.cn_not_in_f v' (h ▸ isderm_implies_homogeneity)
  have hu0 : ∀ v', D.theta_automorphic_forms.τ • (0 : 𝓞 L) ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    rw [_root_.smul_zero] at h
    have h1 := (D.cur.h_cn_range v').2
    have h2 : D.cur.cN v' = 0 := by exact_mod_cast h.symm
    omega
  have height_bound_with_discriminant_height_and_lattice_definitions : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]
    positivity
  have e₁ := D.distance_bound_via_v m hum hh D.c₀ hz V₁ hV₁ h₁ x' hx'
  have e₀ := D.distance_bound_via_v 0 hu0 height_bound_with_discriminant_height_and_lattice_definitions D.c₀ norm_nonneg_z V₀ v_bound_2 (by simpa using h₀) x hx
  calc dist (w.field_map p x') (w.field_map p x)
      ≤ dist (D.def_height_bounds_and_constructions_2.support_pair (D.def_height_bounds_and_constructions_3 D.c₀)) (w.field_map p x') + dist (D.def_height_bounds_and_constructions_2.support_pair (D.def_height_bounds_and_constructions_3 D.c₀)) (w.field_map p x) :=
        dist_triangle_left _ _ _
    _ ≤ D.tolerance_epsilon + D.tolerance_epsilon := add_le_add e₁ e₀
    _ = 2 * D.tolerance_epsilon := by ring

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.dist_bound_local_conditions
