module

public import Proofs.weighted_smul_module

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.distance_bound_via_dependence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem dist_bound_via_dependence (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))) (X : product_finite_type → ∀ α, ZMod (Q' α))
    (A₁ A₂ : product_finite_type → ∀ α, ZMod (Q α)) (h₁ : uniform_random_variable (shifted_pair X A₁)) (h₂ : uniform_random_variable (shifted_pair X A₂)) {I I₁ : Finset pair_index_type_entropy_decomposition_determinant}
    (hd : Disjoint I I₁) (hI : DependsOn (shifted_pair X A₁) (I : Set pair_index_type_entropy_decomposition_determinant)) (hI₁ : DependsOn A₂ (I₁ : Set pair_index_type_entropy_decomposition_determinant)) :
    dist (lifted_mean_field v ρ₀ Y (shifted_pair X A₁)) ((indicator_map Q' v ρ₀ Y).Y X) ^ 2 ≤
      dist (lifted_mean_field v ρ₀ Y (shifted_pair X A₁)) (lifted_mean_field v ρ₀ Y (shifted_pair X A₂)) ^ 2 / 2 := by
  have hX : DependsOn X (I : Set pair_index_type_entropy_decomposition_determinant) := fun x y h => congrArg Prod.fst (hI h)
  set y₁ := lifted_mean_field v ρ₀ Y (shifted_pair X A₁) with hy₁
  set y₂ := lifted_mean_field v ρ₀ Y (shifted_pair X A₂) with hy₂
  have hz₁ : (indicator_map Q' v ρ₀ Y).Y X = preserves_truncation X y₁ := push_y_evaluates_component (mk_lifted_product_field v ρ₀ Y) X A₁ h₁
  have hz₂ : (indicator_map Q' v ρ₀ Y).Y X = preserves_truncation X y₂ := push_y_evaluates_component (mk_lifted_product_field v ρ₀ Y) X A₂ h₂
  set z := (indicator_map Q' v ρ₀ Y).Y X with hz
  have hb : proj_onto_indexed_set_probabilistic_independence_bounds_3 I y₂ = z := by
    rw [hz₂]; exact proj_disjoint_decomposition_eq_averaging hd hX hI₁ (lifted_field_fixed_point v ρ₀ Y (shifted_pair X A₂) h₂)
  have hL : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y₁ := stabilizer_of_coloring.indep_implies_determined (lifted_field_fixed_point v ρ₀ Y (shifted_pair X A₁) h₁) hI
  have hK₁ := projection_properties_probabilistic_independence_bounds_3 (indexed_fixed_set_nonempty_closed (X := w.A.M.F) I).1 (indexed_fixed_set_nonempty_closed (X := w.A.M.F) I).2 y₂
  have hK := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) X).1 (fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) X).2 y₁
  have e1 : inner_product_form y₂ y₁ ≤ inner_product_form z y₁ := by
    have : inner_product_form y₂ y₁ ≤ inner_product_form (proj_onto_indexed_set_probabilistic_independence_bounds_3 I y₂) y₁ := hK₁.2.2.1 y₁ hL
    rwa [hb] at this
  have e2 : inner_product_form y₁ z = norm_from_origin z ^ 2 := by
    have : inner_product_form y₁ (preserves_truncation X y₁) = norm_from_origin (preserves_truncation X y₁) ^ 2 := hK.2.1
    rwa [← hz₁] at this
  have hn : norm_from_origin y₁ = norm_from_origin y₂ := y_image_constant (mk_lifted_product_field v ρ₀ Y) (shifted_pair X A₁) (shifted_pair X A₂) h₁ h₂
  have hs : ∀ a b : w.A.M.F, inner_product_form a b = inner_product_form b a := by
    intro a b; unfold inner_product_form; rw [dist_comm]; ring
  have d1 : dist y₁ z ^ 2 = norm_from_origin y₁ ^ 2 + norm_from_origin z ^ 2 - 2 * inner_product_form y₁ z := by unfold inner_product_form; ring
  have d2 : dist y₁ y₂ ^ 2 = norm_from_origin y₁ ^ 2 + norm_from_origin y₂ ^ 2 - 2 * inner_product_form y₁ y₂ := by unfold inner_product_form; ring
  rw [d1, d2, e2, ← hn]
  have := hs y₁ y₂
  have := hs z y₁
  nlinarith [e1, e2]

end spectral_character_approximation.sieve_equidistribution.distance_bound_via_dependence
