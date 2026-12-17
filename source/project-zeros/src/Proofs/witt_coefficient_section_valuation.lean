module

public import Proofs.witt_vector_modular_forms
public import Proofs.abel_summation_truncation
import Proofs.zmod_coeff_map_surjective
import Proofs.teichmuller_rep_linear_map

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.cone_pairing_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

namespace witt_vector_coefficient_identity_sub

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem witt_vector_coefficient_identity_witt_vector_teichmuller_eval : uniform_random_variable fun ω (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
  have h := measurable_split_coordinates (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p m) l) ω) =
      fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [lift_to_zmod_power]
    rw [scaled_grid_lattice.identity_coeff_at_index]
  rwa [e] at h

end witt_vector_coefficient_identity_sub

open witt_vector_coefficient_identity_sub

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem span_implies (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) :
    ∀ s, stabilizer_of_coloring (fun (ω : product_finite_type) (α : Fin (r + 1)) => lift_to_zmod_power (p := p) (m := m) ι r α ω) (η.support_pair s) := by
  intro s g hg
  have hunif := witt_vector_coefficient_identity_witt_vector_teichmuller_eval (p := p) (m := m) (r := r) ι
  set η' := martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) η with eta_bound
  have last_component_7 : ∀ t, η'.support_pair t = g • η.support_pair t := fun t => by
    rw [eta_bound, martingale_type_via_monotone_linear_growth.hom_app_unit]
    rfl
  have key : ∀ u : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p, u ≠ 0 → u ≠ 1 →
      η'.support_pair (u : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = η.support_pair (u : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
    intro u h0 h1
    rw [last_component_7]
    have e1 := hη.fib (Units.mk0 u h0) h1
    simp only [Units.val_mk0] at e1
    rw [e1]
    exact smoothed_sum_is_smooth S (Z := lift_to_zmod_power (p := p) (m := m) ι r) hU hUI ok hξ hc hunif _ g hg
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in Filter.cofinite, η'.support_pair t = η.support_pair t := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)),
      ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} : Set (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))).subset ?_
    intro t ht
    induction t using OnePoint.rec with
    | infty => simp
    | coe u =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1⟩ := hmem
      exact ht (key u (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])))
  have hd_one_one : inner_product_form η' η = inner_product_form η' η' :=
    tendsto_nhds_unique (martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := η') (η := η))
      ((martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := η') (η := η')).congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun t ht => by
        show inner_product_form (η'.support_pair t) (η'.support_pair t) = inner_product_form (η'.support_pair t) (η.support_pair t)
        rw [ht]))
  have blocks_eq : inner_product_form η' η = inner_product_form η η :=
    tendsto_nhds_unique (martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := η') (η := η))
      ((martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := η) (η := η)).congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun t ht => by
        show inner_product_form (η.support_pair t) (η.support_pair t) = inner_product_form (η'.support_pair t) (η.support_pair t)
        rw [ht]))
  have hd : dist η' η ^ 2 = 0 := by
    rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm]
    linarith
  have h0 : dist η' η = 0 := (pow_eq_zero_iff two_ne_zero).1 hd
  have hs := martingale_type_via_monotone_linear_growth.projection_distance_contraction (ξ := η') (η := η) (s := s)
  rw [h0] at hs
  rw [← last_component_7]
  exact dist_le_zero.1 hs

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.cone_pairing_bounds
