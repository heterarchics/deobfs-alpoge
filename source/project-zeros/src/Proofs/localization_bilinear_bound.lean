module
public import Proofs.height_weighted_morphism
public import Proofs.galois_twist_weighted
public import Proofs.compose_projection_inclusion
public import Proofs.lipschitz_bilinear_bound
public import Proofs.rational_approx_covering
public import Proofs.convex_sum_pairing_bounds
public import Proofs.fiber_cardinality_sieve
public import Proofs.coboundary_entropy
public import Proofs.independent_family_props
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_localization_vanishing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve

theorem localization_vanishing {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, product_finite_type → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (matrix_patch W Z t).step_mean = 0 := by
  have key : ∀ l : List W.M.F, (∀ x ∈ l, x.step_mean = 0) → (l.foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold matrix_patch span_of_finset_pairwise
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, additive_combinatorics_sieve.localized_coboundary_vanishes W (hL j), mul_zero]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_localization_vanishing

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem scaled_bilinear_bound_main_construction_bounds (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (hX : uniform_random_variable fun o α => X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (minkowski_construction : ℝ≥0)
    (hst : s = minkowski_construction • t) :
    (w.pair_equiv_fin_mul p).b y ((w.pair_equiv_fin_mul p).base_point (weighted_morphism_construction w p X s)) ≤
      minkowski_construction * inner_product_form (w.field_map p y) (matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (X α)) t) + 2 * norm_from_origin y.is_rat_of := by
  have hU := indep_pi_iff.mp hX
  have hL : ∀ α, Loc (compose_projection_inclusion p (X α)) := fun α => (hU.1 α).1.comp fun x => p.1.ι (lift_vec_to_O (w.basis_poly_term 1) x)
  have hC : mutually_independent fun α => compose_projection_inclusion p (X α) := injective_map_composition hU.2 fun _ x => p.1.ι (lift_vec_to_O (w.basis_poly_term 1) x)
  have hs : weighted_morphism_construction w p X s = minkowski_construction • weighted_morphism_construction w p X t := by
    rw [hst]
    exact weighted_sum_smul_linearity w.W minkowski_construction t
  have h_main_bound_3 : w.field_map p (weighted_morphism_construction w p X t) = matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (X α)) t :=
    weighted_sum_commutes_with_rescaling w p hC hL t
  have hm : (matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (X α)) t).step_mean = 0 :=
    field_localization_vanishing.localization_vanishing _ hL t
  have top_val_eq : entropy_decomposition_determinant.top_val ((w.A.res p.1.P).M.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans (w.A.res p.1.P).mass
  rw [hs]
  refine (additive_combinatorics_sieve.Field.field_bridge_data.pl_b_scaled_bound (w.res p) y (weighted_morphism_construction w p X t) minkowski_construction).trans (le_of_eq ?_)
  change minkowski_construction * inner_product_form (w.field_map p y).is_rat_of (w.field_map p (weighted_morphism_construction w p X t)).is_rat_of + 2 * norm_from_origin y.is_rat_of = _
  rw [h_main_bound_3, step_function_structure_entropy_decomposition_determinant.proj_mul_sub top_val_eq, hm, mul_zero, sub_zero]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
