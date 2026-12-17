import Proofs.conjecture_encoding_bound
import Proofs.matrix_row_update

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace conjecture_main_implication

variable {p : ℕ} [Fact p.Prime]

theorem zmod_to_algebraic_closure_injective {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => embed_zmod_to_algebraic_closure (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem dist_lipschitz_bound_via_integer_map {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u s) (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := zmod_to_algebraic_closure_injective hN
  refine (probabilistic_independence_bounds.dist_agg_le_sum_dist p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem F_variance_equals_norm [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n}
    {ξ : morphism_family_type W n} {κ : ℝ}
    (hR : good_morphism_structure ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → product_finite_type → ZMod (p ^ n)) {w w' : Matrix σ A (witt_vector_over_Zp p)} (a : σ × Fin n → ℝ≥0)
    (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    (hw : matrix_submodule_retraction w) (hw' : matrix_submodule_retraction w') : norm_from_origin (ξ Z w a) = norm_from_origin (ξ Z w' a) := by
  have h := hR.gram Z w a a morphism_evaluation_at_points hw
  have h' := hR.gram Z w' a a morphism_evaluation_at_points hw'
  rw [inner_product_identities.dist_self_eq_norm_sq] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (inner_product_identities.norm_nonneg_normed_cone_structure_2 _) (inner_product_identities.norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 h

end conjecture_main_implication

open conjecture_main_implication in
theorem main_lipschitz_result : conjecture_main_implication := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s morphism_evaluation_at_points hw hinj hI hN hs
  set z : witt_vector_over_Zp p → W.M.F := fun t => ξ Z (matrix_row_update_add top bot t w) a
  set X := norm_from_origin (ξ Z w a)
  have hX : 0 ≤ X := inner_product_identities.norm_nonneg_normed_cone_structure_2 _
  have hzs : norm_from_origin (z s) = X :=
    F_variance_equals_norm hR Z a morphism_evaluation_at_points (sieve_bilinear_intersection_axioms.top_bot_combination_bound.matrix_property_preserved hinj s hw) hw
  have hex := hE Z w a top bot k N s morphism_evaluation_at_points hw hinj hI hN hs
  have hd := dist_lipschitz_bound_via_integer_map hN u (fun v => z (N v : witt_vector_over_Zp p)) (constant_term_to_one_point s)
  have hip := bregman_one_sided_lipschitz (z s) (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) (fun v => z (N v : witt_vector_over_Zp p))
      (constant_term_to_one_point s))
    (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s))
  rw [dist_symm_normed_cone_structure (z s), dist_symm_normed_cone_structure (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : witt_vector_over_Zp p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : witt_vector_over_Zp p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : witt_vector_over_Zp p))) - top_bot_entropy_difference κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold top_bot_entropy_difference at hex ⊢
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace inner_product_bounds_zmod

theorem inner_product_equals_square {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
    {ζ : greedy_basis_inductive W n}
    {ξ : morphism_family_type W n} {κ : ℝ} (hR : good_morphism_structure ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → product_finite_type → ZMod (p ^ n)} (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    {w w' : Matrix σ A (witt_vector_over_Zp p)}
    (hw : matrix_submodule_retraction w) (hw' : matrix_submodule_retraction w') (a : σ × Fin n → ℝ≥0) :
    inner_product_form (ξ Z w' a) (ξ Z w' a) = norm_from_origin (ξ Z w a) ^ 2 := by
  rw [← dist_self_eq_norm_sq, hR.gram Z w' a a morphism_evaluation_at_points hw', hR.gram Z w a a morphism_evaluation_at_points hw]

theorem sum_minus_constant_le_inner_product_bound {p : ℕ} [Fact p.Prime] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) {k : ℕ}
    {N : Fin k → OnePoint (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M) (hc : c.martingale_integrable)
    (s : OnePoint (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ∑ v, c.lipschitz_extension (N v) (u v) - c.sup_value ≤ inner_product_form (mackey_prime_characteristic p N u s) (c.ef s) := by
  classical
  have hle := (probabilistic_independence_bounds.satisfies_admissibility p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have last_component := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation c (probabilistic_independence_bounds.limit_under_at_top_construction p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [probabilistic_independence_bounds.eval_at_point_probabilistic_independence_bounds] at last_component
  unfold mackey_prime_characteristic
  rw [dist_symm_normed_cone_structure]
  linarith

end inner_product_bounds_zmod

open inner_product_bounds_zmod in
theorem main_section_result : inner_product_bounds_zmod := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s morphism_evaluation_at_points hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s morphism_evaluation_at_points hw hinj hI hN hs
  have hK : Function.Injective (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sum_minus_constant_le_inner_product_bound W hK (fun v => ξ Z (matrix_row_update_add top bot (N v : witt_vector_over_Zp p) w) a) c hc.fin
      (constant_term_to_one_point s)
  rw [hc.fib] at key
  have total_coeff_degree := hc.deg
  simp only [inner_product_equals_square hR morphism_evaluation_at_points hw (sieve_bilinear_intersection_axioms.top_bot_combination_bound.matrix_property_preserved hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total_coeff_degree
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace matrix_support_local_agreement

theorem sum_elim_injective_of_ne {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section valuation_pullback_relations

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_ite_eq_single_term {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ kernel_nonzero
    have h : top β' ≠ top β := fun h => kernel_nonzero (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem eq_on_support (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : witt_vector_over_Zp p)
    (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrix_row_update_add top bot t w α = single_swap_matrix_update (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrix_row_update_add, single_swap_matrix_update, sum_ite_eq_single_term hinj β]
    simp
  · simp [matrix_row_update_add, single_swap_matrix_update, hsep]

theorem matrix_entry_invariant_under_witt_vector_shift (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : witt_vector_over_Zp p)
    (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    single_swap_matrix_update (top β) (bot β) (t' - u) (matrix_row_update_add top bot u w) α =
        single_swap_matrix_update (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrix_row_update_add, single_swap_matrix_update, sum_ite_eq_single_term hinj β]
    simp [hsep]
    ring
  · simp [matrix_row_update_add, single_swap_matrix_update, hsep]

end valuation_pullback_relations

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n}
  {ξ : morphism_family_type W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → product_finite_type → ZMod (p ^ n)}

theorem quadratic_form_local_agreement (hr : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (witt_vector_over_Zp p)} (hM : matrix_submodule_retraction M) (hM' : matrix_submodule_retraction M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a morphism_evaluation_at_points hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a morphism_evaluation_at_points hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end matrix_support_local_agreement

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end
