module
public import Proofs.lifted_resultant_frobenius
public import Proofs.three_point_sieve

@[expose] public section

open Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds.point_satisfies_relation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.coprime_polynomial_existence spectral_character_approximation.Filter

section Closure

variable {p : ℕ} [Fact p.Prime]

theorem resultant_invariance_under_map (f g : (ZMod p)[X]) :
    max_nat_degree (f.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (g.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) = max_nat_degree f g := by
  simp only [max_nat_degree, Polynomial.natDegree_map]

theorem binary_op_commutes_with_ring_map (a b : ZMod p) :
    slope_to_one_point (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) a) (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) b) = onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (slope_to_one_point a b) := by
  unfold slope_to_one_point
  by_cases ha : a = 0
  · simp [ha, onepoint_embedding_zmodp_to_k]
  · have ha' : algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    simp [ha, ha', onepoint_embedding_zmodp_to_k, map_div₀]

theorem ring_hom_preserves_infinity : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [onepoint_embedding_zmodp_to_k]

theorem embed_finite_point (v : ZMod p) :
    onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (v : OnePoint (ZMod p)) = ((algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  simp [onepoint_embedding_zmodp_to_k]

theorem embed_commutes_mobius (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p x) = onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (reduce_modulo_place f g x) := by
  unfold lifted_one_point_eval map_poly_to_extension
  cases x with
  | infty =>
    rw [ring_hom_preserves_infinity]
    simp only [reduce_modulo_place, OnePoint.elim_infty, resultant_invariance_under_map, Polynomial.coeff_map]
    exact binary_op_commutes_with_ring_map _ _
  | coe v =>
    rw [embed_finite_point]
    simp only [reduce_modulo_place, OnePoint.elim_some, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact binary_op_commutes_with_ring_map _ _

theorem embed_commutes_resultant (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    linear_combination_at_point (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p x) (f.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (g.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) =
      (linear_combination_at_point x f g).map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  cases x with
  | infty =>
    rw [ring_hom_preserves_infinity]
    simp only [linear_combination_at_point, OnePoint.elim_infty]
  | coe v =>
    rw [embed_finite_point]
    simp only [linear_combination_at_point, OnePoint.elim_some, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]

theorem embed_commutes_derivative (D : ℕ) (q : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    boundary_weight_probabilistic_independence_bounds (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p x) D (q.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) = boundary_weight_probabilistic_independence_bounds x D q := by
  cases x with
  | infty =>
    rw [ring_hom_preserves_infinity]
    simp only [boundary_weight_probabilistic_independence_bounds, OnePoint.elim_infty, Polynomial.natDegree_map]
  | coe v =>
    rw [embed_finite_point]
    simp only [boundary_weight_probabilistic_independence_bounds, OnePoint.elim_some]
    exact (Polynomial.eq_rootMultiplicity_map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).injective v).symm

theorem fixed_point_embedded_consequences (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) (hx : reduce_modulo_place f g x = x) :
    lifted_one_point_eval f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p x) = onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p x ∧
      lifted_resultant_count f g (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p x) = boundary_weight_probabilistic_independence_bounds x (max_nat_degree f g) (linear_combination_at_point x f g) := by
  have h1 := embed_commutes_mobius f g x
  rw [hx] at h1
  refine ⟨h1, ?_⟩
  unfold lifted_resultant_count
  rw [h1]
  exact (congrArg (boundary_weight_probabilistic_independence_bounds (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p x) (max_nat_degree f g)) (embed_commutes_resultant f g x)).trans (embed_commutes_derivative _ _ x)

end Closure

section Identity

variable {k : Type} [Field k]

theorem degree_one_poly_mobius : max_nat_degree (1 : k[X]) X = 1 := by
  simp [max_nat_degree]

theorem identity_mobius_fixes_points (x : OnePoint k) : reduce_modulo_place (1 : k[X]) X x = x := by
  cases x with
  | infty => simp [reduce_modulo_place, degree_one_poly_mobius, slope_to_one_point, Polynomial.coeff_one]
  | coe v => simp [reduce_modulo_place, slope_to_one_point]

theorem identity_mobius_derivative_trivial (x : OnePoint k) : boundary_weight_probabilistic_independence_bounds x 1 (linear_combination_at_point x (1 : k[X]) X) = 1 := by
  cases x with
  | infty => simp [boundary_weight_probabilistic_independence_bounds, linear_combination_at_point]
  | coe v => simp [boundary_weight_probabilistic_independence_bounds, linear_combination_at_point, Polynomial.rootMultiplicity_X_sub_C_self]

end Identity

section indexing_map_density_and_fiber_bounds

variable {p : ℕ} [Fact p.Prime]

theorem cube_root_embedding_injective : Function.Injective fun v : Fin 3 => option_int_type.mk_word p (Q_to_B v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [option_int_type.mk_word, Q_to_B] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem left_inverse_of_cube_root (v : Fin 3) : three_point_index p (option_int_type.mk_word p (Q_to_B v)) = v := by
  have hinj := cube_root_embedding_injective (p := p)
  unfold three_point_index
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_reindex_by_cube_root {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ three_point_set_sieve_constructions p, f (three_point_index p x) = ∑ v, f v := by
  classical
  unfold three_point_set_sieve_constructions
  rw [Finset.sum_image (fun a _ b _ h => cube_root_embedding_injective h)]
  exact Finset.sum_congr rfl fun v _ => by rw [left_inverse_of_cube_root]

theorem cube_root_set_cardinality : (three_point_set_sieve_constructions p).card = 3 := by
  classical
  unfold three_point_set_sieve_constructions
  rw [Finset.card_image_of_injective _ cube_root_embedding_injective]
  simp

theorem roundtrip_cube_root_on_set {x : OnePoint (ZMod p)} (hx : x ∈ three_point_set_sieve_constructions p) : option_int_type.mk_word p (Q_to_B (three_point_index p x)) = x := by
  classical
  unfold three_point_set_sieve_constructions at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [left_inverse_of_cube_root]

theorem cube_root_image_in_set (v : Fin 3) : option_int_type.mk_word p (Q_to_B v) ∈ three_point_set_sieve_constructions p := by
  classical
  unfold three_point_set_sieve_constructions
  exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩

theorem every_point_is_cube_root (x : OnePoint (ZMod p)) : ∃ t : option_int_type, option_int_type.mk_word p t = x := by
  cases x with
  | infty => exact ⟨none, rfl⟩
  | coe k =>
    refine ⟨some ((k.val : ℕ) : ℤ), ?_⟩
    show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
    simp

end indexing_map_density_and_fiber_bounds

end spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds.point_satisfies_relation
