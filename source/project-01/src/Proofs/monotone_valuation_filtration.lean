import Proofs.ball_containment_valuation
set_option autoImplicit false

namespace hilbert_function_degree_bounds.C.approximation_maps_construction
open MvPolynomial bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

theorem prime_subgroup : bounded_complexity_polynomial_closure where
  mono h := fun ⟨R, b, e⟩ => ⟨R, monotone_in_degree_ball_containment_valuation_properties h b, e⟩
  var t := ⟨X (.inl t), X_degree_one _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  par j := ⟨X (.inr j), X_degree_one _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  one := ⟨1, valuation_one_ball_containment_valuation_properties, fun _ _ _ => (map_one _).symm⟩
  sub := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R - R', valuation_sub_ball_containment_valuation_properties b b', fun Ω _ c => by rw [map_sub, ← e, ← e']⟩
  mul := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R * R', valuation_mul_ball_containment_valuation_properties b b', fun Ω _ c => by rw [map_mul, ← e, ← e']⟩
  pow k := fun ⟨R, b, e⟩ => ⟨R ^ k, valuation_pow_ball_containment_valuation_properties b k, fun Ω _ c => by rw [map_pow, ← e]⟩
  sum h := by
    choose R b e using h
    exact ⟨∑ i, R i, (valuation_finsum_finprod b).1, fun Ω _ c => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => e i Ω c⟩
  det h := by
    choose R b e using h
    exact ⟨(Matrix.of R).det, valuation_matrix_det_ball_containment_valuation_properties b, fun Ω _ c => by
      rw [AlgHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun i j => e i j Ω c)⟩
  bind := fun {γ τ τ' g g' p q} ⟨R, b, e⟩ h => by
    choose Q d f using h
    refine ⟨aeval (Sum.elim Q fun j => X (.inr j)) R, monotone_in_degree_ball_containment_valuation_properties (le_of_eq (by ring)) (valuation_aeval_ball_containment_valuation_properties (g' := g' + 1) b ?_), fun Ω _ c => ?_⟩
    · rintro (t | j)
      exacts [monotone_in_degree_ball_containment_valuation_properties (Nat.le_succ _) (d t), monotone_in_degree_ball_containment_valuation_properties (Nat.le_add_left _ _) (X_degree_one _)]
    · simp only [e, f]
      exact bind_aeval_composition c Q R
  main_result_6_2 := fun {γ N e} j => by
    refine ⟨∑ μ, X (.inr (j μ)) * if ∑ i, (μ i : ℕ) = e then ∏ i, X (.inl i) ^ (μ i : ℕ) else 0,
      monotone_in_degree_ball_containment_valuation_properties ?_ (valuation_finsum_finprod (g := 1 + (N + 1) * e) fun μ => valuation_mul_ball_containment_valuation_properties (X_degree_one _) ?_).1, fun Ω _ c => ?_⟩
    · have a : 1 + (N + 1) * e ≤ (e + 1) ^ (N + 1) := by
        have := one_add_mul_le_pow (a := (e : ℤ)) (by omega) (N + 1)
        rw [add_comm e]; exact_mod_cast this
      have b : (e + 1) ^ (N + 1) ≤ (e + 2) ^ (N + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ (e + 2), mul_add]
      omega
    · split_ifs
      · have := (valuation_finsum_finprod (g := e) fun i : Fin (N + 1) => monotone_in_degree_ball_containment_valuation_properties (by have := (μ i).2; omega)
          (valuation_pow_ball_containment_valuation_properties (X_degree_one (Sum.inl i : Fin (N + 1) ⊕ γ)) (μ i))).2
        rwa [Fintype.card_fin] at this
      · exact busemann_b_zero_left
    · rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, aeval_X, smul_eq_C_mul, height_chain_conjectures.extended_model]
      split_ifs
      · simp only [map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      · rw [map_zero, mul_zero, mul_zero]

end hilbert_function_degree_bounds.C.approximation_maps_construction
