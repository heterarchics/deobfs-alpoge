import Proofs.tensor_ranking_lift
import Proofs.valuation_order_ranking
set_option autoImplicit false
noncomputable section

namespace effective_complexity_bounds.K.effective_field_structure
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.arithmetical_definability fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Set
attribute [local irreducible] power_2
variable {k K σ : Type} [Field k] [Field K] {g : ℕ}
theorem uncountable_field_has_uncountably_many_elements [CharZero K] [Uncountable K] : One fun x y : K => x = y := ⟨fun _ _ => sub_eq_zero.symm, fun 𝓓 h c n => by
  have f := (zero_set_finite_degree_bound h).1
  have t : ∀ c ∉ zero_set_of_polynomial_family 𝓓, ∀ f ∈ 𝓓, f.eval c = 0 ↔ f = 0 := fun c n f m => ⟨fun e => by_contra fun o => n ⟨f, m, o, e⟩, fun e => by simp [e]⟩
  refine ⟨(zero_set_of_polynomial_family 𝓓)ᶜ, fun c' n' f m => (t c n f m).trans (t c' n' f m).symm, fun a => not_countable_univ
    (union_compl_self (zero_set_of_polynomial_family 𝓓) ▸ f.countable.union a), ?_⟩
  obtain ⟨_, ⟨m, a, rfl⟩, b⟩ := exists_mem_notMem_of_ncard_lt_ncard (t := Nat.cast '' (Finset.range ((zero_set_of_polynomial_family 𝓓).ncard + 1) : Set ℕ)) (by
    rw [ncard_image_of_injective _ Nat.cast_injective, ncard_coe_finset]; simp) f
  exact ⟨m, b, .inl ⟨m, by simpa [Nat.lt_succ_iff] using a, rfl⟩⟩⟩
theorem valuation_diff_bound {x y : K} (h : vanishing_ideal_cone_geometry g x) (h' : vanishing_ideal_cone_geometry g y) : vanishing_ideal_cone_geometry (ack 4 (g + 18)) (x - y) := by
  have l := A_iterate_increasing 4 (g + 2)
  have := bounded_add_tower_exp_and_integral_bounds (complex_ball_monotone h (by omega)) (bounded_mul_tower_exp_and_integral_bounds (int_abs_le_implies_bounded (c := -1) (R := g + 2) (by simp; omega) (by omega)) (complex_ball_monotone h' (by omega)) (by omega)) (by omega)
  rw [← Function.iterate_add_apply, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact complex_ball_monotone this (iterate_finrank_span_bound_by_ackermann _ _)
open MvPolynomial
theorem mv_poly_valuation_diff_bound {P Q : MvPolynomial σ K} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (h' : monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (ack 4 (g + 18)) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le h.1 h'.1).trans (by have := lt_ack_right 4 (g + 18); omega)), fun m => by
    rw [coeff_sub]; exact valuation_diff_bound (h.2 m) (h'.2 m)⟩
variable [Algebra k K]
theorem algebraMap_preserves_valuation {c : k} : vanishing_ideal_cone_geometry g (algebraMap k K c) ↔ vanishing_ideal_cone_geometry g c := by
  simp only [vanishing_ideal_cone_geometry, Polynomial.aeval_algebraMap_apply, map_eq_zero]
theorem mv_poly_algebraMap_preserves_valuation {P : MvPolynomial σ k} : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (map (algebraMap k K) P) ↔ monomial_product_eval_multilinear_expansion_and_weighted_bounds g P := by
  simp only [monomial_product_eval_multilinear_expansion_and_weighted_bounds, coeff_map, algebraMap_preserves_valuation, totalDegree, support_map_of_injective _ (algebraMap k K).injective]
def co (K σ : Type) [Fintype σ] : FiniteDimAlgebraicClosure.ι K (σ → K) ≃ σ := Equiv.prodPUnit σ
theorem eval_comp_ring_hom [Fintype σ] (z : σ → K) (P : MvPolynomial (FiniteDimAlgebraicClosure.ι K (σ → K)) k) : fast_growing_bounds_algebraic.ev z (map (algebraMap k K) P) = aeval z (rename (co K σ) P) := by
  rw [fast_growing_bounds_algebraic.ev, eval_map, aeval_rename]
  rfl
variable [IsAlgClosed k] [CharZero k]
theorem complex_e_root {c : K} (h : vanishing_ideal_cone_geometry g c) : c ∈ range (algebraMap k K) := by
  obtain ⟨p, o, -, -, e⟩ := h
  exact (IsAlgClosed.splits (p.map (algebraMap ℤ k))).mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 o)
    (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_map_algebraMap, e])
theorem reduction_map_lift_addMonoidHom {P : MvPolynomial σ K} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) : P ∈ range (map (algebraMap k K)) :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => let ⟨n, _, e⟩ := mem_coeffs_iff.1 m; e ▸ complex_e_root (h.2 n)
end effective_complexity_bounds.K.effective_field_structure
