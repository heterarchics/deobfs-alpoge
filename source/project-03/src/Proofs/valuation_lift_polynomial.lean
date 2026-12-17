module
public import Proofs.encard_iterate_bounds
public import Proofs.bounded_model_cocycle
public import Proofs.trivial_size_measure

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R S : Type} [CommRing R] [CommRing S]

def subadditive_monotone_functional.is_approximately_pth_power (ν : subadditive_monotone_functional R) (ρ : R →+* S) (Z : Set S) : Prop := ∀ z ∈ Z, ∃ r, ν.size r ≤ 1 ∧ ρ r = z

private theorem lift_polynomial_coeffwise (ν : subadditive_monotone_functional R) (ρ : R →+* S) {q : S[X]} {c : ℕ}
    (h : ∀ k, ∃ r, ν.size r ≤ c ∧ ρ r = q.coeff k) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.poly_height_instance.size q₀ ≤ q.natDegree + c := by
  choose r hr hρ using h
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), monomial k (r k), ?_, ?_⟩
  · rw [Polynomial.map_sum]
    simp only [map_monomial, hρ]
    exact (q.as_sum_range' _ (Nat.lt_succ_self _)).symm
  · refine ν.height_le_degree_plus_coeff_bound ?_ fun k => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · exact hr k
      · rw [ν.size_zero]
        exact Nat.zero_le _

namespace subadditive_monotone_functional.is_approximately_pth_power

variable {ν : subadditive_monotone_functional R} {ρ : R →+* S} {Z W : Set S}

theorem mono (h : ν.is_approximately_pth_power ρ Z) (hW : W ⊆ Z) : ν.is_approximately_pth_power ρ W :=
  fun z hz => h z (hW hz)

variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

theorem sorted_enumeration_surjective (h : ν.is_approximately_pth_power ρ Z) {z : S} (hz : z ∈ Z) : ∃ r, ρ r = z ∧ ν.size r ≤ G^[i + 5] b := by
  obtain ⟨r, hr, e⟩ := h z hz
  exact ⟨r, e, hr.trans (hG.lam_ge_1 (i := i + 4))⟩

theorem ghost_is_polynomial_aeval {q : S[X]} (h : ν.is_approximately_pth_power ρ (coeff_range q)) (hq : (trivial_size_measure S).poly_height_instance.size q ≤ G^[i] b) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.poly_height_instance.size q₀ ≤ G^[i + 5] b := by
  obtain ⟨q₀, e, hs⟩ := lift_polynomial_coeffwise ν ρ fun k => h _ (Set.mem_range_self k)
  rw [trivial_poly_size_eq_natDegree] at hq
  exact ⟨q₀, e, hs.trans (hG.up (hG.iterate_succ_strict_growth hq) (by omega))⟩

theorem basis_change_preserves_F {q : S[X][Y]} (h : ν.is_approximately_pth_power ρ (bivariate_coeff_range q)) (hq : (trivial_size_measure S).half_module.size q ≤ G^[i] b) :
    ∃ q₀ : R[X][Y], q₀.map (mapRingHom ρ) = q ∧ ν.half_module.size q₀ ≤ G^[i + 5] b := by
  have hc : ∀ j, ∃ p : R[X], ν.poly_height_instance.size p ≤ G^[i + 2] b ∧ mapRingHom ρ p = q.coeff j := by
    intro j
    obtain ⟨p, e, hp⟩ := lift_polynomial_coeffwise ν ρ (q := q.coeff j) fun k => h _ ⟨(k, j), rfl⟩
    refine ⟨p, hp.trans ?_, by rw [coe_mapRingHom, e]⟩
    have h₁ := (trivial_size_measure S).poly_height_instance.coeff_bound_via_house hG hq j
    rw [trivial_poly_size_eq_natDegree] at h₁
    exact hG.iterate_succ_strict_growth h₁
  obtain ⟨q₀, e, hs⟩ := lift_polynomial_coeffwise ν.poly_height_instance (mapRingHom ρ) hc
  refine ⟨q₀, e, hs.trans ?_⟩
  have h₂ : q.natDegree ≤ G^[i] b := (trivial_size_measure S).poly_height_instance.natDegree_bounded_by_family hG hq
  exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up h₂ (by omega)) le_rfl) (by omega)

end subadditive_monotone_functional.is_approximately_pth_power

variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition}
include hG

theorem coefficient_data.model_bounded.lift_tower_step {t : coefficient_data s S} (ht : t.model_bounded (trivial_size_measure S) (G^[i] b))
    (hs : s.model_bounded (G^[i] b)) : ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : subadditive_monotone_functional R) (ρ : R →+* S), ν.is_approximately_pth_power ρ Z →
        ∃ t₀ : coefficient_data s R, t₀.pair_data_map ρ = t ∧ t₀.model_bounded ν (G^[i + 5] b) := by
  refine ⟨Set.range t.core ∪ Set.range t.branch ∪
      Set.range (fun p : Σ k : valuation_subring_structure s.σ.g, Fin (fiber_dim_formula s.σ.g k.1) × bounded_degree_index (k.1 * s.σ.degree_param_map_ring_hom_group ^ 2) =>
        t.left p.1 p.2.1 p.2.2) ∪ {t.U, t.h_coefficient_2, t.q, t.computable_inv_computable_function_closure_2} ∪
      ⋃ η, bivariate_coeff_range (t.coefficient_def η) ∪ coeff_range (t.denom η) ∪ coeff_range (t.poly_coeff_map η), ?_, ?_⟩
  · have hA := hG.encard_range_fin_le (hs.model.card_sigma_bound_size_bound_group hG) t.core
    have hB := hG.encard_range_fin_le (hG.up (hs.branch.card_beta_bound hG) (by omega : i + 3 ≤ i + 16)) t.branch
    have hg := hs.model.genus_2
    have hp := hs.model.degree_param_bound hG
    have hL : Nat.card (Σ k : valuation_subring_structure s.σ.g, Fin (fiber_dim_formula s.σ.g k.1) × bounded_degree_index (k.1 * s.σ.degree_param_map_ring_hom_group ^ 2)) ≤
        G^[i + 16] b := by
      refine hG.up (hG.sigma_card_le_iterated_growth (hG.up (valuation_subring_cardinality_iterate_upper_bound hG hg) (by omega : i + 6 ≤ i + 10)) fun k => ?_)
        (by omega)
      have hk := exp_decay_monotone_bound hG hg k
      have hd : k.1 * s.σ.degree_param_map_ring_hom_group ^ 2 ≤ G^[i + 6] b :=
        hG.dual_scalar_mul_le (hG.up hk (by omega))
          (hG.two_pow_q_le_C (hG.up hp (by omega)) (show 2 ≤ G^[i + 4] b from hG.iterate_bound_1000 (by norm_num)))
      exact hG.prod_card_le_iterated_growth (hG.fin_card_le_iterated_growth (hG.up (fiber_dim_formula_iterate_upper_bound hG (i := i + 5) (hG.up hg (by omega)) hk)
        (by omega))) (hG.up (hG.finite_type_cardinality_bound hd) (by omega))
    have hC := hG.encard_range_fin_le hL fun p => t.left p.1 p.2.1 p.2.2
    have hD : ({t.U, t.h_coefficient_2, t.q, t.computable_inv_computable_function_closure_2} : Set S).encard ≤ (G^[i + 4] b : ℕ) :=
      hG.encard_insert_iterate_bound _ (hG.encard_insert_iterate_bound _ (hG.encard_insert_iterate_bound _ (hG.encard_singleton_iterate_bound (i := i) _)))
    have hE : (⋃ η, bivariate_coeff_range (t.coefficient_def η) ∪ coeff_range (t.denom η) ∪ coeff_range (t.poly_coeff_map η)).encard ≤
        (G^[i + 8] b : ℕ) := by
      refine hG.encard_iUnion_finite_bound (hG.up (hs.extended_vertex_type_card_bound hG) (by omega)) fun η => ?_
      refine hG.encard_union_iterate_bound (hG.encard_union_iterate_bound ((trivial_size_measure S).encard_poly_bivariate_bound hG (ht.coefficient_def η))
        (hG.encard_monotone_iterate_bound ((trivial_size_measure S).encard_poly_univariate_bound hG (ht.denom η)) (by omega))) ?_
      exact hG.encard_monotone_iterate_bound ((trivial_size_measure S).encard_poly_univariate_bound hG (ht.poly_coeff_map η)) (by omega)
    have h₁ := hG.encard_union_iterate_bound hA hB
    have h₂ := hG.encard_union_iterate_bound h₁ (hG.encard_monotone_iterate_bound hC (by omega))
    have h₃ := hG.encard_union_iterate_bound h₂ (hG.encard_monotone_iterate_bound hD (by omega))
    exact hG.encard_monotone_iterate_bound (hG.encard_union_iterate_bound h₃ (hG.encard_monotone_iterate_bound hE (by omega))) (by omega)
  intro R _ ν ρ hρ
  choose core construction_bound core_witness using fun l => hρ (t.core l) (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))
  choose branch h_branch h_branch_choice using fun l => hρ (t.branch l) (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
  choose left hleft h_left_bound using fun k a c => hρ (t.left k a c) (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))
  obtain ⟨U, hU, nat_equiv_unit_finsupp⟩ := hρ t.U (Or.inl (Or.inr (Or.inl rfl)))
  obtain ⟨h_coefficient_2, hUinv, rho_prop⟩ := hρ t.h_coefficient_2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨q, hq, eq⟩ := hρ t.q (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨computable_inv_computable_function_closure_2, h_q_inv_le_j, closure_bound⟩ := hρ t.computable_inv_computable_function_closure_2 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  choose cof h_coeff h_product_bound_4 using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩)).basis_change_preserves_F hG (ht.coefficient_def η)
  choose den h_denominator hden using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩)).ghost_is_polynomial_aeval hG (ht.denom η)
  choose leaf_2 h_leaf_witness hwit using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩)).ghost_is_polynomial_aeval hG (ht.poly_coeff_map η)
  have h₁ : 1 ≤ G^[i + 5] b := hG.lam_ge_1 (i := i + 4)
  refine ⟨⟨core, branch, left, U, h_coefficient_2, q, computable_inv_computable_function_closure_2, cof, den, leaf_2, t.degree_bound_3⟩, ?_, ?_⟩
  · simp only [coefficient_data.pair_data_map, core_witness, h_branch_choice, h_left_bound, nat_equiv_unit_finsupp, rho_prop, eq, closure_bound, h_coeff, h_denominator, h_leaf_witness]
  · exact ⟨fun l => (construction_bound l).trans h₁, fun l => (h_branch l).trans h₁, fun k a c => (hleft k a c).trans h₁,
      hU.trans h₁, hUinv.trans h₁, hq.trans h₁, h_q_inv_le_j.trans h₁, h_product_bound_4, hden, hwit,
      fun η => hG.up (ht.degree_bound_3 η) (by omega)⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
