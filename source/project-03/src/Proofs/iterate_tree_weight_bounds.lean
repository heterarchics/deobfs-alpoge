module
public import Proofs.bounded_model_cocycle
public import Proofs.weight_index_construction
import all Proofs.weight_index_construction

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section Size
variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b g r m : ℕ}
include hG

private theorem rm_plus_one_iterate_bound (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : r * m + 1 ≤ G^[i + 2] b :=
  hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le hr hm)

private theorem iterate_bound_linear_recurrence_and_polynomial_bounds_2 (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : four_rm_plus_one_minus_one r m ≤ G^[i + 3] b :=
  hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i) (by norm_num)) (rm_plus_one_iterate_bound hG hr hm))

private theorem iterate_bound_linear_recurrence_and_polynomial_bounds_3 (hm : m ≤ G^[i] b) : four_m_plus_two m ≤ G^[i + 4] b :=
  hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i) (x := 4) (by norm_num)) (hG.up hm (by omega)))
    (hG.iterate_bound_1000 (i := i + 1) (x := 2) (by norm_num))

private theorem linear_product_iterate_bound (hg : g ≤ G^[i] b) (hm : m ≤ G^[i] b) : (8 * g - 8) * m ≤ G^[i + 4] b :=
  hG.dual_scalar_mul_le (eight_g_minus_eight_bound hG hg) (hG.up hm (by omega))

private theorem iterate_bound_linear_recurrence_and_polynomial_bounds_4 (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    triple_m_plus_genus_term g r m ≤ G^[i + 6] b := by
  have h₃ : 3 * m + 2 ≤ G^[i + 4] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i) (x := 3) (by norm_num)) (hG.up hm (by omega)))
      (hG.iterate_bound_1000 (i := i + 1) (x := 2) (by norm_num))
  have hp : (8 * g - 8) * m * (r * m + 1) ≤ G^[i + 5] b :=
    hG.dual_scalar_mul_le (linear_product_iterate_bound hG hg hm) (hG.up (rm_plus_one_iterate_bound hG hr hm) (by omega))
  exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up h₃ (by omega)) hp

private theorem four_iterate_bound (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    4 * triple_m_plus_genus_term g r m ≤ G^[i + 7] b :=
  hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 4) (by norm_num)) (iterate_bound_linear_recurrence_and_polynomial_bounds_4 hG hg hr hm)

private theorem tree_weight_bound_iterated {Γ : Type} (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (t : index_type_for_construction_g g Γ r m) : weight_function_on_index t ≤ G^[i + 7] b := by
  rcases t with _ | k | _ | _ | _ | ⟨j, l, e⟩
  · show 4 ≤ G^[i + 7] b
    exact hG.iterate_bound_1000 (i := i + 5) (by norm_num)
  · show k.1.1 ≤ G^[i + 7] b
    exact hG.up (exp_decay_monotone_bound hG hg k.1) (by omega)
  · show 40 ≤ G^[i + 7] b
    exact hG.iterate_bound_1000 (i := i + 5) (by norm_num)
  · show four_rm_plus_one_minus_one r m ≤ G^[i + 7] b
    exact hG.up (iterate_bound_linear_recurrence_and_polynomial_bounds_2 hG hr hm) (by omega)
  · show 4 * triple_m_plus_genus_term g r m ≤ G^[i + 7] b
    exact four_iterate_bound hG hg hr hm
  · have he : e.1 + 1 ≤ G^[i + 4] b := (Nat.succ_le_of_lt e.2).trans (linear_product_iterate_bound hG hg hm)
    fin_cases j
    · show four_m_plus_two m ≤ G^[i + 7] b
      exact hG.up (iterate_bound_linear_recurrence_and_polynomial_bounds_3 hG hm) (by omega)
    · show four_m_plus_two m + (e.1 + 1) * four_rm_plus_one_minus_one r m ≤ G^[i + 7] b
      exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (iterate_bound_linear_recurrence_and_polynomial_bounds_3 hG hm) (by omega))
        (hG.dual_scalar_mul_le he (hG.up (iterate_bound_linear_recurrence_and_polynomial_bounds_2 hG hr hm) (by omega)))) (by omega)
    · show difference_of_triple_terms g r m e.1 ≤ G^[i + 7] b
      exact hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (four_iterate_bound hG hg hr hm))

private theorem tree_cardinality_bound_iterated {Γ : Type} (hg : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm : m ≤ G^[i] b) : Nat.card (index_type_for_construction_g g Γ r m) ≤ G^[i + 12] b := by
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 2] b := hG.fin_card_le_iterated_growth (hG.iterate_bound_1000 (i := i) (by norm_num))
  have hr' : Nat.card (Fin r) ≤ G^[i + 4] b := hG.fin_card_le_iterated_growth (hG.up hr (by omega))
  have hA : Nat.card (Γ × Fin 3) ≤ G^[i + 3] b := hG.prod_card_le_iterated_growth (hG.up hΓ (by omega)) h₃
  have hE : Nat.card (Fin ((8 * g - 8) * m)) ≤ G^[i + 4] b := hG.fin_card_le_iterated_growth (linear_product_iterate_bound hG hg hm)
  have hF : Nat.card (Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 6] b :=
    hG.prod_card_le_iterated_growth (hG.up h₃ (by omega)) (hG.prod_card_le_iterated_growth hr' hE)
  have hC : Nat.card (Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 7] b :=
    hG.sum_type_card_le_iterated_growth (hG.up hr' (by omega)) hF
  have hU : Nat.card (Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 8] b :=
    hG.sum_type_card_le_iterated_growth (hG.unit_card_le_iterated_growth_instance (i := i + 6)) hC
  have h₂ : Nat.card (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 9] b :=
    hG.sum_type_card_le_iterated_growth (hG.fin_card_le_iterated_growth (hG.iterate_bound_1000 (i := i + 6) (by norm_num))) hU
  have hB : Nat.card (fiber_index_type g ⊕ Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤
      G^[i + 11] b :=
    hG.sum_type_card_le_iterated_growth (fiber_index_type_card_bound hG hg) (hG.up h₂ (by omega))
  exact hG.sum_type_card_le_iterated_growth (hG.up hA (by omega)) hB

end Size
theorem main_existence_theorem_linear_recurrence_and_polynomial_bounds_4 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ]
    (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) (hg' : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm' : m ≤ G^[i] b) :
    ∃ (poly_degree_bound_structure : Type) (_ : Fintype poly_degree_bound_structure) (wt : poly_degree_bound_structure → ℕ) (conditional_weight_pos : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → poly_degree_bound_structure)
      (weight_eq_four : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → poly_degree_bound_structure) (wt_inf_eq : ∀ j, wt (inf j) = 40)
      (β : tower_data_linear_recurrence_and_polynomial_bounds ⟨g, hg, Γ, base, poly_degree_bound_structure, wt, conditional_weight_pos, sec, weight_eq_four, inf, wt_inf_eq⟩) (basis : fiber_index_type g → poly_degree_bound_structure)
      (wt_basis_eq_index : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        graph_data_with_weight_condition.admissible_data_condition_linear_recurrence_and_polynomial_bounds ⟨⟨g, hg, Γ, base, poly_degree_bound_structure, wt, conditional_weight_pos, sec, weight_eq_four, inf, wt_inf_eq⟩, β, basis, wt_basis_eq_index⟩ ∧
        graph_data_with_weight_condition.model_bounded ⟨⟨g, hg, Γ, base, poly_degree_bound_structure, wt, conditional_weight_pos, sec, weight_eq_four, inf, wt_inf_eq⟩, β, basis, wt_basis_eq_index⟩
          (G^[i + 30] b) := by
  classical
  let σ : hyperbolic_graph_data := ⟨g, hg, Γ, base, index_type_for_construction_g g Γ r m, weight_function_on_index, weight_positivity, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : tower_data_linear_recurrence_and_polynomial_bounds σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := triple_m_plus_genus_term g r m
      eta := .inr (.inr (.inr (.inl ())))
      wt_eta_eq := by change four_rm_plus_one_minus_one r m + 1 = _; unfold four_rm_plus_one_minus_one; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      weight_zero_below_threshold := fun _ _ => rfl
      poly_degree_bound_3 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      weight_eq_four_m := fun _ => rfl
      poly_degree_bound_2 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      weight_sum_eq := fun _ e => (difference_bounds_and_identity e.2).2 }
  have aux : ∀ l, β.index_to_element_map l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  have size : graph_data_with_weight_condition.model_bounded ⟨σ, β, fun i => .inr (.inl i), fun _ => rfl⟩ (G^[i + 30] b) :=
    ⟨⟨hG.up hg' (by omega), hG.up hΓ (by omega), hG.up (tree_cardinality_bound_iterated hG hg' hΓ hr hm') (by omega),
        fun t => hG.up (tree_weight_bound_iterated hG hg' hr hm' t) (by omega)⟩,
      ⟨hG.up hr (by omega), hG.up hm' (by omega), hG.up (rm_plus_one_iterate_bound hG hr hm') (by omega),
        hG.up (iterate_bound_linear_recurrence_and_polynomial_bounds_4 hG hg' hr hm') (by omega)⟩⟩
  refine ⟨σ.poly_degree_bound_structure, σ.h_weight_4, σ.wt, σ.conditional_weight_pos, σ.s, σ.weight_eq_four, σ.inf, σ.wt_inf_eq, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (difference_bounds_and_identity e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩, size⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
