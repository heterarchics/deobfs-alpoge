module

public import Proofs.integer_representable_equivalence

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.valuation_data_diophantine_approximation_framework_2

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def one_2 (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : one_2 V ≠ 0 :=
  fun h => by simpa [one_2] using congrFun h fun _ => ()

theorem product_function_is_multilinear [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    approximation_data_structure_inner_product_convergence S (of_finset_x (A := A) (univ : Finset V)) := by
  rw [show S = ∑ a, fun x => ∏ v, α a v (x v) from
    funext fun z => by simp [h, Finset.sum_apply]]
  exact (approximation_data_structure_inner_product_convergence.height_sum_le_bounded_arithmetic_instances_3 (T := one_2 V) fun a => approximation_data_structure_inner_product_convergence.product_equiv_nonzero (α a) one_ne_zero').trans
    (approximation_data_structure_inner_product_convergence.sub' (fun _ x => x.1) fun z => by simp [proj_second_component, one_2])

theorem push_preserves_multilinear_multilinear_evaluation_3 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    approximation_data_structure_inner_product_convergence (push h (of_finset_x (A := Bool) (univ : Finset V)))
      (of_finset_x (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  haveI : Nonempty V' := ⟨h v₀⟩
  refine product_function_is_multilinear (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v boolean_component_weight => boolean_component_weight ▸ H v⟩
  simp only [push, of_finset_x, Fintype.prod_boole, key, mem_univ, true_implies]
  rw [sum_eq_single (z (h v₀) v₀) (fun b _ hb => if_neg fun H => hb (H v₀).symm) (by simp)]
  exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl

theorem product_split_multilinear (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    approximation_data_structure_inner_product_convergence (fun z : ∀ v, Fin n → X v =>
                                                           (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (proj_second_component (nat_poly_bound_growth_bound_predicates k S) (nat_poly_bound_growth_bound_predicates (n - k) T)) := by
  let twisted_eval_hom := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let e_map_i_idempotent := (Fintype.equivFinOfCardEq ((Fintype.card_coe sᶜ).trans
    (by rw [card_compl, Fintype.card_fin, hs]))).symm
  refine approximation_data_structure_inner_product_convergence.sub' (fun v x => (fun j => x (twisted_eval_hom j), fun j => x (e_map_i_idempotent j))) fun z => ?_
  simp only [proj_second_component, nat_poly_bound_growth_bound_predicates]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1 <;> exact (Equiv.prod_comp _ _).symm

theorem sum_multilinear_decomposition [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, nat_poly_bound_growth_bound_predicates n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      approximation_data_structure_inner_product_convergence (W k) (proj_second_component (of_finset_x (A := powersetCard k (univ : Finset (Fin n))) univ)
        (proj_second_component (nat_poly_bound_growth_bound_predicates k S) (nat_poly_bound_growth_bound_predicates (n - k) T))) := by
  refine ⟨fun k => ∑ t : powersetCard k (univ : Finset (Fin n)), fun z =>
    (∏ i ∈ t.1, S fun v => z v i) * ∏ i ∈ t.1ᶜ, T fun v => z v i, ?_, fun k =>
    approximation_data_structure_inner_product_convergence.height_sum_le_bounded_arithmetic_instances_3 fun t => product_split_multilinear S T t.1 (mem_powersetCard.1 t.2).2⟩
  funext z
  simp only [nat_poly_bound_growth_bound_predicates, Pi.add_apply, Finset.sum_apply, prod_add, sum_powerset, card_univ,
    Fintype.card_fin, compl_eq_univ_sdiff]
  exact sum_congr rfl fun k _ => (sum_coe_sort _ _).symm

omit [Fintype V] in
theorem pair_two_element_eq_indicator {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    of_finset_x {u, v} z = if z u = z v then 1 else 0 := by
  by_cases h : z u = z v
  · simp [of_finset_x, h]
  · simp [of_finset_x, h, Ne.symm h]

omit [Fintype V] in
theorem edge_product_decomposition {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    edge_indicator en A =
      indexed_mul (X := fun e _ => A e) fun e => of_finset_x (A := A e) {en e false, en e true} := by
  funext z; simp only [edge_indicator, indexed_mul, pair_two_element_eq_indicator, Fintype.prod_boole]

theorem le_of_mul_le_all {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact (h n).not_gt ((div_lt_iff₀ (not_le.1 ha)).1 hn)

end entropy_decomposition_determinant.valuation_data_diophantine_approximation_framework_2
