module

public import Proofs.integer_representable_equivalence

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.pointed_stalk_hom

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def one_2 (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : one_2 V ≠ 0 := fun h => by simpa [one_2] using congrFun h fun _ => ()

theorem product_expansion_is_multilinear [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    approximation_data_structure_inner_product_convergence S (constant_on_finset_indicator (A := A) (univ : Finset V)) := by
  have hS : S = ∑ a, fun z : ∀ v, X v => ∏ v, α a v (z v) := funext fun z => by simp [h]
  rw [hS]
  refine (approximation_data_structure_inner_product_convergence.G_sum fun a => approximation_data_structure_inner_product_convergence.product_equiv_nonzero (α a) (one_ne_zero' (V := V))).trans ?_
  exact approximation_data_structure_inner_product_convergence.sub' (fun _ x => x.1) fun x => by simp [kronecker_2, one_2]

theorem push_preserves_multilinear_multilinear_evaluation_2 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    approximation_data_structure_inner_product_convergence (push h (constant_on_finset_indicator (A := Bool) (univ : Finset V))) (constant_on_finset_indicator (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty V' := ⟨h v₀⟩
  refine product_expansion_is_multilinear (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b : Bool, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v ratio_le_sum_cross => ratio_le_sum_cross ▸ H v⟩
  simp only [Fintype.prod_boole, key, push, constant_on_finset_indicator, mem_univ, forall_const]
  rw [Fintype.sum_eq_single (z (h v₀) v₀)]
  · exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl
  · exact fun b hb => ite_eq_right fun H => hb (H v₀).symm

theorem mixed_product_multilinear (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    approximation_data_structure_inner_product_convergence (fun z : ∀ v, Fin n → X v => (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (kronecker_2 (power_sum_product_bound k S) (power_sum_product_bound (n - k) T)) := by
  have hc : sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hs]
  refine approximation_data_structure_inner_product_convergence.sub' (fun _ x => (fun j => x ((s.equivFinOfCardEq hs).symm j),
    fun j => x ((sᶜ.equivFinOfCardEq hc).symm j))) fun z => ?_
  simp only [kronecker_2, power_sum_product_bound]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ, ← (s.equivFinOfCardEq hs).symm.prod_comp,
    ← (sᶜ.equivFinOfCardEq hc).symm.prod_comp]

theorem sum_decomposition_multilinear [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, power_sum_product_bound n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      approximation_data_structure_inner_product_convergence (W k) (kronecker_2 (constant_on_finset_indicator (A := powersetCard k (univ : Finset (Fin n))) univ) (kronecker_2 (power_sum_product_bound k S) (power_sum_product_bound (n - k) T))) := by
  refine ⟨fun k => ∑ s : powersetCard k (univ : Finset (Fin n)),
    fun z => (∏ i ∈ s.1, S fun v => z v i) * ∏ i ∈ s.1ᶜ, T fun v => z v i, funext fun z => ?_,
    fun k => approximation_data_structure_inner_product_convergence.G_sum fun s => mixed_product_multilinear S T s.1 (mem_powersetCard.1 s.2).2⟩
  simp only [power_sum_product_bound, Pi.add_apply, Finset.sum_apply]
  rw [prod_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_coe_sort]
  simp only [compl_eq_univ_sdiff]

omit [Fintype V] in
theorem indicator_pair_eq_delta {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    constant_on_finset_indicator {u, v} z = if z u = z v then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and, and_true]
  exact ⟨fun H => H.1, fun H => ⟨H, H.symm⟩⟩

omit [Fintype V] in
theorem product_indicator_decomposition {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    edge_indicator en A = indexed_mul (X := fun e _ => A e) fun e => constant_on_finset_indicator (A := A e) {en e false, en e true} := by
  funext z
  simp only [edge_indicator, indexed_mul, indicator_pair_eq_delta, Fintype.prod_boole]

theorem nonpos_of_n_times_bounded {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact absurd (h n) (not_le.2 ((div_lt_iff₀ (not_le.1 ha)).1 hn))

end entropy_decomposition_determinant.pointed_stalk_hom
