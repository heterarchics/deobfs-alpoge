module
public import Proofs.boolean_approximation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
open W (F)

lemma indicator_eq_one_iff (p : Prop) : (lift_equiv p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [lift_equiv, hp]

lemma bool_function_unique_option_assignment (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : optional_bool, ∀ c, a c = lift_equiv (s = some c) := by
  simp only [indep_congr_x, Bool.forall_bool, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

lemma sum_over_option_states_cardinality_bound (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → optional_bool, (lift_equiv (bounded_fiber_count_circuit_complexity_encoding σ st) * lift_equiv (∀ v c, a v c = lift_equiv (st v = some c)) : p_adic_condition) =
      lift_equiv (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => bool_function_unique_option_assignment (a v) (h v)
  have key : ∀ st : V → optional_bool, (∀ v c, a v c = lift_equiv (st v = some c)) ↔ st = s := fun st =>
    ⟨fun H => funext fun v => hu v _ (H v), by rintro rfl; exact hs⟩
  simp_rw [prop_to_field_indicator_iff (key _), mul_comm (lift_equiv (bounded_fiber_count_circuit_complexity_encoding σ _) : p_adic_condition), indicator_delta_right]
  refine prop_to_field_indicator_iff (forall_congr' fun c => ?_)
  simp_rw [hs, indicator_eq_one_iff]

lemma sum_reindex_with_sum_type [Fintype B] (σ : ℕ) (g : V → optional_bool → p_adic_condition) (g' : V → (Bool ⊕ B → F) → p_adic_condition)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, lift_equiv (∀ c, b (.inl c) = lift_equiv (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → optional_bool, lift_equiv (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, lift_equiv (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  calc ∑ st : V → optional_bool, lift_equiv (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ v, g v (st v)
      = ∑ st : V → optional_bool, ∑ β : V → Bool ⊕ B → F,
          lift_equiv (bounded_fiber_count_circuit_complexity_encoding σ st) * lift_equiv (∀ v c, β v (.inl c) = lift_equiv (st v = some c)) * ∏ v, g' v (β v) := by
        refine sum_congr rfl fun st _ => ?_
        simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, indicator_prod_eq_forall, mul_assoc]
    _ = ∑ β : V → Bool ⊕ B → F, (∑ st : V → optional_bool,
          lift_equiv (bounded_fiber_count_circuit_complexity_encoding σ st) * lift_equiv (∀ v c, β v (.inl c) = lift_equiv (st v = some c))) * ∏ v, g' v (β v) := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun β _ => ?_
        by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
        · exact congrArg (· * _) (sum_over_option_states_cardinality_bound σ (fun v c => β v (.inl c)) hb)
        · push Not at hb
          obtain ⟨v, h1, h2⟩ := hb
          rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma sum_split_sum_type_circuit_complexity_encoding_3 {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → p_adic_condition) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  let e : (Q → R ⊕ U × C → F) ≃ (Q → R → F) × (Q × U → C → F) :=
    { toFun := fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b)))
      invFun := fun p q => Sum.elim (p.1 q) fun x => p.2 (q, x.1) x.2
      left_inv := fun ω => by funext q x; rcases x with r | ⟨u, c⟩ <;> rfl
      right_inv := fun p => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ω => rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding
