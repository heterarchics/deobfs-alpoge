module

public import Proofs.fiber_count_approximation

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
open W (F)

lemma bool_to_field_eq_one_iff_circuit_complexity_encoding_2 (p : Prop) : (is_unit_of_is_unit_submodule p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma exists_unique_option_matching_bool_function (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : optional_bool, ∀ c, a c = is_unit_of_is_unit_submodule (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← bool_to_field_eq_one_iff_circuit_complexity_encoding_2 (s = some c), ← bool_to_field_eq_one_iff_circuit_complexity_encoding_2 (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma sum_option_states_equals_cardinality_bound (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → optional_bool, (is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * is_unit_of_is_unit_submodule (∀ v c, a v c = is_unit_of_is_unit_submodule (st v = some c)) : nnreal_weighted_index) =
      is_unit_of_is_unit_submodule (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => exists_unique_option_matching_bool_function (a v) (h v)
  have e : ∀ st : V → optional_bool, (∀ v c, a v c = is_unit_of_is_unit_submodule (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ _))]
  rw [sum_ite_eq_right s fun st => is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st)]
  refine prop_to_field_indicator_iff (forall_congr' fun c => ?_)
  simp only [hs _ c, bool_to_field_eq_one_iff_circuit_complexity_encoding_2]

lemma sum_option_states_decomposition [Fintype B] (σ : ℕ) (g : V → optional_bool → nnreal_weighted_index) (g' : V → (Bool ⊕ B → F) → nnreal_weighted_index)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, is_unit_of_is_unit_submodule (∀ c, b (.inl c) = is_unit_of_is_unit_submodule (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, is_unit_of_is_unit_submodule (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum_prod_distrib_finite, prod_mul_distrib, prod_ite_eq_ite_all, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [sum_option_states_equals_cardinality_bound σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma sum_split_inl_inr {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → nnreal_weighted_index) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
