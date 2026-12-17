module

public import Proofs.local_consistency_domain
public import Proofs.approximation_circuit_encoding
public import Proofs.bounded_approximation_property

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def complex_uncountable (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma product_decomposition_by_row_sd_b (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (four_element_index row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, four_element_index] <;> ring

def tensor_balance_indicator (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma cut_int_vector_index_evaluation (row sd b c : Bool) (cut int : Bool → V) :
    tensor_balance_indicator row cut int (branch_index_selector (four_element_index row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_decomposition_by_cut_int [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (tensor_balance_indicator row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => tensor_balance_indicator row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (branch_index_selector (four_element_index row false !t) !row),
    fun sd => u (branch_index_selector (four_element_index row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [cut_int_vector_index_evaluation]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma sum_reindex_option_product {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma sum_restriction_via_bijection {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (dual_anticommuting_system : O → Prop)
    (h : card {o // dual_anticommuting_system o} = card M) : ∃ reindex_multiset_element : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ dual_anticommuting_system o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (reindex_multiset_element o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : dual_anticommuting_system o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : dual_anticommuting_system o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra kernel_nonzero
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : dual_anticommuting_system o
    · simp [c]
    · simp [c, hf z kernel_nonzero o c]

lemma product_sum_swap_disjoint_support {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have matrix_rank_and_entry_bound_circuit_complexity_encoding_2 : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (matrix_rank_and_entry_bound_circuit_complexity_encoding_2 c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => matrix_rank_and_entry_bound_circuit_complexity_encoding_2 c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → boolean_formula l) → main_structure_valuation_derivation_bounds_2}

def decomposable_predicate (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → boolean_formula l) → main_structure_valuation_derivation_bounds_2) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → boolean_formula l) → main_structure_valuation_derivation_bounds_2, (∀ sd, bounded_approximation_property D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (four_element_index row sd p.1) p.2) θ)

lemma decomposable_predicate.mono {s' : ℕ} (h : decomposable_predicate D j s row M ψ) (hs : s ≤ s') : decomposable_predicate D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma decomposable_predicate.multivariate_eval (h : decomposable_predicate D j s row M ψ) :
    bounded_approximation_property D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → boolean_formula l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (four_element_index row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact is_projection.block_to_move _)
  exact ((bounded_approximation_property.finset_prod_x side).growth_bound_finset_sum.mono (by simp)).congr fun a => h2 _

lemma decomposable_predicate.decomposable_from_bounded_card8 (h : bounded_approximation_property D j s fun a : Fin 4 × Fin 4 → boolean_formula l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    decomposable_predicate D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    complex_uncountable row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (ite_one_zero (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => is_projection.block_to_move _).mono (by omega)
    · exact (bounded_approximation_property.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_ite_eq_right]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, complex_uncountable, four_element_index]

abbrev message_type := Option (Fin 4 ⊕ Bool × Fin 5)
def option_elim_selector {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : message_type → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def decomposable_sum_product_formula (B : Fin 4 → (message_type → boolean_formula l) → main_structure_valuation_derivation_bounds_2) (x : Fin 4 → Fin 4 → boolean_formula l) : main_structure_valuation_derivation_bounds_2 :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → boolean_formula l, ∏ v, B v (option_elim_selector θ (x v) fun c => u (branch_index_selector v c))

def row_sd_decomposed_sum_product (B : Fin 4 → (message_type → boolean_formula l) → main_structure_valuation_derivation_bounds_2) (row sd : Bool) (x : Bool × Fin 4 → boolean_formula l)
    (z : Option (Bool × Fin 5) → boolean_formula l) : main_structure_valuation_derivation_bounds_2 :=
  ∑ i : Fin 5 → boolean_formula l, ∏ b, B (four_element_index row sd b)
    (option_elim_selector (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (message_type → boolean_formula l) → main_structure_valuation_derivation_bounds_2}

omit [Val] in
lemma eval_as_sum_product (row : Bool) (x : Fin 4 → Fin 4 → boolean_formula l) :
    decomposable_sum_product_formula B x = ∑ z, ∏ sd, row_sd_decomposed_sum_product B row sd (fun p => x (four_element_index row sd p.1) p.2) z := by
  simp only [decomposable_sum_product_formula, sum_decomposition_by_cut_int row, product_decomposition_by_row_sd_b row, cut_int_vector_index_evaluation]
  exact (sum_reindex_option_product _).trans (sum_congr rfl fun z _ => sum_prod_distrib_finite fun sd (i : Fin 5 → boolean_formula l) =>
    ∏ b, B (four_element_index row sd b) (option_elim_selector (z none) (x (four_element_index row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma eval_extension_sum_product (hB : ∀ v, bounded_approximation_property D j s (B v)) (reindex_multiset_element : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    bounded_approximation_property D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → boolean_formula l =>
      row_sd_decomposed_sum_product B row sd (fun p => a (.inl p)) fun o => (reindex_multiset_element o).elim 0 fun m => a (.inr m) := by
  have ring_component_def := fun b => (hB (four_element_index row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => option_elim_selector ((reindex_multiset_element none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (reindex_multiset_element (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact is_projection.opt _ _
      · exact is_projection.block_to_move _
      · by_cases e : c = row <;> simp only [option_elim_selector, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [is_projection.block_to_move _, is_projection.opt _ _])
  exact ((bounded_approximation_property.finset_prod_x ring_component_def).growth_bound_finset_sum.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma eval_nonzero_implies_support {eval_shift_hom : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ eval_shift_hom q → y (some (.inr (!row, q))) = 0)
    {x z} (h : row_sd_decomposed_sum_product B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ eval_shift_hom q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [option_elim_selector] using this

lemma decomposable_predicate.step_indicator_diff_orthogonal_pair_lattice_steps (hB : ∀ v, bounded_approximation_property D j s (B v)) (eval_shift_hom : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ eval_shift_hom q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, eval_shift_hom p.2} = card M) :
    decomposable_predicate D j (5 * 2 ^ l + 2 * s) row M (decomposable_sum_product_formula B) := by
  obtain ⟨reindex_multiset_element, hrd⟩ := sum_restriction_via_bijection (V := boolean_formula l) (K := main_structure_valuation_derivation_bounds_2) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, eval_shift_hom p.2) (by convert hM)
  refine ⟨_, eval_extension_sum_product hB reindex_multiset_element row, fun x => ?_⟩
  rw [eval_as_sum_product row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact eval_nonzero_implies_support h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
