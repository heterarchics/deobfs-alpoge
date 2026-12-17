module

public import Proofs.decision_tree_computability

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma le_one_pow (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma pow_le_pow_mul_circuit_complexity_encoding (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma le_mul_pow_zero (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma mul_le_mul_pow_add (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma mul_comm_le_mul_pow_add (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ mul_le_mul_pow_add h h'
lemma add_le_mul_pow_add_succ [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (add_le_pow_succ le_rfl le_rfl))
lemma le_of_le_pow_mono [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (pow_le_pow_of_le_sorting_network_permutation_bounds h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact le_one_pow (by omega)
  | ((with_reducible apply add_le_pow_succ) <;> pb) | ((with_reducible apply mul_le_pow_x) <;> pb) | ((with_reducible apply pow_le_pow_mul_circuit_complexity_encoding); pb))
syntax "alg_indep_tactic" : tactic
macro_rules | `(tactic| alg_indep_tactic) => `(tactic| first
  | with_reducible assumption | exact le_mul_pow_zero (by omega) | ((with_reducible apply add_le_mul_pow_add_succ) <;> alg_indep_tactic)
  | ((with_reducible apply mul_le_mul_pow_add); (case h' => pb); alg_indep_tactic) | ((with_reducible apply mul_comm_le_mul_pow_add); (case h' => pb); alg_indep_tactic))
macro "nb" : tactic => `(tactic| (apply le_of_le_pow_mono; (case h => alg_indep_tactic); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma transcendental_extension_class_valuation_derivation_degree.le {g g' : (ι → F) → κ → F} (h : transcendental_extension_class_valuation_derivation_degree s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : transcendental_extension_class_valuation_derivation_degree s' g' := by
  rw [funext e]; exact degree_monotone_circuit_complexity_encoding h hs
lemma transcendental_extension_class_valuation_derivation_degree.multi_poly_index_map {g : (ι → F) → κ → F} (h : transcendental_extension_class_valuation_derivation_degree s g) (r : ι → R) : transcendental_extension_class_valuation_derivation_degree s fun x => g fun i => x (r i) :=
  measurable_precompose h (Sum.map r id)
lemma transcendental_extension_class_valuation_derivation_degree.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : transcendental_extension_class_valuation_derivation_degree s g) (h' : transcendental_extension_class_valuation_derivation_degree s' f) :
    transcendental_extension_class_valuation_derivation_degree (card κ + (s + s')) fun x => f (g x) :=
  transcendental_extension_class_valuation_derivation_degree.use (h.multi_poly_index_map (R := ι ⊕ R) .inl)
    (measurable_precompose h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma transcendental_extension_class_valuation_derivation_degree.Sub_prod [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, transcendental_extension_class_valuation_derivation_degree s (g j)) :
    transcendental_extension_class_valuation_derivation_degree (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  measurable_congr_circuit_complexity_encoding (measurable_forall fun j => measurable_precompose (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma transcendental_extension_class_valuation_derivation_degree.function_from_p [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, transcendental_extension_class_valuation_derivation_degree s fun x (_ : Unit) => g x k) :
    transcendental_extension_class_valuation_derivation_degree (card κ * s) g :=
  measurable_congr_circuit_complexity_encoding (measurable_forall fun k => measurable_precompose (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma transcendental_extension_class_valuation_derivation_degree.bounded_select_finite [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    transcendental_extension_class_valuation_derivation_degree (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  degree_monotone_circuit_complexity_encoding (measurable_precompose (finite_function_low_complexity (κ ⊕ Unit) fun y => is_unit_of_is_unit_submodule ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma transcendental_extension_class_valuation_derivation_degree.nth_element {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : transcendental_extension_class_valuation_derivation_degree (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => nth_element (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  measurable_congr_circuit_complexity_encoding (action_value_output_checker_exists_circuit_complexity_encoding_3 _ J V σ n _ _ _ h (fun j => depends_on_single_coord.block_to_move (Sum.inl (act j))) (fun j k => depends_on_single_coord.block_to_move (.inl (val j k)))
    fun i k => depends_on_single_coord.block_to_move (.inr (i, k))) fun x => by simp [funext_iff]

lemma computable_with_card_bound.if_then_pick {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : computable_with_card_bound m S ν)
    (h' : ∀ i, computable_with_card_bound m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    transcendental_extension_class_valuation_derivation_degree ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_forall (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', eigenvalue_2_decomposition_partial, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ : computable_with_card_bound m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', eigenvalue_2_decomposition_partial, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := h' i
      exact ⟨I', _, μ', fun u => some (eigenvalue_2_decomposition_partial u), ceiling_quotient_formula, fun ω => congrArg some (degree_formula_local_embedding_approximation ω), unit_shift_lemma⟩
  have := transcendental_extension_class_valuation_derivation_degree.use (h3.multi_poly_index_map (R := R ⊕ Unit) .inl)
    (transcendental_extension_class_valuation_derivation_degree.use (unit_shift_lemma.multi_poly_index_map fun i => .inl (.inl i))
    (measurable_precompose (finite_function_low_complexity ((Unit ⊕ I) ⊕ I') fun y => is_unit_of_is_unit_submodule (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (eigenvalue_2_decomposition_partial fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding this ?_) fun x => by simp only [h2, degree_formula_local_embedding_approximation]; rfl
  have := Nat.mul_le_mul (pow_two_mono_sorting_network_permutation_bounds h1) (pow_two_mono_sorting_network_permutation_bounds ceiling_quotient_formula)
  simp [pow_add, mul_assoc, sq]; omega

def find_first_satisfying {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ rank_in_subset S j = i then some h.choose else none
lemma constraint_eval_eq_find_first {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    nth_element S v i = (find_first_satisfying S i).elim 0 v := by unfold nth_element find_first_satisfying; split_ifs <;> rfl
lemma pred_index_eq_some_iff {J : Type} [Fintype J] {S : J → Prop} {i j} : find_first_satisfying S i = some j ↔ S j ∧ rank_in_subset S j = i := by
  unfold find_first_satisfying; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (rank_injective_circuit_complexity_encoding h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma option_injective_embedding_into_functions {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma prod_option_elim_eq_prod {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → nnreal_weighted_index)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sum_bijection_preservation {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → nnreal_weighted_index} {g : B → nnreal_weighted_index} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, is_unit_of_is_unit_submodule (p a) * f a = ∑ b, is_unit_of_is_unit_submodule (q b) * g b := by
  simp only [prop_to_field_indicator_unfold, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def count_ones {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma pred_index_eq_none_iff {J : Type} [Fintype J] {S : J → Prop} {i} : find_first_satisfying S i = none ↔ count_ones S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := rank_surjective hi; h j (pred_index_eq_some_iff.2 a),
    fun h j a => h ((pred_index_eq_some_iff.1 a).2 ▸ rank_lt_card (pred_index_eq_some_iff.1 a).1)⟩
lemma ite_bool_eq_one_iff (p : Prop) : ((is_unit_of_is_unit_submodule p : F) = 1) = p := propext (eq_one_iff_prop.1 rfl)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
