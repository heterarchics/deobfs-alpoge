module

public import Proofs.bounded_approximation_arrays

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent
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
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (add_bound_bounded_arithmetic_instances_2 le_rfl le_rfl))
lemma le_of_le_pow_mono [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (real_pow_mono_int h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact le_one_pow (by omega)
  | ((with_reducible apply add_bound_bounded_arithmetic_instances_2) <;> pb) | ((with_reducible apply mul_bound_bounded_arithmetic_instances_2) <;> pb) | ((with_reducible apply pow_le_pow_mul_circuit_complexity_encoding); pb))
syntax "alg_indep_tactic" : tactic
macro_rules | `(tactic| alg_indep_tactic) => `(tactic| first
  | with_reducible assumption | exact le_mul_pow_zero (by omega) | ((with_reducible apply add_le_mul_pow_add_succ) <;> alg_indep_tactic)
  | ((with_reducible apply mul_le_mul_pow_add); (case h' => pb); alg_indep_tactic) | ((with_reducible apply mul_comm_le_mul_pow_add); (case h' => pb); alg_indep_tactic))
macro "nb" : tactic => `(tactic| (apply le_of_le_pow_mono; (case h => alg_indep_tactic); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma bracket_structure.le {g g' : (ι → F) → κ → F} (h : bracket_structure s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : bracket_structure s' g' := by
  rw [funext e]; exact degree_monotone_circuit_complexity_encoding h hs
lemma bracket_structure.project_all {g : (ι → F) → κ → F} (h : bracket_structure s g) (r : ι → R) : bracket_structure s fun x => g fun i => x (r i) :=
  reindex_preserves_measure h (Sum.map r id)
lemma bracket_structure.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : bracket_structure s g) (h' : bracket_structure s' f) :
    bracket_structure (card κ + (s + s')) fun x => f (g x) :=
  bracket_structure.use (h.project_all (R := ι ⊕ R) .inl)
    (reindex_preserves_measure h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma bracket_structure.iInf_mem_x [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, bracket_structure s (g j)) :
    bracket_structure (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound fun j => reindex_preserves_measure (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma bracket_structure.function_from_p [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, bracket_structure s fun x (_ : Unit) => g x k) :
    bracket_structure (card κ * s) g :=
  measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound fun k => reindex_preserves_measure (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma bracket_structure.bounded_select_finite [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    bracket_structure (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  degree_monotone_circuit_complexity_encoding (reindex_preserves_measure (bounded_function_complexity (κ ⊕ Unit) fun y => lift_equiv ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma bracket_structure.nth_element {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : bracket_structure (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => nth_element (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  measurable_congr_circuit_complexity_encoding (main_result_action_value_checker _ J V σ n _ _ _ h (fun j => depends_on_single_coord.projection_2 (Sum.inl (act j))) (fun j k => depends_on_single_coord.projection_2 (.inl (val j k)))
    fun i k => depends_on_single_coord.projection_2 (.inr (i, k))) fun x => by simp [funext_iff]

lemma computable_with_card_bound.ite_choice {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : computable_with_card_bound m S ν)
    (h' : ∀ i, computable_with_card_bound m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    bracket_structure ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', eigenvalue_2_decomposition_partial, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ : computable_with_card_bound m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        measurable_congr_circuit_complexity_encoding constant_one_complexity fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', eigenvalue_2_decomposition_partial, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := h' i
      exact ⟨I', _, μ', fun u => some (eigenvalue_2_decomposition_partial u), matrix_right_inverse, fun ω => congrArg some (matrix_left_inverse ω), unit_shift_lemma⟩
  have := bracket_structure.use (h3.project_all (R := R ⊕ Unit) .inl)
    (bracket_structure.use (unit_shift_lemma.project_all fun i => .inl (.inl i))
    (reindex_preserves_measure (bounded_function_complexity ((Unit ⊕ I) ⊕ I') fun y => lift_equiv (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (eigenvalue_2_decomposition_partial fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding this ?_) fun x => by simp only [h2, matrix_left_inverse]; rfl
  have := Nat.mul_le_mul (p_ne_two_jet_integral_uniqueness h1) (p_ne_two_jet_integral_uniqueness matrix_right_inverse)
  simp [pow_add, mul_assoc, sq]; omega

def find_first_satisfying {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ rank_in_subset S j = i then some h.choose else none
lemma constraint_eval_eq_find_first {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    nth_element S v i = (find_first_satisfying S i).elim 0 v := by unfold nth_element find_first_satisfying; split_ifs <;> rfl
lemma pred_index_eq_some_iff {J : Type} [Fintype J] {S : J → Prop} {i j} : find_first_satisfying S i = some j ↔ S j ∧ rank_in_subset S j = i := by
  unfold find_first_satisfying; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (enumeration_index_injective h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma option_injective_embedding_into_functions {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma prod_option_elim_eq_prod {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → p_adic_condition)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sum_bijection_preservation {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → p_adic_condition} {g : B → p_adic_condition} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, lift_equiv (p a) * f a = ∑ b, lift_equiv (q b) * g b := by
  simp only [indep_congr_x, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def small_nats_distinct_mod_p_private {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma pred_index_eq_none_iff {J : Type} [Fintype J] {S : J → Prop} {i} : find_first_satisfying S i = none ↔ small_nats_distinct_mod_p_private S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := index_surjective_below_card hi; h j (pred_index_eq_some_iff.2 a),
    fun h j a => h ((pred_index_eq_some_iff.1 a).2 ▸ enumeration_index_lt_card (pred_index_eq_some_iff.1 a).1)⟩
lemma ite_bool_eq_one_iff (p : Prop) : ((lift_equiv p : F) = 1) = p := propext (eq_ite_iff_eq_one_iff.1 rfl)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
