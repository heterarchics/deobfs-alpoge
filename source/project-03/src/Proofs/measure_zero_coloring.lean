module

public import Proofs.injective_bool_fin_encoding
public import Proofs.multilinear_embedding_extend

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.multilinear_valuation_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {T η : ℕ} {ι coproduct_type Kv : Type}

lemma cardinality_of_multilinear_valuation_construction_2 : card (linear_independence_degree_bound_pair_type T η) = 2 ^ T * 2 ^ η := by simp
lemma cardinality_of_multilinear_valuation_construction_3 : card (almost_complex_lattice_automorphic T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace main_structure_unitary_approximation_setup
variable (G : main_structure_unitary_approximation_setup T η) {m : (ι → F) → linear_independence_degree_bound_pair_type T η → bool_vec η}
lemma composition_preserves_measure_zero (hm : ∀ i t, depends_on_single_coord (m · i t)) (s i t) : depends_on_single_coord fun x => G.combined_selection s (m x) i t :=
  (hm i t).map (· + G.color_indicator s i.1 t)
lemma mid_composition_preserves_measure_zero [Nonempty ι] (hm : ∀ i t, depends_on_single_coord (m · i t)) (i t) : depends_on_single_coord fun x => G.mid (m x) i t := by
  simp only [mid_expansion]
  exact depends_on_single_coord.depends_on_single_coord_if (fun _ => hm i _) fun _ => .const _

def computable_binary_composition_computable_function_closure_5 (col : (linear_independence_degree_bound_pair_type T η → bool_vec T) → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) : linear_independence_degree_bound_pair_type T η → bool_vec η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma existence_of_good_coloring_bound (hc : column_extraction_existence) (coproduct_type : Type) [Fintype coproduct_type] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) → Bool → linear_independence_degree_bound_pair_type T η → bool_vec η, (∀ c, mf_truncation c → G.valid_encoding_structure_conditional_midpoint_protocol c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) (o : (ι → F) → Bool → almost_complex_lattice_automorphic T η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_single_coord (c · j t)) → (∀ s p t, depends_on_single_coord (o · s p t)) →
      expressible_by_small_circuit (10 ^ 16 * (2 ^ T * 2 ^ η) * (card coproduct_type + T) ^ 5) fun x => ite_one_zero (o x = G.color_weight_function (c x) (m (c x)) ∧ mf_truncation (c x)) := by
  have left_kernel_of_one_minus_eps : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := main_encoding_existence_multilinear_valuation_construction hc (linear_independence_degree_bound_pair_type T η) coproduct_type (Fin T) (σ := 2 * T) (η := η) (cardinality_of_multilinear_valuation_construction_2.trans_le left_kernel_of_one_minus_eps) (by omega)
  have ok : ∀ c, mf_truncation c → G.valid_encoding_structure_conditional_midpoint_protocol c (G.computable_binary_composition_computable_function_closure_5 (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (mid_preserves_independence_conditional_midpoint_protocol_2 n0)]
  refine ⟨fun c => G.computable_binary_composition_computable_function_closure_5 (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × linear_independence_degree_bound_pair_type T η × Fin η
  have lb : ∀ b j t, depends_on_single_coord fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .block_to_move _
  have h_depends : ∀ j t, depends_on_single_coord fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).multi_poly_index_map Sum.inl
  let m : (ι ⊕ B → F) → Bool → linear_independence_degree_bound_pair_type T η → bool_vec η := fun x s j t => x (.inr (some s, j, t))
  have val_le_sup : ∀ s j t, depends_on_single_coord fun x => G.conditional_mid (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.mid_composition_preserves_measure_zero (lb _) j t]
  have lp : ∀ (s : Bool) (j : linear_independence_degree_bound_pair_type T η) t, depends_on_single_coord fun x => cond s (G.combined_selection false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.composition_preserves_measure_zero (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and
    (measurable_forall fun s : Bool => h1 _ _ (fun x => G.conditional_mid (m x) s) (fun x => m x s) h_depends (val_le_sup s) (lb (some s)))
    (lead_complexity_bound (b := 10 * (card coproduct_type + T)) (approximation_step_frobenius_approximation_convergence := fun x => G.combined_selection true (m x true)) h_depends (G.composition_preserves_measure_zero (lb _) _)
      (lb none) (cardinality_of_multilinear_valuation_construction_2.le.trans (by omega)) hM (by simp; omega)))
    (measurable_forall fun s : Bool => assignment_complexity_bound (b := 10 * (card coproduct_type + T)) (ν := fun x => G.build_triple (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => conditional_vector_select (cond s (G.combined_selection false (m x false) i) i.2) fun t => x (.inr (none, i, t))) triple_to_sum_injection
      (fun j => h_depends j (.inl true)) (fun j => triple_preserves_bounded_complexity (val_le_sup s j) (h_depends j _) (G.composition_preserves_measure_zero (lb _) s j))
      (fun j => conditional_preserves_bounded_complexity (lp s j) (lb none j)) (fun p t => (lo s p t).multi_poly_index_map Sum.inl)
      ((congrArg₂ (· + ·) cardinality_of_multilinear_valuation_construction_2 cardinality_of_multilinear_valuation_construction_3).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.combined_selection true (G.computable_binary_composition_computable_function_closure_5 (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.computable_binary_composition_computable_function_closure_5 (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, lead_condition_iff]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, eval_rename_sum_inr_eq_aeval_map⟩
      have e : m (Sum.elim x b) = G.computable_binary_composition_computable_function_closure_5 (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 eval_rename_sum_inr_eq_aeval_map
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [color_weight_function, ← e2] using (assignment_consistency_iff triple_to_sum_injection_injective ((ok _ h).triple_injective s)).1 (eval_rename_sum_inr_eq_aeval_map s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (assignment_consistency_iff triple_to_sum_injection_injective ((ok _ h).triple_injective s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (linear_independence_degree_bound_pair_type T η), cardinality_of_multilinear_valuation_construction_2, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card coproduct_type + T + 2 * T + 1) ^ 5 ≤ (4 * (card coproduct_type + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card coproduct_type + T) ^ 3 ≤ (card coproduct_type + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card coproduct_type + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card coproduct_type + T) ^ 5 = y, (card coproduct_type + T) ^ 3 = z, (card coproduct_type + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end main_structure_unitary_approximation_setup

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.multilinear_valuation_construction
