module

public import Proofs.sum_product_reindex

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

variable {D j l s : ℕ} {p : parameter_tuple_circuit_complexity_encoding}

def reindex_sum_elim (e : Fin (2 ^ l) ≃ bool_vec l) (a : message_type → boolean_formula l) :
    Fin (2 ^ l) ⊕ exists_witness_with_approximation 4 (2 ^ l) ⊕ Bool × exists_witness_with_approximation (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_reindex_equiv (e : Fin (2 ^ l) ≃ bool_vec l) (f : (Fin (2 ^ l) → F) → main_structure_valuation_derivation_bounds_2) :
    ∑ θ, f θ = ∑ θ : boolean_formula l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma product_sum_factorization_truncated_pattern_sum_bounds_2 (e : Fin (2 ^ l) ≃ bool_vec l) (f : (Fin 4 → exists_witness_with_approximation (4 + 1) (2 ^ l) → F) → main_structure_valuation_derivation_bounds_2) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → boolean_formula l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma decomposition_with_vanishing_conditions (h : gowers_sphere_energy_bounds D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (message_type → boolean_formula l) → main_structure_valuation_derivation_bounds_2) (G : Bool → (Fin 4 → Fin 4 → boolean_formula l) → main_structure_valuation_derivation_bounds_2),
      (∀ c v, bounded_approximation_property D j s (A c v)) ∧ (∀ b, bounded_approximation_property D j s fun a : Fin 4 × Fin 4 → boolean_formula l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, derivation_on_polynomial_ring D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, decomposable_sum_product_formula (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, norm_sup, norm_squared_bound, cls, zero, triangular_map⟩ := h
  let e : Fin (2 ^ l) ≃ bool_vec l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → boolean_formula l) → Fin 4 × exists_witness_with_approximation 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (reindex_sum_elim e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => norm_sup ..⟩,
    fun b => ⟨measurable_precompose (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(triangular_map _).poly_range_in_domain (some b), norm_squared_bound ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => reindex_sum_elim e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact depends_on_single_coord.block_to_move _)
  · simpa [reindex_sum_elim] using zero c v _ k b (q, e.symm i) hq
  · convert triangular_map (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [recursive_evaluation_scheme, Option.elim_none, decomposable_sum_product_formula, sum_reindex_equiv e, product_sum_factorization_truncated_pattern_sum_bounds_2 e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def eval_shift_hom (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_bool_filtered_fin5 (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, eval_shift_hom hi p.2} = card (Fin (side_count hi (.inl hi))) := by
  unfold eval_shift_hom
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [side_count]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [side_count]

lemma decomposition_bool_split_vanishing (h : gowers_sphere_energy_bounds D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (message_type → boolean_formula l) → main_structure_valuation_derivation_bounds_2) (G : Bool → (Fin 4 → Fin 4 → boolean_formula l) → main_structure_valuation_derivation_bounds_2),
      (∀ hi v, bounded_approximation_property D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, bounded_approximation_property D j s fun a : Fin 4 × Fin 4 → boolean_formula l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ eval_shift_hom hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, derivation_on_polynomial_ring D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (decomposable_sum_product_formula (B false) x + decomposable_sum_product_formula (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, triangular_map⟩ := decomposition_with_vanishing_conditions h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (bounded_approximation_property.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [eval_shift_hom, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : decomposable_sum_product_formula (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4, decomposable_sum_product_formula (A c.castSucc) x := by
      simp only [decomposable_sum_product_formula]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => product_sum_swap_disjoint_support _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert triangular_map x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem exists_large_row_bound (h : gowers_sphere_energy_bounds D j p 4 (2 ^ l) s) :
    ∃ A : assignment_family (boolean_formula l), local_consistency D j p A ∧ ∀ row st side, bounded_approximation_property D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, triangular_map⟩ := decomposition_bool_split_vanishing h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => decomposable_predicate.step_indicator_diff_orthogonal_pair_lattice_steps (hB hi) (eval_shift_hom hi) (zero hi) (card_bool_filtered_fin5 hi)
  have prodLift_x : ∀ row st, decomposable_predicate D j (1000 * (s + 2 ^ l)) row (Fin (side_count row st))
      (Sum.elim (fun hi => decomposable_sum_product_formula (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : side_count hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (decomposable_predicate.decomposable_from_bounded_card8 (good hi).multivariate_eval (by simp [side_count, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (decomposable_predicate.decomposable_from_bounded_card8 (hG b) (by simp [side_count])).mono (by omega)
  choose A h1 h2 using prodLift_x
  exact ⟨A, ⟨Sum.elim (fun hi => decomposable_sum_product_formula (B hi)) G, triangular_map, h2⟩, h1⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
