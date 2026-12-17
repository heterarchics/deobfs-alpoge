module
public import Proofs.fin_four_sum_product

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D j l s : ℕ} {p : parameter_tuple_circuit_complexity_encoding}

def reindex_sum_elim (e : Fin (2 ^ l) ≃ bool_vec l) (a : option_fin4_bool_fin5 → polynomial_function l) :
    Fin (2 ^ l) ⊕ index_pair_type_circuit_complexity_encoding 4 (2 ^ l) ⊕ Bool × index_pair_type_circuit_complexity_encoding (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_reindex_via_equiv (e : Fin (2 ^ l) ≃ bool_vec l) (f : (Fin (2 ^ l) → F) → valuation_and_derivative_properties) :
    ∑ θ, f θ = ∑ θ : polynomial_function l, f fun k => θ (e k) := by
  exact ((Equiv.arrowCongr e (Equiv.refl F)).symm.sum_comp f).symm
lemma product_sum_factorization_truncated_pattern_sum_bounds_3 (e : Fin (2 ^ l) ≃ bool_vec l) (f : (Fin 4 → index_pair_type_circuit_complexity_encoding (4 + 1) (2 ^ l) → F) → valuation_and_derivative_properties) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → polynomial_function l, f fun v q => u v q.1 (e q.2) := by
  exact (Equiv.sum_comp
    { toFun := fun u v q => u v q.1 (e q.2), invFun := fun u v a b => u v (a, e.symm b)
      left_inv := fun u => by ext; simp, right_inv := fun u => by ext; simp } f).symm

variable [Val]

lemma decomposition_existence_bounded_approximation_arrays (h : gowers_sphere_energy_bounds D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (option_fin4_bool_fin5 → polynomial_function l) → valuation_and_derivative_properties) (G : Bool → (Fin 4 → Fin 4 → polynomial_function l) → valuation_and_derivative_properties),
      (∀ c v, bounded_approximation_property D j s (A c v)) ∧ (∀ b, bounded_approximation_property D j s fun a : Fin 4 × Fin 4 → polynomial_function l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, smoothness_data_structure D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, decomposable_sum_product_formula (A c) x) fun b => G b x := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ l) ≃ bool_vec l) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨A, G, hA, hG, hAn, h_gap_strict, hu, hz, ht⟩ := h
  refine ⟨fun c v a => A c v (reindex_sum_elim e a), fun b x => G b fun z => x z.1 z.2.1 (e z.2.2), fun c v => ⟨?_, fun a => hAn c v _⟩,
    fun b => ⟨reindex_preserves_measure (hG b) fun z => ((z.1, z.2.1), e z.2.2), fun a => ⟨(ht fun z => a (z.1, z.2.1) (e z.2.2)).bounded_complexity_in_range (some b), h_gap_strict b _⟩⟩,
    fun c c' v v' y y' h1 h2 h3 => hu c c' v v' _ _ h1 h2 fun k => congrFun h3 (e k),
    fun c v y hy b q hq => funext fun w => by simpa [reindex_sum_elim] using hz c v _ hy b (q, e.symm w) hq, fun x => ?_⟩
  · exact measurable_congr_circuit_complexity_encoding (reindex_preserves_measure (hA c v) (Sum.elim (fun k => (none, e k)) (Sum.elim (fun q => (some (.inl q.1), e q.2))
      fun q => (some (.inr (q.1, q.2.1)), e q.2.2)))) fun x => congrArg (A c v) (funext fun i => by rcases i with k | q | q <;> rfl)
  · convert ht (fun z => x z.1 z.2.1 (e z.2.2)) using 2
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    rename_i st
    rcases st with _ | b
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [decomposable_sum_product_formula, sum_reindex_via_equiv e]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [product_sum_factorization_truncated_pattern_sum_bounds_3 e]
      rfl
    · rfl

def eval_shift_hom (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_option_bool_fin5_eq (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, eval_shift_hom hi p.2} = card (Fin (side_count hi (.inl hi))) := by
  rw [Fintype.card_fin]
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [eval_shift_hom, side_count]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [eval_shift_hom, side_count]

lemma decomposition_existence_shifted (h : gowers_sphere_energy_bounds D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (option_fin4_bool_fin5 → polynomial_function l) → valuation_and_derivative_properties) (G : Bool → (Fin 4 → Fin 4 → polynomial_function l) → valuation_and_derivative_properties),
      (∀ hi v, bounded_approximation_property D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, bounded_approximation_property D j s fun a : Fin 4 × Fin 4 → polynomial_function l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ eval_shift_hom hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, smoothness_data_structure D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (decomposable_sum_product_formula (B false) x + decomposable_sum_product_formula (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hu, hz, ht⟩ := decomposition_existence_bounded_approximation_arrays h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G,
    fun hi v => ?_, hG, fun hi v y hy q hq => ?_, fun x => ?_⟩
  · cases hi
    · exact (hA _ v).mono (by omega)
    · exact (bounded_approximation_property.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · cases hi
    · exact hz _ v y hy true q (by have := q.isLt; simp [eval_shift_hom] at hq; simp; omega)
    · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c : Fin 4, A c.castSucc v y ≠ 0 from hy)
      exact hz _ v y hc false q (by have := c.isLt; simp [eval_shift_hom] at hq; simp; omega)
  · convert ht x using 2
    rename_i st
    rcases st with _ | b
    · show _ + _ = ∑ c, decomposable_sum_product_formula (A c) x
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      calc _ = ∑ θ : polynomial_function l, ∑ u : Fin 4 → Fin 5 → polynomial_function l, ∑ c : Fin 4,
              ∏ v, A c.castSucc v (option_elim_selector θ (x v) fun c' => u (branch_index_selector v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun u _ =>
              prod_sum_swap_disjoint_support (fun c v => A c.castSucc v (option_elim_selector θ (x v) fun c' => u (branch_index_selector v c')))
                fun c c' v v' h1 h2 => Fin.castSucc_injective _ (hu _ _ v v' (option_elim_selector θ (x v) fun b => u (branch_index_selector v b)) (option_elim_selector θ (x v') fun b => u (branch_index_selector v' b)) h1 h2 rfl)
        _ = ∑ θ : polynomial_function l, ∑ c : Fin 4, ∑ u : Fin 4 → Fin 5 → polynomial_function l,
              ∏ v, A c.castSucc v (option_elim_selector θ (x v) fun c' => u (branch_index_selector v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    · rfl

theorem main_existence_theorem_bounded_approximation_arrays_3 (h : gowers_sphere_energy_bounds D j p 4 (2 ^ l) s) :
    ∃ A : assignment_family (polynomial_function l), local_consistency D j p A ∧ ∀ row st side, bounded_approximation_property D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, h0, ht⟩ := decomposition_existence_shifted h
  have cut : ∀ hi, multilinear_decomposition_property D j (5 * 2 ^ l + 2 * (132 + 40 * s)) hi (Fin (side_count hi (.inl hi))) (decomposable_sum_product_formula (B hi)) :=
    fun hi => multilinear_decomposition_property.step_indicator_diff_orthogonal_pair_lattice_steps (hB hi) (eval_shift_hom hi) (h0 hi) (card_option_bool_fin5_eq hi)
  let ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → polynomial_function l) → valuation_and_derivative_properties := fun st => st.elim (fun hi => decomposable_sum_product_formula (B hi)) G
  have hR : ∀ row st, multilinear_decomposition_property D j (1000 * (s + 2 ^ l)) row (Fin (side_count row st)) (ψ st) := by
    intro row st
    have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rcases st with hi | b
    · by_cases hr : row = hi
      · subst hr
        exact (cut row).mono (by omega)
      · refine (multilinear_decomposition_property.decomposition_from (cut hi).multivariate_eval (by simp [side_count, hr])).mono ?_
        cases hi <;> simp [side_count] <;> omega
    · exact (multilinear_decomposition_property.decomposition_from (hG b) (by simp [side_count])).mono (by omega)
  unfold multilinear_decomposition_property at hR
  choose A hA h_a_2 using hR
  exact ⟨A, ⟨ψ, ht, h_a_2⟩, hA⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
