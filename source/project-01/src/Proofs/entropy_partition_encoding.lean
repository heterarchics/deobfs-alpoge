module

public import Proofs.approximation_minimal_set
public import Proofs.tensor_entropy_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {I : Finset Nat_index_type} {x : path_2 Nat_index_type} {j : ℕ}

theorem weight_nonneg_delta_kernel_encoding (Y : tree_node_tree_pullback_submodule Nat_index_type) : 0 ≤ entropy_of_partition Y I j := Real.log_natCast_nonneg _

theorem entropy_partition_upper_bound (Y : tree_node_tree_pullback_submodule Nat_index_type) : entropy_of_partition Y I j ≤ 2 ^ j * Real.log (Fintype.card (additive_characteroid_structure I)) := by
  classical
  have h : #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y : evaluation_continuity_factorization I j → admissible_sequence_structure I j)) ≤ Fintype.card (additive_characteroid_structure I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (additive_characteroid_structure I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (additive_characteroid_structure I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', entropy_of_partition]
  rcases Nat.eq_zero_or_pos #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y : evaluation_continuity_factorization I j → admissible_sequence_structure I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem summation_by_parts_delta_kernel_encoding {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def algebraic_elements_are_base {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : weighted_family (Fin (N i)) :=
  germ_weighted_count (Fin (N i)) (fun α => if α ≤ i then e α * eval_option_pl_u j else 0)
    (-(e i * eval_option_pl_u j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem approximation_existence_delta_kernel_encoding (hx : is_valid_indexed_element I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : evaluation_continuity_factorization I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (additive_characteroid_structure I))) ∧
      (canonical_energy_state I j x).structure_dominance_transitive_closure ((weighted_family.Sub_prod (algebraic_elements_are_base e N j)).reindex_T f) ∧ (weighted_family.delta_family _).structure_dominance_transitive_closure ((weighted_family.Sub_prod (algebraic_elements_are_base 0 N j)).reindex_T f) := by
  obtain ⟨n, e, he, h0, hE⟩ := sorted_enumeration_exists fun e (he : e ∈ commutator_span x) => minimal_set_positive he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → tree_node_tree_pullback_submodule Nat_index_type := Fin.snoc (fun α => x (e α)) ⊤
  have h_continuous_ext : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have mem_inf_left : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have log_height_nonneg_5 : Y 0 = ⊥ := (h_continuous_ext 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact mem_inf_left ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [h_continuous_ext, h_continuous_ext]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := chain_factorization hj Y hY (log_height_nonneg_5 ▸ bot_le) mem_inf_left
  have det : ∀ e', delta_function_structure ((weighted_family.Sub_prod (algebraic_elements_are_base e' N j)).reindex_T f) fun ω l => f ω l.1 := fun e' =>
    (delta_function_structure.Sub_prod fun i => delta_kernel_satisfies_property _ _ _).reindex_T f
  have word : ∀ {e' ω ω'}, (∀ l, ((weighted_family.Sub_prod (algebraic_elements_are_base e' N j)).reindex_T f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : commutator_span x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : commutator_span x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((weighted_family.Sub_prod (algebraic_elements_are_base e N j)).reindex_T f).d ⟨i, some α⟩ = (canonical_energy_state I j x).d (some u) := fun u α i hα hi => by
    simp only [weighted_family.reindex_T, weighted_family.Sub_prod, algebraic_elements_are_base, germ_weighted_count, canonical_energy_state, extended_state_with_energy_construction, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, delta_dominates (has_property_one _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    delta_dominates (delta_function_structure.delta_family _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, entropy_partition_upper_bound (I := I) (j := j) (Y i.castSucc), weight_nonneg_delta_kernel_encoding (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.approximation_step_frobenius_approximation_convergence (x u) = ω'.approximation_step_frobenius_approximation_convergence (x u)
      rw [← hα, ← h_continuous_ext]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -scaled_entropy_integral x I j = ∑ i, -(e i * eval_option_pl_u j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [partition_formula hx.1.1 e he h0 (hE.symm ▸ opaque_theorem_4 hx.1.1)]
    simp only [← h_continuous_ext, Fintype.card_fin, hN]
    rw [← summation_by_parts_delta_kernel_encoding e h0 (fun i => entropy_of_partition (Y i) I j) (by rw [mem_inf_left, top_is_zero_indexed_norm_entropy_fiber]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [weighted_family.delta_family, weighted_family.reindex_T, weighted_family.Sub_prod, algebraic_elements_are_base, germ_weighted_count]

private theorem truncated_value_in_interval {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * eval_option_pl_u j else 0) ∈ Set.Icc 0 (e i * eval_option_pl_u j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (positivity_entropy_determinant_bounds j).le, mul_le_mul_of_nonneg_right (he h) (positivity_entropy_determinant_bounds j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (positivity_entropy_determinant_bounds j).le⟩

private theorem exponential_product_bound_delta_kernel_encoding (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (coroot_commutes_with_other_e : Monotone e') (k_nonneg_2 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (computable_pair_computable_function_closure_5_2 s (weighted_family.Sub_prod (algebraic_elements_are_base e N j)) (weighted_family.Sub_prod (algebraic_elements_are_base e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (ext_measure_product_inequality F hs.le hG (fun i => delta_kernel_satisfies_property _ _ _) fun i => delta_kernel_satisfies_property _ _ _).trans
    (prod_le_prod₀ (fun i _ => flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (exponential_bound_delta_kernel_tensor F (mul_nonneg (h0 i) (positivity_entropy_determinant_bounds j).le) (mul_nonneg (k_nonneg_2 i) (positivity_entropy_determinant_bounds j).le)
    (truncated_value_in_interval he h0 j i) (truncated_value_in_interval coroot_commutes_with_other_e k_nonneg_2 j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, sq_eq_two_pow_neg]
  field_simp
  ring

private theorem uniform_bound_existence_delta_kernel_encoding (F : Flat) (hx : is_valid_indexed_element I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family _) (canonical_energy_state I j x)).ex F G ≤ B ∧ (computable_pair_computable_function_closure_5_2 s (canonical_energy_state I j x) (weighted_family.delta_family _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := approximation_existence_delta_kernel_encoding hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (additive_characteroid_structure I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (evaluation_continuity_factorization.tower_morphism_exists hj).map f
  constructor
  · refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_2 h₂ h₁) hG).trans ?_
    rw [ex_invariant_under_equiv]
    simpa using exponential_product_bound_delta_kernel_encoding F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (entailment_congruence_indexed_norm_entropy_fiber_2 h₁ h₂) hG).trans ?_
    rw [ex_invariant_under_equiv]
    simpa using exponential_product_bound_delta_kernel_encoding F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem opaque_theorem_3 (F : Flat) {x y : path_2 Nat_index_type} (hx : is_valid_indexed_element I x) (hy : is_valid_indexed_element I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (computable_pair_computable_function_closure_5_2 s (canonical_energy_state I j y) (canonical_energy_state I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := uniform_bound_existence_delta_kernel_encoding F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := uniform_bound_existence_delta_kernel_encoding F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F (ex_add_split (s / 2) (s / 2) (canonical_energy_state I j y) (canonical_energy_state I j x)) hs
  rw [add_halves, flat_instance_indexed_norm_entropy_fiber.ex_mul_multiplicative_flat_instance_energy, ex_invariant_under_shift_delta_kernel_encoding] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _) ((flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 _ _ _).trans (hB j hj).1))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
