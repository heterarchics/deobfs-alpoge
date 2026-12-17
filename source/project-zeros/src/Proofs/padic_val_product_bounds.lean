module

public import Proofs.submodule_vertex_polynomial
public import Proofs.relation_measure_decomposition

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

theorem padicValInt_finset_prod (ℓ : Nat.Primes) {σ : Type} (s : Finset σ) (f : σ → ℤ)
    (hf : ∀ x ∈ s, f x ≠ 0) : padicValInt ℓ (∏ x ∈ s, f x) = ∑ x ∈ s, padicValInt ℓ (f x) := by
  classical
  haveI := Fact.mk ℓ.2
  revert hf
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    padicValInt.mul (hf a (Finset.mem_insert_self a s))
      (Finset.prod_ne_zero_iff.2 fun x hx => hf x (Finset.mem_insert_of_mem hx)),
    ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem padicValInt_pow (ℓ : Nat.Primes) {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt ℓ (a ^ n) = n * padicValInt ℓ a := by
  have h := padicValInt_finset_prod ℓ (Finset.range n) (fun _ => a) (fun _ _ => ha)
  simpa [Finset.prod_const, Finset.card_range] using h

theorem padicValInt_neg (ℓ : Nat.Primes) (a : ℤ) : padicValInt ℓ (-a) = padicValInt ℓ a := by
  simp [padicValInt]

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem node_distinct_nonzero {v w : Fin k} (h : v ≠ w) : F.node v - F.node w ≠ 0 :=
  sub_ne_zero.2 (F.inj.ne h)

theorem weight_product_formula_padic_submodule_bound (v : Fin k) :
    F.eval_polynomial_at_node v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  unfold labeled_edge_structure.eval_polynomial_at_node labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
  rw [Polynomial.eval_prod]
  simp

theorem coeff_zero_product_formula_padic_submodule_bound (b : ℕ) (m : Fin k) :
    (product_polynomial_over_nodes F b m).coeff 0 =
      ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (F.node m - F.node w) ^ b := by
  unfold product_polynomial_over_nodes
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

theorem coeff_zero_nonzero_padic_submodule_bound (b : ℕ) (m : Fin k) : (product_polynomial_over_nodes F b m).coeff 0 ≠ 0 := by
  rw [coeff_zero_product_formula_padic_submodule_bound]
  exact Finset.prod_ne_zero_iff.2 fun w hw =>
    pow_ne_zero _ (node_distinct_nonzero F (ne_of_gt (Finset.mem_filter.1 hw).2))

theorem sum_padicVal_coeff_zero (ℓ : Nat.Primes) (b : ℕ) :
    ∑ m, (padicValInt ℓ ((product_polynomial_over_nodes F b m).coeff 0) : ℝ) =
      (b / 2 : ℝ) * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) := by
  classical
  set g : Fin k → Fin k → ℝ := fun v w => (padicValInt ℓ (F.node v - F.node w) : ℝ) with hg
  have hsym : ∀ v w, g v w = g w v := fun v w => by
    simp only [hg]
    rw [← neg_sub, padicValInt_neg]
  have h1 : ∀ m, (padicValInt ℓ ((product_polynomial_over_nodes F b m).coeff 0) : ℝ) =
      b * ∑ w, if w < m then g m w else 0 := by
    intro m
    have kernel_nonzero_2 : ∀ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m),
        (F.node m - F.node w) ^ b ≠ 0 :=
      fun w hw => pow_ne_zero _ (node_distinct_nonzero F (ne_of_gt (Finset.mem_filter.1 hw).2))
    rw [coeff_zero_product_formula_padic_submodule_bound, padicValInt_finset_prod ℓ _ _ kernel_nonzero_2, Nat.cast_sum, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [padicValInt_pow ℓ (node_distinct_nonzero F (ne_of_gt hw))]
      push_cast
      rfl
    · simp
  have h2 : ∀ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ) = ∑ w, if w ≠ v then g v w else 0 := by
    intro v
    rw [weight_product_formula_padic_submodule_bound F v, padicValInt_finset_prod ℓ _ _
      (fun w hw => node_distinct_nonzero F (Finset.ne_of_mem_erase hw).symm), Nat.cast_sum,
      ← Finset.filter_ne', Finset.sum_filter]
  have hsplit : ∀ v w, (if w ≠ v then g v w else 0) =
      (if w < v then g v w else 0) + (if v < w then g v w else 0) := by
    intro v w
    rcases lt_trichotomy w v with h | h | h
    · simp [h, h.ne, (not_lt.2 h.le)]
    · subst h
      simp
    · simp [h, h.ne', (not_lt.2 h.le)]
  have h3 : ∑ v, ∑ w, (if w ≠ v then g v w else 0) =
      2 * ∑ m, ∑ w, (if w < m then g m w else 0) := by
    have hc : ∑ v, ∑ w, (if v < w then g v w else 0) = ∑ v, ∑ w, (if w < v then g v w else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hsym]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hc]
    ring
  rw [Finset.sum_congr rfl (fun m _ => h1 m), ← Finset.mul_sum,
    Finset.sum_congr rfl (fun v _ => h2 v), h3]
  ring

theorem polynomial_factorization {b i : ℕ} (main_hypothesis_chain_two_unconditional : b ≤ i) (m : Fin k) : shifted_polynomial_power F i m = product_polynomial_over_nodes F b m * node_polynomial_product_padic_submodule_bound F b i m := by
  classical
  have hQ : shifted_polynomial_power F i m =
      ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ i := by
    unfold shifted_polynomial_power labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
    rw [Polynomial.prod_comp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [Polynomial.C_sub]
    ring
  rw [hQ]
  unfold product_polynomial_over_nodes node_polynomial_product_padic_submodule_bound
  rw [← Finset.filter_ne']
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rcases lt_trichotomy w m with h | h | h
  · simp only [if_pos h, if_pos h.ne]
    rw [← pow_add, Nat.add_sub_cancel' main_hypothesis_chain_two_unconditional]
  · subst h
    simp
  · simp only [if_pos h.ne', if_neg (not_lt.2 h.le)]
    rw [one_mul]

theorem exists_sparse_approximant (ℓ : Nat.Primes) {b i : ℕ} (main_hypothesis_chain_two_unconditional : b ≤ i) (hi : i ≤ 2 * F.pair_relation_def) (m : Fin k) :
    ∃ f' : ℤ[X], ∃ c : ℤ, c ≠ 0 ∧ (padicValInt ℓ c : ℝ) ≤ F.p_adic_weight_step_function_and_node_energy ℓ m ∧
      ∀ j < b, (node_polynomial_product_padic_submodule_bound F b i m * f').coeff j = if j = 0 then c else 0 := by
  classical
  set shifted_val_difference : {w : Fin k // w ≠ m} → ℤ := fun s => F.node m - F.node s.1 with iterated_deriv_eq
  have h_const_coeff_one : ∀ s, shifted_val_difference s ≠ 0 := fun s => node_distinct_nonzero F s.2.symm
  set n : {w : Fin k // w ≠ m} → ℕ := fun s => if s.1 < m then i - b else i with hn
  obtain ⟨f', hf'⟩ := exists_poly_coeff_factorization shifted_val_difference h_const_coeff_one n b
  have hq : node_polynomial_product_padic_submodule_bound F b i m = ∏ s, (Polynomial.X + Polynomial.C (shifted_val_difference s)) ^ n s := by
    unfold node_polynomial_product_padic_submodule_bound
    exact Finset.prod_subtype _ (fun w => by simp) _
  refine ⟨f', ∏ s, shifted_val_difference s ^ (n s + b),
    Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (h_const_coeff_one s), ?_, ?_⟩
  · have hd : F.eval_polynomial_at_node m = ∏ s : {w : Fin k // w ≠ m}, shifted_val_difference s := by
      rw [weight_product_formula_padic_submodule_bound F m]
      exact Finset.prod_subtype _ (fun w => by simp) _
    rw [padicValInt_finset_prod ℓ _ _ (fun s _ => pow_ne_zero _ (h_const_coeff_one s))]
    unfold labeled_edge_structure.p_adic_weight_step_function_and_node_energy
    rw [hd, padicValInt_finset_prod ℓ _ _ (fun s _ => h_const_coeff_one s)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [padicValInt_pow ℓ (h_const_coeff_one s)]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : n s + b ≤ 2 * (2 * F.pair_relation_def) := by
      simp only [hn]
      split_ifs <;> omega
    exact_mod_cast this
  · intro j hj
    rw [hq]
    exact hf' j hj

end spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound
