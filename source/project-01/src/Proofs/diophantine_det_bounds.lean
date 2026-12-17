module

public import Proofs.encoding_error_bounds
public import Proofs.approximation_decomposition

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace approximation_error_bounds

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem multilinear_map_factorization (B : Fin j → (weighted_family (2 * m * h) → Fin k → Q) → ℚ)
    (z : bounded_by_Q m → Fin j → (weighted_family (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    indexed_mul (X := fun _ _ => _) (fun i => pushforward_operator q (B i)) z =
      indexed_mul (X := fun _ _ => Fin k → Q) B (fun e i => (z (inverse_index_map (edge_div_nat_map e)) i).1 e) *
        power_sum_product_bound j (const_map_witt_vector_valuation_filtration_2 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem determinant_of_boolean_matrix_is_zero_or_one {A : Type} [DecidableEq A] (z : bounded_by_Q m → Fin j → Bool → A) :
    power_sum_product_bound j (const_map_witt_vector_valuation_filtration_2 m A) z = if ∀ e, (fun i => z (signed_bool_map m e false) i e) = fun i => z (signed_bool_map m e true) i e then 1
      else 0 := by
  simp only [power_sum_product_bound, const_map_witt_vector_valuation_filtration_2, edge_indicator, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem diophantine_approximation_bound_approximation_error_bounds_3_2 {L : Fin 3 → (augmented_label → Q) → ℚ} {e b : ℝ} (hL : matrix_split_data L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (bounded_by_Q m → Fin j → (weighted_family (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * power_sum_product_bound j (pushforward_operator q (tensor_balance_indicator_extended (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ eval_with_bound (2 * m * h) k j A A',
        (indexed_mul (X := fun _ _ => _) (fun i => pushforward_operator q (transport_object L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, morphism_evaluation_at_points⟩ := dehomogenization L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if power_sum_product_bound j (const_map_witt_vector_valuation_filtration_2 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (inverse_index_map (edge_div_nat_map e)) i).1 e else 0, fun z => ?_⟩
  have hz := morphism_evaluation_at_points fun e i => (z (inverse_index_map (edge_div_nat_map e)) i).1 e
  simp only [eq_fin j (pushforward_operator q _), multilinear_map_factorization, ← eq_fin]
  by_cases h1 : power_sum_product_bound j (const_map_witt_vector_valuation_filtration_2 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : power_sum_product_bound j (const_map_witt_vector_valuation_filtration_2 m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [determinant_of_boolean_matrix_is_zero_or_one] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem weight_extension_with_sum_constraint {g A A' M : ℕ} {τ : Fin j → graph_size_condition g k} (hτ : τ ∈ eval_with_bound g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → resolution_approximation_system g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, filter_indices_by_bool (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have h_sum_bound_12 : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, card_of_index_type, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := exists_subfamily_with_prescribed_sum (M := M) (fun p : Fin j × dense_embedding_data g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem cardinality_bound_of_set (g k j A A' : ℕ) : (#(eval_with_bound g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(eval_with_bound g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem injective_map_preserves_polynomial {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : weighted_family g → A) : tensor_balance_indicator_extended g B (fun e => f (x e)) = tensor_balance_indicator_extended g A x := by
  simp only [tensor_balance_indicator_extended, hf.eq_iff]

theorem determinant_reindexing_existence [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (weighted_family (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (weighted_family (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, power_sum_product_bound n (evaluated_atom m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        power_sum_product_bound j (pushforward_operator q (tensor_balance_indicator_extended (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := reindexing_of_multivariate_polynomial (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (edge_div_nat_map e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : power_sum_product_bound n (evaluated_atom m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      power_sum_product_bound n (tensor_balance_indicator_extended (2 * m) (Fin ϱ → Q)) (fun e t => (x (inverse_index_map e) t).1 e) *
        power_sum_product_bound n (const_map_witt_vector_valuation_filtration_2 m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, eq_fin j, multilinear_map_factorization, hr, determinant_of_boolean_matrix_is_zero_or_one, determinant_of_boolean_matrix_is_zero_or_one]
  congr 1
  · exact prod_congr rfl fun i _ => (injective_map_preserves_polynomial f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end approximation_error_bounds

end entropy_decomposition_determinant
