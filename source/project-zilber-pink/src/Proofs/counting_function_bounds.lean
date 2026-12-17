module

public import Proofs.entropy_correction_bounds
public import Proofs.approximation_transfer_2

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace approximation_error_bounds

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem product_factorization_approximation_error_bounds_3 (B : Fin j → (weighted_family (2 * m * h) → Fin k → Q) → ℚ)
    (z : Parameters m → Fin j → (weighted_family (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    indexed_mul (X := fun _ _ => _) (fun i => pushforward_operator q (B i)) z =
      indexed_mul (X := fun _ _ => Fin k → Q) B (fun e i => (z (inverse_index_map (edge_div_nat_map e)) i).1 e) *
        nat_poly_bound_growth_bound_predicates j (sup_of_scaled_elements m (Fin (h * k * q) → Q)) fun v i => (z v i).2 := by
  simp only [indexed_mul, pushforward_operator, proj_second_component, push, nat_poly_bound_growth_bound_predicates, prod_mul_distrib]

theorem counting_function_bool_equality_indicator {A : Type} [DecidableEq A] (z : Parameters m → Fin j → Bool → A) :
    nat_poly_bound_growth_bound_predicates j (sup_of_scaled_elements m A) z =
      if ∀ e, (fun i => z (signed_bool_map m e false) i e) = fun i => z (signed_bool_map m e true) i e then 1
      else 0 := by
  simp only [nat_poly_bound_growth_bound_predicates, sup_of_scaled_elements, edge_indicator, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

theorem approximation_bound_with_integer_correction {L : Fin 3 → (augmented_label → Q) → ℚ} {e b : ℝ} (hL : matrix_split_data L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ)
      (Z : (Parameters m → Fin j → (weighted_family (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * nat_poly_bound_growth_bound_predicates j (pushforward_operator q (tensor_balance_indicator_extended (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ phi_from_scaled (2 * m * h) k j A A',
        (indexed_mul (X := fun _ _ => _) (fun i => pushforward_operator q (extract_fin_option L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := weierstrass_curve_lattice_embedding.three_term_max_bound _ hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if nat_poly_bound_growth_bound_predicates j (sup_of_scaled_elements m _) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (inverse_index_map (edge_div_nat_map e)) i).1 e else 0, fun z => ?_⟩
  have := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [as_product j (pushforward_operator _ _), product_factorization_approximation_error_bounds_3, counting_function_bool_equality_indicator]
  split_ifs <;> simp_all [← sum_mul, as_product]
  positivity

theorem exists_extension_with_prescribed_sum {g A A' M : ℕ} {τ : Fin j → graph_size_condition g k} (hτ : τ ∈ phi_from_scaled g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → resolution_approximation_system g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, filter_finset_by_bool (ω i) = M := by
  simp only [phi_from_scaled, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at hτ
  obtain ⟨hk, h2, h1⟩ := hτ
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]; ring
  simp only [sum_add_distrib] at e
  obtain ⟨μ, hμ, hM'⟩ := exists_subsum_of_bounded_total (fun p : Fin j × dense_embedding_data g => (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp only [Fintype.sum_prod_type]; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), by have := hμ (i, s); have := (τ i s 0).2; omega⟩),
    fun s => hμ (i, s)⟩, fun _ => rfl, ?_⟩
  simpa [filter_finset_by_bool, Fintype.sum_prod_type] using hM'

theorem cardinality_bound_exponential (g k j A A' : ℕ) :
    (#(phi_from_scaled g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  calc (#(phi_from_scaled g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf

theorem injective_map_preserves_counting {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f)
    (x : weighted_family g → A) : tensor_balance_indicator_extended g B (fun e => f (x e)) = tensor_balance_indicator_extended g A x := by
  simp only [tensor_balance_indicator_extended, hf.eq_iff]

theorem counting_function_reindexing [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (weighted_family (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (weighted_family (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, nat_poly_bound_growth_bound_predicates n (evaluated_atom m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        nat_poly_bound_growth_bound_predicates j (pushforward_operator q (tensor_balance_indicator_extended (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r₀, hr⟩ := reindexing_of_multivariate_polynomial (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Function.Embedding.nonempty_of_card_le (by simp; nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i => (fun e => f (r₀ e (fun a => (y a).1 (edge_div_nat_map e)) i),
    fun b t =>
      Function.extend φ (fun p => (y p.1).2 b p.2) (fun _ => Classical.arbitrary Q) (i, t)),
    fun x => ?_⟩
  simp only [as_product j (pushforward_operator _ _), product_factorization_approximation_error_bounds_3]
  rw [show nat_poly_bound_growth_bound_predicates n _ x =
      nat_poly_bound_growth_bound_predicates n (tensor_balance_indicator_extended (2 * m) _) (fun e a => (x (inverse_index_map e) a).1 e) * nat_poly_bound_growth_bound_predicates n (sup_of_scaled_elements m _) fun v a => (x v a).2
    by simp only [nat_poly_bound_growth_bound_predicates, evaluated_atom, proj_second_component, push, prod_mul_distrib]]
  congr 1
  · simp only [nat_poly_bound_growth_bound_predicates, indexed_mul, injective_map_preserves_counting f.injective] at hr ⊢
    exact hr _
  · rw [counting_function_bool_equality_indicator, counting_function_bool_equality_indicator]
    refine if_congr ⟨fun H e => funext fun i => funext fun t => ?_,
      fun H e => funext fun a => funext fun s => ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp only [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      · simp [Function.extend_apply' _ _ _ hp]
    · have := congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2
      simpa [φ.injective.extend_apply] using this

end approximation_error_bounds

end entropy_decomposition_determinant
