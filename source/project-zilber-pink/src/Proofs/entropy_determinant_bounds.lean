module

public import Proofs.stabilizer_perm_invariance

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds

section sum_type_family
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}

theorem weight_nonneg_entropy_determinant_bounds (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ log_fiber_cardinality T v :=
  Real.log_natCast_nonneg _

theorem weight_upper_bound_entropy_determinant_bounds (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) :
    log_fiber_cardinality T v ≤ c := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x v, ?_⟩))).2
    ((Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)).trans hc)
  · exact mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  · obtain ⟨-, y, hy, rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    exact h y hy

end sum_type_family

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : zeta_measure_structure Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

theorem function_space_cardinality (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp [Fintype.card_fun]

theorem nonzero_implies_nonempty (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (evaluation_continuity_factorization I j) := by
  obtain ⟨r, i, ω, -⟩ := nonzero_determinant_exists_decomposition h
  exact ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem weight_bound_with_card (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl false) ≤ n * transfer_structure_linear_algebra_transfer I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, hκ, hW⟩ := nonzero_implies_nonempty hn h
  refine weight_upper_bound_entropy_determinant_bounds h (univ : Finset ((Fin n → evaluation_continuity_factorization I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).scaled_ker_projection ⊥)) (fun x hx => ?_) (le_of_eq ?_)
  · obtain ⟨r, i, ω, -, rfl⟩ := nonzero_determinant_implies_well_typed hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [transfer_structure_linear_algebra_transfer, card_univ, Fintype.card_prod, Nat.cast_mul, function_space_cardinality, function_space_cardinality,
      Real.exp_add]

private theorem entropy_bound_with_finite_set_card (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0)
    (W : Finset (Fin n → ρ)) (hW : ∀ r, finsupp_of_tuple (fun a => a) r = tau_at_rho τ → r ∈ W) {c : ℝ}
    (hc : #W ≤ Real.exp c) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) ≤ n * transfer_structure_linear_algebra_transfer I j + c := by
  obtain ⟨-, -, hω⟩ := nonzero_implies_nonempty hn h
  refine weight_upper_bound_entropy_determinant_bounds h ((univ : Finset (Fin n → evaluation_continuity_factorization I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).scaled_ker_projection ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := nonzero_determinant_implies_well_typed hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r hr.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, function_space_cardinality, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem entropy_bound_neg_mul_log (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) ≤
      n * transfer_structure_linear_algebra_transfer I j + n * ∑ r, Real.negMulLog (tau_at_rho τ r / n) :=
  entropy_bound_with_finite_set_card hn h {u | finsupp_of_tuple (fun a => a) u = tau_at_rho τ}
    (fun r hr => mem_filter.2 ⟨mem_univ r, hr⟩)
    (cardinality_exp_negmullog_bound hn _ _ fun u hu => (mem_filter.1 hu).2)

theorem entropy_bound_log_card_entropy_determinant_bounds (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) ≤ n * transfer_structure_linear_algebra_transfer I j + n * Real.log (Fintype.card ρ) := by
  obtain ⟨hρ, -, -⟩ := nonzero_implies_nonempty hn h
  exact entropy_bound_with_finite_set_card hn h univ (fun r _ => mem_univ r)
    (le_of_eq (by rw [card_univ, function_space_cardinality]))

theorem entropy_lower_bound_entropy_determinant_bounds (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    n * transfer_structure_linear_algebra_transfer I j ≤ log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) := by
  classical
  obtain ⟨r, i, -, hr⟩ := nonzero_determinant_exists_decomposition h
  rw [log_fiber_cardinality, filter_congr_decidable]
  refine Eq.trans_le ?_ (log_monotone_entropy_determinant_bounds (card_le_card_of_injOn (s := univ)
    (fun ω => indicator_map s E r i ω (.inl true))
    (fun ω _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, _, hr.multi_term_determinant_nonzero ω, rfl⟩))
    fun ω _ ω' _ e => (injectivity_of_rank_and_weight_in_right_case e).2))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, transfer_structure_linear_algebra_transfer]

theorem conditional_entropy_bound_entropy_determinant_bounds (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) (e : E) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, tau_at_kappa τ c * entropy_of_partition (s.x c e) I j := by
  obtain ⟨-, hκ, hω⟩ := nonzero_implies_nonempty hn h
  simp only [mul_comm (tau_at_kappa τ _ : ℝ)]
  refine weight_upper_bound_entropy_determinant_bounds h (({i | finsupp_of_tuple (fun a => a) i = tau_at_kappa τ} : Finset (Fin n → κ)).sigma
    fun i => Fintype.piFinset fun k => univ.image (evaluation_continuity_factorization.scaled_ker_projection (s.x (i k) e)))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := nonzero_determinant_implies_well_typed hx
    exact ⟨⟨i, _⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hr.vec_single_of_vanishing⟩,
      Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ (ω k))⟩, rfl⟩
  rw [card_sigma, Nat.cast_sum, Real.exp_add]
  refine (sum_le_card_nsmul _ _ (Real.exp (∑ c, entropy_of_partition (s.x c e) I j * tau_at_kappa τ c))
    fun i hi => le_of_eq ?_).trans ?_
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← (mem_filter.1 hi).2, ← fiber_count_sum_reindexing,
      Real.exp_sum]
    exact prod_congr rfl fun k _ =>
      (Real.exp_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)).symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 (card_le_univ _)).trans (function_space_cardinality κ n).le) (Real.exp_pos _).le

theorem sq_eq_two_pow_neg (j : ℕ) : log_ratio_expr j ^ 2 = 2 / 2 ^ j :=
  Real.sq_sqrt (by positivity)

theorem sq_le_two_entropy_determinant_bounds_3 (j : ℕ) : log_ratio_expr j ^ 2 ≤ 2 :=
  (sq_eq_two_pow_neg j).trans_le (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem le_good_regime_parameter_bounds (j : ℕ) : log_ratio_expr j ≤ 2 := by
  nlinarith [sq_le_two_entropy_determinant_bounds_3 j, positivity_entropy_determinant_bounds j]

theorem weighted_sq_log_bound (I : Finset Nat_index_type) (j : ℕ) :
    transfer_structure_linear_algebra_transfer I j * log_ratio_expr j ^ 2 ≤ 2 * Real.log (Fintype.card (indexed_fin_tuple I)) := by
  have := log_monotone_entropy_determinant_bounds (Fintype.card_le_of_injective
    (Subtype.val : evaluation_continuity_factorization I j → Fin (2 ^ j) → indexed_fin_tuple I) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  rw [sq_eq_two_pow_neg, mul_div_left_comm, transfer_structure_linear_algebra_transfer]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact this.trans_eq (mul_comm _ _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
