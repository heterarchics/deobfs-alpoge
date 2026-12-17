module

public import Proofs.stabilizer_perm_symmetry

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds

section sum_type_family
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem entropy_nonneg_entropy_determinant_bounds (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ log_fiber_cardinality T v := Real.log_natCast_nonneg _

theorem entropy_upper_bound_by_finite_support (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : log_fiber_cardinality T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [log_fiber_cardinality, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem entropy_lower_bound_by_injection {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ log_fiber_cardinality T v :=
  log_monotone_nat_entropy_determinant_bounds (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end sum_type_family

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : graded_system Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

theorem card_functions_exp_log_card (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem nonempty_types_from_nonzero_coefficient (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (evaluation_continuity_factorization I j) :=
  let ⟨r, i, ω, _⟩ := nonzero_determinant_exists_decomposition h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem entropy_false_case_upper_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl false) ≤ n * relation_module I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := nonempty_types_from_nonzero_coefficient hn h
  refine entropy_upper_bound_by_finite_support h (univ : Finset ((Fin n → evaluation_continuity_factorization I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).approximation_step_frobenius_approximation_convergence ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := nonzero_determinant_implies_well_typed hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, card_functions_exp_log_card, card_functions_exp_log_card, Real.exp_add, relation_module]

private theorem entropy_true_case_finite_set_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, homogeneous_independent_count_bound (fun a => a) r = tau_at_rho τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) ≤ n * relation_module I j + c := by
  obtain ⟨-, -, _⟩ := nonempty_types_from_nonzero_coefficient hn h
  refine entropy_upper_bound_by_finite_support h ((univ : Finset (Fin n → evaluation_continuity_factorization I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).approximation_step_frobenius_approximation_convergence ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := nonzero_determinant_implies_well_typed hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, card_functions_exp_log_card, Real.exp_add, relation_module]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem entropy_true_case_neg_mul_log_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) ≤ n * relation_module I j + n * ∑ r, Real.negMulLog (tau_at_rho τ r / n) := by
  classical
  exact entropy_true_case_finite_set_bound hn h {r | homogeneous_independent_count_bound (fun a => a) r = tau_at_rho τ} (by simp)
    (cardinality_exp_entropy_bound hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem entropy_true_case_log_card_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) ≤ n * relation_module I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := nonempty_types_from_nonzero_coefficient hn h
  exact entropy_true_case_finite_set_bound hn h univ (by simp) (card_functions_exp_log_card ρ n).le

theorem entropy_true_case_lower_bound (h : coeff_sum_abbreviation s I E j n τ ≠ 0) : n * relation_module I j ≤ log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := nonzero_determinant_exists_decomposition h
  have := entropy_lower_bound_by_injection (T := coeff_sum_abbreviation s I E j n τ) (fun ω : Fin n → evaluation_continuity_factorization I j => indicator_map s E r i ω (.inl true))
    (fun _ _ e => (injectivity_of_true_branch_construction e).2) fun ω => ⟨_, ho.multi_term_determinant_nonzero ω, rfl⟩
  simpa [relation_module] using this

theorem entropy_inr_case_upper_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) (e : E) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, tau_at_kappa τ c * entropy_of_partition (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := nonempty_types_from_nonzero_coefficient hn h
  let approximation_step_frobenius_approximation_convergence : κ → Finset (admissible_sequence_structure I j) := fun c => univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (s.x c e))
  let W : Finset (Fin n → κ) := {i | homogeneous_independent_count_bound (fun a => a) i = tau_at_kappa τ}
  refine entropy_upper_bound_by_finite_support h (W.sigma fun i => Fintype.piFinset fun k => approximation_step_frobenius_approximation_convergence (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := nonzero_determinant_implies_well_typed hx
    refine ⟨⟨i, fun k => (ω k).approximation_step_frobenius_approximation_convergence (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.mod_index, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have almost_every (c : κ) : (#(approximation_step_frobenius_approximation_convergence c) : ℝ) = Real.exp (entropy_of_partition (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have log_height_bound_2 : ∀ i ∈ W, (#(Fintype.piFinset fun k => approximation_step_frobenius_approximation_convergence (i k)) : ℝ) =
        Real.exp (∑ c, tau_at_kappa τ c * entropy_of_partition (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => almost_every (i k), ← Real.exp_sum,
        fiber_count_sum_decomposition (fun a => a) i fun c => entropy_of_partition (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl log_height_bound_2, sum_const, nsmul_eq_mul, Real.exp_add, ← card_functions_exp_log_card]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem sq_eq_two_pow_neg (j : ℕ) : eval_option_pl_u j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem sq_le_two_entropy_determinant_bounds_2 (j : ℕ) : eval_option_pl_u j ^ 2 ≤ 2 := by
  rw [sq_eq_two_pow_neg]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem le_eta (j : ℕ) : eval_option_pl_u j ≤ 2 := by nlinarith [sq_le_two_entropy_determinant_bounds_2 j, positivity_entropy_determinant_bounds j]

theorem weighted_sq_le_log_card (I : Finset Nat_index_type) (j : ℕ) : relation_module I j * eval_option_pl_u j ^ 2 ≤ 2 * Real.log (Fintype.card (additive_characteroid_structure I)) := by
  have h : relation_module I j ≤ 2 ^ j * Real.log (Fintype.card (additive_characteroid_structure I)) := by
    have := log_monotone_nat_entropy_determinant_bounds (Fintype.card_le_of_injective (fun ω : evaluation_continuity_factorization I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [sq_eq_two_pow_neg]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
