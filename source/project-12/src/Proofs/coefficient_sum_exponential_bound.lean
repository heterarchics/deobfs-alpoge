module

public import Proofs.stabilizer_perm_symmetry

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : zeta_function_structure Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

abbrev abs_value_of_component (s : zeta_function_structure Nat_index_type ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem sum_bound_under_over_condition {M : ℝ} (omega1_relation : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, well_typed_multi_term_structure s τ r i) → ∑ i ∈ U, ∏ k, abs_value_of_component s (r k) (i k) ≤ M)
    (a : Fin n → pair_type_definition ρ κ I j) (W : Finset (bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j)) (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(coeff_sum_abbreviation s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, coeff_sum_abbreviation s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, kernel_nonzero_3⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := nonzero_determinant_implies_well_typed kernel_nonzero_3
  let U : Finset (Fin n → κ) := {i | well_typed_multi_term_structure s τ r i}
  have hU (i) (hi : i ∈ U) : well_typed_multi_term_structure s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(coeff_sum_abbreviation s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => indicator_map s E r i ω, |(coeff_sum_abbreviation s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := nonzero_determinant_implies_well_typed (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := injectivity_of_true_branch_construction ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, abs_value_of_component s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (injectivity_of_false_branch_construction (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).multi_term_determinant_formula, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem nonzero_witness_exponential_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), well_typed_multi_term_structure s τ r₀ i₀ ∧ ∀ (a : Fin n → pair_type_definition ρ κ I j)
      (W : Finset (bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(coeff_sum_abbreviation s I E j n τ x : ℝ)| ≤
        Real.exp (conditional_mutual_info_like (abs_value_of_component s) n (pair_multiset_count r₀ i₀) + Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := nonzero_determinant_exists_decomposition h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => well_typed_multi_term_structure s τ p.1 p.2)
    (fun p => conditional_mutual_info_like (abs_value_of_component s) n (pair_multiset_count p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, sum_bound_under_over_condition (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine fiber_sum_polynomial_bound r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (product_sum_exp_bound_entropy_determinant_bounds_2 (abs_value_of_component s) hn r (pair_multiset_count r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
