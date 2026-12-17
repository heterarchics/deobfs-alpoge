module

public import Proofs.stabilizer_perm_invariance

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : zeta_measure_structure Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

abbrev abs_value_of_component (s : zeta_measure_structure Nat_index_type ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem sum_abs_coefficient_bound {M : ℝ} (omega1_relation : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, type_consistent_structure s τ r i) →
      ∑ i ∈ U, ∏ k, abs_value_of_component s (r k) (i k) ≤ M)
    (a : Fin n → pair_type_definition ρ κ I j) (W : Finset (bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j))
    (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(coeff_sum_abbreviation s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h0 : ∃ x ∈ W, coeff_sum_abbreviation s I E j n τ x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := h0
    obtain ⟨r, i₀, ω, -, rfl⟩ := nonzero_determinant_implies_well_typed h₀
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (univ.filter (type_consistent_structure s τ r)).image (indicator_map s E r · ω)) ?_
      fun _ _ _ => abs_nonneg _).trans ?_
    · intro x hx
      obtain ⟨hxW, kernel_nonzero_2⟩ := mem_filter.1 hx
      obtain ⟨r', i, ω', ho, rfl⟩ := nonzero_determinant_implies_well_typed (Rat.cast_ne_zero.1 (abs_ne_zero.1 kernel_nonzero_2))
      obtain ⟨rfl, rfl⟩ := injectivity_of_rank_and_weight_in_right_case ((hW _ hxW).trans (hW _ hx₀).symm)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ho⟩)
    rw [sum_image fun i _ i' _ h => (injectivity_of_index_and_weight_in_left_case (congrFun h (.inl false))).1]
    refine (sum_congr rfl fun i hi => ?_).trans_le (hM r _ fun i hi => (mem_filter.1 hi).2)
    rw [(mem_filter.1 hi).2.determinant_as_product_of_coefficients]
    push_cast
    exact abs_prod _ _
  · push_neg at h0
    rw [sum_eq_zero fun x hx => by simp [h0 x hx]]
    exact omega1_relation

theorem nonzero_coefficient_exp_bound (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), type_consistent_structure s τ r₀ i₀ ∧ ∀ (a : Fin n → pair_type_definition ρ κ I j)
      (W : Finset (bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(coeff_sum_abbreviation s I E j n τ x : ℝ)| ≤
        Real.exp (conditional_mutual_info_like (abs_value_of_component s) n (joint_multiplicity r₀ i₀) +
          Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r, i, -, ho⟩ := nonzero_determinant_exists_decomposition h
  obtain ⟨⟨r₀, i₀⟩, hm, hmax⟩ :=
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => type_consistent_structure s τ p.1 p.2).exists_max_image
      (fun p => conditional_mutual_info_like (abs_value_of_component s) n (joint_multiplicity p.1 p.2)) ⟨(r, i), mem_filter.2 ⟨mem_univ _, ho⟩⟩
  refine ⟨r₀, i₀, (mem_filter.1 hm).2, fun a W hW =>
    sum_abs_coefficient_bound (by positivity) (fun r U hU => ?_) a W hW⟩
  refine (fiber_sum_bound_entropy_determinant_bounds r U (fun i => ∏ k, abs_value_of_component s (r k) (i k))
    (Real.exp_nonneg (conditional_mutual_info_like (abs_value_of_component s) n (joint_multiplicity r₀ i₀))) fun i hi => ?_).trans_eq ?_
  · refine (product_sum_exp_bound_entropy_determinant_bounds_3 (abs_value_of_component s) hn r (joint_multiplicity r i) _ (fun i' hi' => (mem_filter.1 hi').2)
      fun i' hi' k => ?_).trans
      (Real.exp_le_exp.2 (hmax (r, i) (mem_filter.2 ⟨mem_univ _, hU i hi⟩)))
    exact abs_pos.2 (by exact_mod_cast (hU i' (mem_filter.1 hi').1).ne k)
  · rw [add_comm (conditional_mutual_info_like _ _ _), Real.exp_add, mul_comm (_ * _ : ℝ) (Real.log _), Real.exp_mul,
      Real.exp_log (by positivity)]
    norm_cast

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
