module
public import Proofs.derivation_leibniz_rule

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations

variable {L K : Type} [CommRing L] [CommRing K] [Algebra L K]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem degree_eq_zero_plus_tail_degree {g : ℕ} (α : Fin (g + 1) →₀ ℕ) : α.degree = α 0 + α.tail.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp [Finsupp.tail_apply]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem degree_one_implies_single {g : ℕ} {t : Fin g →₀ ℕ} (ht : t.degree = 1) :
    ∃ j, t = Finsupp.single j 1 := by
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    simp at ht
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
    by_contra! h
    exact height_of_finite_family_nonneg (Finsupp.ext h)
  have hle : t j ≤ 1 := by
    rw [← ht, Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have sieve_exists : Finsupp.single j 1 ≤ t := by
    intro i
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · exact Nat.zero_le _
  have total_coeff_degree : (t - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree (add_tsub_cancel_of_le sieve_exists)
    rw [map_add, Finsupp.degree_single, ht] at this
    omega
  refine ⟨j, ?_⟩
  rw [← add_tsub_cancel_of_le sieve_exists, (Finsupp.degree_eq_zero_iff _).1 total_coeff_degree, add_zero]

theorem iterated_derivation_zero_is_id {g : ℕ} (D : Fin g → Derivation L K K) : prod_derivation_powers D 0 = 1 := by
  simp [prod_derivation_powers]

theorem iterate_derivation_preserves_subring (R : Subring K) (D : Derivation L K K) (hD : ∀ r ∈ R, D r ∈ R) (n : ℕ) :
    ∀ r ∈ R, ((D : K →ₗ[L] K) ^ n) r ∈ R := by
  induction n with
  | zero => intro r hr; simpa using hr
  | succ n ih =>
    intro r hr
    rw [pow_succ', Module.End.mul_apply]
    exact hD _ (ih r hr)

theorem multi_derivation_preserves_subring (R : Subring K) {g : ℕ} (D : Fin g → Derivation L K K)
    (hD : ∀ j, ∀ r ∈ R, D j r ∈ R) (α : Fin g →₀ ℕ) : ∀ r ∈ R, prod_derivation_powers D α r ∈ R := by
  induction g with
  | zero =>
    intro r hr
    have : α = 0 := Subsingleton.elim _ _
    rw [this, iterated_derivation_zero_is_id]
    exact hr
  | succ g ih =>
    intro r hr
    rw [iterated_derivation_factor, Module.End.mul_apply]
    exact iterate_derivation_preserves_subring R (D 0) (hD 0) _ _ (ih (fun i => D i.succ) (fun j => hD j.succ) α.tail r hr)

theorem kernel_element_killed_by_iterate (D : Derivation L K K) {x : K} (hx : D x = 0) {n : ℕ} (hn : n ≠ 0) :
    ((D : K →ₗ[L] K) ^ n) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, Module.End.mul_apply, Derivation.coeFn_coe, hx, map_zero]

theorem multi_derivation_killed_on_joint_kernel {g : ℕ} (D : Fin g → Derivation L K K) {x : K} (hx : ∀ j, D j x = 0)
    {α : Fin g →₀ ℕ} (hα : α ≠ 0) : prod_derivation_powers D α x = 0 := by
  induction g with
  | zero => exact absurd (Subsingleton.elim α 0) hα
  | succ g ih =>
    rw [iterated_derivation_factor, Module.End.mul_apply]
    by_cases ht : α.tail = 0
    · rw [ht, iterated_derivation_zero_is_id, Module.End.one_apply]
      refine kernel_element_killed_by_iterate _ (hx 0) fun h0 => hα ?_
      rw [← Finsupp.cons_tail α, h0, ht, Finsupp.cons_zero_zero]
    · rw [ih (fun i => D i.succ) (fun j => hx j.succ) ht, map_zero]

theorem single_index_derivation_equals_component {g : ℕ} (D : Fin g → Derivation L K K) (x : K) (j : Fin g) :
    prod_derivation_powers D (Finsupp.single j 1) x = D j x := by
  induction g with
  | zero => exact j.elim0
  | succ g ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [← Finsupp.cons_zero_eq_single_zero, iterated_derivation_factor, Finsupp.cons_zero, Finsupp.tail_cons,
        iterated_derivation_zero_is_id, Module.End.mul_apply, Module.End.one_apply, pow_one, Derivation.coeFn_coe]
    · rw [← Finsupp.cons_zero_single_eq_single_succ, iterated_derivation_factor, Finsupp.cons_zero, Finsupp.tail_cons,
        pow_zero, one_mul, ih (fun i => D i.succ) j']

theorem second_order_vanishing_on_kernel {g : ℕ} (D : Fin g → Derivation L K K) {x : K}
    (hx : ∀ j k, D k (D j x) = 0) {α : Fin g →₀ ℕ} (hα : 2 ≤ α.degree) : prod_derivation_powers D α x = 0 := by
  induction g with
  | zero =>
    rw [Subsingleton.elim α 0] at hα
    simp at hα
  | succ g ih =>
    rw [iterated_derivation_factor, Module.End.mul_apply]
    rw [degree_eq_zero_plus_tail_degree] at hα
    rcases Nat.lt_or_ge α.tail.degree 2 with h | h
    · interval_cases htd : α.tail.degree
      · rw [(Finsupp.degree_eq_zero_iff _).1 htd, iterated_derivation_zero_is_id, Module.End.one_apply]
        obtain ⟨m, hm⟩ : ∃ m, α 0 = m + 1 := ⟨α 0 - 1, by omega⟩
        rw [hm, pow_succ, Module.End.mul_apply]
        exact kernel_element_killed_by_iterate _ (hx 0 0) (by omega)
      · obtain ⟨j, hj⟩ := degree_one_implies_single htd
        rw [hj, single_index_derivation_equals_component]
        exact kernel_element_killed_by_iterate _ (hx j.succ 0) (by omega)
    · rw [ih (fun i => D i.succ) (fun j k => hx j.succ k.succ) h, map_zero]

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
