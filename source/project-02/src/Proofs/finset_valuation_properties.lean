import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree.set_valuation_properties

open Filter
open scoped Pointwise

variable {K : Type} (τ : valuation_data_valuation_norm_height_bounds K)

theorem valuation_of_finset_nonneg (S : Finset K) : 0 ≤ τ.sup_2 S := by
  unfold valuation_data_valuation_norm_height_bounds.sup_2
  exact Real.iSup_nonneg fun _ => τ.v.nonneg _

theorem le_sup_of_finite {S : Finset K} {a : K} (ha : a ∈ S) : τ.v (τ.φ a) ≤ τ.sup_2 S := by
  unfold valuation_data_valuation_norm_height_bounds.sup_2
  exact le_ciSup (f := fun b : S => τ.v (τ.φ b)) (Set.finite_range _).bddAbove ⟨a, ha⟩

theorem set_valuation_le_sup {S : Finset K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ S, τ.v (τ.φ a) ≤ c) : τ.sup_2 S ≤ c := by
  unfold valuation_data_valuation_norm_height_bounds.sup_2
  exact Real.iSup_le (fun a => h a a.2) hc

theorem valuation_empty_set_is_zero : τ.sup_2 ∅ = 0 :=
  le_antisymm (set_valuation_le_sup τ le_rfl fun a ha => absurd ha (Finset.notMem_empty a)) (valuation_of_finset_nonneg τ _)

theorem fiber_function_constant {S : Finset K} (hS : S.Nonempty) : ∃ a ∈ S, τ.sup_2 S = τ.v (τ.φ a) := by
  have : Nonempty S := hS.coe_sort
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b : S => τ.v (τ.φ b))
  exact ⟨a, a.2, ha.symm⟩

theorem valuation_union_is_max [DecidableEq K] (S T : Finset K) : τ.sup_2 (S ∪ T) = max (τ.sup_2 S) (τ.sup_2 T) := by
  apply le_antisymm
  · refine set_valuation_le_sup τ ((valuation_of_finset_nonneg τ S).trans (le_max_left _ _)) fun a ha => ?_
    rcases Finset.mem_union.mp ha with h | h
    · exact (le_sup_of_finite τ h).trans (le_max_left _ _)
    · exact (le_sup_of_finite τ h).trans (le_max_right _ _)
  · exact max_le (set_valuation_le_sup τ (valuation_of_finset_nonneg τ _) fun a ha => le_sup_of_finite τ (Finset.mem_union_left T ha))
      (set_valuation_le_sup τ (valuation_of_finset_nonneg τ _) fun a ha => le_sup_of_finite τ (Finset.mem_union_right S ha))

theorem valuation_of_singleton (a : K) : τ.sup_2 {a} = τ.v (τ.φ a) :=
  le_antisymm (set_valuation_le_sup τ (τ.v.nonneg _) fun b hb => by rw [Finset.mem_singleton.mp hb])
    (le_sup_of_finite τ (Finset.mem_singleton_self a))

theorem sup_mul_distributes [Field K] [DecidableEq K] {S T : Finset K}
    (hm : ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b) : τ.sup_2 (S * T) = τ.sup_2 S * τ.sup_2 T := by
  apply le_antisymm
  · refine set_valuation_le_sup τ (mul_nonneg (valuation_of_finset_nonneg τ S) (valuation_of_finset_nonneg τ T)) fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hc
    rw [hm a ha b hb, map_mul]
    exact mul_le_mul (le_sup_of_finite τ ha) (le_sup_of_finite τ hb) (τ.v.nonneg _) (valuation_of_finset_nonneg τ S)
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [valuation_empty_set_is_zero, zero_mul]
      exact valuation_of_finset_nonneg τ _
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [valuation_empty_set_is_zero, mul_zero]
      exact valuation_of_finset_nonneg τ _
    obtain ⟨a, ha, idempotent_commutes_with_a⟩ := fiber_function_constant τ hS
    obtain ⟨b, hb, matrix_dim⟩ := fiber_function_constant τ hT
    rw [idempotent_commutes_with_a, matrix_dim, ← map_mul, ← hm a ha b hb]
    exact le_sup_of_finite τ (Finset.mul_mem_mul ha hb)

theorem divisibility_iff_nonzero_witness [Field K] {S : Finset K} (h0 : τ.φ 0 = 0) (kernel_nonzero : ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0) :
    0 < τ.sup_2 S ↔ ∃ a ∈ S, a ≠ 0 := by
  constructor
  · intro hpos
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [valuation_empty_set_is_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    obtain ⟨a, ha, idempotent_commutes_with_a⟩ := fiber_function_constant τ hS
    refine ⟨a, ha, fun h => ?_⟩
    rw [idempotent_commutes_with_a, h, h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨a, ha, ha0⟩
    exact (τ.v.pos (kernel_nonzero a ha ha0)).trans_le (le_sup_of_finite τ ha)

theorem val_X_multiplicative [Field K] (S T : Finset K) :
    ∀ᶠ τ in gen K, ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  exact phi_converges_to_ring_hom.mul a b

theorem ev_nonzero_of_units [Field K] (S : Finset K) : ∀ᶠ τ in gen K, ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0 := by
  rw [eventually_all_finset]
  intro a _
  by_cases ha : a = 0
  · exact .of_forall fun _ h => absurd ha h
  · exact (phi_converges_to_ring_hom.map_ne_zero_2 ha).mono fun _ h _ => h

end bounded_height_framework.scheme_height_bounds.binary_tree.set_valuation_properties

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter
open scoped Classical Pointwise

theorem finite_set_valuation_properties_valuation_norm_height_bounds_2 : statement_e_alias := by
  intro K _ S T
  refine ⟨fun τ => ⟨set_valuation_properties.valuation_of_finset_nonneg τ S, set_valuation_properties.valuation_union_is_max τ S T,
    fun a ha => set_valuation_properties.le_sup_of_finite τ ha, set_valuation_properties.valuation_of_singleton τ, set_valuation_properties.fiber_function_constant τ⟩, ?_⟩
  filter_upwards [set_valuation_properties.val_X_multiplicative S T, phi_converges_to_ring_hom.zero_2, set_valuation_properties.ev_nonzero_of_units S] with τ hm h0 kernel_nonzero
  exact ⟨set_valuation_properties.sup_mul_distributes τ hm, set_valuation_properties.divisibility_iff_nonzero_witness τ h0 kernel_nonzero⟩

end bounded_height_framework.scheme_height_bounds.binary_tree
