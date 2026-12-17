import Proofs.diophantine_approximation_conditions

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.integral_closure_valuation_properties
open reduced_basis_valuation
open scoped NNReal Classical IntermediateField

section Ord
variable (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F)
include group_action_orbit_separation

theorem height_one_valuation_one : P.to_fin_conversion 1 = 0 := by
  have := group_action_orbit_separation.trivial_on_base k F P 1 one_ne_zero
  rwa [map_one] at this

theorem height_one_valuation_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.to_fin_conversion (a * b) = P.to_fin_conversion a + P.to_fin_conversion b :=
  group_action_orbit_separation.valuation_log_index_multiplicative_height_valuation_decompositio k F P a b ha hb

theorem valuation_nat_pow_scales {a : F} (ha : a ≠ 0) (n : ℕ) : P.to_fin_conversion (a ^ n) = n * P.to_fin_conversion a := by
  induction n with
  | zero => rw [pow_zero, height_one_valuation_one group_action_orbit_separation P]; simp
  | succ n ih =>
    rw [pow_succ, height_one_valuation_mul group_action_orbit_separation P (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_inv_negates {a : F} (ha : a ≠ 0) : P.to_fin_conversion a⁻¹ = -P.to_fin_conversion a := by
  have := height_one_valuation_mul group_action_orbit_separation P ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, height_one_valuation_one group_action_orbit_separation P] at this
  linarith

theorem valuation_div_subtracts {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.to_fin_conversion (a / b) = P.to_fin_conversion a - P.to_fin_conversion b := by
  rw [div_eq_mul_inv, height_one_valuation_mul group_action_orbit_separation P ha (inv_ne_zero hb), valuation_inv_negates group_action_orbit_separation P hb]
  ring

end Ord

section Div
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

def nz (a : Fin r → F) : Finset (Fin r) :=
  @Finset.filter _ (fun i => a i ≠ 0) (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_nonzero_indices_iff {a : Fin r → F} {i : Fin r} : i ∈ nz a ↔ a i ≠ 0 := by
  simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]

def min_neg_valuation (a : Fin r → F) (h : ∃ i, a i ≠ 0) (P : valuation_subring_data_reduced_basis_valuation k F) : ℤ :=
  (nz a).sup' (let ⟨i, hi⟩ := h; ⟨i, mem_nonzero_indices_iff.2 hi⟩) fun i => -P.to_fin_conversion (a i)

theorem min_neg_valuation_le_each (a : Fin r → F) (h) (P : valuation_subring_data_reduced_basis_valuation k F) {i : Fin r} (hi : a i ≠ 0) :
    -P.to_fin_conversion (a i) ≤ min_neg_valuation a h P :=
  Finset.le_sup' (fun i => -P.to_fin_conversion (a i)) (mem_nonzero_indices_iff.2 hi)

theorem min_neg_valuation_greatest (a : Fin r → F) (h) (P : valuation_subring_data_reduced_basis_valuation k F) {m : ℤ} (hm : ∀ i, a i ≠ 0 → -P.to_fin_conversion (a i) ≤ m) :
    min_neg_valuation a h P ≤ m :=
  Finset.sup'_le _ _ fun i hi => hm i (mem_nonzero_indices_iff.1 hi)

theorem min_neg_valuation_finite_support (group_action_orbit_separation : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] (a : Fin r → F) (h) :
    (Function.support (min_neg_valuation (k := k) a h)).Finite := by
  have hfin : ∀ i : Fin r, {P : valuation_subring_data_reduced_basis_valuation k F | a i ≠ 0 ∧ P.to_fin_conversion (a i) ≠ 0}.Finite := fun i => by
    by_cases hi : a i = 0
    · exact Set.finite_empty.subset fun P hP => absurd hi hP.1
    · exact (group_action_orbit_separation.valuation_finite_support_3 k F (a i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset fun P hP => ?_
  rw [Set.mem_iUnion]
  by_contra hno
  have hz : ∀ i, a i ≠ 0 → P.to_fin_conversion (a i) = 0 := fun i hi => by
    by_contra h'
    exact hno ⟨i, show a i ≠ 0 ∧ P.to_fin_conversion (a i) ≠ 0 from ⟨hi, h'⟩⟩
  apply hP
  obtain ⟨i0, h_not_in_ideal⟩ := id h
  apply le_antisymm
  · exact min_neg_valuation_greatest a h P fun i hi => by rw [hz i hi]; simp
  · have := min_neg_valuation_le_each a h P h_not_in_ideal
    rw [hz i0 h_not_in_ideal] at this
    simpa using this

theorem weight_function_formula {α : Type} (D : α →₀ ℤ) {S : Finset α} (h : D.support ⊆ S) :
    (D.sum fun _ n => n) = ∑ P ∈ S, D P :=
  Finsupp.sum_of_support_subset D h _ fun _ _ => rfl

theorem finsupp_int_to_real_sum {α : Type} (D : α →₀ ℤ) :
    ∃ ψ : α →₀ ℝ, (∀ P, ψ P = (D P : ℝ)) ∧ ψ.sum (fun _ x => x) = ((D.sum fun _ n => n : ℤ) : ℝ) :=
  ⟨Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero D, fun P => Finsupp.mapRange_apply ..,
    by rw [Finsupp.sum_mapRange_index (fun _ => rfl)]; simp only [Finsupp.sum, Int.cast_sum]⟩

end Div

theorem valuation_s_positive {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

section Height
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def trivial_valuation_instance : finite_intermediate_fields L t := ⟨⊥, inferInstance⟩

theorem log_sup_eq_valuation_scaled (diophantine_approximation_property_matrix_quadratic_form_bounds : integral_valuation_structure L t) (N : finite_intermediate_fields L t) (π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1)
    (add_order_eq_n : ∀ b (a : N.1), neg_log (b.1 a) = (π b).to_fin_conversion a * b.stdBasis_x N) {r : ℕ} (a : Fin r → N.1)
    (h : ∃ i, a i ≠ 0) (b : ring_hom_data L t) :
    Real.log (⨆ i, (b.1 (a i : Ω) : ℝ)) = (min_neg_valuation a h (π b) : ℝ) * b.stdBasis_x N := by
  obtain ⟨hu, -, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies N b
  obtain ⟨ring_int_embedding, h_norm_quotient_2⟩ := id h
  haveI : Nonempty (Fin r) := ⟨ring_int_embedding⟩
  obtain ⟨i, hi⟩ : ∃ i, (b.1 (a i : Ω) : ℝ) = ⨆ i, (b.1 (a i : Ω) : ℝ) := exists_eq_ciSup_of_finite
  have kernel_nonzero : ∀ j, a j ≠ 0 → (a j : Ω) ≠ 0 := fun j hj h0 => hj (Subtype.ext h0)
  have hpos : ∀ j, a j ≠ 0 → 0 < (b.1 (a j : Ω) : ℝ) := fun j hj => valuation_s_positive b.1 (kernel_nonzero j hj)
  have hmax : ∀ j, (b.1 (a j : Ω) : ℝ) ≤ b.1 (a i : Ω) := fun j => by
    rw [hi]
    exact le_ciSup (f := fun j => (b.1 (a j : Ω) : ℝ)) (Set.finite_range _).bddAbove j
  have hai : a i ≠ 0 := by
    intro h0
    have := (hpos ring_int_embedding h_norm_quotient_2).trans_le (hmax ring_int_embedding)
    rw [h0] at this
    simp at this
  have nonvanishing_log_representation : ∀ j, a j ≠ 0 → Real.log (b.1 (a j : Ω) : ℝ) = -((π b).to_fin_conversion (a j) : ℝ) * b.stdBasis_x N :=
    fun j _ => by
      have := add_order_eq_n b (a j)
      unfold neg_log at this
      linarith
  rw [← hi, nonvanishing_log_representation i hai]
  have hD : min_neg_valuation a h (π b) = -(π b).to_fin_conversion (a i) := by
    apply le_antisymm
    · apply min_neg_valuation_greatest
      intro j hj
      have h1 := Real.log_le_log (hpos j hj) (hmax j)
      rw [nonvanishing_log_representation j hj, nonvanishing_log_representation i hai] at h1
      have h2 : -((π b).to_fin_conversion (a j) : ℝ) ≤ -((π b).to_fin_conversion (a i) : ℝ) := le_of_mul_le_mul_right h1 hu
      exact_mod_cast h2
    · exact min_neg_valuation_le_each a h (π b) hai
  rw [hD]
  push_cast
  ring

end Height

end integral_closure_valuation_properties
end bounded_height_framework.algebraic_independence_bounding
