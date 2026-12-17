module
public import Proofs.modular_data_recursive_lift

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace modular_data_structure
variable (L : modular_data_structure)

theorem digit_at_top_equals_last : L.lambda_at_least_100 L.n = lift_vec_to_O L.Z := by
  simp [lambda_at_least_100, recursive_lift_sequence]

theorem digit_recursive_formula_digit_representation {k : ℕ} (hk : k < L.n) (ω : product_finite_type) :
    L.lambda_at_least_100 k ω = (((lift_vec_to_O (L.X k) ω + (L.s : ℤ) * L.lambda_at_least_100 (k + 1) ω : ℤ) : ZMod (L.M k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [lambda_at_least_100, h, recursive_lift_sequence]
  rw [h']

theorem digit_bounds {k : ℕ} (hk : k ≤ L.n) (ω : product_finite_type) : 0 ≤ L.lambda_at_least_100 k ω ∧ L.lambda_at_least_100 k ω < L.M k := by
  rcases Nat.lt_or_ge k L.n with h | h
  · rw [L.digit_recursive_formula_digit_representation h]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = L.n := le_antisymm hk h
    subst hk'
    rw [L.digit_at_top_equals_last]
    simp only [lift_vec_to_O, M, Nat.sub_self, mul_zero, zero_add]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem suffix_digits_well_defined {j : ℕ} (hj : j ≤ L.n) {ω ω' : product_finite_type}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (one_point_weighted_sum_probabilistic_independence_bounds : L.Z ω = L.Z ω') :
    L.recursive_lift_sequence j ω = L.recursive_lift_sequence j ω' := by
  induction j with
  | zero => simp [recursive_lift_sequence, lift_vec_to_O, one_point_weighted_sum_probabilistic_independence_bounds]
  | succ j ih =>
    simp only [recursive_lift_sequence, lift_vec_to_O]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem small_at_n_equals_top (top : product_finite_type → ℤ) : L.small top L.n = top := by
  simp [small, generic_lift_sequence]

theorem small_recursive_formula_digit_representation (top : product_finite_type → ℤ) {k : ℕ} (hk : k < L.n) (ω : product_finite_type) :
    L.small top k ω =
      (((lift_vec_to_O (L.X k) ω + (L.q₀ : ℤ) * L.small top (k + 1) ω : ℤ) : ZMod (L.modulus_exponent_shifted k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [small, h, generic_lift_sequence]
  rw [h']

theorem small_range_bound (top : product_finite_type → ℤ) {k : ℕ} (hk : k < L.n) (ω : product_finite_type) :
    0 ≤ L.small top k ω ∧ L.small top k ω < L.modulus_exponent_shifted k := by
  rw [L.small_recursive_formula_digit_representation top hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem carry_digit_range_bound {c : ℤ} (hc : c = 0 ∨ c = 1) (ω : product_finite_type) :
    0 ≤ L.scaled_R_element c ω ∧ L.scaled_R_element c ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
  have h0 : (0 : ℤ) ≤ lift_vec_to_O L.R ω := Int.natCast_nonneg _
  have h1 : lift_vec_to_O L.R ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
    simp only [lift_vec_to_O]; exact_mod_cast ZMod.val_lt _
  have hp : (0 : ℤ) < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := pow_pos (by exact_mod_cast L.q₀.2.pos) _
  rcases hc with rfl | rfl <;> simp [scaled_R_element] <;> omega

theorem small_suffix_well_defined (top : product_finite_type → ℤ) {j : ℕ} (hj : j ≤ L.n) {ω ω' : product_finite_type}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (ht : top ω = top ω') :
    L.generic_lift_sequence top j ω = L.generic_lift_sequence top j ω' := by
  induction j with
  | zero => simp [generic_lift_sequence, ht]
  | succ j ih =>
    simp only [generic_lift_sequence, lift_vec_to_O]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem measurable_truncated_sigma_algebra {k : ℕ} (hk : k ≤ L.n) :
    measurable_wrt (L.lambda_at_least_100 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  exact L.suffix_digits_well_defined (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem measurable_small_shifted_sigma_algebra (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    measurable_wrt (L.small (L.scaled_R_element c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  have hR : L.R ω = L.R ω' := congrArg Prod.snd h
  refine L.small_suffix_well_defined _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [scaled_R_element, lift_vec_to_O, hR]

def blank_if_flag {k : ℕ} (hk : k < L.n) :=
  fun ω : product_finite_type => ((fun j : {j : Fin L.n // j ≠ ⟨k, hk⟩} => L.X j ω), L.Z ω, L.R ω,
    fun j : Fin L.N => (L.sign_order_encard_bounds j ω, L.polynomial_closure j ω))

theorem X_k_is_regularity {k : ℕ} (hk : k < L.n) : uniform_random_variable (shifted_pair (L.X k) (L.blank_if_flag hk)) := by
  have h := independent_family_measure.indep_equiv_map L.unit_interval_measure
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin L.n) fun j : Fin L.n =>
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (j : ℕ) - 1) + L.b₀))).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem X_k_measurable {k : ℕ} (hk : k < L.n) : uniform_random_variable (L.X k) := (indep_pair_iff_probabilistic_independence_bounds_3.1 (L.X_k_is_regularity hk)).1

theorem X_k_indep_of_omit_k {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.blank_if_flag hk) :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (L.X_k_is_regularity hk)).2.2

theorem z_is_measurable : uniform_random_variable L.Z :=
  independent_family_measure.indep_fst (indep_pair_iff_probabilistic_independence_bounds_3.1 L.unit_interval_measure).2.1

theorem relation_transitivity_componentwise_independence_bounds {Γ Δ Θ : Type} {A : product_finite_type → Γ} {B : product_finite_type → Δ} {C : product_finite_type → Θ} (h : measurable_wrt A B) (h' : measurable_wrt B C) :
    measurable_wrt A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem trunc_k_plus_1_measurable_wrt_omit_k {k : ℕ} (hk : k < L.n) :
    measurable_wrt (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.Z ω)) (L.blank_if_flag hk) := by
  intro ω ω' h
  simp only [blank_if_flag, Prod.mk.injEq] at h
  obtain ⟨hX, one_point_weighted_sum_probabilistic_independence_bounds, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) one_point_weighted_sum_probabilistic_independence_bounds
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem trunc_k_plus_1_R_measurable_wrt_omit_k {k : ℕ} (hk : k < L.n) :
    measurable_wrt (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.R ω)) (L.blank_if_flag hk) := by
  intro ω ω' h
  simp only [blank_if_flag, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem X_k_indep_of_M_trunc {k : ℕ} (hk : k < L.n) : Indep (L.X k) (slice_by_fixed_q (L.M (k + 1)) (L.lambda_at_least_100 (k + 1))) :=
  (L.X_k_indep_of_omit_k hk).mono (independent_family_measure.indep_self _)
    (relation_transitivity_componentwise_independence_bounds (independent_family_measure.loc_composed_measurable (L.lambda_at_least_100 (k + 1)) fun z : ℤ => (z : ZMod (L.M (k + 1))))
      (relation_transitivity_componentwise_independence_bounds (L.measurable_truncated_sigma_algebra (by omega)) (L.trunc_k_plus_1_measurable_wrt_omit_k hk)))

theorem X_k_indep_of_small_k_plus_1 (c : ℤ) {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.small (L.scaled_R_element c) (k + 1)) :=
  (L.X_k_indep_of_omit_k hk).mono (independent_family_measure.indep_self _)
    (relation_transitivity_componentwise_independence_bounds (L.measurable_small_shifted_sigma_algebra c (by omega)) (L.trunc_k_plus_1_R_measurable_wrt_omit_k hk))

theorem M_recursive_step {k : ℕ} (hk : k < L.n) : L.M k = L.s * L.M (k + 1) := by
  simp only [M, s]
  rw [← pow_add]
  congr 1
  have : L.n - k = L.n - (k + 1) + 1 := by omega
  rw [this]; ring

theorem equals_u_times_M_digit_representation (k : ℕ) : L.modulus_exponent_shifted k = L.u * L.M (k + 1) := by
  simp only [modulus_exponent_shifted, M, u]
  rw [← pow_add, Nat.sub_sub]
  congr 1; ring

theorem s_divides_digit_representation (k : ℕ) : L.s ∣ L.modulus_exponent_shifted k := by
  simp only [s, modulus_exponent_shifted]
  apply Nat.pow_dvd_pow
  have h1 : L.b ≤ L.b₀ := le_trans (Nat.le_add_left _ _) L.sieve_width_bound
  calc 2 * L.b = L.b + L.b := two_mul _
    _ ≤ L.b + L.b₀ := by omega
    _ ≤ L.b + 2 * L.b * (L.n - k - 1) + L.b₀ := Nat.add_le_add_right (Nat.le_add_right _ _) _

end modular_data_structure
end additive_combinatorics_sieve
