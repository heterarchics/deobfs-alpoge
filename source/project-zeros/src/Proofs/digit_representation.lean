module
public import Proofs.field_valuation_data

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace field_data_structure_field_valuation_galois
namespace digit_representation
variable {b : Module.Basis D ℤ (𝓞 L)}

theorem repr_nat_mul (s : ℕ) (t : 𝓞 L) (j : D) : b.repr ((s : 𝓞 L) * t) j = s * b.repr t j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem repr_equivFun_symm (f : D → ℤ) (j : D) : b.repr (b.equivFun.symm f) j = f j := by
  simpa [Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply f) j

theorem repr_roundtrip_mod_q {q : ℕ} [NeZero q] {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) :
    lift_vec_to_O b (basis_repr_to_zmod b q t) = t := by
  apply b.repr.injective
  ext j
  rw [basis_repr_rounding b]
  simp only [basis_repr_to_zmod]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem repr_mod_reduce {q m : ℕ} (x : vec_mod_q D q) (j : D) :
    basis_repr_to_zmod b m (lift_vec_to_O b x) j = (((x j).val : ℕ) : ZMod m) := by
  simp only [basis_repr_to_zmod]
  rw [basis_repr_rounding b, Int.cast_natCast]

variable {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem digit_at_top_equals_last (ω : product_finite_type) : G.lambda_at_least_100 G.n ω = lift_vec_to_O b (G.Z ω) := by
  simp [field_data_structure_field_valuation_galois.lambda_at_least_100, field_data_structure_field_valuation_galois.recursive_lift_sequence]

theorem digit_recursive_formula_digit_representation {k : ℕ} (hk : k < G.n) (ω : product_finite_type) :
    G.lambda_at_least_100 k ω = lift_vec_to_O b (basis_repr_to_zmod b (G.M k) (lift_vec_to_O b (G.X k ω) + (G.s : 𝓞 L) * G.lambda_at_least_100 (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [field_data_structure_field_valuation_galois.lambda_at_least_100, h, field_data_structure_field_valuation_galois.recursive_lift_sequence]
  rw [h']

theorem small_at_n_equals_top (top : product_finite_type → 𝓞 L) : G.small top G.n = top := by
  simp [field_data_structure_field_valuation_galois.small, field_data_structure_field_valuation_galois.generic_lift_sequence]

theorem small_recursive_formula_digit_representation (top : product_finite_type → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : product_finite_type) :
    G.small top k ω = lift_vec_to_O b (basis_repr_to_zmod b (G.modulus_exponent_shifted k) (lift_vec_to_O b (G.X k ω) + G.π k * G.small top (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [field_data_structure_field_valuation_galois.small, h, field_data_structure_field_valuation_galois.generic_lift_sequence]
  rw [h']

theorem M_at_n_equals_B0 : G.M G.n = G.B₀ := by
  simp [field_data_structure_field_valuation_galois.M]

theorem M_recursive_step {k : ℕ} (hk : k < G.n) : G.M k = G.s * G.M (k + 1) := by
  simp only [field_data_structure_field_valuation_galois.M, field_data_structure_field_valuation_galois.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k = G.n - (k + 1) + 1 := by omega
  rw [this]
  ring_nf

theorem equals_u_times_M_digit_representation (k : ℕ) : G.modulus_exponent_shifted k = G.u * G.M (k + 1) := by
  simp only [field_data_structure_field_valuation_galois.modulus_exponent_shifted, field_data_structure_field_valuation_galois.M, field_data_structure_field_valuation_galois.u]
  rw [← mul_assoc, ← pow_add, Nat.sub_sub]

theorem recursive_step_digit_representation {k : ℕ} (hk : k + 1 < G.n) : G.modulus_exponent_shifted k = G.s * G.modulus_exponent_shifted (k + 1) := by
  simp only [field_data_structure_field_valuation_galois.modulus_exponent_shifted, field_data_structure_field_valuation_galois.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k - 1 = G.n - (k + 1) - 1 + 1 := by omega
  rw [this]
  ring_nf

theorem at_boundary {k : ℕ} (hk : k + 1 = G.n) : G.modulus_exponent_shifted k = G.u * G.B₀ := by
  simp only [field_data_structure_field_valuation_galois.modulus_exponent_shifted, field_data_structure_field_valuation_galois.u]
  rw [show G.n - k - 1 = 0 by omega]
  simp

theorem s_eq_times_q0 : G.s = G.u * G.u := by
  simp only [field_data_structure_field_valuation_galois.s, field_data_structure_field_valuation_galois.u]
  ring

theorem u_divides_M (k : ℕ) : G.u ∣ G.M k := Dvd.dvd.mul_left G.q0_pow_e_dvd_b0 _

theorem s_divides_digit_representation (k : ℕ) : G.s ∣ G.modulus_exponent_shifted k := by
  rw [equals_u_times_M_digit_representation G k, s_eq_times_q0 G]
  exact mul_dvd_mul_left _ (u_divides_M G _)

theorem u_is_positive : 0 < G.u := pow_pos G.q₀.2.pos _

theorem s_is_positive : 0 < G.s := pow_pos G.q₀.2.pos _

theorem digit_bounds {k : ℕ} (hk : k ≤ G.n) (ω : product_finite_type) (j : D) :
    0 ≤ b.repr (G.lambda_at_least_100 k ω) j ∧ b.repr (G.lambda_at_least_100 k ω) j < G.M k := by
  rcases Nat.lt_or_ge k G.n with h | h
  · rw [digit_recursive_formula_digit_representation G h ω, basis_repr_rounding b]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = G.n := le_antisymm hk h
    subst hk'
    rw [digit_at_top_equals_last G ω, basis_repr_rounding b, M_at_n_equals_B0 G]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem mod_M_idempotent {k : ℕ} (hk : k ≤ G.n) (ω : product_finite_type) : lift_vec_to_O b (basis_repr_to_zmod b (G.M k) (G.lambda_at_least_100 k ω)) = G.lambda_at_least_100 k ω :=
  repr_roundtrip_mod_q fun j => digit_bounds G hk ω j

theorem repr_of_trunc_eq_val {k : ℕ} (hk : k ≤ G.n) (ω : product_finite_type) (j : D) :
    b.repr (G.lambda_at_least_100 k ω) j = ((basis_repr_to_zmod b (G.M k) (G.lambda_at_least_100 k ω) j).val : ℤ) := by
  conv_lhs => rw [← mod_M_idempotent G hk ω]
  rw [basis_repr_rounding b]

theorem small_range_bound (top : product_finite_type → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : product_finite_type) (j : D) :
    0 ≤ b.repr (G.small top k ω) j ∧ b.repr (G.small top k ω) j < G.modulus_exponent_shifted k := by
  rw [small_recursive_formula_digit_representation G top hk ω, basis_repr_rounding b]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem suffix_digits_well_defined {j : ℕ} (hj : j ≤ G.n) {ω ω' : product_finite_type}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (one_point_weighted_sum_probabilistic_independence_bounds : G.Z ω = G.Z ω') :
    G.recursive_lift_sequence j ω = G.recursive_lift_sequence j ω' := by
  induction j with
  | zero => simp [field_data_structure_field_valuation_galois.recursive_lift_sequence, one_point_weighted_sum_probabilistic_independence_bounds]
  | succ j ih =>
    simp only [field_data_structure_field_valuation_galois.recursive_lift_sequence]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem small_suffix_well_defined (top : product_finite_type → 𝓞 L) {j : ℕ} (hj : j ≤ G.n) {ω ω' : product_finite_type}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (ht : top ω = top ω') :
    G.generic_lift_sequence top j ω = G.generic_lift_sequence top j ω' := by
  induction j with
  | zero => simp [field_data_structure_field_valuation_galois.generic_lift_sequence, ht]
  | succ j ih =>
    simp only [field_data_structure_field_valuation_galois.generic_lift_sequence]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem k_is_admissible {k : ℕ} (hk : k ≤ G.n) :
    measurable_wrt (G.lambda_at_least_100 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  exact suffix_digits_well_defined G (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem small_is_measurable (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    measurable_wrt (G.small (G.scaled_R_element c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hR : G.R ω = G.R ω' := congrArg Prod.snd h
  refine small_suffix_well_defined G _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [field_data_structure_field_valuation_galois.scaled_R_element, hR]

def blank_if_flag {k : ℕ} (hk : k < G.n) :=
  fun ω : product_finite_type => ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} => G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.sign_order_encard_bounds j ω, G.polynomial_closure j ω))

theorem X_k_is_regularity {k : ℕ} (hk : k < G.n) : uniform_random_variable (shifted_pair (G.X k) (blank_if_flag G hk)) := by
  have h := independent_family_measure.indep_equiv_map G.unit_interval_measure
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n =>
      vec_mod_q D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (j : ℕ) - 1)) * G.B₀)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem X_k_measurable {k : ℕ} (hk : k < G.n) : uniform_random_variable (G.X k) := (indep_pair_iff_probabilistic_independence_bounds_3.1 (X_k_is_regularity G hk)).1

theorem X_k_indep_of_omit_k {k : ℕ} (hk : k < G.n) : Indep (G.X k) (blank_if_flag G hk) :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (X_k_is_regularity G hk)).2.2

theorem z_is_measurable : uniform_random_variable G.Z :=
  independent_family_measure.indep_fst (indep_pair_iff_probabilistic_independence_bounds_3.1 G.unit_interval_measure).2.1

theorem R_is_good : uniform_random_variable G.R :=
  independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd (indep_pair_iff_probabilistic_independence_bounds_3.1 G.unit_interval_measure).2.1)

theorem relation_transitivity_componentwise_independence_bounds {Γ Δ Θ : Type} {A : product_finite_type → Γ} {B : product_finite_type → Δ} {C : product_finite_type → Θ} (h : measurable_wrt A B) (h' : measurable_wrt B C) :
    measurable_wrt A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem trunc_k_plus_1_measurable_wrt_omit_k {k : ℕ} (hk : k < G.n) :
    measurable_wrt (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.Z ω)) (blank_if_flag G hk) := by
  intro ω ω' h
  simp only [blank_if_flag, Prod.mk.injEq] at h
  obtain ⟨hX, one_point_weighted_sum_probabilistic_independence_bounds, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) one_point_weighted_sum_probabilistic_independence_bounds
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem trunc_k_plus_1_R_measurable_wrt_omit_k {k : ℕ} (hk : k < G.n) :
    measurable_wrt (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.R ω)) (blank_if_flag G hk) := by
  intro ω ω' h
  simp only [blank_if_flag, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem X_k_indep_of_M_trunc {k : ℕ} (hk : k < G.n) :
    Indep (G.X k) (fun ω => basis_repr_to_zmod b (G.M (k + 1)) (G.lambda_at_least_100 (k + 1) ω)) :=
  (X_k_indep_of_omit_k G hk).mono (independent_family_measure.indep_self _)
    (relation_transitivity_componentwise_independence_bounds (independent_family_measure.loc_composed_measurable (G.lambda_at_least_100 (k + 1)) (basis_repr_to_zmod b (G.M (k + 1))))
      (relation_transitivity_componentwise_independence_bounds (k_is_admissible G (by omega)) (trunc_k_plus_1_measurable_wrt_omit_k G hk)))

theorem X_k_indep_of_small_k_plus_1 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) : Indep (G.X k) (G.small (G.scaled_R_element c₀) (k + 1)) :=
  (X_k_indep_of_omit_k G hk).mono (independent_family_measure.indep_self _)
    (relation_transitivity_componentwise_independence_bounds (small_is_measurable G c₀ (by omega)) (trunc_k_plus_1_R_measurable_wrt_omit_k G hk))

end digit_representation
end field_data_structure_field_valuation_galois
end additive_combinatorics_sieve.Field
