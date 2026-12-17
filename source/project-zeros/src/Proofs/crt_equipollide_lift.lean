module
public import Proofs.additive_comb_sieve
public import Proofs.uniform_random_preservation
public import Proofs.event_probability_bounds
public import Proofs.independent_family_props

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_equiv_equipollide_lift

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def crt_equiv_crt_independence_combination (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) : ZMod N ≃ ZMod a × ZMod b where
  toFun x := ((x.val : ZMod a), ((x.val / a : ℕ) : ZMod b))
  invFun y := ((y.1.val + a * y.2.val : ℕ) : ZMod N)
  left_inv x := by
    have hx : x.val < a * b := by rw [← hN]; exact ZMod.val_lt x
    have hq : x.val / a < b := Nat.div_lt_of_lt_mul hx
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    have h1 : y.1.val < a := ZMod.val_lt y.1
    have h2 : y.2.val < b := ZMod.val_lt y.2
    have hlt : y.1.val + a * y.2.val < N := by
      rw [hN]
      have : a * (y.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a h2
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val]

theorem zmod_crt_equiv_fst (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) (x : ZMod N) :
    (crt_equiv_crt_independence_combination a b N hN x).1 = (x.val : ZMod a) :=
  rfl

theorem lift_equipollide_to_higher_power {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) (P : Nat.Primes) {m n : ℕ}
    (hmn : m ≤ n) {τ : ℝ} {E : product_finite_type → ZMod ((P : ℕ) ^ m)} (hE : exceptional_set_density_prop τ E (lift_vec_to_O X)) :
    ∃ E' : product_finite_type → ZMod ((P : ℕ) ^ n), exceptional_set_density_prop (2 * τ + 3 * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E' (lift_vec_to_O X) ∧
      ∀ ω, residual_map (P : ℕ) m (E' ω) = E ω := by
  classical
  have hN : (P : ℕ) ^ n = (P : ℕ) ^ m * (P : ℕ) ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  let e := crt_equiv_crt_independence_combination ((P : ℕ) ^ m) ((P : ℕ) ^ (n - m)) ((P : ℕ) ^ n) hN
  obtain ⟨H, hH⟩ := v_mod_p_reduction (m := (P : ℕ) ^ n) hX
  let R : product_finite_type → ZMod ((P : ℕ) ^ m) := fun ω => (e (H ω)).1
  let U : product_finite_type → ZMod ((P : ℕ) ^ (n - m)) := fun ω => (e (H ω)).2
  have h_shifted_action_data : uniform_random_variable (shifted_pair R U) := independent_family_measure.indep_equiv_map hH.1 e
  obtain ⟨hR, hU, h_indep_pair_24⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_shifted_action_data
  have r_eq_transfer : ∀ ω, R ω = residual_map (P : ℕ) m (H ω) := fun ω => zmod_crt_equiv_fst _ _ _ hN (H ω)
  have h_density_prop : exceptional_set_density_prop ((((P : ℕ) ^ n : ℕ) : ℝ) / q) R (lift_vec_to_O X) := by
    refine ⟨hR, le_trans (modular_update_probability.entropy_monotone_in_event (B := fun ω => H ω ≠ slice_by_fixed_q ((P : ℕ) ^ n) (lift_vec_to_O X) ω)
      fun ω h hc => h ?_) hH.2⟩
    rw [r_eq_transfer, hc]
    exact of_integer_cast hmn (lift_vec_to_O X ω)
  have h_taylor_eq := exceptional_set_density_prop.disagreement_bound_field_sieve_construction hE h_density_prop
  have set_zmod_bound : ∀ A : Set (ZMod ((P : ℕ) ^ m) × ZMod ((P : ℕ) ^ (n - m))),
      probability_x (fun ω => (E ω, U ω) ∈ A) ≤
        (𝔼 c : ZMod ((P : ℕ) ^ (n - m)), probability_x fun ω => (E ω, c) ∈ A) + probability_x (fun ω => E ω ≠ R ω) := by
    intro A
    have h1 : probability_x (fun ω => (E ω, U ω) ∈ A) ≤ probability_x (fun ω => (R ω, U ω) ∈ A) + probability_x (fun ω => E ω ≠ R ω) :=
      modular_update_probability.measure_subadditivity_union fun ω hB hC => by
        rw [not_not] at hC
        rw [hC]
        exact hB
    have h2 : probability_x (fun ω => (R ω, U ω) ∈ A) = 𝔼 c : ZMod ((P : ℕ) ^ (n - m)), probability_x fun ω => (R ω, c) ∈ A :=
      modular_update_probability.indep_expectation_decomposition hU h_indep_pair_24.symm (fun r u => (r, u) ∈ A)
    have h3 : ∀ c : ZMod ((P : ℕ) ^ (n - m)), probability_x (fun ω => (R ω, c) ∈ A) = probability_x (fun ω => (E ω, c) ∈ A) :=
      fun c => (modular_update_probability.uniform_probability_expectation hR (fun r => (r, c) ∈ A)).trans
        (modular_update_probability.uniform_probability_expectation hE.1 (fun r => (r, c) ∈ A)).symm
    rw [h2] at h1
    simp only [h3] at h1
    exact h1
  obtain ⟨D, hD, hDE, h_mul_le_17⟩ := modular_update_probability.exists_independent_complement_rename (Γ := ZMod ((P : ℕ) ^ (n - m))) hE.1.1 hU.1 set_zmod_bound
  refine ⟨fun ω => e.symm (E ω, D ω), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact independent_family_measure.indep_equiv_map (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE.1, hD, hDE.symm⟩) e.symm
  · have ceiling_quotient_formula : probability_x (fun ω => e.symm (E ω, D ω) ≠ slice_by_fixed_q ((P : ℕ) ^ n) (lift_vec_to_O X) ω) ≤
        probability_x (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) + probability_x (fun ω => H ω ≠ slice_by_fixed_q ((P : ℕ) ^ n) (lift_vec_to_O X) ω) :=
      modular_update_probability.measure_subadditivity_union fun ω hB hC kernel_nonzero_2 => by
        push_neg at hB hC
        apply kernel_nonzero_2
        rw [hB.1, hB.2, ← hC]
        exact e.symm_apply_apply (H ω)
    have degree_formula_local_embedding_approximation : probability_x (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) ≤ probability_x (fun ω => E ω ≠ R ω) + probability_x (fun ω => D ω ≠ U ω) :=
      modular_update_probability.measure_subadditivity_union fun ω hB hC h => h.elim hB hC
    refine le_trans ceiling_quotient_formula ?_
    rw [mul_div_assoc]
    linarith [hH.2]
  · have h := congrArg Prod.fst (e.apply_symm_apply (E ω, D ω))
    rw [zmod_crt_equiv_fst] at h
    exact h

end spectral_character_approximation.crt_equiv_equipollide_lift
