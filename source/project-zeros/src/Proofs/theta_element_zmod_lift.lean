module
public import Proofs.bounded_ideal_field_sieve
public import Proofs.modular_approximation_bounds
public import Proofs.reduction_modulo_prime_power
public import Proofs.independence_factorization
public import Proofs.event_probability_bounds
import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve.bounded_ideal_data
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)

def theta_element (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

def f_i (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.sieve_map_definition P (n + 1) (T.theta_element P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

def h_lift_zmod (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) := w.sieve_map_definition P (n + 1) T.H

def coefficient_mod_p (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) : ℤ :=
  (((T.f_i P n)⁻¹ * w.sieve_map_definition P (n + 1) (T.slope_at_prime l)).val : ℤ)

def difference_map_zmod (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) :
    product_finite_type → ZMod ((P : ℕ) ^ (n + 1)) := fun o =>
  T.f_i P n * (T.h_lift_zmod P n)⁻¹ * w.sieve_map_definition P (n + 1) (T.U' β N' o - T.U β N' o)

def scaled_lift_zmod (P : Nat.Primes) (n : ℕ) (E : product_finite_type → ZMod ((P : ℕ) ^ n)) : product_finite_type → ZMod ((P : ℕ) ^ n) := fun o =>
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.f_i P n * (T.h_lift_zmod P n)⁻¹) * E o

def pair_integer_valuations (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → product_finite_type → ℤ :=
  ![fun o => ((w.sieve_map_definition P (n + 1) (T.U β N' o)).val : ℤ), fun o => ((T.difference_map_zmod β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem depends_on_set (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') (i : Fin 2) :
    DependsOn (T.pair_integer_valuations β N' P n i) (w.bounded_finset_field_sieve_construction Y N' : Set pair_index_type_entropy_decomposition_determinant) := by
  have hM : measurable_wrt (T.pair_integer_valuations β N' P n i) (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N')) := by
    intro a b hab
    have h0 : a (index_split Y 0) = b (index_split Y 0) := congrFun hab ⟨index_split Y 0, by simp [main_construction_data_additive_combinatorics_sieve.bounded_finset_field_sieve_construction, additive_combinatorics_sieve.three_element_test_set]⟩
    have h1 : a (index_split (w.scaled_count Y N') 1) = b (index_split (w.scaled_count Y N') 1) :=
      congrFun hab ⟨index_split (w.scaled_count Y N') 1, by simp [main_construction_data_additive_combinatorics_sieve.bounded_finset_field_sieve_construction, additive_combinatorics_sieve.three_element_test_set]⟩
    have h2 : a (index_split (w.scaled_count Y N') 2) = b (index_split (w.scaled_count Y N') 2) :=
      congrFun hab ⟨index_split (w.scaled_count Y N') 2, by simp [main_construction_data_additive_combinatorics_sieve.bounded_finset_field_sieve_construction, additive_combinatorics_sieve.three_element_test_set]⟩
    have hU : T.crt_index_first β N' a = T.crt_index_first β N' b := by simp only [crt_index_first, crt_push_filter, h0, h1]
    have hU' : T.crt_index_second β N' a = T.crt_index_second β N' b := by simp only [crt_index_second, crt_push_filter, h0, h2]
    have C_eps_plus_T_pow_plus_r2_term_plus_exp : T.U β N' a = T.U β N' b := by simp only [U, twisted_module_map, hU]
    have h_commutation_product_eq : T.U' β N' a = T.U' β N' b := by simp only [U', twisted_module_map, hU']
    fin_cases i
    · simp [pair_integer_valuations, C_eps_plus_T_pow_plus_r2_term_plus_exp]
    · simp [pair_integer_valuations, difference_map_zmod, C_eps_plus_T_pow_plus_r2_term_plus_exp, h_commutation_product_eq]
  exact independent_family_measure.depends_on_rename (independent_family_measure.depends_on_projection _) hM

theorem coefficient_mod_p_consistency (l : Bool × 𝓞 L) :
    ((T.coefficient_mod_p P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) = (T.f_i P n)⁻¹ * w.sieve_map_definition P (n + 1) (T.slope_at_prime l) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  simp only [coefficient_mod_p, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem h_times_difference_identity (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : product_finite_type) :
    T.H * T.divisibility_witness β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hmem : T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
    ((T.exists_crt_equiv β N').choose_spec (crt_push_filter Y 0 o) (crt_push_filter Y 0 o) (crt_push_filter (w.scaled_count Y N') 2 o)
      (crt_push_filter (w.scaled_count Y N') 1 o)).2 rfl
  have hd := T.dvd _ hmem
  simp only [divisibility_witness, dif_pos hd]
  exact hd.choose_spec.symm

theorem h_times_shift_identity (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) (o : product_finite_type) :
    T.H * (T.shifted_family β N' l o - T.U β N' o) = T.slope_at_prime l * (T.U' β N' o - T.U β N' o) := by
  have hY := T.h_times_difference_identity β N' o
  rcases l with ⟨b, u⟩
  cases b
  · show T.H * (T.U β N' o + u * T.divisibility_witness β N' o - T.U β N' o) = (T.m₀ : 𝓞 L) * u * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY
  · show T.H * (T.U' β N' o + u * T.divisibility_witness β N' o - T.U β N' o) =
      (T.H + (T.m₀ : 𝓞 L) * u) * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY

theorem teichmuller_unit_and_lift_identity (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.f_i P n) ∧ w.sieve_map_definition P (n + 1) (T.theta_element P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.f_i P n := by
  have hS : P ∈ w.multiplicative_submultiplicative := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.reduction_compatible_with_projection hS (show 1 ≤ n + 1 by omega) (T.theta_element P)
  have h2 := w.reduction_compatible_with_projection hS (show 2 ≤ n + 1 by omega) (T.theta_element P)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1 h2
  have e1 : w.sieve_map_definition P 1 (T.theta_element P) = 0 := T.reduction_preserves_one P hP
  have e2 : w.sieve_map_definition P 2 (T.theta_element P) ≠ 0 := T.bezout_trivial_for_radical P hP
  rw [← h1, ZMod.natCast_eq_zero_iff, pow_one] at e1
  rw [← h2, Ne, ZMod.natCast_eq_zero_iff] at e2
  obtain ⟨k, hk⟩ := e1
  have h_ker_finrank_eq : (w.sieve_map_definition P (n + 1) (T.theta_element P)).val / (P : ℕ) = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
  have h_comp_cond : T.f_i P n = (k : ZMod ((P : ℕ) ^ (n + 1))) := by
    unfold f_i; rw [h_ker_finrank_eq]
  refine ⟨?_, ?_⟩
  · rw [h_comp_cond, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rintro ⟨j, rfl⟩
    apply e2
    rw [hk]
    exact ⟨j, by ring⟩
  · rw [h_comp_cond, ← ZMod.natCast_zmod_val (w.sieve_map_definition P (n + 1) (T.theta_element P)), hk, Nat.cast_mul]

theorem teichmuller_lift_is_unit (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) : IsUnit (T.h_lift_zmod P n) := by
  have hS : P ∈ w.multiplicative_submultiplicative := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.reduction_compatible_with_projection hS (show 1 ≤ n + 1 by omega) T.H
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hu := T.unit P hP
  rw [← h1, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hu
  unfold h_lift_zmod
  rw [← ZMod.natCast_zmod_val (w.sieve_map_definition P (n + 1) T.H), ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))

theorem teichmuller_galois_expansion (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (l : Bool × 𝓞 L) (o : product_finite_type) :
    w.sieve_map_definition P (n + 1) (T.shifted_family β N' l o) =
      w.sieve_map_definition P (n + 1) (T.U β N' o) + ((T.coefficient_mod_p P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.difference_map_zmod β N' P n o := by
  have hS : P ∈ w.multiplicative_submultiplicative := hIn hP
  have e1 := ZMod.inv_mul_of_unit _ (T.teichmuller_unit_and_lift_identity hIn hP hn).1
  have e2 := ZMod.inv_mul_of_unit _ (T.teichmuller_lift_is_unit (n := n) hIn hP)
  have hL := congrArg (w.ring_hom_map P hS (n + 1)) (T.h_times_shift_identity β N' l o)
  simp only [map_mul, map_sub] at hL
  rw [T.coefficient_mod_p_consistency]
  simp only [difference_map_zmod, h_lift_zmod, w.sieve_map_unfold hS, map_sub] at e2 ⊢
  linear_combination
    (-(w.ring_hom_map P hS (n + 1) (T.shifted_family β N' l o) - w.ring_hom_map P hS (n + 1) (T.U β N' o)) *
        (w.ring_hom_map P hS (n + 1) T.H)⁻¹ * w.ring_hom_map P hS (n + 1) T.H) * e1 +
      (-(w.ring_hom_map P hS (n + 1) (T.shifted_family β N' l o) - w.ring_hom_map P hS (n + 1) (T.U β N' o))) * e2 +
      ((T.f_i P n)⁻¹ * T.f_i P n * (w.ring_hom_map P hS (n + 1) T.H)⁻¹) * hL

theorem shift_by_uP (u : 𝓞 L) : T.slope_at_prime (true, u + T.u P) = T.slope_at_prime (false, u) + T.theta_element P := by
  show T.H + (T.m₀ : 𝓞 L) * (u + T.u P) = (T.m₀ : 𝓞 L) * u + (T.H + (T.m₀ : 𝓞 L) * T.u P)
  ring

theorem mod_shift_by_P (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (u : 𝓞 L) :
    ((T.coefficient_mod_p P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.coefficient_mod_p P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  have e1 := ZMod.inv_mul_of_unit _ (T.teichmuller_unit_and_lift_identity hIn hP hn).1
  rw [T.coefficient_mod_p_consistency, T.coefficient_mod_p_consistency, T.shift_by_uP, map_add, (T.teichmuller_unit_and_lift_identity hIn hP hn).2]
  linear_combination ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * e1

theorem iota_factors_through_zmod_cast (hS : P ∈ w.multiplicative_submultiplicative) (a : 𝓞 L) :
    w.ι P hS a = ZMod.castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (algebraic_closure_zmod P) (w.sieve_map_definition P (n + 1) a) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.reduction_compatible_with_projection hS (show 1 ≤ n + 1 by omega) a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.iota_def P hS a, ← w.sieve_map_unfold hS, ← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_one,
    ← CharP.cast_eq_mod (algebraic_closure_zmod P) (P : ℕ)]

theorem iota_of_product_formula (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (l : Bool × 𝓞 L) :
    w.ι P (hIn hP) (T.slope_at_prime l) = (((T.f_i P n).val : ℕ) : algebraic_closure_zmod P) * ((T.coefficient_mod_p P n l : ℤ) : algebraic_closure_zmod P) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have e1 := ZMod.mul_inv_of_unit _ (T.teichmuller_unit_and_lift_identity hIn hP hn).1
  have hsplit : w.sieve_map_definition P (n + 1) (T.slope_at_prime l) =
      T.f_i P n * ((T.f_i P n)⁻¹ * w.sieve_map_definition P (n + 1) (T.slope_at_prime l)) := by
    linear_combination (-(w.sieve_map_definition P (n + 1) (T.slope_at_prime l))) * e1
  rw [iota_factors_through_zmod_cast (n := n) (hIn hP), hsplit, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val, coefficient_mod_p, Int.cast_natCast]

theorem galois_approximation_extension_crt_twisted_module_construction (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.tendsto_to_zero_transverse_tendsto ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → product_finite_type → ZMod ((P : ℕ) ^ n)}
    (hE : w.valid_modular_assignment P n τ E (T.V β N')) :
    additive_combinatorics_sieve.valid_modular_assignment τ ![E 0, T.scaled_lift_zmod P n (E 1)] (T.pair_integer_valuations β N' P n) := by
  have hS : P ∈ w.multiplicative_submultiplicative := hIn hP
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hk := (T.teichmuller_unit_and_lift_identity hIn hP hn).1
  have hh := T.teichmuller_lift_is_unit (n := n) hIn hP
  have hcu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.f_i P n * (T.h_lift_zmod P n)⁻¹)) :=
    (hk.mul ⟨⟨(T.h_lift_zmod P n)⁻¹, T.h_lift_zmod P n, ZMod.inv_mul_of_unit _ hh, ZMod.mul_inv_of_unit _ hh⟩, rfl⟩).map
      (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)))
  have hcomp : ∀ a : 𝓞 L, (((w.sieve_map_definition P (n + 1) a).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.sieve_map_definition P n a := by
    intro a
    rw [Int.cast_natCast, w.sieve_map_unfold hS, w.sieve_map_unfold hS, w.galois_approximation_bound P hS n a]
  have hy : ∀ o, (((T.difference_map_zmod β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.f_i P n * (T.h_lift_zmod P n)⁻¹) *
        w.sieve_map_definition P n (T.U' β N' o - T.U β N' o) := by
    intro o
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := pow_dvd_pow (P : ℕ) (Nat.le_succ n))]
    simp only [difference_map_zmod, map_mul]
    rw [w.reduction_compatible_with_projection hS (Nat.le_succ n)]
  refine ⟨uniform_random_variable.indep_respects_indistinguishability hE.1 fun o o' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, scaled_lift_zmod]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, hcu.mul_left_cancel h1⟩
  · refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event ?_) (hE.2 0)
    intro o ho h0
    apply ho
    show E 0 o = (((w.sieve_map_definition P (n + 1) (T.U β N' o)).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hcomp, h0]
    rfl
  · refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event ?_) (hE.2 1)
    intro o ho h1
    apply ho
    show ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.f_i P n * (T.h_lift_zmod P n)⁻¹) *
        E 1 o = (((T.difference_map_zmod β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hy, h1]
    rfl

end main_construction_data_additive_combinatorics_sieve.bounded_ideal_data

end additive_combinatorics_sieve.Field.field_galois_approximation
