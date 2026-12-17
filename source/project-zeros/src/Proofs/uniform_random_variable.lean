module
public import Proofs.lattice_recurrence_approximation
public import Proofs.approximation_existence_sieve

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace modular_data_structure
variable (L : modular_data_structure)

def truncate_or_extend {saturation_connectedness_transfer : ℕ} (T : product_finite_type → ZMod saturation_connectedness_transfer) (j : ℕ) : product_finite_type → ℤ := if j < L.n then lift_vec_to_O (L.X j) else lift_vec_to_O T

def eval_X_family : product_finite_type → ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) :=
  fun ω k => L.X k ω

def eval_Z_R_w : product_finite_type → ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
    (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) :=
  fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.sign_order_encard_bounds j ω, L.polynomial_closure j ω))

theorem X_family_ZR_independent : uniform_random_variable L.eval_X_family ∧ uniform_random_variable L.eval_Z_R_w ∧ Indep L.eval_X_family L.eval_Z_R_w :=
  indep_pair_iff_probabilistic_independence_bounds_3.mp L.unit_interval_measure

theorem X_j_has_property {j : ℕ} (hj : j < L.n) : uniform_random_variable (L.X j) :=
  ((indep_pi_iff (E := fun k : Fin L.n => L.X k)).mp L.X_family_ZR_independent.1).1 ⟨j, hj⟩

theorem Z_has_property : uniform_random_variable L.Z :=
  independent_family_measure.indep_fst (E' := fun ω => (L.R ω, fun j : Fin L.N => (L.sign_order_encard_bounds j ω, L.polynomial_closure j ω))) L.X_family_ZR_independent.2.1

theorem R_has_property : uniform_random_variable L.R :=
  independent_family_measure.indep_fst (E' := fun ω => fun j : Fin L.N => (L.sign_order_encard_bounds j ω, L.polynomial_closure j ω))
    (independent_family_measure.pair_independent_snd (E := L.Z) L.X_family_ZR_independent.2.1)

theorem X_family_Z_combined_property : uniform_random_variable (shifted_pair L.eval_X_family L.Z) :=
  indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨L.X_family_ZR_independent.1, L.Z_has_property,
    L.X_family_ZR_independent.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩

theorem X_family_R_combined_property : uniform_random_variable (shifted_pair L.eval_X_family L.R) :=
  indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨L.X_family_ZR_independent.1, L.R_has_property,
    L.X_family_ZR_independent.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg (fun p => p.2.1) h)⟩

def split_at_j {saturation_connectedness_transfer : ℕ} (j : ℕ) (hj : j < L.n) :
    ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod saturation_connectedness_transfer →+
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - j - 1) + L.b₀)) ×
        (((k : {k : Fin L.n // j < (k : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k.1 - 1) + L.b₀))) ×
          ZMod saturation_connectedness_transfer) where
  toFun p := (p.1 ⟨j, hj⟩, (fun k => p.1 k.1, p.2))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem split_at_j_surjective {saturation_connectedness_transfer : ℕ} (j : ℕ) (hj : j < L.n) :
    Function.Surjective (L.split_at_j (saturation_connectedness_transfer := saturation_connectedness_transfer) j hj) := by
  rintro ⟨a, f, t⟩
  refine ⟨(Function.update (fun k : Fin L.n => if h : j < (k : ℕ) then f ⟨k, h⟩ else 0) ⟨j, hj⟩ a, t), ?_⟩
  simp only [split_at_j, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self, Prod.mk.injEq, true_and,
    and_true]
  funext k
  have hk : k.1 ≠ ⟨j, hj⟩ := fun h => by have := k.2; rw [h] at this; simp at this
  rw [Function.update_of_ne hk, dif_pos k.2]

theorem truncated_independent {saturation_connectedness_transfer : ℕ} [NeZero saturation_connectedness_transfer] (T : product_finite_type → ZMod saturation_connectedness_transfer) (hT : uniform_random_variable (shifted_pair L.eval_X_family T)) {j : ℕ}
    (hj : j < L.n + 1) : Indep (L.truncate_or_extend T j) (shifted_sequence_tail (L.n + 1) (L.truncate_or_extend T) (j + 1)) := by
  by_cases hjn : j < L.n
  · have hU := uniform_random_variable.comp hT (surjective_add_hom_is_measurable (L.split_at_j j hjn) (L.split_at_j_surjective j hjn))
    have hI := (indep_pair_iff_probabilistic_independence_bounds_3.mp hU).2.2
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [truncate_or_extend, if_pos hjn, lift_vec_to_O]
      simp only [Function.comp, split_at_j, AddMonoidHom.coe_mk, ZeroHom.coe_mk, shifted_pair, eval_X_family] at h
      rw [h]
    · simp only [Function.comp, split_at_j, AddMonoidHom.coe_mk, ZeroHom.coe_mk, shifted_pair, eval_X_family,
        Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      simp only [shifted_sequence_tail, truncate_or_extend]
      by_cases hlt : j + 1 + (i : ℕ) < L.n
      · rw [if_pos hlt]
        have := congrFun h1 ⟨⟨j + 1 + i, hlt⟩, by simp only; omega⟩
        simp only at this
        simp only [lift_vec_to_O]
        rw [this]
      · rw [if_neg hlt]
        simp only [lift_vec_to_O, h2]
  · have hloc : Loc (L.truncate_or_extend T j) := by
      simp only [truncate_or_extend, if_neg hjn]
      exact Loc.comp (independent_family_measure.pair_independent_snd hT).1 (fun x : ZMod saturation_connectedness_transfer => ((x.val : ℕ) : ℤ))
    exact (modular_update_probability.indep_trivial hloc).mono (fun _ _ h => h)
      (fun ω ω' _ => funext fun i => absurd i.isLt (by omega))

theorem iterate_Z_equals : L.lambda_at_least_100 L.n = lift_vec_to_O L.Z := by
  simp [lambda_at_least_100, recursive_lift_sequence]

theorem small_at_n_is_identity_modular_lift_approximations (top : product_finite_type → ℤ) : L.small top L.n = top := by
  simp [small, generic_lift_sequence]

theorem B0_lower_bound (k : ℕ) : (L.B₀ : ℝ) ≤ L.modulus_exponent_shifted k := by
  have h1 : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  exact_mod_cast Nat.pow_le_pow_right h1 (by omega)

theorem B0_positive : (0 : ℝ) < L.B₀ := by
  exact_mod_cast pow_pos L.q₀.2.pos _

theorem exists_encoding_low_disagreement {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : product_finite_type → (Fin (L.n + 1) → ZMod m), uniform_random_variable E ∧
      probability_x (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ slice_by_fixed_q m (L.conditional_generator k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := approximation_existence_additive_combinatorics_sieve_2 L.n k m hk (L.s : ℤ) 1 (L.truncate_or_extend L.Z) (L.conditional_generator k)
    (fun j => if j < L.n then (m : ℝ) / L.modulus_exponent_shifted j else (m : ℝ) / L.B₀) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.modulus_exponent_shifted j, inferInstance, L.X j, L.X_j_has_property hjn, by simp [truncate_or_extend, hjn], by simp [hjn]⟩
      · exact ⟨L.B₀, inferInstance, L.Z, L.Z_has_property, by simp [truncate_or_extend, hjn], by simp [hjn]⟩)
    (fun j hj => L.truncated_independent L.Z L.X_family_Z_combined_property hj)
    (fun j hj => by simp [conditional_generator, truncate_or_extend, hj, show j < L.n by omega])
    (fun main_result_q_submodule_and_formal_series => by simp [conditional_generator, truncate_or_extend, show ¬ L.n < k by omega, iterate_Z_equals])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (modular_update_probability.probability_congr fun ω => ?_)) (L.recurrence_measure_small hjn)
      have e1 : L.conditional_generator k j = L.lambda_at_least_100 j := by simp [conditional_generator, show ¬ j < k by omega]
      have e2 : L.truncate_or_extend L.Z j = lift_vec_to_O (L.X j) := by simp [truncate_or_extend, hjn]
      have eval_rename_sum_inr_eq_aeval_map : (if j + 1 = L.n then (1 : ℤ) * L.conditional_generator k L.n ω else L.conditional_generator k (j + 1) ω) =
          L.lambda_at_least_100 (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, one_mul, h1]
          simp [conditional_generator, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [conditional_generator, show ¬ j + 1 < k by omega]
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map])
  refine ⟨E, trunc_error_bound, le_trans sorted_enumeration_tail ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hε : ∀ j ∈ (Finset.univ : Finset (Fin (L.n + 1))),
      (if (j : ℕ) < L.n then (m : ℝ) / L.modulus_exponent_shifted j else (m : ℝ) / L.B₀) ≤ m / L.B₀ := by
    intro j _
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) L.B0_positive (L.B0_lower_bound j)
    · exact le_rfl
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  rw [h1, h2]
  have hX : (0 : ℝ) ≤ ((L.n : ℝ) + 1) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hu]

theorem exists_encoding_low_disagreement_shifted {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : product_finite_type → (Fin (L.n + 1) → ZMod m), uniform_random_variable E ∧
      probability_x (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ slice_by_fixed_q m (L.piecewise_lift_or_scaled c k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + 2 * m / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := approximation_existence_additive_combinatorics_sieve_2 L.n k m hk (L.q₀ : ℤ) c (L.truncate_or_extend L.R) (L.piecewise_lift_or_scaled c k)
    (fun j => if j < L.n then (m : ℝ) / L.modulus_exponent_shifted j else (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.modulus_exponent_shifted j, inferInstance, L.X j, L.X_j_has_property hjn, by simp [truncate_or_extend, hjn], by simp [hjn]⟩
      · exact ⟨(L.q₀ : ℕ) ^ L.b₁, inferInstance, L.R, L.R_has_property, by simp [truncate_or_extend, hjn],
          by simp [hjn]⟩)
    (fun j hj => L.truncated_independent L.R L.X_family_R_combined_property hj)
    (fun j hj => by simp [piecewise_lift_or_scaled, truncate_or_extend, hj, show j < L.n by omega])
    (fun main_result_q_submodule_and_formal_series => by simp [piecewise_lift_or_scaled, truncate_or_extend, show ¬ L.n < k by omega])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (modular_update_probability.probability_congr fun ω => ?_)) (L.small_element_error_bound hc hjn)
      have e1 : L.piecewise_lift_or_scaled c k j = L.small (L.scaled_R_element c) j := by
        simp [piecewise_lift_or_scaled, show ¬ j < k by omega, show j ≠ L.n by omega]
      have e2 : L.truncate_or_extend L.R j = lift_vec_to_O (L.X j) := by simp [truncate_or_extend, hjn]
      have eval_rename_sum_inr_eq_aeval_map : (if j + 1 = L.n then c * L.piecewise_lift_or_scaled c k L.n ω else L.piecewise_lift_or_scaled c k (j + 1) ω) =
          L.small (L.scaled_R_element c) (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, h1, small_at_n_is_identity_modular_lift_approximations]
          simp [piecewise_lift_or_scaled, scaled_R_element, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [piecewise_lift_or_scaled, show ¬ j + 1 < k by omega, h1]
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map])
  refine ⟨E, trunc_error_bound, le_trans sorted_enumeration_tail ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hR : (0 : ℝ) ≤ (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  have hε : ∀ i ∈ (Finset.univ : Finset (Fin L.n)), (m : ℝ) / L.modulus_exponent_shifted i ≤ m / L.B₀ := fun i _ =>
    div_le_div_of_nonneg_left (by positivity) L.B0_positive (L.B0_lower_bound i)
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  have h3 : 2 * (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ = 2 * ((m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by ring
  rw [h1, h2, h3]
  have hX : (0 : ℝ) ≤ (L.n : ℝ) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hB, hR, hu]
end modular_data_structure
end additive_combinatorics_sieve
