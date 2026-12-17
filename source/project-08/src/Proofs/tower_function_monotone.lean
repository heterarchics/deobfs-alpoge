module
public import Proofs.iterated_derivation_bound
public import Proofs.height_valuation_properties
public import Proofs.derivative_poly_sequence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

section Bounds

private lemma tower_function_monotone_heights_valuations_kahler : Monotone gen_bound_four_g_plus_one_pow_four := fun a b h => by
  unfold gen_bound_four_g_plus_one_pow_four
  exact Nat.pow_le_pow_left (by omega) 4

private lemma tower_function_exceeds_successor (x : ℕ) : x + 1 ≤ gen_bound_four_g_plus_one_pow_four x := by
  unfold gen_bound_four_g_plus_one_pow_four
  calc x + 1 ≤ 4 * (x + 1) := by omega
    _ = (4 * (x + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (x + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma iterate_bound_tower (g : ℕ) :
    degree_growth_coefficient g (iterated_totient_times_n g) ≤ gen_bound_four_g_plus_one_pow_four^[4] (g + 1) := by
  have h4 : gen_bound_four_g_plus_one_pow_four^[4] (g + 1) =
      gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (g + 1)))) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  obtain ⟨R, hR⟩ : ∃ R, R = gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four (g + 1)) := ⟨_, rfl⟩
  rw [h4, ← hR]
  have hs1 : gen_bound_four_g_plus_one_pow_four g ≤ gen_bound_four_g_plus_one_pow_four (g + 1) := tower_function_monotone_heights_valuations_kahler (by omega)
  have h_rs_bound : gen_bound_four_g_plus_one_pow_four g ≤ R := by
    rw [hR]
    exact hs1.trans ((Nat.le_succ _).trans (tower_function_exceeds_successor _))
  have hrR : gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four g) ≤ R := by
    rw [hR]
    exact tower_function_monotone_heights_valuations_kahler hs1
  have h_g_le_n_3 : g + 2 ≤ R := by
    rw [hR]
    exact (tower_function_exceeds_successor (g + 1)).trans ((Nat.le_succ _).trans (tower_function_exceeds_successor _))
  have hR1 : 1 ≤ R := by omega
  have valuation_compat_expansion : R ≤ R ^ 3 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num)
  have hc : iterated_totient_times_n g ≤ R ^ 3 := by
    unfold iterated_totient_times_n
    calc gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four g) * gen_bound_four_g_plus_one_pow_four g * (g + 2) ≤ R * R * R :=
          Nat.mul_le_mul (Nat.mul_le_mul hrR h_rs_bound) h_g_le_n_3
      _ = R ^ 3 := by ring
  unfold degree_growth_coefficient
  have hx : g + iterated_totient_times_n g + 1 ≤ 3 * R ^ 3 := by omega
  have house_pow_le_pow_house : (R : ℕ) ^ 15 ≤ (R + 1) ^ 16 :=
    (Nat.pow_le_pow_left (Nat.le_succ R) 15).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc 100 * (g + iterated_totient_times_n g + 1) ^ 5 ≤ 100 * (3 * R ^ 3) ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hx 5)
    _ = 24300 * R ^ 15 := by ring
    _ ≤ 4 ^ 20 * (R + 1) ^ 16 := Nat.mul_le_mul (by norm_num) house_pow_le_pow_house
    _ = (4 * (4 * (R + 1)) ^ 4) ^ 4 := by ring
    _ ≤ (4 * ((4 * (R + 1)) ^ 4 + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = gen_bound_four_g_plus_one_pow_four (gen_bound_four_g_plus_one_pow_four R) := by unfold gen_bound_four_g_plus_one_pow_four; ring

end Bounds

section approximation_condition_weighted_triple_approximation
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

private lemma nonneg_approximation_height_valuation (P : F[X][X]) : 0 ≤ bounded_level_bound P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end approximation_condition_weighted_triple_approximation

theorem final_theorem_assembly : main_conjecture_with_growth := by
  intro hinv F K _ _ _ _ P t y f D g H hP hD total_coeff_degree hH hf m
  have h_alg_indep_apply : 0 ≤ H := (nonneg_approximation_height_valuation P).trans hH
  have is_match_at := iterated_derivation_height_bound_heights_valuations_kahler hD h_alg_indep_apply hf (derivation_bound_at_root hinv hP hD total_coeff_degree hH) m
  have hle := iterate_bound_tower g
  refine condition_monotone_in_parameters is_match_at (Nat.mul_le_mul_right _ hle) ?_
  have nonvanishing_log_representation : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hle' : (degree_growth_coefficient g (iterated_totient_times_n g) : ℝ) ≤ (gen_bound_four_g_plus_one_pow_four^[4] (g + 1) : ℕ) := by
    exact_mod_cast hle
  gcongr

end valuation_height_bounds_4.heights_valuations_kahler
