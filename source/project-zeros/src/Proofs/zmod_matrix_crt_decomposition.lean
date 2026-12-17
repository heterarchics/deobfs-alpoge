module

public import Proofs.independent_uniform_measure
public import Proofs.independence_outer_measure

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant.probabilistic_independence_bounds

variable {J : Type} [Fintype J] [DecidableEq J]

def zmod_to_int {q : ℕ} (Z : J → ZMod q) : J → ℤ := fun j => ((Z j).val : ℤ)

def matrix_division_correction (q : ℕ) (g : Matrix J J ℤ) (Z : J → ZMod q) : J → ℤ :=
  fun j => ((g.mulVec (zmod_to_int Z)) j - zmod_to_int ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j) / (q : ℤ)

def reduce_mod_n (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod q'' := fun j => ((Z j).val : ZMod q'')

def truncation_mod_p_restricted (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod m := fun j => (((Z j).val / q'' : ℕ) : ZMod m)

theorem matrix_mul_mod_decomposition (q : ℕ) [NeZero q] (g : Matrix J J ℤ) (Z : J → ZMod q) :
    zmod_to_int ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) = g.mulVec (zmod_to_int Z) - (q : ℤ) • matrix_division_correction q g Z := by
  funext j
  have hd : (q : ℤ) ∣ (g.mulVec (zmod_to_int Z)) j - zmod_to_int ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [zmod_to_int, Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp only [matrix_division_correction, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hd]
  ring

theorem crt_decomposition (q'' m : ℕ) [NeZero q''] [NeZero m] (Z : J → ZMod (q'' * m)) :
    zmod_to_int Z = zmod_to_int (reduce_mod_n q'' m Z) + (q'' : ℤ) • zmod_to_int (truncation_mod_p_restricted q'' m Z) := by
  funext j
  simp only [zmod_to_int, reduce_mod_n, truncation_mod_p_restricted, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have boolean_component_weight := (Z j).val_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul boolean_component_weight)]
  exact_mod_cast (Nat.mod_add_div _ _).symm

theorem pair_of_reductions_is_measurable (q'' m : ℕ) [NeZero q''] [NeZero m] {Z : product_finite_type → J → ZMod (q'' * m)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    uniform_random_variable (shifted_pair (fun ω => reduce_mod_n q'' m (Z ω)) fun ω => truncation_mod_p_restricted q'' m (Z ω)) := by
  classical
  have hinj : Function.Injective (fun z : J → ZMod (q'' * m) => (reduce_mod_n q'' m z, truncation_mod_p_restricted q'' m z)) := by
    intro z z' h
    simp only [Prod.mk.injEq] at h
    have hl := crt_decomposition q'' m z
    have hl' := crt_decomposition q'' m z'
    rw [h.1, h.2, ← hl'] at hl
    funext j
    have := congrFun hl j
    simp only [zmod_to_int, Nat.cast_inj] at this
    exact ZMod.val_injective _ this
  have hbij : Function.Bijective (fun z : J → ZMod (q'' * m) => (reduce_mod_n q'' m z, truncation_mod_p_restricted q'' m z)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card, mul_pow]
  exact independence_outer_measure.bijection_preserves_independence one_point_weighted_sum_probabilistic_independence_bounds hbij

theorem correction_equals_division_under_bound (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ) (Z : J → ZMod (q'' * m)) (j : J)
    (h_integrable_15 : ¬ (((g.map (Int.cast : ℤ → ZMod m)).mulVec (truncation_mod_p_restricted q'' m Z) j).val < ∑ k, (g j k).natAbs ∨
      m ≤ ((g.map (Int.cast : ℤ → ZMod m)).mulVec (truncation_mod_p_restricted q'' m Z) j).val + ∑ k, (g j k).natAbs)) :
    matrix_division_correction (q'' * m) g Z j = (g.mulVec (zmod_to_int (truncation_mod_p_restricted q'' m Z))) j / (m : ℤ) := by
  set x := (g.map (Int.cast : ℤ → ZMod m)).mulVec (truncation_mod_p_restricted q'' m Z) j with h_x_def
  set S : ℕ := ∑ k, (g j k).natAbs with h_s_def_2
  set A : ℤ := (g.mulVec (zmod_to_int (reduce_mod_n q'' m Z))) j with ha_def_2
  set B : ℤ := (g.mulVec (zmod_to_int (truncation_mod_p_restricted q'' m Z))) j with b_def
  have hq : (0 : ℤ) < q'' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q'')
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : ((x.val : ℕ) : ℤ) = B % m := by
    rw [← ZMod.val_intCast]
    congr 2
    simp [h_x_def, b_def, Matrix.mulVec, dotProduct, zmod_to_int, Matrix.map_apply]
  have hS : ((S : ℕ) : ℤ) = ∑ k, |g j k| := by
    simp [h_s_def_2]
  have hA : |A| ≤ (S : ℤ) * q'' := by
    calc |A| ≤ ∑ k, |g j k * ((reduce_mod_n q'' m Z k).val : ℤ)| := by
          simp only [ha_def_2, Matrix.mulVec, dotProduct, zmod_to_int]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |g j k| * (q'' : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h0 := (reduce_mod_n q'' m Z k).val_lt
          have h1 : |((reduce_mod_n q'' m Z k).val : ℤ)| ≤ q'' := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast h0.le
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (S : ℤ) * q'' := by rw [← Finset.sum_mul, hS]
  have weight_lower_bound : S ≤ x.val ∧ x.val + S < m := by omega
  have h1 : (S : ℤ) ≤ B % m := by rw [← hx]; exact_mod_cast weight_lower_bound.1
  have h2 : B % m + S < m := by rw [← hx]; exact_mod_cast weight_lower_bound.2
  have hL : g.mulVec (zmod_to_int Z) j = A + (q'' : ℤ) * B := by
    rw [crt_decomposition q'' m Z, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [ha_def_2, b_def]
  have hc := congrFun (matrix_mul_mod_decomposition (q'' * m) g Z) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have r_nonneg : (0 : ℤ) ≤ zmod_to_int ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j := by
    simp only [zmod_to_int]
    exact Int.natCast_nonneg _
  have hR1 : zmod_to_int ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j < ((q'' * m : ℕ) : ℤ) := by
    simp only [zmod_to_int]
    exact_mod_cast ZMod.val_lt _
  have hqm : (0 : ℤ) < ((q'' * m : ℕ) : ℤ) := by push_cast; positivity
  have h_derivation_rule : matrix_division_correction (q'' * m) g Z j = g.mulVec (zmod_to_int Z) j / ((q'' * m : ℕ) : ℤ) := by
    set c := matrix_division_correction (q'' * m) g Z j
    have ceiling_quotient_formula : c * ((q'' * m : ℕ) : ℤ) ≤ g.mulVec (zmod_to_int Z) j := by linarith
    have degree_formula_local_embedding_approximation : g.mulVec (zmod_to_int Z) j < (c + 1) * ((q'' * m : ℕ) : ℤ) := by linarith
    have e1 := (Int.le_ediv_iff_mul_le hqm).mpr ceiling_quotient_formula
    have e2 := (Int.ediv_lt_iff_lt_mul hqm).mpr degree_formula_local_embedding_approximation
    exact le_antisymm e1 (Int.lt_add_one_iff.mp e2)
  rw [h_derivation_rule, hL]
  push_cast
  exact independence_outer_measure.integer_div_shift_identity hq hm hA h1 h2

theorem entropy_bound_via_matrix_correction (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ)
    (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) (H : ℝ) (hH : ∀ j, ∑ k, ((|g j k| : ℤ) : ℝ) ≤ H)
    {Z : product_finite_type → J → ZMod (q'' * m)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    ∃ c : (J → ZMod m) → J → ℤ,
      probability_x (fun ω => matrix_division_correction (q'' * m) g (Z ω) ≠ c (truncation_mod_p_restricted q'' m (Z ω))) ≤ 4 * Fintype.card J * H / m := by
  classical
  set gl_int_to_matrix_R := g.map (Int.cast : ℤ → ZMod m) with hgm
  let S : J → ℕ := fun j => ∑ k, (g j k).natAbs
  let option_condition : J → Finset (ZMod m) := fun j =>
    Finset.univ.filter (fun x => x.val < S j ∨ m ≤ x.val + S j)
  refine ⟨fun h j => (g.mulVec (zmod_to_int h)) j / (m : ℤ), ?_⟩
  have hY : uniform_random_variable (fun ω => gl_int_to_matrix_R.mulVec (truncation_mod_p_restricted q'' m (Z ω))) :=
    independence_outer_measure.bijection_preserves_independence (independent_family_measure.pair_independent_snd (pair_of_reductions_is_measurable q'' m one_point_weighted_sum_probabilistic_independence_bounds))
      (independence_outer_measure.unit_matrix_mod_m_bijection q'' m g hg)
  have key : ∀ ω, matrix_division_correction (q'' * m) g (Z ω) ≠ (fun j => (g.mulVec (zmod_to_int (truncation_mod_p_restricted q'' m (Z ω)))) j / (m : ℤ)) →
      ∃ j, gl_int_to_matrix_R.mulVec (truncation_mod_p_restricted q'' m (Z ω)) j ∈ option_condition j := by
    intro ω kernel_nonzero_2
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    apply kernel_nonzero_2
    funext j
    have := cubic_diophantine_bound_for_helper_fn j
    simp only [option_condition, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact correction_equals_division_under_bound q'' m g (Z ω) j this
  have hcard : ∀ j, ((option_condition j).card : ℝ) ≤ 4 * H := by
    intro j
    have h1 : (option_condition j).card ≤ 2 * S j := independence_outer_measure.zmod_interval_card_bound m (S j)
    have h2 : (S j : ℝ) ≤ H := by
      have := hH j
      simpa [S, Nat.cast_sum, Nat.cast_natAbs] using this
    have h3 : ((option_condition j).card : ℝ) ≤ 2 * (S j : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ S j := Nat.cast_nonneg _
    linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  calc probability_x (fun ω => matrix_division_correction (q'' * m) g (Z ω) ≠ (fun h j => (g.mulVec (zmod_to_int h)) j / (m : ℤ)) (truncation_mod_p_restricted q'' m (Z ω)))
      ≤ probability_x (fun ω => ∃ j, gl_int_to_matrix_R.mulVec (truncation_mod_p_restricted q'' m (Z ω)) j ∈ option_condition j) := independence_outer_measure.monotone_additive_combinatorics_sieve_4 key
    _ ≤ ∑ j, probability_x (fun ω => gl_int_to_matrix_R.mulVec (truncation_mod_p_restricted q'' m (Z ω)) j ∈ option_condition j) := independence_outer_measure.outer_measure_subadditivity_finite_independence_outer_measure _
    _ = ∑ j, ((option_condition j).card : ℝ) / m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [independence_outer_measure.uniform_measure_finite_type (independence_outer_measure.a_measurable hY j) (option_condition j), ZMod.card]
    _ ≤ ∑ _j : J, 4 * H / m := Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcard j) hm.le
    _ = 4 * Fintype.card J * H / m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
