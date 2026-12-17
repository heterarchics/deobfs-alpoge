module
public import Proofs.galois_field_data_construction
public import Proofs.step_function_energy
public import Proofs.admissible_density_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_energy_bound (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (hk : 1 ≤ k) (E : w.matrix_family_structure k)
    (h₀ : E.bounded_prime_predicate (0, 1)) {u : w.W.M.F} {R : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (triple_y_one_one_y_inv : w.finite_step_range_condition u) (hu : step_function_threshold_probabilistic_independence_bounds u R)
    (hlo : ∀ v a, (u.translate_step (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.translate_step (ρ : ℝ)).step a) :
    w.conductor_sum (E.box_sum_over_finite_set (0, 1)) ≤ ∑ v, w.conductor_sum (E.z v) + w.supported_by_K_only * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      w.supported_by_K_only * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have r_nonneg : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 : u.step (-R) = ⊥ := hu.2 (-R) (by linarith)
    have product_valuation_bound_relation_valuation_construction : (⊤ : w.W.M.Sub Unit) = ⊥ := hu.1.symm.trans h1
    have hm1 := w.W.mass
    simp only [finite_strict_complete_distance.lift_sum_formula, lift_sum_formula, product_valuation_bound_relation_valuation_construction, valued_complete_lattice.val_bot, finite_strict_complete_distance.rank_bot_zero] at hm1
    norm_num at hm1
  have rho_cont_diff : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_delta_bound_3 : (0 : ℝ) < ρ := by linarith
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have spec_map_comp_eq : (0 : ℝ) ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  set c : ℕ := ⌈R / ρ⌉₊ with hc
  have hcR : R ≤ (c : ℝ) * ρ := by
    have := Nat.le_ceil (R / ρ)
    rw [div_le_iff₀ h_delta_bound_3] at this
    linarith
  have c_rho_lt : (c : ℝ) * ρ < R + ρ := by
    have := Nat.ceil_lt_add_one (div_nonneg r_nonneg h_delta_bound_3.le)
    have h2 : (c : ℝ) < R / ρ + 1 := this
    have h3 : (c : ℝ) * ρ < (R / ρ + 1) * ρ := mul_lt_mul_of_pos_right h2 h_delta_bound_3
    rwa [add_mul, div_mul_cancel₀ R h_delta_bound_3.ne', one_mul] at h3
  have hW : w.antitone_word_structure E (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) :=
    { anti := fun i j hij => u.anti (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact mul_le_mul_of_nonneg_right this h_delta_bound_3.le)
      word := fun j => triple_y_one_one_y_inv.2 _
      pos := fun _ => hρ
      le := fun v j => by
        have h := hlo v ((j : ℝ) * ρ)
        simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate] at h
        have e : ((j + 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - -(ρ : ℝ) := by push_cast; ring
        simpa only [e] using h
      ge := fun v j => by
        have h := hhi v ((j : ℝ) * ρ)
        simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate] at h
        have e : ((j - 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - (ρ : ℝ) := by push_cast; ring
        simpa only [e] using h }
  have hm : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) ((c + 1) * (fun _ : Fin k => ρ) v) := by
    intro v
    refine ⟨(E.int v).1, ?_, ?_⟩
    · apply top_unique
      have h := hlo v (-(((c + 1) * ρ : ℕ) : ℝ))
      simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate] at h
      refine le_trans ?_ h
      rw [← hu.1]
      apply u.anti
      push_cast
      nlinarith
    · apply le_bot_iff.mp
      have h := hhi v ((((c + 1) * ρ : ℕ) : ℝ) + 1)
      simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate] at h
      refine le_trans h (le_of_eq (hu.2 _ ?_))
      push_cast
      nlinarith
  have key := w.entropy_admissible.scaled_y0_plus_theta E hk h₀ (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) hW (c + 1) hm
  have hsum : ((∑ _v : Fin k, ρ : ℕ) : ℝ) = (k : ℝ) * ρ := by
    simp [Finset.sum_const, Finset.card_univ]
  simp only [hsum] at key
  refine key.trans ?_
  have hL : 0 ≤ Real.log (24 * k * ρ) := Real.log_nonneg (by nlinarith)
  have nonvanishing_log_representation : Real.log (24 * ((k : ℝ) * ρ)) = Real.log (24 * k * ρ) := by ring_nf
  rw [nonvanishing_log_representation]
  have log_bound_2 : ((c + 1 : ℕ) + 2 : ℝ) * ((k : ℝ) * ρ) ≤ (k : ℝ) * (R + 4 * ρ) := by
    push_cast
    nlinarith
  have h3 : w.supported_by_K_only * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ) ≤
      w.supported_by_K_only * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
    calc w.supported_by_K_only * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ)
        = w.supported_by_K_only * (((((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ)) * Real.log (24 * k * ρ)) := by ring
      _ ≤ w.supported_by_K_only * (((k : ℝ) * (R + 4 * ρ)) * Real.log (24 * k * ρ)) := by gcongr
      _ = w.supported_by_K_only * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by ring
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
