module

public import Proofs.degree_height_bound
public import Proofs.step_function_energy
public import Proofs.admissible_density_projection

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

theorem field_energy_bound {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (hk : 1 ≤ k) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k)
    (h₀ : E.bounded_prime_predicate (0, 1)) {u : A.M.F} {R : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (triple_y_one_one_y_inv : A.finite_step_range_condition u) (hu : step_function_threshold_probabilistic_independence_bounds u R)
    (hlo : ∀ v a, (u.translate_step (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.translate_step (ρ : ℝ)).step a) :
    d.D (E.box_sum_over_finite_set (0, 1)) ≤ ∑ v, d.D (E.z v) + 60 * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      80 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have r_nonneg : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 : u.step (-R) = ⊥ := hu.2 (-R) (by linarith)
    have product_valuation_bound_relation_valuation_construction : (⊤ : A.M.Sub Unit) = ⊥ := hu.1.symm.trans h1
    have hm1 := submodule_index_one A
    rw [lift_sum_formula, product_valuation_bound_relation_valuation_construction, valued_complete_lattice.val_bot] at hm1
    norm_num at hm1
  have rho_cont_diff : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_delta_bound_3 : (0 : ℝ) < ρ := by linarith
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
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
  have hW : bounded_antitone_word E (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) :=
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
  have key := degree_bound_with_height d hk E h₀ hW hm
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
  have := mul_le_mul_of_nonneg_right log_bound_2 hL
  nlinarith

end additive_combinatorics_sieve
