module

public import Proofs.elliptic_crt_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.conditional_update_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation.elliptic_crt_lift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem value_distribution_bound (E : main_structure_spectral_character_approximation L) {μ : Type} [Fintype μ] [DecidableEq μ] (e : ℕ) {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] (V : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (hnone : q none = E.P ^ e)
    (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) (hV : E.family_independence V) (hc : 1 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T)
    (k : μ) :
    probability_x (fun o => E.w.twisted_module_map 1 (E.add_mod_q (V (some k)) (V none)) o ≠ E.w.twisted_module_map 1 (V (some k)) o + E.w.twisted_module_map 1 (V none) o) ≤
      E.sc.τ / 8 := by
  classical
  have hsub : ∀ o, E.w.twisted_module_map 1 (E.add_mod_q (V (some k)) (V none)) o ≠
      E.w.twisted_module_map 1 (V (some k)) o + E.w.twisted_module_map 1 (V none) o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val := by
    intro o h
    by_contra hn
    simp only [not_exists, not_and, not_le] at hn
    apply h
    simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha := hn j (Finset.mem_univ _)
    have hb : (V none o j).val < E.P ^ e := by
      rw [← hnone]
      exact ZMod.val_lt _
    have h_b_ne_zero_2 : (V none o j).val < q (some k) := by omega
    have boolean_component_weight : (E.add_mod_q (V (some k)) (V none) o j).val = (V (some k) o j).val + (V none o j).val := by
      show (V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))).val = _
      rw [ZMod.val_add_of_lt, ZMod.val_natCast, Nat.mod_eq_of_lt h_b_ne_zero_2]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_b_ne_zero_2]
      omega
    rw [boolean_component_weight, Nat.cast_add, add_smul]
  have hunion : probability_x (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val) ≤
      ∑ j, probability_x (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) := by
    unfold probability_x
    have hs : {o | ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val} =
        ⋃ j ∈ (Finset.univ : Finset E.w.D), {o | q (some k) - E.P ^ e ≤ (V (some k) o j).val} := by
      ext o
      simp
    rw [hs]
    exact MeasureTheory.measureReal_biUnion_finset_le _ _
  have hypothesis_name_2 : ∀ j, probability_x (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) ≤
      (E.P ^ e : ℕ) / (q (some k) : ℝ) := by
    intro j
    let f : (∀ i, vec_mod_q E.w.D (q i)) →+ ZMod (q (some k)) :=
      (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (q (some k))) j).comp
        (Pi.evalAddMonoidHom (fun i => vec_mod_q E.w.D (q i)) (some k))
    have hf : Function.Surjective f := fun c => ⟨Pi.single (some k) (fun _ => c), by simp [f]⟩
    have hV' : uniform_random_variable (fun o i => V i o) := hV
    have hU : uniform_random_variable (f ∘ fun o i => V i o) := hV'.comp (surjective_add_hom_is_measurable f hf)
    have hpr := independent_family_measure.probability_of_preimage hU (fun a : ZMod (q (some k)) => q (some k) - E.P ^ e ≤ a.val)
    calc probability_x (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val)
        = gl_index_type.probability_x (fun a : ZMod (q (some k)) => q (some k) - E.P ^ e ≤ a.val) := hpr
      _ ≤ (E.P ^ e : ℕ) / (q (some k) : ℝ) := by
        unfold gl_index_type.probability_x
        rw [ZMod.card]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Nat.cast_le.mpr
        calc _ ≤ ((Finset.Ico (q (some k) - E.P ^ e) (q (some k))).image (fun n : ℕ => (n : ZMod (q (some k))))).card := by
              apply Finset.card_le_card
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              simp only [Finset.mem_image, Finset.mem_Ico]
              exact ⟨a.val, ⟨ha, ZMod.val_lt a⟩, ZMod.natCast_zmod_val a⟩
          _ ≤ (Finset.Ico (q (some k) - E.P ^ e) (q (some k))).card := Finset.card_image_le
          _ = q (some k) - (q (some k) - E.P ^ e) := Nat.card_Ico _ _
          _ ≤ E.P ^ e := by omega
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hq_inv : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 0 < E.P)
  have hm : (0 : ℝ) < ((E.P ^ e : ℕ) : ℝ) := by positivity
  have h_upsilon_pos : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)
  have h_ratio_in_oval : ((E.P ^ e : ℕ) : ℝ) / (q (some k) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    rw [hsome k]
    push_cast
    field_simp
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans (E.pow_le.trans hZT)
  have hW := E.beta_T_bounds.1.2
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hβ : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans hW.2.2.1
  have hx : (100 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have beta_sc_le_lo : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ (by linarith) (by omega)).trans hW.2.2.2.1
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    simpa [main_structure_spectral_character_approximation.Υ] using this
  have h_x_le_shift : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by linarith) beta_sc_le_lo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans lo_sq_bound
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  calc probability_x (fun o => E.w.twisted_module_map 1 (E.add_mod_q (V (some k)) (V none)) o ≠
                     E.w.twisted_module_map 1 (V (some k)) o + E.w.twisted_module_map 1 (V none) o)
      ≤ probability_x (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q (some k) - E.P ^ e ≤ (V (some k) o j).val) :=
        elliptic_crt_lift.outer_measure_monotone_crt_zmod_function_equivalences hsub
    _ ≤ ∑ j, probability_x (fun o => q (some k) - E.P ^ e ≤ (V (some k) o j).val) := hunion
    _ ≤ ∑ _j : E.w.D, ((E.P ^ e : ℕ) : ℝ) / (q (some k) : ℝ) := Finset.sum_le_sum fun j _ => hypothesis_name_2 j
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_ratio_in_oval]
        ring
    _ ≤ E.sc.T / (E.g.β * E.sc.T) ^ 4 := div_le_div₀ (by linarith) hD (by positivity) h_x_le_shift
    _ ≤ E.g.β⁻¹ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hx3 : (8 : ℝ) ≤ (E.g.β * E.sc.T) ^ 3 := by
          have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.g.β * E.sc.T) (by norm_num : (3 : ℕ) ≠ 0)
          linarith
        have : E.sc.T * 8 ≤ E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 := by
          have beta_ne_zero : E.g.β ≠ 0 := by linarith
          have e1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.sc.T * (E.g.β * E.sc.T) ^ 3 := by
            field_simp
          rw [e1]
          exact mul_le_mul_of_nonneg_left hx3 (by linarith)
        linarith
    _ ≤ E.sc.τ / 8 := by linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.conditional_update_bounds

end
