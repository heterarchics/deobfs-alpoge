import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

namespace factorization_exists

theorem integer_abs_bounded_by_exp {F : Type} [Field F] [NumberField F] (c : ℤ) :
    |(c : ℝ)| ≤ Real.exp (log_house (c : 𝓞 F)) := by
  unfold log_house
  have h : ((c : 𝓞 F) : F) = ((c : ℤ) : F) := rfl
  rw [h, house_intCast, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  push_cast
  exact le_max_right _ _

theorem val_single_term {A : masking_structure} {n : ℕ} (K : valuation_system_axioms A n) (k : ℤ) :
    K.val (fun I => if I = ∅ then k else 0) = (k : A.computable_with_exp_bound) := by
  unfold valuation_system_axioms.val
  rw [Finset.sum_eq_single ∅ (fun I _ hI => by simp [hI]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [K.h_mon_empty_eq_one]

end factorization_exists

theorem main_result_131 : simple_implication_b := by
  classical
  intro h_ring hH A T K a Q' M decode_dyadic_level y e hK hQ h_decode _hι hV
  have hN := hK.num
  have hF := h_ring A.computable_with_exp_bound T.n
  have zero_character_bounded_denominator : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have nonvanishing_log_representation : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_q_prime_pos : (0 : ℝ) < (Q' : ℝ) := (hN.q_pow_pos 13).trans_le hQR
  have h_ratio_bound_8 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hN.j_positive.le (hN.q_pow_pos 13) hQR
  have k_j_div_nonneg : 0 ≤ K.J / (Q' : ℝ) := div_nonneg hN.j_positive.le h_q_prime_pos.le
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hN.scaled_power_inequality_parameter_bounds_inequalities hN.j_positive.le (by norm_num)
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hN.j_positive (hN.q_pow_pos 13)).le
  have hx0 : 0 ≤ K.x := hN.root_in_subfield.2.2.2.2.2
  have hoff : ∀ I, K.sqrt_2 I ≤ K.x := fun I => by unfold valuation_system_axioms.sqrt_2; split_ifs <;> linarith
  have twisted_in_complement : K.sqrt_2 ∅ = 0 := by simp [valuation_system_axioms.sqrt_2]
  have h_bound_10 : ∀ l, 3 * K.x ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ) := fun l =>
    hN.flat.1.trans ((hV.flat.2.1 l).trans (a.interleave_sequences_transcendental_element_existence l).1)
  have sieve_card_bound : ∀ l I, K.lemma_nat_inequality (a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ)) I =
      K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I := fun l I => by
    unfold valuation_system_axioms.lemma_nat_inequality; simp only [h_bound_10 l, ↓reduceIte]
  have he : ∀ v l, e v l ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.interleave_sequences_transcendental_element_existence l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.j_positive.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.algebraic_structure_data_centralizer_adjoin_approximation l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 nonvanishing_log_representation
  have hensel_lift_result : ∀ v l, log_house (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
    intro v l
    have h := (le_div_iff₀' h_q_prime_pos).2 (hV.adm v l).2
    linarith
  have hlq : ∀ k : ℕ, log_house (((a.q : ℕ) : A.computable_with_exp_bound) ^ k) ≤ k * Real.log ((a.q : ℕ) : ℝ) := by
    intro k
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 (((a.q : ℕ) : ℤ) ^ k) (k * Real.log ((a.q : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) nonvanishing_log_representation.le) (by
        rw [Real.exp_nat_mul, Real.exp_log zero_character_bounded_denominator]; push_cast
        exact (abs_of_nonneg (by positivity)).le)
    push_cast at h
    exact h
  have hw : ∀ v l, ∃ c : K.C → ℤ, K.val c = 1 * ((a.q : ℕ) : A.computable_with_exp_bound) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * y v l ∧
      (y v l = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l *
        Real.exp (K.lemma_nat_inequality (a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ)) I) := by
    intro v l
    have hfl : approximation_by_surjective_eval T.n (((a.q : ℕ) : A.computable_with_exp_bound) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * y v l) := by
      have h1 : approximation_by_surjective_eval T.n (((((a.q : ℕ) : ℤ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) : ℤ) : A.computable_with_exp_bound)) := hF.1 _
      push_cast at h1
      exact ((hF.2.1 _ _ h1 (hV.flat.2.2.1 v l)).2.2)
    have hz : log_house (((a.q : ℕ) : A.computable_with_exp_bound) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * y v l) ≤
        a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
      have h1 := (hH (F := A.F) (((a.q : ℕ) : A.computable_with_exp_bound) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l)) (y v l)).2.2.1
      have h2 := hlq (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l)
      have h3 := hensel_lift_result v l
      have h4 : ((a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l : ℕ) : ℝ) = a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l := Nat.cast_sub (he v l)
      rw [h4] at h2
      have h5 : ((a.algebraic_structure_data_centralizer_adjoin_approximation l : ℝ) - e v l) * Real.log ((a.q : ℕ) : ℝ) + e v l * Real.log ((a.q : ℕ) : ℝ) =
          a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨c, hc, hc0, hcb⟩ := hK.small_set_annihilator_2 _ _ hfl hz (by linarith [h_bound_10 l])
    refine ⟨c, by rw [one_mul, ← hc], fun hy => hc0 (by rw [hy, mul_zero]), fun I => ?_⟩
    rw [sieve_card_bound l I]
    calc |(c I : ℝ)|
        ≤ Real.exp (a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' + K.J / (K.Q : ℝ) ^ 13 - K.x) := hcb I
      _ ≤ Real.exp (a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ) + (K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I)) :=
          Real.exp_le_exp.2 (by linarith [hoff I])
      _ = ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log zero_character_bounded_denominator]
  choose pi_form_sum h_ce_upper using hw
  choose c0 hc0 using hV.flat.2.2.2
  have bounded_height_galois : ∀ v (h : v ∈ T.small) l, |(c0 v h l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v h l
    have h1 := factorization_exists.integer_abs_bounded_by_exp (F := A.F) (c0 v h l)
    have h2 := hensel_lift_result v l
    have he0 : e v l = 0 := by simp [hV.small v h]
    rw [he0, hc0 v h l, Nat.cast_zero, zero_mul, zero_add] at h2
    exact h1.trans (Real.exp_le_exp.2 (h2.trans (h_ratio_bound_8.trans (by linarith))))
  let c : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ T.small then fun I => if I = ∅ then c0 v h l * ((a.q : ℕ) : ℤ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l else 0
    else pi_form_sum v l
  refine ⟨1, c, ⟨one_ne_zero, ?_⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v frame_derivative_formula => ?_, fun v _ l => ?_⟩
  ·
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    push_cast at h
    exact h.trans hN.j_positive.le
  ·
    show |(((c v l I : ℤ)) : ℝ)| ≤ ((1 : ℕ) : ℝ) *
      (((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.lemma_nat_inequality (a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.log ((a.q : ℕ) : ℝ)) I))
    rw [Nat.cast_one, one_mul]
    by_cases frame_derivative_formula : v ∈ T.small
    · simp only [c, frame_derivative_formula, ↓reduceDIte]
      rw [sieve_card_bound l I]
      split_ifs with hI
      · subst hI
        push_cast
        rw [abs_mul, abs_of_nonneg (pow_nonneg zero_character_bounded_denominator.le _), mul_comm, twisted_in_complement, sub_zero]
        exact mul_le_mul_of_nonneg_left (bounded_height_galois v frame_derivative_formula l) (pow_nonneg zero_character_bounded_denominator.le _)
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · simp only [c, frame_derivative_formula, ↓reduceDIte]
      exact (h_ce_upper v l).2.2 I
  ·
    by_cases frame_derivative_formula : v ∈ T.small
    · have h0 : c0 v frame_derivative_formula l = 0 := by
        have h := hc0 v frame_derivative_formula l
        rw [hy] at h
        exact_mod_cast h.symm
      funext I
      simp [c, frame_derivative_formula, h0]
    · simp only [c, frame_derivative_formula, ↓reduceDIte]
      exact (h_ce_upper v l).2.1 hy
  ·
    refine ⟨fun l I => if I = ∅ then c0 v frame_derivative_formula l else 0, fun l I => ?_, ?_⟩
    · dsimp only
      rw [sieve_card_bound l ∅, twisted_in_complement, sub_zero]
      split_ifs with hI
      · exact bounded_height_galois v frame_derivative_formula l
      · simp
    · funext l I
      simp only [c, frame_derivative_formula, ↓reduceDIte]
      split_ifs <;> simp
  ·
    by_cases frame_derivative_formula : v ∈ T.small
    · simp only [c, frame_derivative_formula, ↓reduceDIte]
      have he0 : e v l = 0 := by simp [hV.small v frame_derivative_formula]
      rw [factorization_exists.val_single_term, hc0 v frame_derivative_formula l, he0, Nat.sub_zero]
      push_cast
      ring
    · simp only [c, frame_derivative_formula, ↓reduceDIte]
      exact (h_ce_upper v l).1

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
