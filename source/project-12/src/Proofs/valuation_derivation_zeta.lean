import Proofs.ordered_group_inequalities

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem pow_injective_x {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hl zero_le' hn))
  · exact he
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hg zero_le' hn))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem determinant_scaling (a u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0) (i j : Fin 4) :
    pairwise_wronskian D (fun k => u k * a (σ k)) i j = u i * u j * pairwise_wronskian D a (σ i) (σ j) := by
  simp only [pairwise_wronskian, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem determinant_invariance_under_units (w : Valuation F Γ) (a u : Fin 4 → F) (σ τ : Fin 4 → Fin 4) (hστ : ∀ i, σ (τ i) = i)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) :
    norm_sup w (fun k => u k * a (σ k)) = norm_sup w a ∧ pair_sup D w (fun k => u k * a (σ k)) = pair_sup D w a := by
  have boolean_component_weight : ∀ k, w (u k * a (σ k)) = w (a (σ k)) := fun k => by rw [map_mul, hw, one_mul]
  have hn : norm_sup w (fun k => u k * a (σ k)) = norm_sup w a := by
    apply le_antisymm
    · show (Finset.univ.sup fun i => w (u i * a (σ i))) ≤ _
      apply Finset.sup_le; intro i _; simp only [boolean_component_weight]; exact each_entry_le_max_valuation w a _
    · show (Finset.univ.sup fun i => w (a i)) ≤ _
      apply Finset.sup_le; intro i _
      have := each_entry_le_max_valuation w (fun k => u k * a (σ k)) (τ i)
      simp only [boolean_component_weight] at this
      rw [hστ] at this
      exact this
  refine ⟨hn, ?_⟩
  unfold pair_sup; rw [hn]; congr 1
  have hp : ∀ i j, w (pairwise_wronskian D (fun k => u k * a (σ k)) i j) = w (pairwise_wronskian D a (σ i) (σ j)) := fun i j => by
    rw [determinant_scaling a u σ hu, map_mul, map_mul, hw, hw, one_mul, one_mul]
  apply le_antisymm
  · apply Finset.sup_le; intro q _; simp only [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le; intro q _
    show w (pairwise_wronskian D a q.1 q.2) ≤ _
    calc w (pairwise_wronskian D a q.1 q.2) = w (pairwise_wronskian D (fun k => u k * a (σ k)) (τ q.1) (τ q.2)) := by rw [hp, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (fun k => u k * a (σ    k)) q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2))

theorem preserved_under_valuation_derivation_core {a : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D a) : valuation_family_main_theorem.sub_equiv_inductive D (swap_last_two a) := by
  obtain ⟨e, n, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨?_, ?_, ?_⟩, fun k l exists_compatible_beta => ?_⟩
  · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -e
  · fin_cases k <;> simp [swap_last_two, n]
  · show a 2 ^ 8 ≠ a 3 ^ 8
    intro h; exact one_le_I1 (by linear_combination e + h)
  · show a 2 ^ 8 ≠ a 0 ^ 8
    exact fun h => three_le_two_pow_I1 h.symm
  · show a 2 ^ 8 + a 1 ^ 8 ≠ 0
    intro h; exact one_le_Co_choice_cardinality_bounds_2 (by linear_combination e + h)
  · have : pairwise_wronskian D (swap_last_two a) k l = pairwise_wronskian D a (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
      fin_cases k <;> fin_cases l <;> first | rfl | simp [pl, swap_last_two]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem derivative_of_8th_root_of_minus_one [CharZero F] {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [derivative_pow_eight D, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have norm_nonneg_z : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have z_sub_x_ne_zero : (8 : F) * ζ ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 norm_nonneg_z)
  exact (mul_eq_zero.1 h).resolve_left z_sub_x_ne_zero

theorem valuation_of_8th_root_of_minus_one_valuation_derivation_core (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
  exact pow_injective_x (by norm_num) h

theorem decomposition_with_units_and_zeta (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) : ∃ (u : Fin 4 → F) (σ τ : Fin 4 → Fin 4),
    (∀ i, σ (τ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧ valuation_family_main_theorem.permuted_b a ζ q = fun k => u k * a (σ k) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [valuation_family_main_theorem.permuted_b, valuation_family_main_theorem.conditional_swap, valuation_family_main_theorem.flat_case_split, swap_last_two]⟩
  · exact ⟨![1, 1, 1, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [valuation_family_main_theorem.permuted_b, valuation_family_main_theorem.conditional_swap, valuation_family_main_theorem.flat_case_split, swap_last_two]⟩
  · exact ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ![0, 2, 1, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [valuation_family_main_theorem.permuted_b, valuation_family_main_theorem.conditional_swap, valuation_family_main_theorem.flat_case_split, swap_last_two]⟩
  · exact ⟨![1, 1, 1, 1], ![1, 3, 0, 2], ![2, 0, 3, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [valuation_family_main_theorem.permuted_b, valuation_family_main_theorem.conditional_swap, valuation_family_main_theorem.flat_case_split, swap_last_two]⟩
  · exact ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ![0, 3, 2, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [valuation_family_main_theorem.permuted_b, valuation_family_main_theorem.conditional_swap, valuation_family_main_theorem.flat_case_split, swap_last_two]⟩
  · exact ⟨![1, ζ, 1, ζ], ![2, 1, 0, 3], ![2, 1, 0, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [valuation_family_main_theorem.permuted_b, valuation_family_main_theorem.conditional_swap, valuation_family_main_theorem.flat_case_split, swap_last_two]⟩

theorem nonzero_quartic_form_under_valuation (w : Valuation F Γ) {c : Fin 4 → F} (hc : ∀ i, c i ≠ 0) : norm_sup w c ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc 0))) (each_entry_le_max_valuation w c 0))

theorem nonzero_under_condition_valuation_derivation_core_2 (w : Valuation F Γ) {c : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D c) : pair_sup D w c ≠ 0 := by
  unfold pair_sup
  refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (s.coprime_quadruple_derivative_nonzero 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (0, 1))))) ?_
  exact pow_ne_zero 2 (nonzero_quartic_form_under_valuation w s.ne)

theorem nonzero_under_condition_valuation_derivation_core (w : Valuation F Γ) {c : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D c) : valuation_family_main_theorem.def_valuation_family_main_theorem_6 D w c ≠ 0 :=
  div_ne_zero ((Valuation.ne_zero_iff w).2 (s.coprime_quadruple_derivative_nonzero 0 1 (by decide))) (pow_ne_zero 2 (nonzero_quartic_form_under_valuation w s.ne))

theorem valuation_bound_and_nonunit_conclusion [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : valuation_family_main_theorem.sub_equiv_inductive D a) (hO : valuation_family_main_theorem.main_conjunction_structure D w δ a ζ X) :
    (∀ q, ¬ valuation_family_main_theorem.term_qmmesj w (valuation_family_main_theorem.permuted_b a ζ q) < 1) ∧ pair_sup D w a ^ 2 ≤ X := by
  have hDz : D ζ = 0 := derivative_of_8th_root_of_minus_one hz
  have hwz := valuation_of_8th_root_of_minus_one_valuation_derivation_core w hz
  have h_solution_exists : ∀ q, valuation_family_main_theorem.sub_equiv_inductive D (valuation_family_main_theorem.permuted_b a ζ q) := fun q => by
    rcases q with ⟨i, s'⟩
    cases s'
    · exact wronskian_cyclic_preservation hz hDz s i
    · exact preserved_under_valuation_derivation_core (wronskian_cyclic_preservation hz hDz s i)
  have hep : ∀ q, pair_sup D w (valuation_family_main_theorem.permuted_b a ζ q) = pair_sup D w a := fun q => by
    obtain ⟨u, σ, τ, hστ, hu, e⟩ := decomposition_with_units_and_zeta a ζ q
    rw [e]
    refine (determinant_invariance_under_units w a u σ τ hστ (fun i => ?_) (fun i => ?_)).2
    · rcases hu i with h | h <;> rw [h]
      exacts [Derivation.map_one_eq_zero D, hDz]
    · rcases hu i with h | h <;> rw [h]
      exacts [map_one w, hwz]
  obtain ⟨hnR, hxi, lift_zeros_mod_nilpotent⟩ := hO
  have h_eq_identity : ¬ ∃ q, valuation_family_main_theorem.term_qmmesj w (valuation_family_main_theorem.permuted_b a ζ q) < 1 := by
    intro hq
    unfold valuation_family_main_theorem.case_split_max_value at hxi
    rw [dif_neg hnR, dif_pos hq] at hxi
    unfold valuation_family_main_theorem.case_split_companion_value at lift_zeros_mod_nilpotent
    rw [dif_neg hnR, dif_pos hq] at lift_zeros_mod_nilpotent
    have hem : valuation_family_main_theorem.term_qmmesj w (valuation_family_main_theorem.permuted_b a ζ hq.choose) < 1 := hq.choose_spec
    have quadratic_form_bound_by_rank := h_solution_exists hq.choose
    have h_obtain_var := hep hq.choose
    have hmax := pow_injective_x two_ne_zero hxi
    have hX : X ≠ 0 := by
      intro h0
      rw [h0] at hmax
      exact (mul_ne_zero (nonzero_under_condition_valuation_derivation_core w quadratic_form_bound_by_rank) (nonzero_under_condition_valuation_derivation_core_2 w s)) (le_antisymm (hmax ▸ le_max_left _ _) zero_le')
    have hR : ¬ valuation_family_main_theorem.def_valuation_family_main_theorem_9 D w δ (valuation_family_main_theorem.permuted_b a ζ hq.choose) := fun h => hnR ⟨hq.choose, h⟩
    unfold valuation_family_main_theorem.def_valuation_family_main_theorem_9 at hR
    rw [if_pos hem, h_obtain_var] at hR
    have hsq : (valuation_family_main_theorem.term_qmmesj w (valuation_family_main_theorem.permuted_b a ζ hq.choose) * pair_sup D w a) ^ 2 ≤ X := by
      by_cases hp : valuation_family_main_theorem.def_valuation_family_main_theorem_6 D w (valuation_family_main_theorem.permuted_b a ζ hq.choose) < valuation_family_main_theorem.term_qmmesj w (valuation_family_main_theorem.permuted_b a ζ hq.choose) * pair_sup D w a
      · have hm := not_lt.1 (fun h => hR ⟨hp, h⟩)
        exact (pow_le_pow_left₀ zero_le' hm 2).trans (hmax ▸ le_max_right _ _)
      · have hp' := not_lt.1 hp
        rw [pow_two]
        exact (mul_le_mul' hp' (mul_le_of_le_one_left' hem.le)).trans (hmax ▸ le_max_left _ _)
    have h3 : valuation_family_main_theorem.sup_of_transformed_values D w δ (valuation_family_main_theorem.permuted_b a ζ hq.choose) < X :=
      lt_of_le_of_lt lift_zeros_mod_nilpotent (by simpa using mul_lt_mul_right_valuation_derivation_core h2 hX)
    obtain ⟨r1, r2⟩ := det_bound_under_valuation w δ quadratic_form_bound_by_rank hem (by rw [h_obtain_var]; exact hsq)
      (by rw [h_obtain_var]; exact hmax ▸ le_max_left _ _) h3
    rw [h_obtain_var] at r2
    exact absurd hmax (ne_of_lt (max_lt r2 r1))
  refine ⟨fun q h => h_eq_identity ⟨q, h⟩, ?_⟩
  unfold valuation_family_main_theorem.case_split_max_value at hxi
  rw [dif_neg hnR, dif_neg h_eq_identity] at hxi
  have h4 : (max (pair_sup D w a) (valuation_family_main_theorem.def_valuation_family_main_theorem_8 D w δ a) ^ 2) ^ 2 = X ^ 2 := by rw [← pow_mul]; exact hxi
  have h5 := pow_injective_x two_ne_zero h4
  rw [← h5]
  exact pow_le_pow_left₀ zero_le' (le_max_left _ _) 2

theorem instance_valuation_derivation_core_3 : h_permutation_agree.valuation_subring_matrix_transfer := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO
  exact valuation_bound_and_nonunit_conclusion w δ h2 hz s hO

end
end bounded_height_framework.valuation_derivation_core
