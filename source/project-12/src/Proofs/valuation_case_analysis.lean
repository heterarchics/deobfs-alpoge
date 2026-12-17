import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace max_valuation_case_analysis

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem max_valuation_upper_bound (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) : w (b i) ≤ norm_sup w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem valuation_min_char_fin4 (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨max_valuation_upper_bound w b 0, max_valuation_upper_bound w b 1⟩, max_valuation_upper_bound w b 2, max_valuation_upper_bound w b 3⟩

theorem max_valuation_pos_nonvanishing (w : Valuation F Γ) (b : Fin 4 → F) (h : ∀ i, b i ≠ 0) : 0 < norm_sup w b :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (h 0)) (max_valuation_upper_bound w b 0)

theorem equal_valuation_from_eighth_power_diff_max_valuation_case_analysis (w : Valuation F Γ) {x y : F} {N : Γ} (hm : max (w x) (w y) = N)
    (hs : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  by_contra hc
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h <;> rw [h] at hm
      · exact absurd hm (ne_of_lt hx')
      · exact hm
    have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, hy'] at hs
    exact lt_irrefl _ hs
  · have hy' : w y < N := lt_of_le_of_ne hy fun h => hc ⟨hx', h⟩
    have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, hx'] at hs
    exact lt_irrefl _ hs

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def derivation_pairwise_sup_valuation (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)

theorem norm_shift_invariant (w : Valuation F Γ) (b : Fin 4 → F) : norm_sup w (swap_last_two b) = norm_sup w b := by
  rw [valuation_min_char_fin4, valuation_min_char_fin4]; simp [swap_last_two, max_comm]

theorem derivation_valuation_case_analysis (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : def_valuation_family_main_theorem_9 D w δ b) :
    (max (w (b 0)) (w (b 1)) < norm_sup w b ∧ w (b 2) = norm_sup w b ∧ w (b 3) = norm_sup w b) ∨
    ((∀ i, w (b i) = norm_sup w b) ∧ w (pairwise_wronskian D b 0 1) < derivation_pairwise_sup_valuation D w b ∧ w (pairwise_wronskian D b 2 3) < derivation_pairwise_sup_valuation D w b) := by
  have hN := max_valuation_pos_nonvanishing w b kernel_nonzero_3
  have n_def_eq : (0 : Γ) < norm_sup w b ^ 8 := pow_pos hN 8
  have hbe : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -heq
  unfold def_valuation_family_main_theorem_9 at h
  split_ifs at h with hem
  · left
    have hm : max (w (b 0)) (w (b 1)) < norm_sup w b := by
      rwa [term_qmmesj, div_lt_one₀ hN] at hem
    have h23 : max (w (b 2)) (w (b 3)) = norm_sup w b := by
      rw [valuation_min_char_fin4 w b] at hm ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h' | h' <;>
        rw [h'] at hm ⊢
      · exact absurd hm (lt_irrefl _)
    have hs : w (b 2 ^ 8 - b 3 ^ 8) < norm_sup w b ^ 8 := by
      rw [hbe]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num))
    exact ⟨hm, equal_valuation_from_eighth_power_diff_max_valuation_case_analysis w h23 hs⟩
  · right
    obtain ⟨witness_5, hnb, hnn, -⟩ := h
    have h_max_eq_sup : max (w (b 0)) (w (b 1)) = norm_sup w b := by
      refine le_antisymm (max_le (max_valuation_upper_bound w b 0) (max_valuation_upper_bound w b 1)) ?_
      rw [term_qmmesj, div_lt_one₀ hN] at hem
      exact not_lt.1 hem
    have h_pow_le_6 : max (w (b 2)) (w (b 3)) = norm_sup w b := by
      rw [term_qmmesj, norm_shift_invariant, div_eq_one_iff_eq (ne_of_gt hN)] at witness_5
      rw [← witness_5]; simp [swap_last_two]
    have hs : w (b 0 ^ 8 - b 1 ^ 8) < norm_sup w b ^ 8 := by
      rwa [term_ajacic, div_lt_one₀ n_def_eq] at hnb
    have hs' : w (b 2 ^ 8 - b 3 ^ 8) < norm_sup w b ^ 8 := by rwa [hbe]
    obtain ⟨h0, h1⟩ := equal_valuation_from_eighth_power_diff_max_valuation_case_analysis w h_max_eq_sup hs
    obtain ⟨h2, h3⟩ := equal_valuation_from_eighth_power_diff_max_valuation_case_analysis w h_pow_le_6 hs'
    refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
    have hN2 : (0 : Γ) < norm_sup w b ^ 2 := pow_pos hN 2
    rw [cross_pair_norm, pair_sup, div_lt_div_iff_of_pos_right hN2, max_lt_iff] at hnn
    exact hnn

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem vbraketo_symmetry (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (pairwise_wronskian D a j i) = w (pairwise_wronskian D a i j) := by
  rw [← Valuation.map_neg]; congr 1; simp only [pairwise_wronskian]; ring

theorem transfer (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0) (hw : ∀ x, w (c x) = 1)
    (hb : ∀ x, b x = c x * a (σ x)) :
    (∀ x, w (b x) = w (a (σ x))) ∧ (∀ x y, w (pairwise_wronskian D b x y) = w (pairwise_wronskian D a (σ x) (σ y))) ∧
      norm_sup w b = norm_sup w a ∧ derivation_pairwise_sup_valuation D w b = derivation_pairwise_sup_valuation D w a := by
  have h1 : ∀ x, w (b x) = w (a (σ x)) := fun x => by rw [hb, map_mul, hw, one_mul]
  have h2 : ∀ x y, w (pairwise_wronskian D b x y) = w (pairwise_wronskian D a (σ x) (σ y)) := fun x y => by
    have : pairwise_wronskian D b x y = c x * c y * pairwise_wronskian D a (σ x) (σ y) := by
      simp only [pairwise_wronskian, hb, Derivation.leibniz, hc, smul_eq_mul]; ring
    rw [this, map_mul, map_mul, hw, hw, one_mul, one_mul]
  refine ⟨h1, h2, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun x _ => (h1 x).symm ▸ max_valuation_upper_bound w a (σ x)
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := hσ y
    exact (h1 x) ▸ max_valuation_upper_bound w b x
  · refine Finset.sup_le fun q _ => ?_
    rw [h2]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨x, hx⟩ := hσ q.1
    obtain ⟨y, hy⟩ := hσ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (x, y))
    simp only at this
    rw [h2, hx, hy] at this
    exact this

theorem valuation_case_analysis (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0)
    (hw : ∀ x, w (c x) = 1) (hb : ∀ x, b x = c x * a (σ x))
    (kernel_nonzero_3 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : def_valuation_family_main_theorem_9 D w δ b) :
    (w (a (σ 0)) < norm_sup w a ∧ w (a (σ 1)) < norm_sup w a ∧ w (a (σ 2)) = norm_sup w a ∧
      w (a (σ 3)) = norm_sup w a) ∨
    ((∀ i, w (a i) = norm_sup w a) ∧ w (pairwise_wronskian D a (σ 0) (σ 1)) < derivation_pairwise_sup_valuation D w a ∧
      w (pairwise_wronskian D a (σ 1) (σ 0)) < derivation_pairwise_sup_valuation D w a ∧ w (pairwise_wronskian D a (σ 2) (σ 3)) < derivation_pairwise_sup_valuation D w a ∧
      w (pairwise_wronskian D a (σ 3) (σ 2)) < derivation_pairwise_sup_valuation D w a) := by
  obtain ⟨h1, h2, h3, h4⟩ := transfer D w a b σ hσ c hc hw hb
  rcases derivation_valuation_case_analysis D w δ b kernel_nonzero_3 heq h with ⟨hm, hb2, h_growth_bound_5⟩ | ⟨cubic_diophantine_bound_for_helper_fn, hp, hq⟩
  · left
    rw [max_lt_iff, h1, h1, h3] at hm
    rw [h1, h3] at hb2 h_growth_bound_5
    exact ⟨hm.1, hm.2, hb2, h_growth_bound_5⟩
  · right
    rw [h2, h4] at hp hq
    refine ⟨fun i => ?_, hp, by rwa [vbraketo_symmetry], hq, by rwa [vbraketo_symmetry]⟩
    obtain ⟨x, rfl⟩ := hσ i
    rw [← h1, cubic_diophantine_bound_for_helper_fn x, h3]

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem derivative_of_power_sum_identity [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have z_sub_x_ne_zero : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2)) = 0 := by
    push_cast at h; linear_combination h
  rcases mul_eq_zero.1 z_sub_x_ne_zero with h | h
  · norm_num at h
  · linear_combination h

theorem valuation_sum_bound_max_valuation_case_analysis (w : Valuation F Γ) {x y z : F} {M : Γ} (h : x + y + z = 0) (hx : w x < M)
    (hy : w y < M) : w z < M := by
  have : z = -(x + y) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem valuation_power_mul_bound (w : Valuation F Γ) {u p : F} {N E : Γ} (hN : 0 < N) (hu : w u = N) :
    w (u ^ 7 * p) < N ^ 7 * E ↔ w p < E := by
  rw [map_mul, map_pow, hu]
  have h7 : (0 : Γ) < N ^ 7 := pow_pos hN 7
  constructor
  · intro h; by_contra h'
    exact absurd (mul_le_mul_of_nonneg_left (not_lt.1 h') (le_of_lt h7)) (not_le.2 h)
  · intro h; exact mul_lt_mul_of_pos_left h h7

theorem valuation_linear_combination_bound_max_valuation_case_analysis (w : Valuation F Γ) {u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 p1 p2 two_pow_le_ack_three : F} {N E : Γ} (hN : 0 < N)
    (h1 : w u1 = N) (h2 : w primrec_snd_unpair = N) (h3 : w witt_vector_generator_root_height_bounds_3_2 = N)
    (h : u1 ^ 7 * p1 + primrec_snd_unpair ^ 7 * p2 + witt_vector_generator_root_height_bounds_3_2 ^ 7 * two_pow_le_ack_three = 0) (hp1 : w p1 < E) (hp2 : w p2 < E) :
    w two_pow_le_ack_three < E :=
  (valuation_power_mul_bound w hN h3).1 (valuation_sum_bound_max_valuation_case_analysis w h ((valuation_power_mul_bound w hN h1).2 hp1) ((valuation_power_mul_bound w hN h2).2 hp2))

theorem all_brackets_strictly_less_contradiction (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (h : ∀ x y : Fin 4, x < y → w (pairwise_wronskian D a x y) < derivation_pairwise_sup_valuation D w a) : False := by
  have hE : (0 : Γ) < derivation_pairwise_sup_valuation D w a := lt_of_le_of_lt zero_le (h 0 1 (by decide))
  have : derivation_pairwise_sup_valuation D w a < derivation_pairwise_sup_valuation D w a := by
    refine (Finset.sup_lt_iff hE).2 fun q _ => ?_
    obtain ⟨x, y⟩ := q
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact h x y hxy
    · simpa [pairwise_wronskian] using hE
    · rw [vbraketo_symmetry]; exact h y x hxy
  exact lt_irrefl _ this

theorem bracket_identities_from_eighth_power [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    (a 1) ^ 7 * pairwise_wronskian D a 1 0 + (a 2) ^ 7 * pairwise_wronskian D a 2 0 + (a 3) ^ 7 * pairwise_wronskian D a 0 3 = 0 ∧
    (a 0) ^ 7 * pairwise_wronskian D a 0 1 + (a 3) ^ 7 * pairwise_wronskian D a 3 1 + (a 2) ^ 7 * pairwise_wronskian D a 1 2 = 0 ∧
    (a 0) ^ 7 * pairwise_wronskian D a 0 2 + (a 3) ^ 7 * pairwise_wronskian D a 3 2 + (a 1) ^ 7 * pairwise_wronskian D a 2 1 = 0 := by
  have hd := derivative_of_power_sum_identity D a heq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [pairwise_wronskian]
  · linear_combination (-(D (a 0))) * heq + a 0 * hd
  · linear_combination (D (a 1)) * heq - a 1 * hd
  · linear_combination (D (a 2)) * heq - a 2 * hd

variable [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)

theorem equal_valuation_bracket_contradiction_1 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (kernel_nonzero_3 : ∀ i, a i ≠ 0)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, w (a i) = norm_sup w a) (height_zero_one_bound : w (pairwise_wronskian D a 0 1) < derivation_pairwise_sup_valuation D w a)
    (h23 : w (pairwise_wronskian D a 2 3) < derivation_pairwise_sup_valuation D w a) (h_height_bound_7 : w (pairwise_wronskian D a 0 2) < derivation_pairwise_sup_valuation D w a)
    (h13 : w (pairwise_wronskian D a 1 3) < derivation_pairwise_sup_valuation D w a) : False := by
  have hN := max_valuation_pos_nonvanishing w a kernel_nonzero_3
  obtain ⟨sum_three_permuted_u_equals_one, r1, -⟩ := bracket_identities_from_eighth_power D a heq
  have sum_ne_zero := valuation_linear_combination_bound_max_valuation_case_analysis w hN (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 3) sum_three_permuted_u_equals_one (by rwa [vbraketo_symmetry]) (by rwa [vbraketo_symmetry])
  have h12 := valuation_linear_combination_bound_max_valuation_case_analysis w hN (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 3) (cubic_diophantine_bound_for_helper_fn 2) r1 height_zero_one_bound (by rwa [vbraketo_symmetry])
  refine all_brackets_strictly_less_contradiction D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem equal_valuation_bracket_contradiction_2 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (kernel_nonzero_3 : ∀ i, a i ≠ 0)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, w (a i) = norm_sup w a) (height_zero_one_bound : w (pairwise_wronskian D a 0 1) < derivation_pairwise_sup_valuation D w a)
    (h23 : w (pairwise_wronskian D a 2 3) < derivation_pairwise_sup_valuation D w a) (sum_ne_zero : w (pairwise_wronskian D a 0 3) < derivation_pairwise_sup_valuation D w a)
    (h12 : w (pairwise_wronskian D a 1 2) < derivation_pairwise_sup_valuation D w a) : False := by
  have hN := max_valuation_pos_nonvanishing w a kernel_nonzero_3
  obtain ⟨sum_three_permuted_u_equals_one, r1, -⟩ := bracket_identities_from_eighth_power D a heq
  have rho_preserves_integral_subring : (a 1) ^ 7 * pairwise_wronskian D a 1 0 + (a 3) ^ 7 * pairwise_wronskian D a 0 3 + (a 2) ^ 7 * pairwise_wronskian D a 2 0 = 0 := by
    linear_combination sum_three_permuted_u_equals_one
  have single_dot_prod : (a 0) ^ 7 * pairwise_wronskian D a 0 1 + (a 2) ^ 7 * pairwise_wronskian D a 1 2 + (a 3) ^ 7 * pairwise_wronskian D a 3 1 = 0 := by
    linear_combination r1
  have h_height_bound_7 := valuation_linear_combination_bound_max_valuation_case_analysis w hN (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 3) (cubic_diophantine_bound_for_helper_fn 2) rho_preserves_integral_subring (by rwa [vbraketo_symmetry]) sum_ne_zero
  have h13 := valuation_linear_combination_bound_max_valuation_case_analysis w hN (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 3) single_dot_prod height_zero_one_bound h12
  rw [vbraketo_symmetry] at h_height_bound_7 h13
  refine all_brackets_strictly_less_contradiction D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem equal_valuation_bracket_contradiction_3 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (kernel_nonzero_3 : ∀ i, a i ≠ 0)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, w (a i) = norm_sup w a) (h_height_bound_7 : w (pairwise_wronskian D a 0 2) < derivation_pairwise_sup_valuation D w a)
    (h13 : w (pairwise_wronskian D a 1 3) < derivation_pairwise_sup_valuation D w a) (sum_ne_zero : w (pairwise_wronskian D a 0 3) < derivation_pairwise_sup_valuation D w a)
    (h12 : w (pairwise_wronskian D a 1 2) < derivation_pairwise_sup_valuation D w a) : False := by
  have hN := max_valuation_pos_nonvanishing w a kernel_nonzero_3
  obtain ⟨-, r1, r2⟩ := bracket_identities_from_eighth_power D a heq
  have single_dot_prod : (a 3) ^ 7 * pairwise_wronskian D a 3 1 + (a 2) ^ 7 * pairwise_wronskian D a 1 2 + (a 0) ^ 7 * pairwise_wronskian D a 0 1 = 0 := by
    linear_combination r1
  have det_map_eq : (a 0) ^ 7 * pairwise_wronskian D a 0 2 + (a 1) ^ 7 * pairwise_wronskian D a 2 1 + (a 3) ^ 7 * pairwise_wronskian D a 3 2 = 0 := by
    linear_combination r2
  have height_zero_one_bound := valuation_linear_combination_bound_max_valuation_case_analysis w hN (cubic_diophantine_bound_for_helper_fn 3) (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 0) single_dot_prod (by rwa [vbraketo_symmetry]) h12
  have h23 := valuation_linear_combination_bound_max_valuation_case_analysis w hN (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 3) det_map_eq h_height_bound_7 (by rwa [vbraketo_symmetry])
  rw [vbraketo_symmetry] at h23
  refine all_brackets_strictly_less_contradiction D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def sig (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def conditional_vector_selector (ζ : F) (i : Fin 3) : Fin 4 → F := if i = 2 then ![1, ζ, 1, ζ] else fun _ => 1

theorem sig_surjective (q : Fin 3 × Bool) : Function.Surjective (sig q) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

theorem adjoin_subalgebra (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (x : Fin 4) :
    permuted_b a ζ q x = conditional_vector_selector ζ q.1 x * a (sig q x) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases x <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, sig, conditional_vector_selector]

theorem valuation_of_8th_root_of_neg_one_is_one_max_valuation_case_analysis (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by norm_num)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by norm_num)))

theorem derivation_of_8th_root_of_neg_one_is_zero [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hζ
  · exact h

theorem derivation_of_is_zero [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3)
    (x : Fin 4) :
    D (conditional_vector_selector ζ i x) = 0 := by
  have := derivation_of_8th_root_of_neg_one_is_zero D hz
  unfold conditional_vector_selector; split_ifs <;> fin_cases x <;> simp [this]

theorem valuation_of_is_one (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3) (x : Fin 4) :
    w (conditional_vector_selector ζ i x) = 1 := by
  have := valuation_of_8th_root_of_neg_one_is_one_max_valuation_case_analysis w hz
  unfold conditional_vector_selector; split_ifs <;> fin_cases x <;> simp [this]

theorem derivation_condition_preserved_under [CharZero F] (D : Derivation K F F) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1)
    (hs : sub_equiv_inductive D a) (q : Fin 3 × Bool) : sub_equiv_inductive D (permuted_b a ζ q) := by
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hD := derivation_of_8th_root_of_neg_one_is_zero D hz
  obtain ⟨heq, kernel_nonzero_3, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, alg_hom_result⟩ := hs
  refine ⟨?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, mul_pow, hz] <;>
      first | linear_combination heq | linear_combination -heq
  · rw [adjoin_subalgebra]; exact mul_ne_zero (by unfold conditional_vector_selector; split_ifs <;> fin_cases x <;> simp [hζ]) (kernel_nonzero_3 _)
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, mul_pow, hz] at h <;>
      first
      | exact one_le_I1 (by linear_combination h) | exact one_le_I1 (by linear_combination -h)
      | exact one_le_I1 (by linear_combination h + heq) | exact one_le_I1 (by linear_combination h - heq)
      | exact one_le_I1 (by linear_combination -h + heq) | exact one_le_I1 (by linear_combination -h - heq)
      | exact three_le_two_pow_I1 (by linear_combination h) | exact three_le_two_pow_I1 (by linear_combination -h)
      | exact three_le_two_pow_I1 (by linear_combination h + heq) | exact three_le_two_pow_I1 (by linear_combination h - heq)
      | exact three_le_two_pow_I1 (by linear_combination -h + heq) | exact three_le_two_pow_I1 (by linear_combination -h - heq)
      | exact one_le_Co_choice_cardinality_bounds_2 (by linear_combination h) | exact one_le_Co_choice_cardinality_bounds_2 (by linear_combination -h)
      | exact one_le_Co_choice_cardinality_bounds_2 (by linear_combination h + heq)
  · have hinj : Function.Injective (sig q) := Finite.injective_iff_surjective.2 (sig_surjective q)
    have : pairwise_wronskian D (permuted_b a ζ q) x y = conditional_vector_selector ζ q.1 x * conditional_vector_selector ζ q.1 y * pairwise_wronskian D a (sig q x) (sig q y) := by
      simp only [pairwise_wronskian, adjoin_subalgebra, Derivation.leibniz, derivation_of_is_zero D hz, smul_eq_mul]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (alg_hom_result _ _ fun h => hxy (hinj h)) <;>
      (unfold conditional_vector_selector; split_ifs <;> fin_cases x <;> fin_cases y <;> simp [hζ])

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

theorem valuation_dichotomy_for (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a) (q : Fin 3 × Bool) (h : def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q)) :
    (w (a (sig q 0)) < norm_sup w a ∧ w (a (sig q 1)) < norm_sup w a ∧ w (a (sig q 2)) = norm_sup w a ∧
      w (a (sig q 3)) = norm_sup w a) ∨
    (w (a 0) = norm_sup w a ∧ w (a 1) = norm_sup w a ∧ w (a 2) = norm_sup w a ∧ w (a 3) = norm_sup w a ∧
      w (pairwise_wronskian D a (sig q 0) (sig q 1)) < derivation_pairwise_sup_valuation D w a ∧
      w (pairwise_wronskian D a (sig q 1) (sig q 0)) < derivation_pairwise_sup_valuation D w a ∧ w (pairwise_wronskian D a (sig q 2) (sig q 3)) < derivation_pairwise_sup_valuation D w a ∧
      w (pairwise_wronskian D a (sig q 3) (sig q 2)) < derivation_pairwise_sup_valuation D w a) := by
  have hb := derivation_condition_preserved_under D a hz hs q
  rcases valuation_case_analysis D w δ a (permuted_b a ζ q) (sig q) (sig_surjective q) (conditional_vector_selector ζ q.1) (derivation_of_is_zero D hz q.1)
    (valuation_of_is_one w hz q.1) (adjoin_subalgebra a ζ q) hb.ne hb.eq h with h | ⟨cubic_diophantine_bound_for_helper_fn, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨cubic_diophantine_bound_for_helper_fn 0, cubic_diophantine_bound_for_helper_fn 1, cubic_diophantine_bound_for_helper_fn 2, cubic_diophantine_bound_for_helper_fn 3, h⟩

set_option maxHeartbeats 800000 in
theorem unique_2 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : sub_equiv_inductive D a) (q q' : Fin 3 × Bool) (h : def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q))
    (h' : def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q')) : q'.1 = q.1 := by
  have choice_I2_lower_bound := valuation_dichotomy_for D w δ a hz hs q h
  have choice_alpha_exponential_bound := valuation_dichotomy_for D w δ a hz hs q' h'
  by_contra kernel_nonzero_3
  have heq := hs.eq
  have h_measure_bound := hs.ne
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp at kernel_nonzero_3 <;> cases s <;> cases s' <;>
    simp [sig] at choice_I2_lower_bound choice_alpha_exponential_bound <;>
    rcases choice_I2_lower_bound with ⟨x1, C0prime_lower_bound, n0_cubed_le_n, delta_le_v0_times_2T⟩ | ⟨x1, C0prime_lower_bound, n0_cubed_le_n, delta_le_v0_times_2T, choice_dimension_positive, n_le_T_choice_cardinality_bounds_2, C_h_le_C0_v0_2T, C_squared_le_C0⟩ <;>
    rcases choice_alpha_exponential_bound with ⟨parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term⟩ | ⟨parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2, h_pred, h_growth_bound_2, y_le_y_pow8⟩ <;>
    first
    | order
    | exact equal_valuation_bracket_contradiction_1 D w a heq h_measure_bound (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact equal_valuation_bracket_contradiction_2 D w a heq h_measure_bound (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact equal_valuation_bracket_contradiction_3 D w a heq h_measure_bound (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F]

section approx
variable (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
include hap

theorem derivation_product_rule_error_bound (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y) := by
  have h := hap.mul x y
  simpa only [Nat.cast_ofNat] using h

theorem derivation_of_one_bound : w (δ 1) ≤ w 2 := by
  have h := derivation_product_rule_error_bound w δ hap 1 1
  rw [one_mul, one_mul, map_one, mul_one, mul_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem logarithmic_derivative_product_error_bound (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y = (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hp : (0 : Γ) < w x * w y := by
    rw [← map_mul]; exact (Valuation.pos_iff w).2 (mul_ne_zero hx hy)
  rw [e, Valuation.map_div, map_mul, div_le_iff₀ hp]
  exact derivation_product_rule_error_bound w δ hap x y

theorem logarithmic_derivative_power_error_bound (x : F) (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : δ (x ^ (n + 1 + 1)) / x ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ (n + 1) * x) / (x ^ (n + 1) * x) - δ (x ^ (n + 1)) / x ^ (n + 1) - δ x / x) +
        (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) := by
      rw [pow_succ]; push_cast; ring
    push_cast at e ⊢
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (logarithmic_derivative_product_error_bound w δ hap _ _ (pow_ne_zero _ hx) hx) ih)

theorem logarithmic_derivative_inverse_error_bound (h : F) (hh : h ≠ 0) : w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ w 2 := by
  have l := logarithmic_derivative_product_error_bound w δ hap h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, div_one] at l
  have e : δ h⁻¹ / h⁻¹ + δ h / h = δ 1 - (δ 1 - δ h / h - δ h⁻¹ / h⁻¹) := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (derivation_of_one_bound w δ hap) l)

theorem logarithmic_derivative_quotient_eighth_power_bound (hw : w 2 < 1) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have e1 := logarithmic_derivative_product_error_bound w δ hap g (h⁻¹ ^ 8) hg (pow_ne_zero _ hk)
  have e2 := logarithmic_derivative_power_error_bound w δ hap h⁻¹ hk 7
  have ratio_bilinear_derivation_difference := logarithmic_derivative_inverse_error_bound w δ hap h hh
  have valuation_8_eq_4_mul_2 : w (8 : F) ≤ 1 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hq : g / h ^ 8 = g * h⁻¹ ^ 8 := by rw [inv_pow, div_eq_mul_inv]
  have e : δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ (7 + 1)) / h⁻¹ ^ (7 + 1) - ((7 : ℕ) + 1 : F) * (δ h⁻¹ / h⁻¹)) +
      8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by
    rw [hq]; norm_num; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le e1 e2)) ?_)
  rw [map_mul]
  calc w 8 * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 := mul_le_mul' valuation_8_eq_4_mul_2 ratio_bilinear_derivation_difference
    _ = w 2 := one_mul _

end approx

theorem symbol_identity_for_eighth_power_quotient (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h + symbol D δ (g / h ^ 8) h⁻¹ =
      -((δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h)) -
      (δ h⁻¹ / h⁻¹ + δ h / h) * (D g / g - 8 * (D h / h)) := by
  unfold symbol
  rw [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ (g / h ^ 8) = A
  generalize δ h⁻¹ = B
  generalize δ g = C
  generalize δ h = E
  field_simp
  ring

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem invariant_under_max_valuation_case_analysis (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    diff_eighth_powers (swap_last_two b) = diff_eighth_powers b := by
  simp only [diff_eighth_powers, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -heq

theorem difference_under (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (kernel_nonzero_3 : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : diff_eighth_powers b ≠ 0) (h2 : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ b - def_valuation_family_main_theorem_3 D δ (swap_last_two b) =
      -(diff_eighth_powers b / b 3 ^ 8 * lam D b ^ 2 *
        ((δ ((diff_eighth_powers b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((diff_eighth_powers b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
          δ (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) / 2) /
        (b 1 / b 3) ^ 4) -
      4 * (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) * lam D b *
        (b 0 / b 3) ^ 7 * (pairwise_wronskian D b 1 0 / (b 1 * b 3)) / (b 1 / b 3) ^ 4 := by
  have h0 := kernel_nonzero_3 0; have h1 := kernel_nonzero_3 1; have h3 := kernel_nonzero_3 3
  have hg : diff_eighth_powers b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have s := symbol_identity_for_eighth_power_quotient D δ (diff_eighth_powers b / b 3 ^ 8) (b 1 / b 3) hg hh
  have idempotent_commutes_with_a : def_valuation_family_main_theorem_3 D δ (swap_last_two b) = diff_eighth_powers b * -lam D b *
      symbol D δ ((diff_eighth_powers b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    have e2 : diff_eighth_powers b / b 1 ^ 8 = (diff_eighth_powers b / b 3 ^ 8) / (b 1 / b 3) ^ 8 := by
      rw [div_pow]; field_simp
    have ratio_bilinear_derivation_difference : b 3 / b 1 = (b 1 / b 3)⁻¹ := by rw [inv_div]
    have bounded_rational_projection_from_linear_map : lam D (swap_last_two b) = -lam D b := by
      simp only [lam, pairwise_wronskian, swap_last_two]; simp; field_simp; ring
    rw [← e2, ← ratio_bilinear_derivation_difference, ← bounded_rational_projection_from_linear_map, ← invariant_under_max_valuation_case_analysis b heq]
    rfl
  have mul_height_exp_bound_algebraic_dependence_transfer_3 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, pairwise_wronskian]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have entropy_bound_m : D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8) - 8 * (D (b 1 / b 3) / (b 1 / b 3)) =
      8 * b 0 ^ 7 * pairwise_wronskian D b 1 0 / (diff_eighth_powers b * b 1) := by
    have hb : diff_eighth_powers b = b 0 ^ 8 - b 1 ^ 8 := rfl
    rw [Derivation.leibniz_div, Derivation.leibniz_div, hb, map_sub, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz_pow]
    rw [hb] at hbe
    simp only [smul_eq_mul, nsmul_eq_mul, pairwise_wronskian]
    have h_b_e_scaling : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := hbe
    field_simp
    ring
  rw [idempotent_commutes_with_a]
  unfold def_valuation_family_main_theorem_3
  rw [entropy_bound_m, mul_height_exp_bound_algebraic_dependence_transfer_3] at s
  generalize δ ((diff_eighth_powers b / b 3 ^ 8) / (b 1 / b 3) ^ 8) = A at s ⊢
  generalize δ (b 1 / b 3)⁻¹ = B at s ⊢
  generalize δ (diff_eighth_powers b / b 3 ^ 8) = C at s ⊢
  generalize δ (b 1 / b 3) = E at s ⊢
  generalize symbol D δ (diff_eighth_powers b / b 3 ^ 8) (b 1 / b 3) = X at s ⊢
  generalize symbol D δ ((diff_eighth_powers b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ = Y at s ⊢
  linear_combination (norm := skip) (diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * s
  field_simp
  ring

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_bound_general (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : diff_eighth_powers b ≠ 0)
    (h2 : (2 : F) ≠ 0) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (cubic_diophantine_bound_for_helper_fn : ∀ i, w (b i) = norm_sup w b) :
    w (def_valuation_family_main_theorem_3 D δ b - def_valuation_family_main_theorem_3 D δ (swap_last_two b)) ≤ max (term_ajacic w b * pair_sup D w b ^ 2) (cross_pair_norm D w b * pair_sup D w b) := by
  have hN := max_valuation_pos_nonvanishing w b kernel_nonzero_3
  have valuation_bound_submodule_2 : norm_sup w b ≠ 0 := ne_of_gt hN
  have hg : diff_eighth_powers b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (kernel_nonzero_3 3))
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have log_deriv_quotient_bound := logarithmic_derivative_quotient_eighth_power_bound w δ hap hw (diff_eighth_powers b / b 3 ^ 8) (b 1 / b 3) hg hh
  have h_log_deriv_bound := logarithmic_derivative_inverse_error_bound w δ hap (b 1 / b 3) hh
  rw [difference_under D δ b kernel_nonzero_3 heq hbe h2]
  generalize (δ ((diff_eighth_powers b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((diff_eighth_powers b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
    δ (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) = e1 at log_deriv_quotient_bound ⊢
  generalize (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) = e2 at h_log_deriv_bound ⊢
  have valuation_bound_sum_T7 : w (diff_eighth_powers b / b 3 ^ 8) = term_ajacic w b := by rw [Valuation.map_div, map_pow, cubic_diophantine_bound_for_helper_fn 3]; rfl
  have one_point_to_flag : w (b 1 / b 3) = 1 := by rw [Valuation.map_div, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, div_self valuation_bound_submodule_2]
  have wr : w (b 0 / b 3) = 1 := by rw [Valuation.map_div, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, div_self valuation_bound_submodule_2]
  have hN2 : (0 : Γ) < norm_sup w b ^ 2 := pow_pos hN 2
  have wl : w (lam D b) ≤ pair_sup D w b := by
    rw [lam, Valuation.map_div, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, ← sq, pair_sup, div_le_div_iff_of_pos_right hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (3, 1))
  have wp : w (pairwise_wronskian D b 1 0 / (b 1 * b 3)) ≤ cross_pair_norm D w b := by
    rw [Valuation.map_div, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, ← sq, cross_pair_norm, div_le_div_iff_of_pos_right hN2,
      vbraketo_symmetry]
    exact le_max_left _ _
  have h_pos_5 : (0 : Γ) < w 2 := (Valuation.pos_iff w).2 h2
  have torsion_setup_w_four_eq_zero : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
  · rw [Valuation.map_neg, Valuation.map_div, map_pow, one_point_to_flag, one_pow, div_one, map_mul, map_mul,
      map_pow, valuation_bound_sum_T7, Valuation.map_div]
    calc term_ajacic w b * w (lam D b) ^ 2 * (w e1 / w 2) ≤ term_ajacic w b * pair_sup D w b ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le wl 2))
            ((div_le_one₀ h_pos_5).2 log_deriv_quotient_bound)
      _ = term_ajacic w b * pair_sup D w b ^ 2 := mul_one _
  · rw [Valuation.map_div, map_pow, one_point_to_flag, one_pow, div_one, map_mul, map_mul, map_mul, map_mul,
      map_pow, wr, one_pow, mul_one]
    have h42 : w 4 * w e2 ≤ 1 := mul_le_one' torsion_setup_w_four_eq_zero (le_trans h_log_deriv_bound (le_of_lt hw))
    calc w 4 * w e2 * w (lam D b) * w (pairwise_wronskian D b 1 0 / (b 1 * b 3)) ≤ 1 * pair_sup D w b * cross_pair_norm D w b :=
          mul_le_mul' (mul_le_mul' h42 wl) wp
      _ = cross_pair_norm D w b * pair_sup D w b := by rw [one_mul, mul_comm]

end max_valuation_case_analysis

namespace max_valuation_case_analysis
variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Field F] in
theorem swap_involution_valuation_group_fundamental (b : Fin 4 → F) : swap_last_two (swap_last_two b) = b := by
  funext x; fin_cases x <;> rfl

theorem valuation_ratio_le_one_max_valuation_case_analysis (w : Valuation F Γ) (b : Fin 4 → F) (kernel_nonzero_3 : ∀ i, b i ≠ 0) : term_qmmesj w b ≤ 1 := by
  rw [term_qmmesj, div_le_one₀ (max_valuation_pos_nonvanishing w b kernel_nonzero_3)]
  exact max_le (max_valuation_upper_bound w b 0) (max_valuation_upper_bound w b 1)

theorem max_valuation_equality (w : Valuation F Γ) (M : Γ) (x y : F) (hd : w (x - y) ^ 2 ≤ M) :
    max M (w x ^ 2) = max M (w y ^ 2) := by
  have key : ∀ u v : F, w (u - v) ^ 2 ≤ M → w u ^ 2 ≤ max M (w v ^ 2) := by
    intro u v h
    have t := w.map_add v (u - v)
    rw [add_sub_cancel] at t
    rcases le_total (w v) (w (u - v)) with h' | h'
    · rw [max_eq_right h'] at t
      exact le_max_of_le_left (le_trans (pow_le_pow_left₀ zero_le t 2) h)
    · rw [max_eq_left h'] at t
      exact le_max_of_le_right (pow_le_pow_left₀ zero_le t 2)
  have hd' : w (y - x) ^ 2 ≤ M := by rwa [Valuation.map_sub_swap]
  exact le_antisymm (max_le (le_max_left _ _) (key x y hd))
    (max_le (le_max_left _ _) (key y x hd'))

theorem f_invariant_under_cyclic_shift (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pair_sup D w (swap_last_two b) = pair_sup D w b := by
  have t := transfer D w b (swap_last_two b) ![2, 3, 0, 1] (by decide) (fun _ => 1)
    (fun _ => Derivation.map_one_eq_zero D) (fun _ => map_one w)
    (fun x => by fin_cases x <;> simp [swap_last_two])
  show derivation_pairwise_sup_valuation D w (swap_last_two b) / norm_sup w (swap_last_two b) ^ 2 = derivation_pairwise_sup_valuation D w b / norm_sup w b ^ 2
  rw [t.2.2.2, norm_shift_invariant]

theorem o_invariant_under_cyclic_shift (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    cross_pair_norm D w (swap_last_two b) = cross_pair_norm D w b := by
  unfold cross_pair_norm; rw [norm_shift_invariant, max_comm]; rfl

theorem invariant_under_permutation (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : term_ajacic w (swap_last_two b) = term_ajacic w b := by
  unfold term_ajacic; rw [invariant_under_max_valuation_case_analysis b heq, norm_shift_invariant]

theorem invariant_under_permutation_max_valuation_case_analysis (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    sup_of_transformed_values D w δ (swap_last_two b) = sup_of_transformed_values D w δ b := by
  have hk : ∀ k, four_permutations k (swap_last_two b) = four_permutations (![2, 3, 0, 1] k) b := by
    intro k; funext x; fin_cases k <;> fin_cases x <;> rfl
  unfold sup_of_transformed_values
  simp only [hk]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k b)) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ![(2 : Fin 4), 3, 0, 1] j = k := by fin_cases k <;> decide
    exact Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations (![2, 3, 0, 1] k) b)) (Finset.mem_univ j)

theorem J_integral_formula [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (hs : sub_equiv_inductive D b) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hr : def_valuation_family_main_theorem_9 D w δ b)
    (hr' : def_valuation_family_main_theorem_9 D w δ (swap_last_two b)) :
    def_valuation_family_main_theorem_10 D w δ b = def_valuation_family_main_theorem_10 D w δ (swap_last_two b) ∧ conditional_bound_or_sup D w δ b = conditional_bound_or_sup D w δ (swap_last_two b) := by
  have kernel_nonzero_3 := hs.ne
  have heq := hs.eq
  have hbe : diff_eighth_powers b ≠ 0 := sub_ne_zero.2 hs.off.1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hN := max_valuation_pos_nonvanishing w b kernel_nonzero_3
  have hem : term_qmmesj w b = 1 := by
    by_contra hc
    have hlt : term_qmmesj w b < 1 := lt_of_le_of_ne (valuation_ratio_le_one_max_valuation_case_analysis w b kernel_nonzero_3) hc
    have norm_inv_two_real_le_one := hr'
    unfold def_valuation_family_main_theorem_9 at norm_inv_two_real_le_one
    have ha : ¬ term_qmmesj w (swap_last_two b) < 1 := by
      rcases derivation_valuation_case_analysis D w δ b kernel_nonzero_3 heq hr with ⟨-, h2', h_g3_fixed⟩ | ⟨cubic_diophantine_bound_for_helper_fn, -⟩
      · rw [term_qmmesj, norm_shift_invariant, div_lt_one₀ hN]
        simp [swap_last_two, h2', h_g3_fixed]
      · rw [term_qmmesj, div_lt_one₀ hN] at hlt
        exact absurd hlt (by rw [cubic_diophantine_bound_for_helper_fn 0, cubic_diophantine_bound_for_helper_fn 1, max_self]; exact lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), swap_involution_valuation_group_fundamental] at norm_inv_two_real_le_one
    exact hc norm_inv_two_real_le_one.1
  have hr1 := hr
  unfold def_valuation_family_main_theorem_9 at hr1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hem]; exact lt_irrefl 1))] at hr1
  obtain ⟨hr1_witness, hnb, -, -⟩ := hr1
  have cubic_diophantine_bound_for_helper_fn : ∀ i, w (b i) = norm_sup w b := by
    rcases derivation_valuation_case_analysis D w δ b kernel_nonzero_3 heq hr with ⟨hm, -⟩ | ⟨cubic_diophantine_bound_for_helper_fn, -⟩
    · rw [term_qmmesj, div_eq_one_iff_eq (ne_of_gt hN)] at hem
      exact absurd hm (by rw [hem]; exact lt_irrefl _)
    · exact cubic_diophantine_bound_for_helper_fn
  have close := valuation_bound_general D w δ b kernel_nonzero_3 heq hbe h2 hw hap cubic_diophantine_bound_for_helper_fn
  have h_val_pos_4 : (0 : Γ) < w 4 := (Valuation.pos_iff w).2 (by norm_num)
  have torsion_setup_w_four_eq_zero : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hpos : term_ajacic w b ^ 2 * pair_sup D w b ^ 4 ≤ term_hjnnub D w b := by
    rw [term_hjnnub, hem, one_pow, one_pow, one_mul, mul_one]
    rw [le_div_iff₀ (lt_of_lt_of_le h_val_pos_4 (le_max_right _ _)), mul_comm (pair_sup D w b ^ 4)]
    exact mul_le_of_le_one_right zero_le (max_le (le_of_lt hnb) torsion_setup_w_four_eq_zero)
  have hd : w (def_valuation_family_main_theorem_3 D δ b - def_valuation_family_main_theorem_3 D δ (swap_last_two b)) ^ 2 ≤
      max ((cross_pair_norm D w b * pair_sup D w b) ^ 2) (term_hjnnub D w b) := by
    refine le_trans (pow_le_pow_left₀ zero_le close 2) ?_
    rcases le_total (term_ajacic w b * pair_sup D w b ^ 2) (cross_pair_norm D w b * pair_sup D w b) with h | h
    · rw [max_eq_right h]; exact le_max_left _ _
    · rw [max_eq_left h]; refine le_max_of_le_right (le_trans (le_of_eq ?_) hpos)
      rw [mul_pow, ← pow_mul]
  have hz2 : def_valuation_family_main_theorem_10 D w δ b = def_valuation_family_main_theorem_10 D w δ (swap_last_two b) := by
    unfold def_valuation_family_main_theorem_10
    rw [o_invariant_under_cyclic_shift, f_invariant_under_cyclic_shift, invariant_under_permutation w b heq, hr1_witness, hem, one_pow]
    have hp : term_hjnnub D w (swap_last_two b) = term_hjnnub D w b := by
      unfold term_hjnnub; rw [invariant_under_permutation w b heq, f_invariant_under_cyclic_shift, hem, hr1_witness]
    rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnb), ite_eq_left_of_eq_true _ _ (eq_true hnb)]
    exact max_valuation_equality w _ _ _ hd
  refine ⟨hz2, ?_⟩
  unfold conditional_bound_or_sup
  rw [← hz2, hem, hr1_witness, f_invariant_under_cyclic_shift, o_invariant_under_cyclic_shift, invariant_under_permutation_max_valuation_case_analysis]

end max_valuation_case_analysis

theorem max_valuation_case_analysis : opaque_prop_implies_choice := by
  intro _ K F _ _ _ _ _ D w δ a ζ hw hap hz hs q
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  refine ⟨max_valuation_case_analysis.derivation_condition_preserved_under D a hz hs q, fun hq => ?_⟩
  have hex : ∃ q, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q) := ⟨q, hq⟩
  have key : ∀ q0, def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q0) → q0.1 = q.1 →
      def_valuation_family_main_theorem_10 D w δ (permuted_b a ζ q0) = def_valuation_family_main_theorem_10 D w δ (permuted_b a ζ q) ∧
      conditional_bound_or_sup D w δ (permuted_b a ζ q0) = conditional_bound_or_sup D w δ (permuted_b a ζ q) := by
    intro q0 h0 h1
    obtain ⟨i, s⟩ := q
    obtain ⟨i0, s0⟩ := q0
    simp only at h1
    subst h1
    have hb : sub_equiv_inductive D (flat_case_split ζ i0 a) := by
      simpa [permuted_b, conditional_swap] using max_valuation_case_analysis.derivation_condition_preserved_under D a hz hs (i0, false)
    cases s0 <;> cases s
    · exact ⟨rfl, rfl⟩
    · simp only [permuted_b, conditional_swap] at h0 hq ⊢
      exact max_valuation_case_analysis.J_integral_formula D w δ _ hb hw hap h0 hq
    · simp only [permuted_b, conditional_swap] at h0 hq ⊢
      obtain ⟨e1, e2⟩ := max_valuation_case_analysis.J_integral_formula D w δ _ hb hw hap hq h0
      exact ⟨e1.symm, e2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hu := max_valuation_case_analysis.unique_2 D w δ a hz hs q hex.choose hq hex.choose_spec
  refine ⟨?_, ?_, fun q' hq' => max_valuation_case_analysis.unique_2 D w δ a hz hs q q' hq hq'⟩
  · unfold case_split_max_value; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).1
  · unfold case_split_companion_value; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).2

end bounded_height_framework.valuation_family_main_theorem
