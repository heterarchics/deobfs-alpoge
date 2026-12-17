import Proofs.wronskian_symmetry_preservation

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem valuation_unit_sends_to_one {t : F} {w : Valuation F Γ} (hw : w ∈ height_bound_system K t) : w t = 1 := by
  have h := hw.2 Polynomial.X
  simpa using h

theorem bounded_valuation_cover_inequality {V : Type} (S : V → complex_structure_derivation_valuation_complex 2 K F D) {t g : F} {c : K}
    (hN : ∀ x, valuation_respects_norm K (S x).base_valuation) (hcov : ∀ w ∈ height_bound_system K t, ∃ x, (S x).base_valuation.IsEquiv w)
    (h : ∀ x, (∃ w ∈ height_bound_system K t, (S x).base_valuation.IsEquiv w) → (S x).base_valuation g ≤ (S x).base_valuation (ι c)) :
    Le K t g ‖c‖ := by
  intro w hw c' hc'
  obtain ⟨x, hx⟩ := hcov w hw
  have h1 := h x ⟨w, hw, hx⟩
  have h2 : (S x).base_valuation (ι c) ≤ (S x).base_valuation (ι c') := ((hN x) c c').2 hc'
  exact (hx g (ι c')).1 (h1.trans h2)

theorem bounded_valuation_cover_strict_bound {V : Type} [Finite V] (S : V → complex_structure_derivation_valuation_complex 2 K F D) {t g : F}
    (hN : ∀ x, valuation_respects_norm K (S x).base_valuation) (hcov : ∀ w ∈ height_bound_system K t, ∃ x, (S x).base_valuation.IsEquiv w)
    (h : ∀ x, (∃ w ∈ height_bound_system K t, (S x).base_valuation.IsEquiv w) → (S x).base_valuation g < 1) :
    Lt_relation K t g 1 := by
  choose c hc using fun x => (S x).scale g
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, zero_lt_one, fun w hw => ?_⟩
    obtain ⟨x, _⟩ := hcov w hw
    exact (IsEmpty.false x).elim
  · let f : V → ℝ := fun x => if (∃ w ∈ height_bound_system K t, (S x).base_valuation.IsEquiv w) then ‖c x‖ else 0
    obtain ⟨x0, hx0⟩ := Finite.exists_max f
    refine ⟨f x0, ?_, fun w hw c' hc' => ?_⟩
    · simp only [f]
      split_ifs with hG
      · have h1 := h x0 hG
        rw [hc x0] at h1
        have h5 : ¬ ‖(1:K)‖ ≤ ‖c x0‖ := fun h2 => by
          have reduction_coordinate_height_dichotomy := ((hN x0) 1 (c x0)).2 h2
          rw [map_one, map_one] at reduction_coordinate_height_dichotomy
          exact absurd h1 (not_lt.2 reduction_coordinate_height_dichotomy)
        simpa using not_le.1 h5
      · exact zero_lt_one
    · obtain ⟨x, hx⟩ := hcov w hw
      have hG : ∃ w ∈ height_bound_system K t, (S x).base_valuation.IsEquiv w := ⟨w, hw, hx⟩
      have h3 : ‖c x‖ ≤ ‖c'‖ := by
        have h7 := hx0 x
        simp only [f, if_pos hG] at h7
        exact h7.trans hc'
      have h4 : (S x).base_valuation g ≤ (S x).base_valuation (ι c') := by rw [hc x]; exact ((hN x) _ _).2 h3
      exact (hx g (ι c')).1 h4

end

section
variable {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)

theorem each_entry_le_max_valuation (i : Fin 4) : v (a i) ≤ norm_sup v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)

theorem max_valuation_attained_valuation_derivation_core_3 : ∃ i, v (a i) = norm_sup v a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  exact ⟨i, hi.symm⟩

theorem max_valuation_invariant_under_perm : norm_sup v (swap_last_two a) = norm_sup v a := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := max_valuation_attained_valuation_derivation_core_3 v (swap_last_two a)
    rw [← hi]
    fin_cases i <;> simp [swap_last_two] <;> exact each_entry_le_max_valuation v a _
  · obtain ⟨i, hi⟩ := max_valuation_attained_valuation_derivation_core_3 v a
    rw [← hi]
    have e : ∀ j : Fin 4, ∃ k : Fin 4, swap_last_two a k = a j := fun j => by
      fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨k, hk⟩ := e i
    rw [← hk]
    exact each_entry_le_max_valuation v _ k

end

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem equal_valuations_from_eighth_power_diff {x y : F} {M : Γ} (hM : M ≠ 0) (hmax : max (v x) (v y) = M)
    (hs : v (x ^ 8 - y ^ 8) < M ^ 8) : v x = M ∧ v y = M := by
  have hx : v x ≤ M := hmax ▸ le_max_left _ _
  have hy : v y ≤ M := hmax ▸ le_max_right _ _
  by_contra hc
  rcases max_choice (v x) (v y) with h | h
  · have h_extra_25 : v x = M := h.symm.trans hmax
    have is_step_fn : v y < M := lt_of_le_of_ne hy (fun e => hc ⟨h_extra_25, e⟩)
    have z_sub_x_ne_zero : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow, h_extra_25]; exact pow_lt_pow_left₀ is_step_fn zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v z_sub_x_ne_zero, map_pow, h_extra_25] at hs
    exact lt_irrefl _ hs
  · have is_step_fn : v y = M := h.symm.trans hmax
    have h_extra_25 : v x < M := lt_of_le_of_ne hx (fun e => hc ⟨e, is_step_fn⟩)
    have z_sub_x_ne_zero : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, is_step_fn]; exact pow_lt_pow_left₀ h_extra_25 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v z_sub_x_ne_zero, map_pow, is_step_fn] at hs
    exact lt_irrefl _ hs

theorem valuation_sum_eighth_powers_bound {x y z : F} {M : Γ} (hx : v x < M) (hy : v y < M) (hz : v z < M) :
    v (x ^ 8 + y ^ 8 - z ^ 8) < M ^ 8 := by
  have p : ∀ {g : F}, v g < M → v (g ^ 8) < M ^ 8 := fun hg => by
    rw [map_pow]; exact pow_lt_pow_left₀ hg zero_le' (by norm_num)
  exact lt_of_le_of_lt ((v.map_sub _ _).trans (max_le_max (v.map_add _ _) le_rfl))
    (max_lt (max_lt (p hx) (p hy)) (p hz))

theorem valuation_eighth_power_implies_lt {x : F} {M : Γ} (h : v (x ^ 8) < M ^ 8) : v x < M := by
  by_contra hc
  have : M ^ 8 ≤ v x ^ 8 := pow_le_pow_left₀ zero_le' (not_lt.1 hc) 8
  rw [map_pow] at h
  exact absurd h (not_lt.2 this)

theorem equal_valuations_and_small_diff_from_derivation {K : Type} [Field K] [Algebra K F] (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F}
    (kernel_nonzero_3 : ∀ i, a i ≠ 0) (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h13 : v (a 1) = v (a 3)) (s : Bool)
    (hR : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D v δ (valuation_family_main_theorem.conditional_swap s a)) :
    (∀ i, v (a i) = norm_sup v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < norm_sup v a ^ 8 := by
  have hle := each_entry_le_max_valuation v a
  have hM : norm_sup v a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (kernel_nonzero_3 0))) (hle 0))
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := max_valuation_attained_valuation_derivation_core_3 v a
  have max_val_not_lt_norm : ¬ max (v (a 0)) (v (a 1)) < norm_sup v a := by
    intro h
    have h0 : v (a 0) < norm_sup v a := lt_of_le_of_lt (le_max_left _ _) h
    have h1 : v (a 1) < norm_sup v a := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : v (a 3) < norm_sup v a := h13 ▸ h1
    have h2 : v (a 2) < norm_sup v a := valuation_eighth_power_implies_lt v (by
      have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]; exact valuation_sum_eighth_powers_bound v h0 h3 h1)
    fin_cases i0 <;> simp at kernel_preservation_bounded_height_polynomials_and_eigenform_exi <;> simp_all
  have max_val_not_lt_norm_2 : ¬ max (v (a 2)) (v (a 3)) < norm_sup v a := by
    intro h
    have h2 : v (a 2) < norm_sup v a := lt_of_le_of_lt (le_max_left _ _) h
    have h3 : v (a 3) < norm_sup v a := lt_of_le_of_lt (le_max_right _ _) h
    have h1 : v (a 1) < norm_sup v a := h13 ▸ h3
    have h0 : v (a 0) < norm_sup v a := valuation_eighth_power_implies_lt v (by
      have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]; exact valuation_sum_eighth_powers_bound v h1 h2 h3)
    fin_cases i0 <;> simp at kernel_preservation_bounded_height_polynomials_and_eigenform_exi <;> simp_all
  have m_zero_one_eq_zero : max (v (a 0)) (v (a 1)) = norm_sup v a := le_antisymm (max_le (hle 0) (hle 1)) (not_lt.1 max_val_not_lt_norm)
  have max_kronecker_eq_norm : max (v (a 2)) (v (a 3)) = norm_sup v a := le_antisymm (max_le (hle 2) (hle 3)) (not_lt.1 max_val_not_lt_norm_2)
  have fin : v (a 0 ^ 8 - a 1 ^ 8) < norm_sup v a ^ 8 → (∀ i, v (a i) = norm_sup v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < norm_sup v a ^ 8 := by
    intro h3
    obtain ⟨p0, p1⟩ := equal_valuations_from_eighth_power_diff v hM m_zero_one_eq_zero h3
    obtain ⟨p2, two_pow_le_ack_three⟩ := equal_valuations_from_eighth_power_diff v hM max_kronecker_eq_norm (by rw [e2]; exact h3)
    exact ⟨fun i => by fin_cases i <;> assumption, h3⟩
  have hpos : 0 < norm_sup v a := zero_lt_iff.2 hM
  have h_pow_pos_6 : 0 < norm_sup v a ^ 8 := pow_pos hpos 8
  cases s
  · have hs : valuation_family_main_theorem.conditional_swap false a = a := by simp [valuation_family_main_theorem.conditional_swap]
    rw [hs] at hR
    unfold valuation_family_main_theorem.def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with hem
    · exact absurd ((div_lt_one₀ hpos).1 (by     simpa [valuation_family_main_theorem.term_qmmesj] using hem)) max_val_not_lt_norm
    · apply fin
      have := hR.2.1
      simp only [valuation_family_main_theorem.term_ajacic, valuation_family_main_theorem.diff_eighth_powers] at this
      exact (div_lt_one₀ h_pow_pos_6).1 this
  · have hs : valuation_family_main_theorem.conditional_swap true a = swap_last_two a := by simp [valuation_family_main_theorem.conditional_swap]
    rw [hs] at hR
    unfold valuation_family_main_theorem.def_valuation_family_main_theorem_9 at hR
    have hA := max_valuation_invariant_under_perm v a
    split_ifs at hR with hem
    · simp only [valuation_family_main_theorem.term_qmmesj, hA] at hem
      exact absurd ((div_lt_one₀ hpos).1 (by simpa      [swap_last_two] using hem)) max_val_not_lt_norm_2
    · apply fin
      have := hR.2.1
      simp only [valuation_family_main_theorem.term_ajacic, valuation_family_main_theorem.diff_eighth_powers, hA] at this
      rw [← e2]
      exact (div_lt_one₀ h_pow_pos_6).1 (by simpa [swap_last_two] using this)

end
end bounded_height_framework.valuation_derivation_core
