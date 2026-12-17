import Proofs.flat_derivation_extension
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_bounds_and_index_set

open bounded_height_framework.reduced_basis_valuation bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

theorem mem_index_set_iff {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ restrict_2 a b ↔ (p.1 < b + 1 ∧ p.2 < a) ∧ a * p.1 + b * p.2 ≤ a * b := by
  simp [restrict_2, Finset.mem_filter, Finset.mem_product]

theorem boundary_point_in_index_set {a b : ℕ} (ha : 0 < a) : (b, 0) ∈ restrict_2 a b := by
  rw [mem_index_set_iff]
  exact ⟨⟨Nat.lt_succ_self b, ha⟩, by simp⟩

theorem strict_inequality_at_non_boundary {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {p : ℕ × ℕ} (hp : p ∈ restrict_2 a b) (kernel_nonzero : p ≠ (b, 0)) {v w : ℤ} (frame_derivative_formula : v < 0) :
    min ((a : ℤ) * w) ((b : ℤ) * v) < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  obtain ⟨⟨-, hj⟩, hw⟩ := mem_index_set_iff.mp hp
  obtain ⟨i, j⟩ := p
  simp only at hj hw ⊢
  have hlt : a * i + b * j < a * b := by
    rcases lt_or_eq_of_le hw with h | h
    · exact h
    exfalso
    have hdvd : a ∣ b * j := ⟨b - i, by rw [Nat.mul_sub, ← h]; omega⟩
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt (hab.dvd_of_dvd_mul_left hdvd) hj
    subst hj0
    have : i = b := by
      simp only [mul_zero, add_zero] at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    exact kernel_nonzero (by rw [this])
  have hlt' : (a : ℤ) * i + b * j < a * b := by exact_mod_cast hlt
  set M := min ((a : ℤ) * w) ((b : ℤ) * v) with hM
  have h1 : M ≤ a * w := min_le_left _ _
  have h2 : M ≤ b * v := min_le_right _ _
  have hbv : (b : ℤ) * v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) frame_derivative_formula
  have omega1_relation : M < 0 := lt_of_le_of_lt h2 hbv
  have e1 : ((a : ℤ) * i) * M ≤ ((a : ℤ) * i) * (b * v) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : ((b : ℤ) * j) * M ≤ ((b : ℤ) * j) * (a * w) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have eval_one_neg_three_sum_twelve : ((a : ℤ) * b) * M < ((a : ℤ) * i + b * j) * M := mul_lt_mul_of_neg_right hlt' omega1_relation
  have h_mul_eq_one : (0 : ℤ) < a * b := by positivity
  by_contra hcon
  have phi_vanishes_on_const := not_lt.mp hcon
  nlinarith

theorem inequality_nonneg_v_neg_w {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ restrict_2 a b) {v w : ℤ}
    (frame_derivative_formula : 0 ≤ v) (hw : w < 0) : (a : ℤ) * w < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  have hj : (p.2 : ℤ) < a := by exact_mod_cast (mem_index_set_iff.mp hp).1.2
  have hi : (0 : ℤ) ≤ (p.1 : ℤ) * v := mul_nonneg (by positivity) frame_derivative_formula
  nlinarith

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem valuation_of_power_valuation_bounds_and_index_set (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {y : F} {j : ℕ} (h : y ≠ 0 ∨ j = 0) :
    P.to_fin_conversion (y ^ j) = j * P.to_fin_conversion y := by
  rcases h with h | h
  · exact P.valuation_nat_pow_scales hM h j
  · subst h
    simp [P.height_one_valuation_one hM]

theorem valuation_lower_bound_monomial (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {x y : F} (hx : x ≠ 0)
    (c : k) (i j : ℕ) {n : ℤ} (hn : (y ≠ 0 ∨ j = 0) → n ≤ i * P.to_fin_conversion x + j * P.to_fin_conversion y) :
    P.upper_tail_sup n (algebraMap k F c * x ^ i * y ^ j) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  by_cases hy : y = 0 ∧ j ≠ 0
  · exact Or.inl (by simp [hy.1, zero_pow hy.2])
  have h' : y ≠ 0 ∨ j = 0 := by tauto
  have h_rxj_in_o : y ^ j ≠ 0 := by
    rcases h' with h' | h'
    · exact pow_ne_zero j h'
    · simp [h']
  refine Or.inr ?_
  rw [mul_assoc, P.valuation_algebra_map_smul hM hC hc, hM k F P _ _ (pow_ne_zero i hx) h_rxj_in_o,
    P.valuation_nat_pow_scales hM hx, valuation_of_power_valuation_bounds_and_index_set hM P h']
  exact hn h'

theorem sum_nonzero_if_valuation_high (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {u s : F} (hu : u ≠ 0)
    (hs : P.upper_tail_sup (P.to_fin_conversion u + 1) s) : u + s ≠ 0 := by
  intro h
  have hus : u = -s := eq_neg_of_add_eq_zero_left h
  have := P.val_neg_valuation_algebraic_properties_3 hM hs
  rw [← hus] at this
  have := (P.iff_le_valuation hu).mp this
  omega

variable {a b : ℕ} {c : ℕ × ℕ → k}

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem aeval_expansion_formula_valuation_bounds_and_index_set (x y : F) :
    MvPolynomial.aeval ![x, y] (half_module a b c) =
      y ^ a + ∑ p ∈ restrict_2 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 := by
  simp [half_module, map_sum]

theorem valuation_balance_coprime (h : conjecture_bundle_reduced_basis_valuation) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ restrict_2 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : valuation_subring_data_reduced_basis_valuation k F) (hP : P.to_fin_conversion x < 0) : (a : ℤ) * P.to_fin_conversion y = b * P.to_fin_conversion x := by
  have hM := h.valuation_log_index_multiplicative_height_valuation_decompositio
  have hC := h.trivial_on_base
  have hA := h.multiplicative_to_additive_valuation
  by_contra kernel_nonzero
  rw [← Finset.add_sum_erase _ _ (boundary_point_in_index_set ha), pow_zero, mul_one] at heq
  dsimp only at heq
  set T := ∑ p ∈ (restrict_2 a b).erase (b, 0), algebraMap k F (c p) * x ^ p.1 * y ^ p.2 with hT
  have upper_tail_sup_3 : P.upper_tail_sup (min ((a : ℤ) * P.to_fin_conversion y) ((b : ℤ) * P.to_fin_conversion x) + 1) T := by
    refine P.valuation_sum_of_each_ge hA _ _ _ fun p hp => valuation_lower_bound_monomial hM hC P hx _ _ _ fun _ => ?_
    exact strict_inequality_at_non_boundary ha hb hab (Finset.mem_of_mem_erase hp)
      (Finset.ne_of_mem_erase hp) hP
  have hcx : algebraMap k F (c (b, 0)) * x ^ b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hc) (pow_ne_zero _ hx)
  have h_map_nat_cast : P.to_fin_conversion (algebraMap k F (c (b, 0)) * x ^ b) = b * P.to_fin_conversion x := by
    rw [P.valuation_algebra_map_smul hM hC hc, P.valuation_nat_pow_scales hM hx]
  rcases lt_or_gt_of_ne kernel_nonzero with hlt | hlt
  ·
    have hy : y ≠ 0 := by
      rintro rfl
      have := P.valuation_alt_zero_maps_to_zero
      rw [this] at hlt
      have : (b : ℤ) * P.to_fin_conversion x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hP
      omega
    have hya : P.to_fin_conversion (y ^ a) = a * P.to_fin_conversion y := P.valuation_nat_pow_scales hM hy a
    refine sum_nonzero_if_valuation_high hM P (u := y ^ a) (s := algebraMap k F (c (b, 0)) * x ^ b + T)
      (pow_ne_zero a hy) ?_ (by linear_combination heq)
    rw [hya]
    refine hA k F P _ _ _ (Or.inr (by rw [h_map_nat_cast]; omega)) ?_
    rwa [min_eq_left hlt.le] at upper_tail_sup_3
  ·
    refine sum_nonzero_if_valuation_high hM P (s := y ^ a + T) hcx ?_ (by linear_combination heq)
    rw [h_map_nat_cast]
    refine hA k F P _ _ _ ?_ ?_
    · by_cases hy : y = 0
      · exact Or.inl (by simp [hy, ha.ne'])
      · exact Or.inr (by rw [P.valuation_nat_pow_scales hM hy]; omega)
    · rwa [min_eq_right hlt.le] at upper_tail_sup_3

theorem valuation_nonneg_implies_y_vanishes (h : conjecture_bundle_reduced_basis_valuation) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ restrict_2 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : valuation_subring_data_reduced_basis_valuation k F) (hP : 0 ≤ P.to_fin_conversion x) : P.upper_tail_sup 0 y := by
  have hM := h.valuation_log_index_multiplicative_height_valuation_decompositio
  by_cases hy : y = 0
  · exact Or.inl hy
  refine Or.inr (not_lt.mp fun hw => sum_nonzero_if_valuation_high hM P (pow_ne_zero a hy) ?_ heq)
  rw [P.valuation_nat_pow_scales hM hy]
  refine P.valuation_sum_of_each_ge h.multiplicative_to_additive_valuation _ _ _ fun p hp => valuation_lower_bound_monomial hM h.trivial_on_base P hx _ _ _ fun _ => ?_
  have := inequality_nonneg_v_neg_w hp hP hw
  omega

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_bounds_and_index_set
