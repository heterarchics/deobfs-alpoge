module
public import Proofs.singular_matrix_counting
public import Proofs.matrix_adjugate_pairing
public import Proofs.modular_form_coefficients

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {h_world cone_correction : ℕ → ℝ} {q : ℚ}

private structure is_det_preserving_perm (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where
  det : ∀ X, (κ X).det = X.det
  pair : ∀ X Y, matrix_trace_product_adjugate (κ X) (κ Y) = matrix_trace_product_adjugate X Y
  smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X

private theorem is_det_preserving_perm.trans {σ κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : is_det_preserving_perm σ) (hκ : is_det_preserving_perm κ) : is_det_preserving_perm (σ.trans κ) :=
  ⟨fun X => by simp [hκ.det, hσ.det], fun X Y => by simp [hκ.pair, hσ.pair],
    fun k X => by simp [hκ.smul, hσ.smul]⟩

private theorem is_det_preserving_perm.symm {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : is_det_preserving_perm σ) : is_det_preserving_perm σ.symm :=
  ⟨fun X => by rw [← hσ.det, Equiv.apply_symm_apply],
    fun X Y => by rw [← hσ.pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun k X => σ.injective (by rw [hσ.smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩

private theorem is_det_preserving_perm.is_det_preserving_perm_injective {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : is_det_preserving_perm κ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : κ X = 0 ↔ X = 0 := by
  have h0 : κ 0 = 0 := by simpa using hκ.smul 0 0
  exact ⟨fun h => κ.injective (h.trans h0.symm), fun h => h ▸ h0⟩

private theorem is_det_preserving_perm.permutation_invariance_valuation_height_bounds_5 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : is_det_preserving_perm κ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    extended_weight_vector h_world cone_correction (κ ψ) (κ X) m = extended_weight_vector h_world cone_correction ψ X m := by
  simp only [extended_weight_vector, hκ.pair, ← hκ.smul, κ.injective.eq_iff]

private theorem is_det_preserving_perm.is_det_preserving_perm_char_sum {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : is_det_preserving_perm κ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (matrix_trace_product_adjugate (κ X) Y) * f Y =
      ∑ Y, ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * f (κ Y) := by
  rw [← Equiv.sum_comp κ]
  simp only [hκ.pair]

private theorem exists_conjugation_perm {a b : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hab : a.det * b.det = 1) :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), is_det_preserving_perm σ ∧ ∀ X, σ X = a * X * b := by
  have ha : IsUnit a.det := IsUnit.of_mul_eq_one _ hab
  have hb : IsUnit b.det := IsUnit.of_mul_eq_one_right _ hab
  refine ⟨⟨fun X => a * X * b, fun X => a⁻¹ * X * b⁻¹, fun X => ?_, fun X => ?_⟩,
    ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp only [mul_assoc, mul_nonsing_inv _ hb, mul_one, nonsing_inv_mul_cancel_left _ _ ha]
  · simp only [mul_assoc, nonsing_inv_mul _ hb, mul_one, mul_nonsing_inv_cancel_left _ _ ha]
  · change (a * X * b).det = X.det
    rw [det_mul, det_mul]
    linear_combination X.det * hab
  · change matrix_trace_product_adjugate (a * X * b) (a * Y * b) = matrix_trace_product_adjugate X Y
    rw [← one_mul (matrix_trace_product_adjugate X Y), ← hab]
    simp only [matrix_trace_product_adjugate, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp

private theorem exists_adjugate_perm :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), is_det_preserving_perm σ ∧ ∀ X, σ X = X.adjugate := by
  have hinv : Function.Involutive fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  refine ⟨hinv.toPerm _, ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp [det_adjugate]
  · change matrix_trace_product_adjugate X.adjugate Y.adjugate = matrix_trace_product_adjugate X Y
    simp only [matrix_trace_product_adjugate, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp [adjugate_smul]

open Classical in
private noncomputable def fiber_of_det_preserving_perm (h_iso_2 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset (Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
  Finset.univ.filter fun κ => is_det_preserving_perm κ ∧ κ ψ = h_iso_2

private theorem fiber_mem_iff_valuation_height_bounds_5 {h_iso_2 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} :
    κ ∈ fiber_of_det_preserving_perm h_iso_2 ψ ↔ is_det_preserving_perm κ ∧ κ ψ = h_iso_2 := by
  simp [fiber_of_det_preserving_perm]

private theorem fiber_sum_invariance {R : Type*} [AddCommMonoid R]
    {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} (hσ : is_det_preserving_perm σ)
    (h_iso_2 ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → R) :
    ∑ κ ∈ fiber_of_det_preserving_perm h_iso_2 (σ ψ), f (κ (σ X)) = ∑ κ ∈ fiber_of_det_preserving_perm h_iso_2 ψ, f (κ X) := by
  refine Finset.sum_nbij' (fun κ => σ.trans κ) (fun κ => σ.symm.trans κ) (fun κ hκ => ?_)
    (fun κ hκ => ?_) (fun κ _ => ?_) (fun κ _ => ?_) (fun κ _ => rfl)
  · rw [fiber_mem_iff_valuation_height_bounds_5] at hκ ⊢
    exact ⟨hσ.trans hκ.1, hκ.2⟩
  · rw [fiber_mem_iff_valuation_height_bounds_5] at hκ ⊢
    exact ⟨hσ.symm.trans hκ.1, by simpa using hκ.2⟩
  · ext1 X
    simp
  · ext1 X
    simp

private theorem fiber_card_constant_on_determinant {h_iso_2 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h₀ : h_iso_2.det ≠ 0)
    (h : ψ.det = h_iso_2.det) : (fiber_of_det_preserving_perm h_iso_2 ψ).card = (fiber_of_det_preserving_perm h_iso_2 h_iso_2).card := by
  have hu : IsUnit h_iso_2.det := isUnit_iff_ne_zero.2 h₀
  obtain ⟨σ, hσ, h_inverse_ext⟩ := exists_conjugation_perm (a := ψ * h_iso_2⁻¹) (b := 1) (by
    rw [det_one, mul_one, det_mul, h, ← det_mul, mul_nonsing_inv _ hu, det_one])
  have e : σ h_iso_2 = ψ := by rw [h_inverse_ext, mul_one, nonsing_inv_mul_cancel_right _ _ hu]
  have := fiber_sum_invariance hσ h_iso_2 h_iso_2 0 fun _ => (1 : ℕ)
  rw [e] at this
  simpa using this

private theorem nonempty_kernel_of_matrix (h_iso_2 : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    0 < (fiber_of_det_preserving_perm h_iso_2 h_iso_2).card :=
  Finset.card_pos.2 ⟨Equiv.refl _, fiber_mem_iff_valuation_height_bounds_5.2
    ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩

private theorem hassum_shift_index_valuation_height_bounds_5_2 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

private theorem coefficient_structure_def.modular_form_coefficient_vanishing {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A M : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : coefficient_structure_def F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : coefficient_structure_def F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, ideal_restriction_norm_bound, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (hassum_shift_index_valuation_height_bounds_5_2 (a := fun m => c m X) hq M ideal_restriction_norm_bound).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (hassum_shift_index_valuation_height_bounds_5_2 (a := fun m => c m X) hq A fun m => hM m X).1 h1

open Classical in
private theorem level_i_finsupp_eval (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ) :
    level_i_finsupp ψ i (m, X) = if ceil_div_three i = m ∧ filter_satisfies_on_option ψ i X then 1 else 0 := by
  simp only [level_i_finsupp, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : ceil_div_three i = m <;> simp [h]

private theorem finsupp_coefficient_explicit (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    base_finsupp_from_singular_matrices q ψ (m, X) = if m = 0 then
      (if X.det = 0 ∧ matrix_trace_product_adjugate X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) else 0 := by
  simp only [base_finsupp_from_singular_matrices, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq, Finsupp.smul_apply, smul_eq_mul]
  rcases eq_or_ne m 0 with rfl | h
  · simp [eq_comm (a := (0 : Matrix (Fin 2) (Fin 2) (ZMod p)))]
  · simp [h, h.symm]

open Classical in
private theorem recursive_decomposition (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w : ℕ → ℚ) (m : ℕ) :
    finsupp_with_weighted_sum q ψ n w (m, X) = base_finsupp_from_singular_matrices q ψ (m, X) +
      ∑ i ∈ Finset.range n, if ceil_div_three i = m ∧ filter_satisfies_on_option ψ i X then w i else 0 := by
  simp [finsupp_with_weighted_sum, level_i_finsupp_eval]

open Classical in
private theorem sum_formula_for_positive_m (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (hm : 0 < m)
    (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    extended_weight_vector h_world cone_correction ψ X m = ∑ i ∈ Finset.range (3 * M),
      if ceil_div_three i = m ∧ filter_satisfies_on_option ψ i X then interleaved_sequence_from_two_sequences h_world cone_correction i else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {3 * k, 3 * k + 1, 3 * k + 2})]
  · have e0 : ceil_div_three (3 * k) = k + 1 := by unfold ceil_div_three; omega
    have e1 : ceil_div_three (3 * k + 1) = k + 1 := by unfold ceil_div_three; omega
    have e2 : ceil_div_three (3 * k + 2) = k + 1 := by unfold ceil_div_three; omega
    have m0 : 3 * k % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have double_poly_map : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [filter_satisfies_on_option, interleaved_sequence_from_two_sequences, extended_weight_vector, e0, e1, e2, m0, m1, double_poly_map, hX]
    by_cases h0 : X = 0
    · subst h0
      have : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • ψ := ⟨0, by simp⟩
      simp [this, matrix_trace_product_adjugate]
    · simp [h0]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [ite_eq_right]
    unfold ceil_div_three
    omega

private theorem weight_sum_approximation_bound {ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)} {M m : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i < 3 * M, 9999 / 10000 * interleaved_sequence_from_two_sequences h_world cone_correction i ≤ (w i : ℝ) ∧
      (w i : ℝ) ≤ 10001 / 10000 * interleaved_sequence_from_two_sequences h_world cone_correction i)
    (hm : 0 < m) (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    9999 / 10000 * extended_weight_vector h_world cone_correction ψ X m ≤ (finsupp_with_weighted_sum q ψ (3 * M) w (m, X) : ℝ) ∧
      (finsupp_with_weighted_sum q ψ (3 * M) w (m, X) : ℝ) ≤ 10001 / 10000 * extended_weight_vector h_world cone_correction ψ X m := by
  rw [sum_formula_for_positive_m ψ X hm hM hX, recursive_decomposition, finsupp_coefficient_explicit, ite_eq_right hm.ne', zero_add,
    Finset.mul_sum, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;> split_ifs
  · exact (hw i (Finset.mem_range.1 hi)).1
  · simp
  · exact (hw i (Finset.mem_range.1 hi)).2
  · simp

private theorem weight_sum_vanishes_when_m_exceeds_M (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (w : ℕ → ℚ)
    (hM : M < m) : finsupp_with_weighted_sum q ψ (3 * M) w (m, X) = 0 := by
  rw [recursive_decomposition, finsupp_coefficient_explicit, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  have := Finset.mem_range.1 hi
  unfold ceil_div_three
  omega

private theorem weight_sum_singular_matrix (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (n : ℕ) (w : ℕ → ℚ) (hX : X.det = 0) :
    finsupp_with_weighted_sum q ψ n w (0, X) = (if matrix_trace_product_adjugate X ψ = 0 then 1 else 0) + (if X = 0 then q else 0) := by
  simp [recursive_decomposition, finsupp_coefficient_explicit, hX, ceil_div_three]

theorem main_existence_result_valuation_height_bounds_5_3 {t : ZMod p} (ht : t ≠ 0)
    (hp : 37 ≤ p) {M₀ : ℕ} (hM : p ^ 2 ≤ M₀) {w' : ℕ → ℚ}
    (hw' : ∀ i < 3 * M₀, 9999 / 10000 * interleaved_sequence_from_two_sequences h_world cone_correction i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * interleaved_sequence_from_two_sequences h_world cone_correction i)
    (hO : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ h_world n ∧ h_world n ≤ 39 * exp (-(n : ℝ) / √p))
    (hL : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ cone_correction n ∧ cone_correction n ≤ 39 * exp (-(n : ℝ) / (p * √p)))
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : rational_weak_modular_form F)
    (hP : negative_index_coefficient_relation F (finsupp_with_weighted_sum q (diag_matrix_t_one t) (3 * M₀) w')) :
    ∃ N₀ c F', good_coefficient_system t N₀ M₀ c F' ∧ coefficient_bound_condition_valuation_height_bounds_5 h_world cone_correction t N₀ M₀ c := by
  obtain ⟨⟨-, hS⟩, A, d₀, c, hd₀, hc, hq₀⟩ := hF
  obtain ⟨d, h_bounded_dep_2, hq⟩ : ∃ d : ℕ, 10 ^ 7 ≤ d ∧ ∀ m X, ∃ z : ℤ, c m X = z / d := by
    refine ⟨10 ^ 7 * d₀, Nat.le_mul_of_pos_right _ hd₀, fun m X => ?_⟩
    obtain ⟨z, hz⟩ := hq₀ m X
    refine ⟨10 ^ 7 * z, ?_⟩
    rw [hz, Int.cast_mul, Nat.cast_mul, Int.cast_pow, Nat.cast_pow, Int.cast_ofNat, Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num)]
  have hd : 0 < d := by omega
  obtain ⟨A', c', hc', next_witness⟩ := hP
  obtain rfl := hc.coefficient_function_unique hc'
  choose z hz using hq
  have h_bound_27 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have coeff_complex_height_bound : ∀ m X, (z m X : ℂ) = d * c m X := fun m X => by rw [hz]; field_simp
  have element_in_b : ∀ (m : ℕ) X, (z (-(m : ℤ)) X : ℚ) = d * finsupp_with_weighted_sum q (diag_matrix_t_one t) (3 * M₀) w' (m, X) :=
    fun m X => by
      have := coeff_complex_height_bound (-(m : ℤ)) X
      rw [next_witness] at this
      exact_mod_cast this
  have norm_nonneg_z : ∀ m X, c m X = 0 → z m X = 0 := fun m X h => by
    have := coeff_complex_height_bound m X
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcM : coefficient_structure_def F M₀ c := hc.modular_form_coefficient_vanishing fun m X hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [next_witness, weight_sum_vanishes_when_m_exceeds_M _ _ _ (by omega), Rat.cast_zero]
  have det_bound_divisibility : (diag_matrix_t_one t).det = t := by simp [diag_matrix_t_one, det_fin_two]
  have hinv : ∀ {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}, is_det_preserving_perm σ → ∀ ψ m X,
      (2 * p : ℤ) * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) (σ ψ), z m (κ (σ X)) =
        (2 * p : ℤ) * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, z m (κ X) := fun hσ ψ m X => by
    rw [fiber_sum_invariance hσ]
  have h_approx_bound_5 : coefficient_bound_condition_valuation_height_bounds_5 h_world cone_correction t (2 * p * d * (fiber_of_det_preserving_perm (diag_matrix_t_one t) (diag_matrix_t_one t)).card) M₀
      fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, z m (κ X) := by
    intro ψ hψ m X hm hmM hX
    rw [← fiber_card_constant_on_determinant (ψ := ψ) (by rwa [det_bound_divisibility]) (by rw [det_bound_divisibility, hψ])]
    have e : ∀ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ,
        d * (9999 / 10000 * extended_weight_vector h_world cone_correction ψ X m) ≤ (z (-(m : ℤ)) (κ X) : ℝ) ∧
        (z (-(m : ℤ)) (κ X) : ℝ) ≤ d * (10001 / 10000 * extended_weight_vector h_world cone_correction ψ X m) := fun κ hκ => by
      obtain ⟨hκ, h_fiber_valuation⟩ := fiber_mem_iff_valuation_height_bounds_5.1 hκ
      have h1 : (z (-(m : ℤ)) (κ X) : ℝ) = d * (finsupp_with_weighted_sum q (diag_matrix_t_one t) (3 * M₀) w' (m, κ X) : ℝ) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (element_in_b m (κ X))
      have h2 := weight_sum_approximation_bound (q := q) (ψ := diag_matrix_t_one t) (X := κ X) hw' hm hmM (by rwa [hκ.det])
      rw [← hκ.permutation_invariance_valuation_height_bounds_5, h_fiber_valuation, h1]
      exact ⟨by gcongr; exact h2.1, by gcongr; exact h2.2⟩
    have l1 := Finset.card_nsmul_le_sum _ _ _ fun κ hκ => (e κ hκ).1
    have q_times_H1_times_exp_le_H1_pi := Finset.sum_le_card_nsmul _ _ _ fun κ hκ => (e κ hκ).2
    rw [nsmul_eq_mul] at l1 q_times_H1_times_exp_le_H1_pi
    have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l1 hp0],
      by linarith [mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi hp0]⟩
  refine ⟨2 * p * d * (fiber_of_det_preserving_perm (diag_matrix_t_one t) (diag_matrix_t_one t)).card,
    fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, z m (κ X),
    fun ψ X τ => 2 * p * d * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, F (κ X) τ,
    ⟨h_bounded_dep_2.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (nonempty_kernel_of_matrix _))), hM, fun ψ hψ => ?_⟩, h_approx_bound_5⟩
  rw [← fiber_card_constant_on_determinant (ψ := ψ) (by rwa [det_bound_divisibility]) (by rw [det_bound_divisibility, hψ])]
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX h_log_height_nonneg_3 => ?_, fun m X hm hmM hX => ?_,
    fun g h m X => ?_, fun m X => ?_, fun u m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ) fun κ _ => (hcM (κ X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ) fun κ _ => (hcM (κ X)).1.2 τ).mul_left
      (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [coeff_complex_height_bound, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, F (κ X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * F (κ Y) τ) := fun κ hκ => by
      rw [hS, fourier_transform_on_matrices, (fiber_mem_iff_valuation_height_bounds_5.1 hκ).1.is_det_preserving_perm_char_sum, Finset.mul_sum]
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ _ => norm_nonneg_z _ _ ((hcM (κ X)).2.1 m hm), mul_zero]
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ hκ => norm_nonneg_z _ _
      ((hcM (κ X)).2.2 m (by rwa [(fiber_mem_iff_valuation_height_bounds_5.1 hκ).1.det])), mul_zero]
  · have e : ∀ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, z 0 (κ X) =
        d * (if matrix_trace_product_adjugate X ψ = 0 then 1 else 0) := fun κ hκ => by
      obtain ⟨hκ, h_fiber_valuation⟩ := fiber_mem_iff_valuation_height_bounds_5.1 hκ
      have := element_in_b 0 (κ X)
      rw [weight_sum_singular_matrix _ _ _ (by rwa [hκ.det]), ← h_fiber_valuation, hκ.pair] at this
      simp only [hκ.is_det_preserving_perm_injective, h_log_height_nonneg_3, ↓reduceIte, add_zero] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · have h := h_approx_bound_5 ψ hψ m X hm hmM hX
    rw [← fiber_card_constant_on_determinant (ψ := ψ) (by rwa [det_bound_divisibility]) (by rw [det_bound_divisibility, hψ])] at h
    have h1 : orbital_integral_weight ψ X m / 1000 ≤ extended_weight_vector h_world cone_correction ψ X m ∧ 0 ≤ orbital_integral_weight ψ X m ∧
        extended_weight_vector h_world cone_correction ψ X m ≤ 39 * exponential_weight_function ψ X m ∧ 0 ≤ exponential_weight_function ψ X m := by
      unfold orbital_integral_weight extended_weight_vector exponential_weight_function
      refine ⟨?_, by positivity, ?_, by positivity⟩ <;> split_ifs <;>
        linarith [(hO m hm).1, (hO m hm).2, (hL m hm).1, (hL m hm).2]
    generalize (2 * p * d * (fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ).card : ℕ) = N at h ⊢
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    exact ⟨by linarith [h.1, mul_le_mul_of_nonneg_left h1.1 hN, mul_nonneg hN h1.2.1],
      by linarith [h.2, mul_le_mul_of_nonneg_left h1.2.2.1 hN, mul_nonneg hN h1.2.2.2]⟩
  · obtain ⟨σ, hσ, e⟩ := exists_conjugation_perm (a := g.1) (b := h.1) (by simp)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := exists_adjugate_perm (p := p)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := exists_conjugation_perm (a := (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (b := (u⁻¹ : GL (Fin 2) (ZMod p))) (by rw [← det_mul, Units.mul_inv, det_one])
    simpa only [e] using hinv hσ ψ m X

end valuation_height_bounds_3
