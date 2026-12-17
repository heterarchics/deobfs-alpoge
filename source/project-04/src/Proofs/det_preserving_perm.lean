module
public import Proofs.weighted_matrix_generating
public import Proofs.matrix_adjugate_pairing
public import Proofs.modular_form_coefficients

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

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

private theorem is_det_preserving_perm.is_det_preserving_perm_pairing_invariant {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : is_det_preserving_perm κ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    orbital_integral_weight (κ ψ) (κ X) m = orbital_integral_weight ψ X m := by
  simp only [orbital_integral_weight, hκ.pair, ← hκ.smul, κ.injective.eq_iff]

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

private theorem matrix_coefficient_vanishing_condition.vanishing_below_threshold_preserves_property {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A M : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : matrix_coefficient_vanishing_condition F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : matrix_coefficient_vanishing_condition F M c := by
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

private theorem base_finsupp_eval (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    base_finsupp ψ (m, X) = if m = 0 then
      (if X.det = 0 ∧ matrix_trace_product_adjugate X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0) else 0 := by
  simp only [base_finsupp, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq]
  rcases eq_or_ne m 0 with rfl | h
  · simp [eq_comm (a := (0 : Matrix (Fin 2) (Fin 2) (ZMod p)))]
  · simp [h, h.symm]

open Classical in
private theorem weighted_count_decomposition (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w : ℕ → ℚ) (m : ℕ) :
    weighted_generating_finsupp ψ n w (m, X) = base_finsupp ψ (m, X) +
      ∑ i ∈ Finset.range n, if ceil_div_three i = m ∧ filter_satisfies_on_option ψ i X then w i else 0 := by
  simp [weighted_generating_finsupp, level_i_finsupp_eval]

open Classical in
private theorem exact_count_as_weighted_sum (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (hm : 0 < m)
    (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    orbital_integral_weight ψ X m = ∑ i ∈ Finset.range (3 * M),
      if ceil_div_three i = m ∧ filter_satisfies_on_option ψ i X then exponential_weight_valuation_height_bounds_5 p i else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {3 * k, 3 * k + 1, 3 * k + 2})]
  · have e0 : ceil_div_three (3 * k) = k + 1 := by unfold ceil_div_three; omega
    have e1 : ceil_div_three (3 * k + 1) = k + 1 := by unfold ceil_div_three; omega
    have e2 : ceil_div_three (3 * k + 2) = k + 1 := by unfold ceil_div_three; omega
    have m0 : 3 * k % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have double_poly_map : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [filter_satisfies_on_option, exponential_weight_valuation_height_bounds_5, orbital_integral_weight, e0, e1, e2, m0, m1, double_poly_map, hX]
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

private theorem weighted_count_bounds {ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)} {M m : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i < 3 * M, exponential_weight_valuation_height_bounds_5 p i / 2 ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ 2 * exponential_weight_valuation_height_bounds_5 p i)
    (hm : 0 < m) (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    orbital_integral_weight ψ X m / 2 ≤ (weighted_generating_finsupp ψ (3 * M) w (m, X) : ℝ) ∧
      (weighted_generating_finsupp ψ (3 * M) w (m, X) : ℝ) ≤ 2 * orbital_integral_weight ψ X m := by
  rw [exact_count_as_weighted_sum ψ X hm hM hX, weighted_count_decomposition, base_finsupp_eval, ite_eq_right hm.ne', zero_add,
    Finset.sum_div, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;> split_ifs
  · exact (hw i (Finset.mem_range.1 hi)).1
  · simp
  · exact (hw i (Finset.mem_range.1 hi)).2
  · simp

private theorem weighted_count_vanishes_beyond_range (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (w : ℕ → ℚ)
    (hM : M < m) : weighted_generating_finsupp ψ (3 * M) w (m, X) = 0 := by
  rw [weighted_count_decomposition, base_finsupp_eval, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  have := Finset.mem_range.1 hi
  unfold ceil_div_three
  omega

private theorem weighted_count_zero_determinant (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (n : ℕ) (w : ℕ → ℚ) (hX : X.det = 0) :
    weighted_generating_finsupp ψ n w (0, X) = (if matrix_trace_product_adjugate X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0) := by
  simp [weighted_count_decomposition, base_finsupp_eval, hX, ceil_div_three]

theorem main_existence_result_valuation_height_bounds_5_2 {t : ZMod p} (ht : t ≠ 0)
    (hp : 1000 ≤ p) {M₀ : ℕ} (hM : p ^ 2 ≤ M₀) {w' : ℕ → ℚ}
    (hw' : ∀ i < 3 * M₀, exponential_weight_valuation_height_bounds_5 p i / 2 ≤ (w' i : ℝ) ∧ (w' i : ℝ) ≤ 2 * exponential_weight_valuation_height_bounds_5 p i)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : rational_weak_modular_form F)
    (hP : negative_index_coefficient_relation F (weighted_generating_finsupp (diag_matrix_t_one t) (3 * M₀) w')) :
    ∃ N₀ c F', p_adjointness_conjecture_data t N₀ M₀ c F' := by
  obtain ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩ := hF
  obtain ⟨A', c', hc', next_witness⟩ := hP
  obtain rfl := hc.coefficient_function_unique hc'
  choose z hz using hq
  have h_bound_34 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have coeff_complex_height_bound : ∀ m X, (z m X : ℂ) = d * c m X := fun m X => by rw [hz]; field_simp
  have element_in_b : ∀ (m : ℕ) X, (z (-(m : ℤ)) X : ℚ) = d * weighted_generating_finsupp (diag_matrix_t_one t) (3 * M₀) w' (m, X) :=
    fun m X => by
      have := coeff_complex_height_bound (-(m : ℤ)) X
      rw [next_witness] at this
      exact_mod_cast this
  have norm_nonneg_z : ∀ m X, c m X = 0 → z m X = 0 := fun m X h => by
    have := coeff_complex_height_bound m X
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcM : matrix_coefficient_vanishing_condition F M₀ c := hc.vanishing_below_threshold_preserves_property fun m X hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [next_witness, weighted_count_vanishes_beyond_range _ _ _ (by omega), Rat.cast_zero]
  have det_bound_divisibility : (diag_matrix_t_one t).det = t := by simp [diag_matrix_t_one, det_fin_two]
  have hinv : ∀ {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}, is_det_preserving_perm σ → ∀ ψ m X,
      (2 * p : ℤ) * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) (σ ψ), z m (κ (σ X)) =
        (2 * p : ℤ) * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, z m (κ X) := fun hσ ψ m X => by
    rw [fiber_sum_invariance hσ]
  refine ⟨2 * p * d * (fiber_of_det_preserving_perm (diag_matrix_t_one t) (diag_matrix_t_one t)).card,
    fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, z m (κ X),
    fun ψ X τ => 2 * p * d * ∑ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, F (κ X) τ,
    Nat.mul_pos (Nat.mul_pos (by omega) hd) (nonempty_kernel_of_matrix _), hM, fun ψ hψ => ?_⟩
  rw [← fiber_card_constant_on_determinant (ψ := ψ) (by rwa [det_bound_divisibility]) (by rw [det_bound_divisibility, hψ])]
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX => ?_, fun m X hm hmM hX => ?_,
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
        d * ((if matrix_trace_product_adjugate X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0)) := fun κ hκ => by
      obtain ⟨hκ, h_fiber_valuation⟩ := fiber_mem_iff_valuation_height_bounds_5.1 hκ
      have := element_in_b 0 (κ X)
      rw [weighted_count_zero_determinant _ _ _ (by rwa [hκ.det]), ← h_fiber_valuation, hκ.pair] at this
      simp only [hκ.is_det_preserving_perm_injective] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  · have e : ∀ κ ∈ fiber_of_det_preserving_perm (diag_matrix_t_one t) ψ, d * (orbital_integral_weight ψ X m / 2) ≤ (z (-(m : ℤ)) (κ X) : ℝ) ∧
        (z (-(m : ℤ)) (κ X) : ℝ) ≤ d * (2 * orbital_integral_weight ψ X m) := fun κ hκ => by
      obtain ⟨hκ, h_fiber_valuation⟩ := fiber_mem_iff_valuation_height_bounds_5.1 hκ
      have h1 : (z (-(m : ℤ)) (κ X) : ℝ) = d * (weighted_generating_finsupp (diag_matrix_t_one t) (3 * M₀) w' (m, κ X) : ℝ) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (element_in_b m (κ X))
      have h2 := weighted_count_bounds (ψ := diag_matrix_t_one t) (X := κ X) hw' hm hmM (by rwa [hκ.det])
      rw [← hκ.is_det_preserving_perm_pairing_invariant, h_fiber_valuation, h1]
      exact ⟨by gcongr; exact h2.1, by gcongr; exact h2.2⟩
    have l1 := Finset.card_nsmul_le_sum _ _ _ fun κ hκ => (e κ hκ).1
    have q_times_H1_times_exp_le_H1_pi := Finset.sum_le_card_nsmul _ _ _ fun κ hκ => (e κ hκ).2
    rw [nsmul_eq_mul] at l1 q_times_H1_times_exp_le_H1_pi
    have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l1 hp0],
      by linarith [mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi hp0]⟩
  · obtain ⟨σ, hσ, e⟩ := exists_conjugation_perm (a := g.1) (b := h.1) (by simp)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := exists_adjugate_perm (p := p)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := exists_conjugation_perm (a := (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (b := (u⁻¹ : GL (Fin 2) (ZMod p))) (by rw [← det_mul, Units.mul_inv, det_one])
    simpa only [e] using hinv hσ ψ m X

end valuation_height_bounds_4
