module
public import Proofs.eisenstein_nonvanishing

@[expose] public section

namespace valuation_height_bounds_4.weil_representations_characters

open valuation_height_bounds_4 diophantine_approximation_height_bounds Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

section Reduce

variable {K : Type} [Field K] (χ : cyclotomic_subring p →+* K)

noncomputable def character_on_modular_form (z : ℂ) : K :=
  if h : z ∈ cyclotomic_subring p then χ ⟨z, h⟩ else 0

theorem lift_char_apply {z : ℂ} (h : z ∈ cyclotomic_subring p) : character_on_modular_form χ z = χ ⟨z, h⟩ := by
  simp [character_on_modular_form, h]

theorem lift_char_additive {z w : ℂ} (hz : z ∈ cyclotomic_subring p) (hw : w ∈ cyclotomic_subring p) :
    character_on_modular_form χ (z + w) = character_on_modular_form χ z + character_on_modular_form χ w := by
  rw [lift_char_apply χ (add_mem hz hw), lift_char_apply χ hz, lift_char_apply χ hw, ← map_add]
  rfl

theorem lift_char_multiplicative {z w : ℂ} (hz : z ∈ cyclotomic_subring p) (hw : w ∈ cyclotomic_subring p) :
    character_on_modular_form χ (z * w) = character_on_modular_form χ z * character_on_modular_form χ w := by
  rw [lift_char_apply χ (mul_mem hz hw), lift_char_apply χ hz, lift_char_apply χ hw, ← map_mul]
  rfl

theorem lift_char_nat_cast (m : ℕ) : character_on_modular_form χ (m : ℂ) = m := by
  rw [lift_char_apply χ (natCast_mem _ m), ← map_natCast χ m]
  rfl

theorem lift_char_int_cast (m : ℤ) : character_on_modular_form χ (m : ℂ) = m := by
  rw [lift_char_apply χ (intCast_mem _ m), ← map_intCast χ m]
  rfl

theorem lift_char_zero : character_on_modular_form χ 0 = 0 := by exact_mod_cast lift_char_nat_cast χ 0

theorem lift_char_one : character_on_modular_form χ 1 = 1 := by exact_mod_cast lift_char_nat_cast χ 1

theorem lift_char_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ t, f i ∈ cyclotomic_subring p) :
    character_on_modular_form χ (∑ i ∈ t, f i) = ∑ i ∈ t, character_on_modular_form χ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [lift_char_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      lift_char_additive χ (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Reduce

theorem std_add_char_mem_roots : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ cyclotomic_subring p := by
  unfold cyclotomic_subring
  exact Subring.subset_closure (Set.mem_singleton _)

theorem mul_char_homomorphism (s t : ZMod p) : scaled_additive_character (s + t) = scaled_additive_character s * scaled_additive_character t := by
  simp only [scaled_additive_character, mul_add, AddChar.map_add_eq_mul]

theorem mul_char_zero : scaled_additive_character (0 : ZMod p) = 1 := by
  simp [scaled_additive_character]

theorem mul_char_mem_roots (t : ZMod p) : scaled_additive_character t ∈ cyclotomic_subring p := by
  have h : scaled_additive_character t = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ ((48 : ZMod p)⁻¹ * t).val := by
    rw [scaled_additive_character, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact pow_mem std_add_char_mem_roots _

theorem mul_char_inv (t : ZMod p) : scaled_additive_character t * scaled_additive_character (-t) = 1 := by
  rw [← mul_char_homomorphism, add_neg_cancel, mul_char_zero]

theorem sum_mul_char_eq_zero (h_four_le_b_pow : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, scaled_additive_character t = 0 := by
  have kernel_nonzero : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero h_four_le_b_pow)
  simpa [AddChar.mulShift_apply, scaled_additive_character] using AddChar.sum_eq_zero_of_ne_one kernel_nonzero

theorem star_mem_roots {z : ℂ} (hz : z ∈ cyclotomic_subring p) :
    starRingEnd ℂ z ∈ cyclotomic_subring p := by
  have hgen : starRingEnd ℂ (ZMod.stdAddChar (1 : ZMod p)) ∈ cyclotomic_subring p := by
    rw [← AddChar.map_neg_eq_conj]
    have h : (ZMod.stdAddChar (-1 : ZMod p) : ℂ) =
        (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (-1 : ZMod p).val := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [h]
    exact pow_mem std_add_char_mem_roots _
  have is_unit_preserved_under_ring_map : (cyclotomic_subring p).map (starRingEnd ℂ) ≤ cyclotomic_subring p := by
    unfold cyclotomic_subring
    rw [RingHom.map_closure, Subring.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact hgen
  exact is_unit_preserved_under_ring_map ⟨z, hz, rfl⟩

theorem operator_composition (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (f : (Fin 3 → ZMod p) → ℂ) : weil_tensor_action ρ (g * h) f = weil_tensor_action ρ g (weil_tensor_action ρ h f) := by
  funext x
  simp only [weil_tensor_action, map_mul, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun y _ => by rw [Finset.prod_univ_sum]]
  simp only [Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

def bounded_integer_vectors_sum_sq_eq_2n (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem card_bound_for_special_n {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (bounded_integer_vectors_sum_sq_eq_2n n).card ≤ 36 ∧ 0 < (bounded_integer_vectors_sum_sq_eq_2n n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem mem_bounded_integer_vectors_iff {n : ℕ} {w : Fin 3 → ℤ} : w ∈ bounded_integer_vectors_sum_sq_eq_2n n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [bounded_integer_vectors_sum_sq_eq_2n, Fintype.mem_piFinset]

theorem mem_bounded_integer_vectors_of_dot_and_div {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (reduction_coordinate_height_dichotomy : (6 : ℤ) ∣ ∑ i, w i) : w ∈ bounded_integer_vectors_sum_sq_eq_2n n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw reduction_coordinate_height_dichotomy
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine mem_bounded_integer_vectors_iff.2 ⟨fun i => ?_, hw, reduction_coordinate_height_dichotomy⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem weight_mod_p_injective (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ bounded_integer_vectors_sum_sq_eq_2n n)
    (hw' : w' ∈ bounded_integer_vectors_sum_sq_eq_2n n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (mem_bounded_integer_vectors_iff.1 hw).1 i
  have b' := (mem_bounded_integer_vectors_iff.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem kappa_values_are_unit {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ)
    {w : Fin 3 → ℤ} (hw : w ∈ bounded_integer_vectors_sum_sq_eq_2n n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, reduction_coordinate_height_dichotomy⟩ := mem_bounded_integer_vectors_iff.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using reduction_coordinate_height_dichotomy, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem weight_function_as_sum_over_solutions {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : is_valid_theta_kernel n κ) (x : Fin 3 → ZMod p) :
    fibonacci_sum_mod_p n κ x = ∑ w ∈ bounded_integer_vectors_sum_sq_eq_2n n, if (fun i => (w i : ZMod p)) = x then κ w else 0 := by
  classical
  unfold fibonacci_sum_mod_p
  have opaque_X_property_from_group_data : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), κ w) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then κ w else 0 := fun w => finsum_eq_if
  simp_rw [opaque_X_property_from_group_data]
  rw [finsum_eq_sum_of_support_subset (s := bounded_integer_vectors_sum_sq_eq_2n n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (mem_bounded_integer_vectors_iff.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, mul_le_scaled_4⟩ := hw
    refine mem_bounded_integer_vectors_of_dot_and_div hn hsq ?_
    have h := hκ.1 w
    have kernel_nonzero : κ w ^ 2 ≠ 0 := pow_ne_zero 2 mul_le_scaled_4
    rw [h] at kernel_nonzero
    by_contra reduction_coordinate_height_dichotomy
    exact kernel_nonzero (ite_eq_right_iff.2 fun hc => absurd hc.1 reduction_coordinate_height_dichotomy)

section Cube

variable {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem weil_rep_formula_nonzero_lower (hρ : is_valid_weil_representation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    weil_tensor_action ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * φ y) *
      scaled_additive_character ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have valuation_compat_3 : ρ g 0 0 = C := by rw [hC]; simp [mul_char_zero]
  unfold weil_tensor_action
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [valuation_compat_3]
  simp only [hC, Fin.prod_univ_three]
  have key : scaled_additive_character ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      scaled_additive_character ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      scaled_additive_character ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      scaled_additive_character (g 1 1 * ν / g 1 0) * scaled_additive_character ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← mul_char_homomorphism, ← mul_char_homomorphism, ← mul_char_homomorphism]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem weil_rep_zero_when_degenerate (hρ : is_valid_weil_representation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    weil_tensor_action ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold weil_tensor_action
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi), zero_mul]

theorem unitarity_diagonal_entry (hρ : is_valid_weil_representation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) :
    (p : ℂ) * (ρ g 0 0 * starRingEnd ℂ (ρ g 0 0)) = 1 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have valuation_compat_3 : ρ g 0 0 = C := by rw [hC]; simp [mul_char_zero]
  have h1 := congrFun (congrFun (hρ.1 g) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have log_height_bound : ∀ y, ρ g 0 y * (ρ g)ᴴ y 0 = C * starRingEnd ℂ C := fun y => by
    rw [Matrix.conjTranspose_apply, hC]
    simp only [star_mul', RCLike.star_def]
    have hw : ∀ t : ZMod p, scaled_additive_character t * starRingEnd ℂ (scaled_additive_character t) = 1 := fun t => by
      rw [scaled_additive_character, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    linear_combination (C * starRingEnd ℂ C) *
      hw ((g 0 0 * 0 ^ 2 - 2 * 0 * y + g 1 1 * y ^ 2) / g 1 0)
  simp only [log_height_bound, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  rw [valuation_compat_3]
  exact h1

end Cube

theorem nat_cast_nonzero_mod_p_weil_representations_characters {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem trace_zero_exists_nonzero_lower_left (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (pred_trace : J.trace = 0) (eval_sum_result : J 1 0 ≠ 0) : ∃ g ∈ stabilizer_orbit_set J, g 1 0 ≠ 0 := by
  classical
  have hd_one_one : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at pred_trace
    linear_combination pred_trace
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast nat_cast_nonzero_mod_p_weil_representations_characters (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast nat_cast_nonzero_mod_p_weil_representations_characters (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    change M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, hd_one_one] <;> ring
  · change N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) eval_sum_result)

theorem eigenvector_implies_trace_det {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hp : p ≠ 2) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_left_kernel_3 : b ᵥ* J = -c • b) : J.trace = 0 ∧ J.det = -c ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have e1 := congrFun haJ 0
  have e2 := congrFun haJ 1
  have eval_rename_sum_inr_eq_aeval_map := congrFun h_left_kernel_3 0
  have bounded_rational_projection_from_linear_map := congrFun h_left_kernel_3 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
  have h_val_bound_9 : (a 0 * b 1 - a 1 * b 0) * J 0 0 = c * (a 0 * b 1 + a 1 * b 0) := by
    linear_combination b 1 * e1 - a 1 * eval_rename_sum_inr_eq_aeval_map
  have hd_one_one : (a 0 * b 1 - a 1 * b 0) * J 1 1 = -c * (a 1 * b 0 + a 0 * b 1) := by
    linear_combination -b 0 * e2 + a 0 * bounded_rational_projection_from_linear_map
  have height_zero_one_bound : (a 0 * b 1 - a 1 * b 0) * J 0 1 = 2 * c * a 1 * b 1 := by
    linear_combination b 1 * e2 - a 1 * bounded_rational_projection_from_linear_map
  have eval_sum_result : (a 0 * b 1 - a 1 * b 0) * J 1 0 = -2 * c * a 0 * b 0 := by
    linear_combination -b 0 * e1 + a 0 * eval_rename_sum_inr_eq_aeval_map
  have hd : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_val_bound_9 height_zero_one_bound eval_sum_result
    have s1 : a 0 * b 1 + a 1 * b 0 = 0 := (mul_eq_zero.mp h_val_bound_9.symm).resolve_left hc
    have h_quadratic_identity : a 0 * b 1 = 0 := by
      have h' : 2 * (a 0 * b 1) = 0 := by linear_combination s1 + h0
      exact (mul_eq_zero.mp h').resolve_left h2
    have h_recurrence_step : a 1 * b 0 = 0 := by linear_combination s1 - h_quadratic_identity
    have h_mul_zero : a 1 * b 1 = 0 := by
      have h' : (2 * c) * (a 1 * b 1) = 0 := by linear_combination -height_zero_one_bound
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    have h_monomial_set_empty : a 0 * b 0 = 0 := by
      have h' : (2 * c) * (a 0 * b 0) = 0 := by linear_combination eval_sum_result
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    apply hb
    by_cases ha0 : a 0 = 0
    · have imaginary_part_inequality : a 1 ≠ 0 := by
        intro imaginary_part_inequality
        apply ha
        ext i
        fin_cases i <;> simp [ha0, imaginary_part_inequality]
      ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp h_recurrence_step).resolve_left imaginary_part_inequality
      · simpa using (mul_eq_zero.mp h_mul_zero).resolve_left imaginary_part_inequality
    · ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp h_monomial_set_empty).resolve_left ha0
      · simpa using (mul_eq_zero.mp h_quadratic_identity).resolve_left ha0
  constructor
  · rw [trace_fin_two]
    refine mul_left_cancel₀ hd ?_
    linear_combination h_val_bound_9 + hd_one_one
  · rw [det_fin_two]
    refine mul_left_cancel₀ (pow_ne_zero 2 hd) ?_
    linear_combination ((a 0 * b 1 - a 1 * b 0) * J 1 1) * h_val_bound_9 +
      (c * (a 0 * b 1 + a 1 * b 0)) * hd_one_one - ((a 0 * b 1 - a 1 * b 0) * J 1 0) * height_zero_one_bound -
      (2 * c * a 1 * b 1) * eval_sum_result

theorem degenerate_conjugators_bounded {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (eval_sum_result : J 1 0 ≠ 0)
    {R : Finset SL(2, ZMod p)} (hR : R ⊆ stabilizer_orbit_set J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  have key : ∀ g ∈ R.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), g 1 0 = 0 ∧
      g 0 0 ^ 4 = 1 ∧ g 0 0 * g 1 1 = 1 ∧
      g 0 1 * J 1 0 = (g 0 0 ^ 2 - 1) * g 0 0 * J 0 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨h_g_le_n_3, hg10⟩ := hg
    have hN := hR h_g_le_n_3
    simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and] at hN
    have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h' := g.2
      rwa [det_fin_two] at h'
    rw [hg10, mul_zero, sub_zero] at det_bound_divisibility
    rcases hN with h | h
    · have g_leq_g_g := congrFun (congrFun h 0) 0
      have weight_bound_via_dp_holds := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two] at g_leq_g_g weight_bound_via_dp_holds
      have h_block_one : g 1 1 = g 0 0 :=
        mul_right_cancel₀ eval_sum_result (by linear_combination weight_bound_via_dp_holds - J 0 0 * hg10 + J 1 1 * hg10)
      have h_upper_unipotent_apply : g 0 1 * J 1 0 = 0 := by linear_combination g_leq_g_g + J 0 1 * hg10
      have sq : g 0 0 ^ 2 = 1 := by linear_combination det_bound_divisibility - g 0 0 * h_block_one
      refine ⟨hg10, ?_, det_bound_divisibility, ?_⟩
      · linear_combination (g 0 0 ^ 2 + 1) * sq
      · rw [h_upper_unipotent_apply, sq]; ring
    · have g_leq_g_g := congrFun (congrFun h 0) 0
      have weight_bound_via_dp_holds := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at g_leq_g_g weight_bound_via_dp_holds
      have h_block_one : g 1 1 = -g 0 0 :=
        mul_right_cancel₀ eval_sum_result (by linear_combination weight_bound_via_dp_holds - J 0 0 * hg10 - J 1 1 * hg10)
      have sq : g 0 0 ^ 2 = -1 := by
        linear_combination -det_bound_divisibility + g 0 0 * h_block_one
      refine ⟨hg10, ?_, det_bound_divisibility, ?_⟩
      · linear_combination (g 0 0 ^ 2 - 1) * sq
      · linear_combination g_leq_g_g - J 0 1 * hg10 - (g 0 0 * J 0 0) * sq
  calc (R.filter fun g => g 1 0 = 0).card
      ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun g => g 0 0) ?_ ?_
        · intro g hg
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [Polynomial.mem_nthRoots (by norm_num)]
          exact (key g hg).2.1
        · intro g hg h hh e
          obtain ⟨g_ge_ten, -, kernel_induced_distance, ad_level_zero_maps_to_level_k⟩ := key g hg
          obtain ⟨h_witness_35, -, hd, height_zero_one_bound⟩ := key h hh
          simp only at e
          have hg0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one kernel_induced_distance
          have h_g01_eq_h01 : g 0 1 = h 0 1 := mul_right_cancel₀ eval_sum_result (by rw [ad_level_zero_maps_to_level_k, height_zero_one_bound, e])
          have threeT_pow_C2_le_2l : g 1 1 = h 1 1 := mul_left_cancel₀ hg0 (by rw [kernel_induced_distance, e, hd])
          apply Subtype.ext
          rw [eta_fin_two g.1, eta_fin_two h.1]
          rw [e, h_g01_eq_h01, threeT_pow_C2_le_2l, g_ge_ten, h_witness_35]
    _ ≤ 4 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 1)

theorem conjugation_preserves_stabilizer (δ : SL(2, ZMod p)) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ stabilizer_orbit_set J) :
    δ⁻¹ * g * δ ∈ stabilizer_orbit_set ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) := by
  have hδ : δ.1 * (δ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold stabilizer_orbit_set at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  have e1 : (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (g.1 * J) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * J * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e2 : (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (J * g.1) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * J * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * g.1 * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  rcases hg with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Matrix.mul_neg, Matrix.neg_mul])

theorem weil_rep_additive_in_test_function (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (h : SL(2, ZMod p)) {ι : Type*} (t : Finset ι) (f : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    weil_tensor_action ρ h (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, weil_tensor_action ρ h (f i) x := by
  unfold weil_tensor_action
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end valuation_height_bounds_4.weil_representations_characters
