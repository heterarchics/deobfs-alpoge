module
public import Proofs.bivariate_counting_estimate

public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd MeasureTheory

private lemma arithmetic_progression_counting_bound_weierstrass_curve_modular_arithmetic {m : ℕ} (hm : 1 ≤ m) (b : ℤ) {x y : ℝ} (hxy : x ≤ y) :
    {B : ℤ | B ≡ b [ZMOD m] ∧ x ≤ B ∧ (B : ℝ) ≤ y}.Finite ∧
      |(({B : ℤ | B ≡ b [ZMOD m] ∧ x ≤ B ∧ (B : ℝ) ≤ y}.ncard : ℕ) : ℝ) - (y - x) / m| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : {B : ℤ | B ≡ b [ZMOD m] ∧ x ≤ B ∧ (B : ℝ) ≤ y} =
      (fun k : ℤ => b + m * k) '' Set.Icc ⌈(x - b) / m⌉ ⌊(y - b) / m⌋ := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Int.ceil_le, Int.le_floor,
      div_le_iff₀ hm', le_div_iff₀ hm']
    constructor
    · rintro ⟨hB, h₁, h₂⟩
      obtain ⟨k, hk⟩ := hB.symm.dvd
      have hB' : (B : ℝ) = b + m * k := by exact_mod_cast (by linarith : B = b + m * k)
      exact ⟨k, ⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨k, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨Int.add_mul_emod_self_left b m k, ?_, ?_⟩ <;> push_cast <;> linarith
  have hinj : Function.Injective (fun k : ℤ => b + m * k) := fun k l h =>
    mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0) (add_left_cancel h)
  have hn : 0 ≤ ⌊(y - b) / m⌋ + 1 - ⌈(x - b) / m⌉ := by
    have : ⌈(x - b) / m⌉ ≤ ⌊(y - b) / m⌋ + 1 := Int.ceil_le.mpr <| by
      push_cast
      linarith [Int.lt_floor_add_one ((y - b) / m), div_le_div_of_nonneg_right (by linarith :
        x - b ≤ y - b) hm'.le]
    omega
  rw [hS]
  refine ⟨(Set.finite_Icc _ _).image _, ?_⟩
  rw [Set.ncard_image_of_injective _ hinj, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc,
    ← Int.cast_natCast, Int.toNat_of_nonneg hn, abs_le]
  have hl : (y - x) / m = (y - b) / m - (x - b) / m := by ring
  push_cast
  constructor <;> linarith [Int.floor_le ((y - b) / m), Int.lt_floor_add_one ((y - b) / m),
    Int.le_ceil ((x - b) / m), Int.ceil_lt_add_one ((x - b) / m)]

private lemma arithmetic_progression_counting_error {m : ℕ} (hm : 1 ≤ m) (b : ℤ) {x y : ℝ} (hxy : x < y) :
    {B : ℤ | B ≡ b [ZMOD m] ∧ x < B ∧ (B : ℝ) < y}.Finite ∧
      |(({B : ℤ | B ≡ b [ZMOD m] ∧ x < B ∧ (B : ℝ) < y}.ncard : ℕ) : ℝ) - (y - x) / m| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : {B : ℤ | B ≡ b [ZMOD m] ∧ x < B ∧ (B : ℝ) < y} =
      (fun k : ℤ => b + m * k) '' Set.Ioo ⌊(x - b) / m⌋ ⌈(y - b) / m⌉ := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioo, Int.floor_lt, Int.lt_ceil,
      div_lt_iff₀ hm', lt_div_iff₀ hm']
    constructor
    · rintro ⟨hB, h₁, h₂⟩
      obtain ⟨k, hk⟩ := hB.symm.dvd
      have hB' : (B : ℝ) = b + m * k := by exact_mod_cast (by linarith : B = b + m * k)
      exact ⟨k, ⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨k, ⟨h₁, h₂⟩, rfl⟩
      refine ⟨Int.add_mul_emod_self_left b m k, ?_, ?_⟩ <;> push_cast <;> linarith
  have hinj : Function.Injective (fun k : ℤ => b + m * k) := fun k l h =>
    mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0) (add_left_cancel h)
  have hn : 0 ≤ ⌈(y - b) / m⌉ - ⌊(x - b) / m⌋ - 1 := by
    have : ⌊(x - b) / m⌋ < ⌈(y - b) / m⌉ := Int.floor_lt.mpr <| by
      linarith [Int.le_ceil ((y - b) / m), div_lt_div_of_pos_right (by linarith :
        x - b < y - b) hm']
    omega
  rw [hS]
  refine ⟨(Set.finite_Ioo _ _).image _, ?_⟩
  rw [Set.ncard_image_of_injective _ hinj, ← Finset.coe_Ioo, Set.ncard_coe_finset, Int.card_Ioo,
    ← Int.cast_natCast, Int.toNat_of_nonneg hn, abs_le]
  have hl : (y - x) / m = (y - b) / m - (x - b) / m := by ring
  push_cast
  constructor <;> linarith [Int.floor_le ((x - b) / m), Int.lt_floor_add_one ((x - b) / m),
    Int.le_ceil ((y - b) / m), Int.ceil_lt_add_one ((y - b) / m)]

private lemma quadratic_inequality_counting_error_le {m : ℕ} (hm : 1 ≤ m) (b : ℤ) (t : ℝ) :
    {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 ≤ t}.Finite ∧
      |(({B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 ≤ t}.ncard : ℕ) : ℝ) -
        volume.real {y : ℝ | 27 * y ^ 2 ≤ t} / m| ≤ 1 ∧
      volume {y : ℝ | 27 * y ^ 2 ≤ t} ≠ ⊤ := by
  rcases lt_or_ge t 0 with ht | ht
  · have hR : {y : ℝ | 27 * y ^ 2 ≤ t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y (hy : _ ≤ _) => by nlinarith [sq_nonneg y]
    have morphism_evaluation_at_points : {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 ≤ t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun B hB => by nlinarith [sq_nonneg (B : ℝ), hB.2]
    simp [hR, morphism_evaluation_at_points]
  set r := √(t / 27)
  have key (y : ℝ) : 27 * y ^ 2 ≤ t ↔ |y| ≤ r := by
    rw [abs_le, ← Real.sq_le (by positivity), le_div_iff₀ (by norm_num), mul_comm]
  have hR : {y : ℝ | 27 * y ^ 2 ≤ t} = Set.Icc (-r) r := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, key, abs_le]
  have morphism_evaluation_at_points : {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 ≤ t} =
      {B : ℤ | B ≡ b [ZMOD m] ∧ -r ≤ B ∧ (B : ℝ) ≤ r} := by
    ext B
    simp only [Set.mem_ofPred_eq, key, abs_le]
  have h0 : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨hf, hc⟩ := arithmetic_progression_counting_bound_weierstrass_curve_modular_arithmetic hm b (by linarith : -r ≤ r)
  refine ⟨morphism_evaluation_at_points ▸ hf, ?_, by rw [hR, Real.volume_Icc]; exact ENNReal.ofReal_ne_top⟩
  rwa [morphism_evaluation_at_points, hR, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

private lemma quadratic_inequality_counting_error_lt {m : ℕ} (hm : 1 ≤ m) (b : ℤ) (t : ℝ) :
    {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 < t}.Finite ∧
      |(({B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 < t}.ncard : ℕ) : ℝ) -
        volume.real {y : ℝ | 27 * y ^ 2 < t} / m| ≤ 1 ∧
      volume {y : ℝ | 27 * y ^ 2 < t} ≠ ⊤ := by
  rcases le_or_gt t 0 with ht | ht
  · have hR : {y : ℝ | 27 * y ^ 2 < t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y (hy : _ < _) => by nlinarith [sq_nonneg y]
    have morphism_evaluation_at_points : {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 < t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun B hB => by nlinarith [sq_nonneg (B : ℝ), hB.2]
    simp [hR, morphism_evaluation_at_points]
  set r := √(t / 27)
  have key (y : ℝ) : 27 * y ^ 2 < t ↔ |y| < r := by
    rw [abs_lt, ← Real.sq_lt, lt_div_iff₀ (by norm_num), mul_comm]
  have hR : {y : ℝ | 27 * y ^ 2 < t} = Set.Ioo (-r) r := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, key, abs_lt]
  have morphism_evaluation_at_points : {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 < t} =
      {B : ℤ | B ≡ b [ZMOD m] ∧ -r < B ∧ (B : ℝ) < r} := by
    ext B
    simp only [Set.mem_ofPred_eq, key, abs_lt]
  have h0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hf, hc⟩ := arithmetic_progression_counting_error hm b (by linarith : -r < r)
  refine ⟨morphism_evaluation_at_points ▸ hf, ?_, by rw [hR, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top⟩
  rwa [morphism_evaluation_at_points, hR, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]

private lemma set_difference_counting_error {s t : Set ℤ} {u v : Set ℝ} {m : ℝ} (hst : s ⊆ t) (ht : t.Finite)
    (huv : u ⊆ v) (hu : MeasurableSet u) (boolean_component_weight : volume v ≠ ⊤)
    (h₁ : |(t.ncard : ℝ) - volume.real v / m| ≤ 1) (h₂ : |(s.ncard : ℝ) - volume.real u / m| ≤ 1) :
    |((t \ s).ncard : ℝ) - volume.real (v \ u) / m| ≤ 2 := by
  have hc : ((t \ s).ncard : ℝ) = t.ncard - s.ncard := by
    rw [← Set.ncard_sdiff_add_ncard_of_subset hst ht]
    push_cast
    ring
  rw [hc, measureReal_sdiff huv hu boolean_component_weight, sub_div]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem counting_conjecture_holds : counting_conjecture := by
  intro σ hσ V hV m hm A b
  unfold fiber_discriminant_volume
  rw [← measureReal_def]
  rcases hσ with rfl | rfl
  · have morphism_evaluation_at_points : {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < 1 * elliptic_curve_discriminant A B ∧
          ((1 * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ V} =
        {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 ≤ V - 4 * A ^ 3} \
          {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 ≤ -4 * A ^ 3} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, elliptic_curve_discriminant, not_and, not_le,
        ← Int.cast_pos (R := ℝ)]
      push_cast
      constructor
      · rintro ⟨hB, h₁, h₂⟩
        exact ⟨⟨hB, by linarith⟩, fun _ => by linarith⟩
      · rintro ⟨⟨hB, h₁⟩, h₂⟩
        exact ⟨hB, by linarith [h₂ hB], by linarith⟩
    have hR : {y : ℝ | ((A : ℝ), y) ∈ signed_discriminant_region 1 V} =
        {y : ℝ | 27 * y ^ 2 ≤ V - 4 * A ^ 3} \ {y : ℝ | 27 * y ^ 2 ≤ -4 * A ^ 3} := by
      ext y
      simp only [signed_discriminant_region, Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
      push_cast
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    obtain ⟨hf, hc₁, boolean_component_weight⟩ := quadratic_inequality_counting_error_le hm b (V - 4 * A ^ 3)
    obtain ⟨-, hc₂, -⟩ := quadratic_inequality_counting_error_le hm b (-4 * A ^ 3)
    rw [morphism_evaluation_at_points, hR]
    exact set_difference_counting_error (fun B hB => ⟨hB.1, by linarith [hB.2]⟩) hf
      (fun y (hy : _ ≤ _) => show _ ≤ _ by linarith)
      (measurableSet_le (by fun_prop) measurable_const) boolean_component_weight hc₁ hc₂
  · have morphism_evaluation_at_points : {B : ℤ | B ≡ b [ZMOD m] ∧ 0 < -1 * elliptic_curve_discriminant A B ∧
          ((-1 * elliptic_curve_discriminant A B : ℤ) : ℝ) ≤ V} =
        {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 < -4 * A ^ 3} \
          {B : ℤ | B ≡ b [ZMOD m] ∧ 27 * (B : ℝ) ^ 2 < -V - 4 * A ^ 3} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, elliptic_curve_discriminant, not_and, not_lt,
        ← Int.cast_pos (R := ℝ)]
      push_cast
      constructor
      · rintro ⟨hB, h₁, h₂⟩
        exact ⟨⟨hB, by linarith⟩, fun _ => by linarith⟩
      · rintro ⟨⟨hB, h₁⟩, h₂⟩
        exact ⟨hB, by linarith, by linarith [h₂ hB]⟩
    have hR : {y : ℝ | ((A : ℝ), y) ∈ signed_discriminant_region (-1) V} =
        {y : ℝ | 27 * y ^ 2 < -4 * A ^ 3} \ {y : ℝ | 27 * y ^ 2 < -V - 4 * A ^ 3} := by
      ext y
      simp only [signed_discriminant_region, Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
      push_cast
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    obtain ⟨hf, hc₁, boolean_component_weight⟩ := quadratic_inequality_counting_error_lt hm b (-4 * A ^ 3)
    obtain ⟨-, hc₂, -⟩ := quadratic_inequality_counting_error_lt hm b (-V - 4 * A ^ 3)
    rw [morphism_evaluation_at_points, hR]
    exact set_difference_counting_error (fun B hB => ⟨hB.1, by linarith [hB.2]⟩) hf
      (fun y (hy : _ < _) => show _ < _ by linarith)
      (measurableSet_lt (by fun_prop) measurable_const) boolean_component_weight hc₁ hc₂

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
