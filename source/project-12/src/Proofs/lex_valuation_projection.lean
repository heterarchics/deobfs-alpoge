import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

def lex_fst_mul_hom : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }

def fst_valuation_map : Γ →*₀ WithZero (Multiplicative ℝ) := WithZero.map' lex_fst_mul_hom

def lex_snd_mul_hom : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).2, map_zero' := rfl, map_add' := fun _ _ => rfl }

def snd_valuation_map : Γ →*₀ WithZero (Multiplicative ℤ) := WithZero.map' lex_snd_mul_hom

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map
local notation "O" => snd_valuation_map

lemma map_L_is_monotone : Monotone L := by
  apply WithZero.map'_mono
  intro x y h
  change (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma L_preserves_max (x y : Γ) : L (max x y) = max (L x) (L y) := map_L_is_monotone.map_max

lemma L_preserves_finset_sup {β : Type*} (s : Finset β) (f : β → Γ) : L (s.sup f) = s.sup (fun b => L (f b)) := by
  have := Finset.apply_sup_eq_sup_comp (s := s) (f := f) (L : Γ → WithZero (Multiplicative ℝ))
    (fun x y => L_preserves_max x y) (map_zero L)
  exact this

lemma L_eq_zero_iff_eq_zero {x : Γ} : L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [fst_valuation_map] at h
  · rintro rfl; exact map_zero L

def Z (x : Γ) : Prop := O x = 0 ∨ O x = 1

lemma property_Z_holds_at_zero : Z 0 := Or.inl (map_zero O)
lemma property_Z_holds_at_one : Z 1 := Or.inr (map_one O)
lemma mul_zero_valuation_int_part_algebraic_laws {x y : Γ} (hx : Z x) (hy : Z y) : Z (x * y) := by
  unfold Z at *; rw [map_mul]
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
lemma Z_inv {x : Γ} (hx : Z x) : Z x⁻¹ := by
  unfold Z at *; rw [map_inv₀]
  rcases hx with h | h <;> simp [h]
lemma Z_div {x y : Γ} (hx : Z x) (hy : Z y) : Z (x / y) := by
  rw [div_eq_mul_inv]; exact mul_zero_valuation_int_part_algebraic_laws hx (Z_inv hy)
lemma Z_pow {x : Γ} (hx : Z x) (n : ℕ) : Z (x ^ n) := by
  induction n with
  | zero => simpa using property_Z_holds_at_one
  | succ n ih => rw [pow_succ]; exact mul_zero_valuation_int_part_algebraic_laws ih hx
lemma Z_max {x y : Γ} (hx : Z x) (hy : Z y) : Z (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
lemma Z_finset_sup {β : Type*} (s : Finset β) (f : β → Γ) (h : ∀ b, Z (f b)) : Z (s.sup f) :=
  Finset.sup_induction property_Z_holds_at_zero (fun _ h1 _ h2 => Z_max h1 h2) (fun b _ => h b)

lemma property_Z_of_valuation_int_part_zero {x : Γ} (h : valuation_int_part x = 0) : Z x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact property_Z_holds_at_zero
  | coe u =>
    right
    simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    simp only [snd_valuation_map, WithZero.map'_coe]
    congr 1

lemma L_strict_mono_on_Z {x y : Γ} (hx : Z x) (hy : Z y) (h : x < y) : L x < L y := by
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd h (not_lt_zero (a := x))
  | coe v =>
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero]
      exact zero_lt_iff.mpr (fun h0 => by simpa using L_eq_zero_iff_eq_zero.mp h0)
    | coe u =>
      simp only [fst_valuation_map, WithZero.map'_coe, WithZero.coe_lt_coe]
      rw [WithZero.coe_lt_coe] at h
      rcases hx with hx | hx
      · simp [snd_valuation_map] at hx
      rcases hy with hy | hy
      · simp [snd_valuation_map] at hy
      simp only [snd_valuation_map, WithZero.map'_coe] at hx hy
      have hx' : lex_snd_mul_hom u = 1 := by exact_mod_cast hx
      have hy' : lex_snd_mul_hom v = 1 := by exact_mod_cast hy
      have h' : Multiplicative.toAdd u < Multiplicative.toAdd v := h
      rcases Prod.Lex.lt_iff.1 h' with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso
        have e1 : (ofLex (Multiplicative.toAdd u)).2 = 0 := congrArg Multiplicative.toAdd hx'
        have e2 : (ofLex (Multiplicative.toAdd v)).2 = 0 := congrArg Multiplicative.toAdd hy'
        rw [e1, e2] at h2; exact lt_irrefl _ h2

lemma L_lt_implies_lt {x y : Γ} (h : L x < L y) : x < y := by
  by_contra h'
  exact absurd (map_L_is_monotone (not_lt.mp h')) (not_le.mpr h)

lemma L_equal_of_zero_iff_and_log_bound_agree {x y : Γ} (h0 : x = 0 ↔ y = 0) (h : log_cubed_bound x = log_cubed_bound y) : L x = L y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [h0.mp rfl]
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (WithZero.coe_ne_zero)
    | coe v =>
      simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
      simp only [fst_valuation_map, WithZero.map'_coe]
      congr 1

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma L_invariant_under_valuation_eq_6 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (norm_sup w' a) = L (norm_sup w a) := by
  simp only [norm_sup, L_preserves_finset_sup, H]

lemma L_invariant_under_valuation_eq_2 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (pair_sup D w' a) = L (pair_sup D w a) := by
  simp only [pair_sup, map_div₀, map_pow, L_preserves_finset_sup, H, L_invariant_under_valuation_eq_6 w w' H]

lemma L_invariant_under_valuation_eq_4 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (cross_pair_norm D w' a) = L (cross_pair_norm D w a) := by
  simp only [cross_pair_norm, map_div₀, map_pow, L_preserves_max, H, L_invariant_under_valuation_eq_6 w w' H]

lemma L_invariant_under_valuation_eq_3 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (term_qmmesj w' a) = L (term_qmmesj w a) := by
  simp only [term_qmmesj, map_div₀, L_preserves_max, H, L_invariant_under_valuation_eq_6 w w' H]

lemma L_invariant_under_valuation_eq_5 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (term_ajacic w' a) = L (term_ajacic w a) := by
  simp only [term_ajacic, map_div₀, map_pow, H, L_invariant_under_valuation_eq_6 w w' H]

lemma L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_2 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (def_valuation_family_main_theorem_6 D w' a) = L (def_valuation_family_main_theorem_6 D w a) := by
  simp only [def_valuation_family_main_theorem_6, map_div₀, map_pow, H, L_invariant_under_valuation_eq_6 w w' H]

lemma L_invariant_under_valuation_eq (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (term_hjnnub D w' a) = L (term_hjnnub D w a) := by
  simp only [term_hjnnub, map_div₀, map_mul, map_pow, L_preserves_max, L_invariant_under_valuation_eq_2 w w' H, L_invariant_under_valuation_eq_5 w w' H, L_invariant_under_valuation_eq_3 w w' H, H]

variable (w : Valuation F Γ) (hw : ∀ g, Z (w g))
include hw

lemma satisfies_Z_2 (a : Fin 4 → F) : Z (norm_sup w a) := Z_finset_sup _ _ fun _ => hw _
lemma satisfies_Z_4 (a : Fin 4 → F) : Z (pair_sup D w a) :=
  Z_div (Z_finset_sup _ _ fun _ => hw _) (Z_pow (satisfies_Z_2 w hw a) _)
lemma satisfies_Z_5 (a : Fin 4 → F) : Z (cross_pair_norm D w a) := Z_div (Z_max (hw _) (hw _)) (Z_pow (satisfies_Z_2 w hw a) _)
lemma satisfies_Z_3 (a : Fin 4 → F) : Z (term_qmmesj w a) := Z_div (Z_max (hw _) (hw _)) (satisfies_Z_2 w hw a)
lemma satisfies_Z (a : Fin 4 → F) : Z (term_ajacic w a) := Z_div (hw _) (Z_pow (satisfies_Z_2 w hw a) _)
lemma satisfies_Z_valuation_monotone_map_and_property_z_2 (a : Fin 4 → F) : Z (def_valuation_family_main_theorem_6 D w a) := Z_div (hw _) (Z_pow (satisfies_Z_2 w hw a) _)
lemma component_satisfies_Z (δ : F → F) (a : Fin 4 → F) (k : Fin 4) : Z (extended_model D w δ a k) :=
  Z_div (hw _) (Z_pow (satisfies_Z_2 w hw a) _)
lemma satisfies_Z_valuation_monotone_map_and_property_z_3 (δ : F → F) (a : Fin 4 → F) : Z (def_valuation_family_main_theorem_8 D w δ a) := Z_finset_sup _ _ fun k => component_satisfies_Z w hw δ a k

end

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F)
    (k : Fin 4) : L (extended_model D w' δ a k) = L (extended_model D w δ a k) := by
  simp only [extended_model, map_div₀, map_pow, H, L_invariant_under_valuation_eq_6 w w' H]

lemma L_invariant_under_valuation_swap (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F) :
    L (def_valuation_family_main_theorem_8 D w' δ a) = L (def_valuation_family_main_theorem_8 D w δ a) := by
  simp only [def_valuation_family_main_theorem_8, L_preserves_finset_sup, L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 w w' H]

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma eq_sigma_reindex (b : Fin 4 → F) (i : Fin 4) : swap_last_two b i = b (σ i) := by
  fin_cases i <;> rfl

lemma sigma_involution (i : Fin 4) : σ (σ i) = i := by fin_cases i <;> rfl

lemma swap_involution_valuation_group_fundamental (b : Fin 4 → F) : swap_last_two (swap_last_two b) = b := by
  funext i; rw [eq_sigma_reindex, eq_sigma_reindex, sigma_involution]

lemma norm_shift_invariant (w : Valuation F Γ) (b : Fin 4 → F) : norm_sup w (swap_last_two b) = norm_sup w b := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      rw [eq_sigma_reindex]; exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · exact Finset.sup_le fun i _ => by
      have : b i = swap_last_two b (σ i) := by rw [eq_sigma_reindex, sigma_involution]
      rw [this]; exact Finset.le_sup (f := fun i => w (swap_last_two b i)) (Finset.mem_univ _)

lemma under_valuation_monotone_map_and_property_z (b : Fin 4 → F) (i j : Fin 4) : pairwise_wronskian D (swap_last_two b) i j = pairwise_wronskian D b (σ i) (σ j) := by
  simp only [pairwise_wronskian, eq_sigma_reindex]

lemma f_invariant_under_cyclic_shift (w : Valuation F Γ) (b : Fin 4 → F) : pair_sup D w (swap_last_two b) = pair_sup D w b := by
  unfold pair_sup
  rw [norm_shift_invariant]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [under_valuation_monotone_map_and_property_z]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · exact Finset.sup_le fun q _ => by
      have : pairwise_wronskian D b q.1 q.2 = pairwise_wronskian D (swap_last_two b) (σ q.1) (σ q.2) := by rw [under_valuation_monotone_map_and_property_z, sigma_involution, sigma_involution]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two b) q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))

lemma shift_under (δ : F → F) (b : Fin 4 → F) : scaled_cross_difference D δ (swap_last_two b) 2 = scaled_cross_difference D δ b 0 := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, swap_last_two, Fin.succAbove]
  ring_nf
  try simp

lemma difference_formula_valuation_monotone_map_and_property_z (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    scaled_cross_difference D δ' a k - scaled_cross_difference D δ a k = 4 * three_by_three_determinant_minor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
  fin_cases k <;> simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove] <;> ring

lemma expansion_valuation_monotone_map_and_property_z_2 (a e : Fin 4 → F) (k : Fin 4) : three_by_three_determinant_minor D a e k =
    e (k.succAbove 0) * pairwise_wronskian D a (k.succAbove 1) (k.succAbove 2) -
    e (k.succAbove 1) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 2) +
    e (k.succAbove 2) * pairwise_wronskian D a (k.succAbove 0) (k.succAbove 1) := by
  simp [three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian]
  ring

end

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma valuation_le (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) : w (a i) ≤ norm_sup w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

lemma norm_nonzero_of_nonzero (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) : norm_sup w a ≠ 0 := by
  intro h
  have := valuation_le w a 0
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact ha 0 this

lemma bounded_by_norm_times (w : Valuation F Γ) (a : Fin 4 → F) (hn : norm_sup w a ≠ 0) (i j : Fin 4) :
    w (pairwise_wronskian D a i j) ≤ pair_sup D w a * norm_sup w a ^ 2 := by
  unfold pair_sup
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

lemma le_one_valuation_monotone_map_and_property_z (w : Valuation F Γ) (a : Fin 4 → F) : term_qmmesj w a ≤ 1 := by
  unfold term_qmmesj
  by_cases hn : norm_sup w a = 0
  · rw [hn, div_zero]; exact zero_le
  · rw [div_le_one₀ (zero_lt_iff.mpr hn)]
    exact max_le (valuation_le w a 0) (valuation_le w a 1)

lemma div_le_div_right_valuation_monotone_map_and_property_z {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

lemma le_2 (w : Valuation F Γ) (a : Fin 4 → F) : def_valuation_family_main_theorem_6 D w a ≤ cross_pair_norm D w a :=
  div_le_div_right_valuation_monotone_map_and_property_z (le_max_left _ _)

lemma shifted_le (w : Valuation F Γ) (b : Fin 4 → F) : def_valuation_family_main_theorem_6 D w (swap_last_two b) ≤ cross_pair_norm D w b := by
  unfold def_valuation_family_main_theorem_6 cross_pair_norm
  rw [norm_shift_invariant, under_valuation_monotone_map_and_property_z]
  exact div_le_div_right_valuation_monotone_map_and_property_z (le_max_right _ _)

lemma le_valuation_monotone_map_and_property_z (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    extended_model D w δ a k ≤ def_valuation_family_main_theorem_8 D w δ a :=
  Finset.le_sup (f := extended_model D w δ a) (Finset.mem_univ k)

lemma shift_index2_eq_index0 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    extended_model D w δ (swap_last_two b) 2 = extended_model D w δ b 0 := by
  unfold extended_model; rw [shift_under, norm_shift_invariant]

lemma div_max_inequality {x y c n : Γ} (hn : n ≠ 0) (h : x ≤ max y (c * n)) : x / n ≤ max (y / n) c := by
  rcases le_max_iff.mp h with h | h
  · exact le_trans (div_le_div_right_valuation_monotone_map_and_property_z h) (le_max_left _ _)
  · refine le_trans (div_le_div_right_valuation_monotone_map_and_property_z h) ?_
    rw [mul_div_cancel_right₀ _ hn]; exact le_max_right _ _

lemma valuation_8_eq_4_mul_2 (w : Valuation F Γ) : w 8 = w 4 * w 2 := by
  rw [← map_mul]; norm_num

lemma perturbation_bound (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : norm_sup w a ≠ 0) (k : Fin 4) :
    w (scaled_cross_difference D δ' a k) ≤ max (w (scaled_cross_difference D δ a k)) (w 8 * pair_sup D w a * norm_sup w a ^ 3) := by
  have e := difference_formula_valuation_monotone_map_and_property_z (D := D) δ δ' φ a k
  have e' : scaled_cross_difference D δ' a k =
      scaled_cross_difference D δ a k + 4 * three_by_three_determinant_minor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, expansion_valuation_monotone_map_and_property_z_2]
  have hb : ∀ i j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * pairwise_wronskian D a j l) ≤
      w 2 * (pair_sup D w a * norm_sup w a ^ 3) := by
    intro i j l
    rw [map_mul]
    calc _ ≤ (w 2 * norm_sup w a) * (pair_sup D w a * norm_sup w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (valuation_le w a i) _)) (bounded_by_norm_times w a hn j l)
      _ = w 2 * (pair_sup D w a * norm_sup w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
  calc w 4 * _ ≤ w 4 * (w 2 * (pair_sup D w a * norm_sup w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _))
          (hb _ _ _)) _
    _ = w 8 * pair_sup D w a * norm_sup w a ^ 3 := by rw [valuation_8_eq_4_mul_2]; ac_rfl

lemma perturbation_bound_valuation_monotone_map_and_property_z_2 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : norm_sup w a ≠ 0) (k : Fin 4) :
    extended_model D w δ' a k ≤ max (extended_model D w δ a k) (w 8 * pair_sup D w a) := by
  unfold extended_model
  apply div_max_inequality (pow_ne_zero _ hn)
  exact perturbation_bound w δ δ' φ hc a hn k

lemma perturbation_bound_valuation_monotone_map_and_property_z_3 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : norm_sup w a ≠ 0) :
    def_valuation_family_main_theorem_8 D w δ' a ≤ max (def_valuation_family_main_theorem_8 D w δ a) (w 8 * pair_sup D w a) :=
  Finset.sup_le fun k _ => le_trans (perturbation_bound_valuation_monotone_map_and_property_z_2 w δ δ' φ hc a hn k)
    (max_le_max (le_valuation_monotone_map_and_property_z w δ a k) le_rfl)

lemma expansion_valuation_monotone_map_and_property_z_3 (a e : Fin 4 → F) :
    three_by_three_determinant_minor D a e 2 = e 0 * pairwise_wronskian D a 1 3 - e 1 * pairwise_wronskian D a 0 3 + e 3 * pairwise_wronskian D a 0 1 := by
  rw [expansion_valuation_monotone_map_and_property_z_2]; rfl

lemma index2_perturbation_bound (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : norm_sup w a ≠ 0) :
    extended_model D w δ' a 2 ≤ max (extended_model D w δ a 2) (w 8 * max (term_qmmesj w a * pair_sup D w a) (def_valuation_family_main_theorem_6 D w a)) := by
  unfold extended_model
  apply div_max_inequality (pow_ne_zero _ hn)
  have e := difference_formula_valuation_monotone_map_and_property_z (D := D) δ δ' φ a 2
  have e' : scaled_cross_difference D δ' a 2 =
      scaled_cross_difference D δ a 2 + 4 * three_by_three_determinant_minor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) 2 := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, expansion_valuation_monotone_map_and_property_z_3]
  set M := max (term_qmmesj w a * pair_sup D w a) (def_valuation_family_main_theorem_6 D w a)
  have hem : term_qmmesj w a * norm_sup w a = max (w (a 0)) (w (a 1)) := by unfold term_qmmesj; rw [div_mul_cancel₀ _ hn]
  have hpn : def_valuation_family_main_theorem_6 D w a * norm_sup w a ^ 2 = w (pairwise_wronskian D a 0 1) := by
    unfold def_valuation_family_main_theorem_6; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hs : ∀ i, i = 0 ∨ i = 1 → ∀ j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * pairwise_wronskian D a j l) ≤
      w 2 * (M * norm_sup w a ^ 3) := by
    intro i hi j l
    rw [map_mul]
    have hai : w (a i) ≤ term_qmmesj w a * norm_sup w a := by
      rw [hem]; rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc _ ≤ (w 2 * (term_qmmesj w a * norm_sup w a)) * (pair_sup D w a * norm_sup w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right hai _)) (bounded_by_norm_times w a hn j l)
      _ = w 2 * ((term_qmmesj w a * pair_sup D w a) * norm_sup w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * norm_sup w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
  have h3 : w ((δ' (a 3) - δ (a 3) - φ * D (a 3)) * pairwise_wronskian D a 0 1) ≤ w 2 * (M * norm_sup w a ^ 3) := by
    rw [map_mul, ← hpn]
    calc _ ≤ (w 2 * norm_sup w a) * (def_valuation_family_main_theorem_6 D w a * norm_sup w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (valuation_le w a 3) _)) le_rfl
      _ = w 2 * (def_valuation_family_main_theorem_6 D w a * norm_sup w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * norm_sup w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  calc w 4 * _ ≤ w 4 * (w 2 * (M * norm_sup w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hs 0 (Or.inl rfl) _ _)
          (hs 1 (Or.inr rfl) _ _)) h3) _
    _ = w 8 * M * norm_sup w a ^ 3 := by rw [valuation_8_eq_4_mul_2]; ac_rfl

end

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma w2_lt_one_implies_w8_lt_one (w : Valuation F Γ) (h2 : w 2 < 1) : w 8 < 1 := by
  have : (8 : F) = 2 ^ 3 := by norm_num
  rw [this, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)

lemma valuation_comparison (base_valuation w' : Valuation F Γ) (δ0 δ' : F → F) (φ : F) (morphism_evaluation_at_points : ∀ g, Z (base_valuation g))
    (H : ∀ g, L (w' g) = L (base_valuation g)) (hc : ∀ g, base_valuation (δ' g - δ0 g - φ * D g) ≤ base_valuation 2 * base_valuation g)
    (h2 : base_valuation 2 < 1) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (R : def_valuation_family_main_theorem_9 D base_valuation δ0 b) :
    def_valuation_family_main_theorem_9 D w' δ' b ∨ (¬ term_qmmesj base_valuation b < 1 ∧ def_valuation_family_main_theorem_9 D w' δ' (swap_last_two b)) := by
  have hn : norm_sup base_valuation b ≠ 0 := norm_nonzero_of_nonzero base_valuation b hb
  have z_sub_x_ne_zero := w2_lt_one_implies_w8_lt_one base_valuation h2
  unfold def_valuation_family_main_theorem_9 at R
  split_ifs at R with hem
  · obtain ⟨r1, r2⟩ := R
    left; unfold def_valuation_family_main_theorem_9
    have hr1_witness : term_qmmesj w' b < 1 := by
      apply L_lt_implies_lt
      rw [L_invariant_under_valuation_eq_3 base_valuation w' H, map_one]
      simpa using L_strict_mono_on_Z (satisfies_Z_3 base_valuation morphism_evaluation_at_points b) property_Z_holds_at_one hem
    rw [if_pos hr1_witness]
    have hpos : 0 < term_qmmesj base_valuation b * pair_sup D base_valuation b := lt_of_le_of_lt zero_le r1
    refine ⟨?_, ?_⟩
    · apply L_lt_implies_lt
      rw [L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_2 base_valuation w' H, map_mul, L_invariant_under_valuation_eq_3 base_valuation w' H, L_invariant_under_valuation_eq_2 base_valuation w' H, ← map_mul]
      exact L_strict_mono_on_Z (satisfies_Z_valuation_monotone_map_and_property_z_2 base_valuation morphism_evaluation_at_points b) (mul_zero_valuation_int_part_algebraic_laws (satisfies_Z_3 base_valuation morphism_evaluation_at_points b) (satisfies_Z_4 base_valuation morphism_evaluation_at_points b)) r1
    · have hm : extended_model D base_valuation δ' b 2 < term_qmmesj base_valuation b * pair_sup D base_valuation b := by
        refine lt_of_le_of_lt (index2_perturbation_bound base_valuation δ0 δ' φ hc b hn) (max_lt r2 ?_)
        rw [max_eq_left r1.le]
        exact mul_lt_of_lt_one_left hpos z_sub_x_ne_zero
      apply L_lt_implies_lt
      rw [L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 base_valuation w' H, map_mul, L_invariant_under_valuation_eq_3 base_valuation w' H, L_invariant_under_valuation_eq_2 base_valuation w' H, ← map_mul]
      exact L_strict_mono_on_Z (component_satisfies_Z base_valuation morphism_evaluation_at_points δ' b 2) (mul_zero_valuation_int_part_algebraic_laws (satisfies_Z_3 base_valuation morphism_evaluation_at_points b) (satisfies_Z_4 base_valuation morphism_evaluation_at_points b)) hm
  · obtain ⟨sum_three_permuted_u_equals_one, r1, r2, real_inequality_convexity⟩ := R
    have e1 : term_qmmesj base_valuation b = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp hem)
    have hep : 0 < pair_sup D base_valuation b := lt_of_le_of_lt zero_le r2
    have hjm : def_valuation_family_main_theorem_8 D base_valuation δ' b < pair_sup D base_valuation b :=
      lt_of_le_of_lt (perturbation_bound_valuation_monotone_map_and_property_z_3 base_valuation δ0 δ' φ hc b hn) (max_lt real_inequality_convexity (mul_lt_of_lt_one_left hep z_sub_x_ne_zero))
    have h_l_eq_one : L (term_qmmesj w' b) = 1 := by rw [L_invariant_under_valuation_eq_3 base_valuation w' H, e1, map_one]
    have h_l_eq_one_2 : L (term_qmmesj w' (swap_last_two b)) = 1 := by rw [L_invariant_under_valuation_eq_3 base_valuation w' H, sum_three_permuted_u_equals_one, map_one]
    have h_l_lt : L (cross_pair_norm D w' b) < L (pair_sup D w' b) := by
      rw [L_invariant_under_valuation_eq_4 base_valuation w' H, L_invariant_under_valuation_eq_2 base_valuation w' H]; exact L_strict_mono_on_Z (satisfies_Z_5 base_valuation morphism_evaluation_at_points b) (satisfies_Z_4 base_valuation morphism_evaluation_at_points b) r2
    have h_ratio_lt_range : L (def_valuation_family_main_theorem_8 D w' δ' b) < L (pair_sup D w' b) := by
      rw [L_invariant_under_valuation_swap base_valuation w' H, L_invariant_under_valuation_eq_2 base_valuation w' H]; exact L_strict_mono_on_Z (satisfies_Z_valuation_monotone_map_and_property_z_3 base_valuation morphism_evaluation_at_points δ' b) (satisfies_Z_4 base_valuation morphism_evaluation_at_points b) hjm
    have h_l_monotone_bound : L (def_valuation_family_main_theorem_6 D w' b) ≤ L (cross_pair_norm D w' b) := map_L_is_monotone (le_2 w' b)
    have l_monotone_bound : L (extended_model D w' δ' b 2) ≤ L (def_valuation_family_main_theorem_8 D w' δ' b) := map_L_is_monotone (le_valuation_monotone_map_and_property_z w' δ' b 2)
    by_cases hb1 : term_qmmesj w' b < 1
    · left; unfold def_valuation_family_main_theorem_9; rw [if_pos hb1]
      constructor
      · apply L_lt_implies_lt; rw [map_mul, h_l_eq_one, one_mul]; exact lt_of_le_of_lt h_l_monotone_bound h_l_lt
      · apply L_lt_implies_lt; rw [map_mul, h_l_eq_one, one_mul]; exact lt_of_le_of_lt l_monotone_bound h_ratio_lt_range
    · by_cases hx1 : term_qmmesj w' (swap_last_two b) = 1
      · left; unfold def_valuation_family_main_theorem_9; rw [if_neg hb1]
        refine ⟨hx1, ?_, L_lt_implies_lt h_l_lt, L_lt_implies_lt h_ratio_lt_range⟩
        apply L_lt_implies_lt
        rw [L_invariant_under_valuation_eq_5 base_valuation w' H, map_one]
        simpa using L_strict_mono_on_Z (satisfies_Z base_valuation morphism_evaluation_at_points b) property_Z_holds_at_one r1
      · right
        refine ⟨hem, ?_⟩
        have hx : term_qmmesj w' (swap_last_two b) < 1 := lt_of_le_of_ne (le_one_valuation_monotone_map_and_property_z _ _) hx1
        unfold def_valuation_family_main_theorem_9; rw [if_pos hx, f_invariant_under_cyclic_shift]
        constructor
        · apply L_lt_implies_lt; rw [map_mul, h_l_eq_one_2, one_mul]
          exact lt_of_le_of_lt (map_L_is_monotone (shifted_le w' b)) h_l_lt
        · apply L_lt_implies_lt; rw [map_mul, h_l_eq_one_2, one_mul, shift_index2_eq_index0]
          exact lt_of_le_of_lt (map_L_is_monotone (le_valuation_monotone_map_and_property_z w' δ' b 0)) h_ratio_lt_range

end

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

lemma respects_L {x y : Γ} (h : L x = L y) : log_cubed_bound x = log_cubed_bound y := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => rfl
    | coe v => exact absurd (L_eq_zero_iff_eq_zero.mp (by rw [← h, map_zero])) WithZero.coe_ne_zero
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (L_eq_zero_iff_eq_zero.mp (by rw [h, map_zero])) WithZero.coe_ne_zero
    | coe v =>
      simp only [fst_valuation_map, WithZero.map'_coe, WithZero.coe_inj] at h
      simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
      exact congrArg Multiplicative.toAdd h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma negation_shift (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    permuted_b a ζ (i, !s) = swap_last_two (permuted_b a ζ (i, s)) := by
  cases s
  · rfl
  · simp only [permuted_b, conditional_swap, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [swap_involution_valuation_group_fundamental]

lemma shift_index_valuation_monotone_map_and_property_z (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    scaled_cross_difference D δ (swap_last_two b) k = scaled_cross_difference D δ b (σ k) := by
  fin_cases k <;> simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, swap_last_two, Fin.succAbove, σ] <;> ring_nf <;>
    try simp

lemma invariant_under_cyclic_shift_valuation_monotone_map_and_property_z (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    def_valuation_family_main_theorem_8 D w δ (swap_last_two b) = def_valuation_family_main_theorem_8 D w δ b := by
  have e : ∀ k, extended_model D w δ (swap_last_two b) k = extended_model D w δ b (σ k) := by
    intro k; unfold extended_model; rw [shift_index_valuation_monotone_map_and_property_z, norm_shift_invariant]
  unfold def_valuation_family_main_theorem_8
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact le_valuation_monotone_map_and_property_z w δ b _
  · exact Finset.sup_le fun k _ => by
      rw [← sigma_involution k, ← e]; exact le_valuation_monotone_map_and_property_z w δ (swap_last_two b) _

lemma o_invariant_under_cyclic_shift (w : Valuation F Γ) (b : Fin 4 → F) : cross_pair_norm D w (swap_last_two b) = cross_pair_norm D w b := by
  unfold cross_pair_norm; rw [norm_shift_invariant, under_valuation_monotone_map_and_property_z, under_valuation_monotone_map_and_property_z, max_comm]; rfl

lemma invariant_under_permutation (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    term_ajacic w (swap_last_two b) = term_ajacic w b := by
  unfold term_ajacic; rw [norm_shift_invariant]
  congr 2
  unfold diff_eighth_powers
  simp only [eq_sigma_reindex]
  change b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination -hb

lemma preserved_under_cyclic_shift_valuation_monotone_map_and_property_z (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (R : def_valuation_family_main_theorem_9 D w δ b) (hem : ¬ term_qmmesj w b < 1) :
    def_valuation_family_main_theorem_9 D w δ (swap_last_two b) := by
  unfold def_valuation_family_main_theorem_9 at R ⊢
  rw [if_neg hem] at R
  obtain ⟨sum_three_permuted_u_equals_one, r1, r2, real_inequality_convexity⟩ := R
  rw [if_neg (by rw [sum_three_permuted_u_equals_one]; exact lt_irrefl 1), swap_involution_valuation_group_fundamental, invariant_under_permutation w b hb, o_invariant_under_cyclic_shift,
    f_invariant_under_cyclic_shift, invariant_under_cyclic_shift_valuation_monotone_map_and_property_z]
  exact ⟨le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp hem), r1, r2, real_inequality_convexity⟩

lemma ne_zero_of_norm_pos (w : Valuation F Γ) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) : cross_pair_norm D w b ≠ 0 := by
  unfold cross_pair_norm
  refine div_ne_zero ?_ (pow_ne_zero _ (norm_nonzero_of_nonzero w b hs.ne))
  intro h
  have := le_max_left (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3))
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) this

lemma nonzero_under_nondeg_valuation_monotone_map_and_property_z_2 (w : Valuation F Γ) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) : def_valuation_family_main_theorem_6 D w b ≠ 0 := by
  unfold def_valuation_family_main_theorem_6
  refine div_ne_zero ?_ (pow_ne_zero _ (norm_nonzero_of_nonzero w b hs.ne))
  rw [Ne, Valuation.zero_iff]; exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)

lemma nonzero_under_nondeg (w : Valuation F Γ) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) : pair_sup D w b ≠ 0 := by
  intro h
  have := bounded_by_norm_times (D := D) w b (norm_nonzero_of_nonzero w b hs.ne) 0 1
  rw [h, zero_mul, le_zero_iff, Valuation.zero_iff] at this
  exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) this

lemma nonzero_under_nondeg_valuation_monotone_map_and_property_z_3 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) :
    def_valuation_family_main_theorem_10 D w δ b ≠ 0 := by
  have h : (cross_pair_norm D w b * pair_sup D w b) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (ne_zero_of_norm_pos w b hs) (nonzero_under_nondeg w b hs))
  have hle : (cross_pair_norm D w b * pair_sup D w b) ^ 2 ≤ def_valuation_family_main_theorem_10 D w δ b := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_left _ _) (le_max_left _ _)
  intro h0
  rw [h0, le_zero_iff] at hle
  exact h hle

lemma nonzero_under_nondeg_valuation_monotone_map_and_property_z_4 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (ha : sub_equiv_inductive D a)
    (hs : ∀ q, sub_equiv_inductive D (permuted_b a ζ q)) : case_split_max_value D w δ a ζ ≠ 0 := by
  unfold case_split_max_value
  split_ifs with h1 h2
  · exact nonzero_under_nondeg_valuation_monotone_map_and_property_z_3 w δ _ (hs _)
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (mul_ne_zero (nonzero_under_nondeg_valuation_monotone_map_and_property_z_2 w _ (hs _)) (nonzero_under_nondeg w a ha))
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (nonzero_under_nondeg w a ha)

end

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

def inner_case_equality : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool),
  z ^ 8 = -1 → sub_equiv_inductive D a → uniform_shift_bound_section_bundle_quotient → Choice →
  def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) → def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) →
  term_ajacic (S.w d) (permuted_b a (algebraMap K F z) q) < term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) ^ 8 →
  log_cubed_bound (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) =
    log_cubed_bound (def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))

def outer_case_no_solution_equality : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → sub_equiv_inductive D a → uniform_shift_bound_section_bundle_quotient → Choice →
  (¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) →
  log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z))

theorem reduce (hI : inner_case_equality) (hO : outer_case_no_solution_equality) : implies_valuation_invariance_under_perm := by
  intro polynomial_evaluation_main_result hC K F _ _ _ _ _ D S a z X hz ha
  show _ ∧ _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ d g, L (S.w d g) = L (S.base_valuation g) := fun d g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : ∀ d, S.w d 2 < 1 := fun d => L_lt_implies_lt (by
    rw [H d, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  have valuation_compat_2 := hC K F D S.base_valuation S.δ0 a (algebraMap K F z) h2 S.alpha_idempotent_on_projection hζ ha
  have h_finrank_bound_2 := fun d => hC K F D (S.w d) (S.δ d) a (algebraMap K F z) (h_derivation_kernel d) (S.ap d) hζ ha
  have hs : ∀ q, sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := fun q => (valuation_compat_2 q).1
  have hcomp : ∀ d, ∃ φ : F, ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro d
    obtain ⟨φ, hφ⟩ := S.compat d
    exact ⟨φ, fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this⟩
  refine ⟨nonzero_under_nondeg_valuation_monotone_map_and_property_z_4 _ _ a _ ha hs, fun d => ⟨nonzero_under_nondeg_valuation_monotone_map_and_property_z_4 _ _ a _ ha hs, ?_, ?_⟩⟩
  · obtain ⟨φ, hc⟩ := hcomp d
    have key : ∀ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) →
        def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) →
        log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) =
          log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
      intro q sum_three_permuted_u_equals_one reindex_multiset_element
      rw [((h_finrank_bound_2 d) q).2 reindex_multiset_element |>.1, (valuation_compat_2 q).2 sum_three_permuted_u_equals_one |>.1]
      by_cases hnb :
          term_ajacic (S.w d) (permuted_b a (algebraMap K F z) q) < term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) ^ 8
      · exact hI K F D S a z d q hz ha polynomial_evaluation_main_result hC sum_three_permuted_u_equals_one reindex_multiset_element hnb
      · have hnab_bound :
            ¬ term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) q) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 8 := by
          intro h
          apply hnb
          apply L_lt_implies_lt
          rw [L_invariant_under_valuation_eq_5 _ _ (H d), map_pow, L_invariant_under_valuation_eq_3 _ _ (H d), ← map_pow]
          exact L_strict_mono_on_Z (satisfies_Z _ morphism_evaluation_at_points _) (Z_pow (satisfies_Z_3 _ morphism_evaluation_at_points _) 8) h
        apply respects_L
        unfold def_valuation_family_main_theorem_10
        rw [if_neg hnb, if_neg hnab_bound]
        simp only [L_preserves_max, map_pow, map_mul, map_zero, L_invariant_under_valuation_eq_4 _ _ (H d), L_invariant_under_valuation_eq_2 _ _ (H d),
          L_invariant_under_valuation_eq _ _ (H d)]
    by_cases hR : ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := hR
      rcases valuation_comparison S.base_valuation (S.w d) S.δ0 (S.δ d) φ morphism_evaluation_at_points (H d) hc h2 _ (hs _).ne hq with h1 | ⟨hem, h1⟩
      · exact key _ hq h1
      · have hq' : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) (i, !s)) := by
          rw [negation_shift]; exact preserved_under_cyclic_shift_valuation_monotone_map_and_property_z _ _ _ (hs _).eq hq hem
        have h_coeff_eq_9 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, !s)) := by
          rw [negation_shift]; exact h1
        exact key _ hq' h_coeff_eq_9
    · exact hO K F D S a z d hz ha polynomial_evaluation_main_result hC hR
  · rintro i ⟨s, hs0⟩
    obtain ⟨φ, hc⟩ := hcomp d
    rcases valuation_comparison S.base_valuation (S.w d) S.δ0 (S.δ d) φ morphism_evaluation_at_points (H d) hc h2 _ (hs _).ne hs0 with h1 | ⟨_, h1⟩
    · exact ⟨s, h1⟩
    · exact ⟨!s, by rw [negation_shift]; exact h1⟩

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

def outer_case_with_solution_equality : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → sub_equiv_inductive D a → uniform_shift_bound_section_bundle_quotient → Choice →
  (¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) →
  (∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) →
  log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z))

def pair_withbot : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → sub_equiv_inductive D a → uniform_shift_bound_section_bundle_quotient → Choice →
  (¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) →
  (¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) →
  (∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) →
  log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma max_invariant_under_delta_change (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F)
    (hn : norm_sup w a ≠ 0) : max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ' a) = max (pair_sup D w a) (def_valuation_family_main_theorem_8 D w δ a) := by
  have z_sub_x_ne_zero : w 8 ≤ 1 := (w2_lt_one_implies_w8_lt_one w h2).le
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have hle : ∀ x y : Γ, x ≤ max y (w 8 * pair_sup D w a) → max (pair_sup D w a) x ≤ max (pair_sup D w a) y := by
    intro x y h
    refine max_le (le_max_left _ _) (le_trans h (max_le (le_max_right _ _) ?_))
    exact le_trans (mul_le_of_le_one_left zero_le z_sub_x_ne_zero) (le_max_left _ _)
  exact le_antisymm (hle _ _ (perturbation_bound_valuation_monotone_map_and_property_z_3 w δ δ' φ hc a hn)) (hle _ _ (perturbation_bound_valuation_monotone_map_and_property_z_3 w δ' δ (-φ) hc' a hn))

end

theorem outer_case_from_subcases (hR : outer_case_with_solution_equality) (hC : pair_withbot) : outer_case_no_solution_equality := by
  intro K F _ _ _ _ _ D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg
  by_cases h_has_fderiv_2 : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)
  · exact hR K F D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2
  by_cases disc_formula : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1
  · exact hC K F D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2 disc_formula
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h_e_eq_zero : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 := by
    rintro ⟨q, hq⟩
    apply disc_formula
    refine ⟨q, L_lt_implies_lt ?_⟩
    rw [L_invariant_under_valuation_eq_3 _ _ H, map_one]
    simpa using L_strict_mono_on_Z (satisfies_Z_3 _ morphism_evaluation_at_points _) property_Z_holds_at_one hq
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  unfold case_split_max_value
  rw [dif_neg h_has_fderiv_2, dif_neg disc_formula, dif_neg r_nonneg, dif_neg h_e_eq_zero]
  apply respects_L
  rw [map_pow, map_pow, L_preserves_max, L_preserves_max, L_invariant_under_valuation_eq_2 _ _ H, L_invariant_under_valuation_swap _ _ H, ← L_preserves_max, ← L_preserves_max,
    max_invariant_under_delta_change S.base_valuation S.δ0 (S.δ d) φ hc h2 a (norm_nonzero_of_nonzero _ a ha.ne)]

theorem main_result_with_three_hypotheses_valuation_monotone_map_and_property_z (hI : inner_case_equality) (hR : outer_case_with_solution_equality) (hC : pair_withbot) : implies_valuation_invariance_under_perm := reduce hI (outer_case_from_subcases hR hC)

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

lemma max_valuation_of_four_elements_expansion (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (max_le (valuation_le w b 0) (valuation_le w b 1)) (max_le (valuation_le w b 2) (valuation_le w b 3))

def P : Fin 3 × Bool → Fin 4 × Fin 4
  | (0, false) => (0, 1) | (0, true) => (2, 3) | (1, false) => (0, 2) | (1, true) => (1, 3)
  | (2, false) => (0, 3) | (2, true) => (2, 1)

lemma valuation_invariant_under_specific_transform (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) :
    norm_sup w (permuted_b a ζ q) = norm_sup w a := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  obtain ⟨i, s⟩ := q
  rw [max_valuation_of_four_elements_expansion, max_valuation_of_four_elements_expansion]
  fin_cases i <;> cases s <;>
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, h1, max_comm, max_left_comm]

lemma lt_one_iff_pair_below_max (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hn : norm_sup w a ≠ 0)
    (q : Fin 3 × Bool) :
    term_qmmesj w (permuted_b a ζ q) < 1 ↔ w (a (P q).1) < norm_sup w a ∧ w (a (P q).2) < norm_sup w a := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  unfold term_qmmesj
  rw [valuation_invariant_under_specific_transform w a ζ hζ, div_lt_one₀ (zero_lt_iff.mpr hn), max_lt_iff]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, h1, P]

lemma fin4_pigeonhole (i j k l m : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i)
    (hlj : l ≠ j) (hlk : l ≠ k) (hm : m ≠ l) : m = i ∨ m = j ∨ m = k := by
  revert i j k l m; decide

lemma main_comparison (w : Valuation F Γ) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hn : norm_sup w a ≠ 0) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : w (a i) < norm_sup w a) (h2 : w (a j) < norm_sup w a) (h3 : w (a k) < norm_sup w a) : False := by
  have hl : ∃ l, w (a l) = norm_sup w a ∧ ∀ m, m ≠ l → w (a m) < norm_sup w a := by
    have hex := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (fun i => w (a i))
    obtain ⟨l, -, hl⟩ := hex
    refine ⟨l, hl.symm, fun m hm => ?_⟩
    have hli : l ≠ i := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h1)
    have hlj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h2)
    have hlk : l ≠ k := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h3)
    have : m = i ∨ m = j ∨ m = k := fin4_pigeonhole i j k l m hij hik hjk hli hlj hlk hm
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨l, hl, hm⟩ := hl
  have p : ∀ m, m ≠ l → w (a m ^ 8) < norm_sup w a ^ 8 := fun m h => by
    rw [map_pow]; exact pow_lt_pow_left₀ (hm m h) zero_le (by norm_num)
  have h_ten_pow_le : w (a l ^ 8) = norm_sup w a ^ 8 := by rw [map_pow, hl]
  fin_cases l
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 3 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 3 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at h_ten_pow_le
    rw [← e, h_ten_pow_le] at this; exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 2 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 2 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at h_ten_pow_le
    rw [← e, h_ten_pow_le] at this; exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 1 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 1 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at h_ten_pow_le
    rw [← e, h_ten_pow_le] at this; exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 0 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 0 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at h_ten_pow_le
    rw [← e, h_ten_pow_le] at this; exact lt_irrefl _ this

lemma unique_small_index_pair (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : norm_sup w a ≠ 0) (q q' : Fin 3 × Bool)
    (h : term_qmmesj w (permuted_b a ζ q) < 1) (h' : term_qmmesj w (permuted_b a ζ q') < 1) : q = q' := by
  rw [lt_one_iff_pair_below_max w a ζ hζ hn] at h h'
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;> simp only [P] at h1 h2 h3 h4 <;>
    first
    | rfl
    | exact (main_comparison w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h3).elim
    | exact (main_comparison w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h3 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h2 h3 h4).elim

end

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma valuation_eq_case_2_false (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (pairwise_wronskian D (permuted_b a ζ (2, false)) 0 1) = w (pairwise_wronskian D a 0 3) := by
  have e : pairwise_wronskian D (permuted_b a ζ (2, false)) 0 1 = ζ * pairwise_wronskian D a 0 3 := by
    simp [pairwise_wronskian, permuted_b, conditional_swap, flat_case_split, Derivation.leibniz, hD]; ring
  rw [e, map_mul, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ, one_mul]

lemma valuation_eq_case_2_true (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (pairwise_wronskian D (permuted_b a ζ (2, true)) 0 1) = w (pairwise_wronskian D a 2 1) := by
  have e : pairwise_wronskian D (permuted_b a ζ (2, true)) 0 1 = ζ * pairwise_wronskian D a 2 1 := by
    simp [pairwise_wronskian, permuted_b, conditional_swap, flat_case_split, swap_last_two, Derivation.leibniz, hD]; ring
  rw [e, map_mul, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ, one_mul]

lemma valuation_eq_all_cases (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : w (pairwise_wronskian D (permuted_b a ζ q) 0 1) = w (pairwise_wronskian D a (P q).1 (P q).2) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  all_goals first
    | (simp [pairwise_wronskian, permuted_b, conditional_swap, flat_case_split, swap_last_two, P]; done)
    | exact valuation_eq_case_2_false w a ζ hζ hD
    | exact valuation_eq_case_2_true w a ζ hζ hD

lemma bound_by (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : norm_sup w a ≠ 0) (q : Fin 3 × Bool) : def_valuation_family_main_theorem_6 D w (permuted_b a ζ q) ≤ pair_sup D w a := by
  unfold def_valuation_family_main_theorem_6
  rw [valuation_invariant_under_specific_transform w a ζ hζ, valuation_eq_all_cases w a ζ hζ hD, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact bounded_by_norm_times w a hn _ _

lemma max_valuation_equality {X m m' E : Γ} (h1 : m' ≤ max m E) (h2 : m ≤ max m' E) (hE : E ^ 2 ≤ X) :
    max X (m' ^ 2) = max X (m ^ 2) := by
  have one : ∀ x y : Γ, y ≤ max x E → max X (y ^ 2) ≤ max X (x ^ 2) := by
    intro x y h
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp h with h | h
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
    · exact le_trans (le_trans (pow_le_pow_left₀ zero_le h 2) hE) (le_max_left _ _)
  exact le_antisymm (one _ _ h1) (one _ _ h2)

lemma max_product_sq_invariant_under_approximation (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : norm_sup w a ≠ 0) (q : Fin 3 × Bool)
    (hs : sub_equiv_inductive D (permuted_b a ζ q)) (he : term_qmmesj w (permuted_b a ζ q) < 1) (hR : ¬ def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q)) :
    max (def_valuation_family_main_theorem_6 D w (permuted_b a ζ q) * pair_sup D w a) (extended_model D w δ' (permuted_b a ζ q) 2 ^ 2) =
      max (def_valuation_family_main_theorem_6 D w (permuted_b a ζ q) * pair_sup D w a) (extended_model D w δ (permuted_b a ζ q) 2 ^ 2) := by
  set c := permuted_b a ζ q
  have hnc : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have e1 := index2_perturbation_bound w δ δ' φ hc c hnc
  have e2 := index2_perturbation_bound w δ' δ (-φ) hc' c hnc
  have z_sub_x_ne_zero := w2_lt_one_implies_w8_lt_one w h2
  unfold def_valuation_family_main_theorem_9 at hR
  rw [if_pos he, not_and_or, not_lt, not_lt] at hR
  rcases le_or_gt (term_qmmesj w c * pair_sup D w c) (def_valuation_family_main_theorem_6 D w c) with hA | hB
  · rw [max_eq_right hA] at e1 e2
    refine max_valuation_equality e1 e2 ?_
    calc (w 8 * def_valuation_family_main_theorem_6 D w c) ^ 2 ≤ def_valuation_family_main_theorem_6 D w c ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le z_sub_x_ne_zero.le) 2
      _ = def_valuation_family_main_theorem_6 D w c * def_valuation_family_main_theorem_6 D w c := sq _
      _ ≤ def_valuation_family_main_theorem_6 D w c * pair_sup D w a := mul_le_mul_right (bound_by w a ζ hζ hD hn q) _
  · rw [max_eq_left hB.le] at e1 e2
    have hpos : 0 < term_qmmesj w c * pair_sup D w c := lt_of_le_of_lt zero_le hB
    have hm0 : term_qmmesj w c * pair_sup D w c ≤ extended_model D w δ c 2 := by
      rcases hR with h | h
      · exact absurd h (not_le.mpr hB)
      · exact h
    have hE : w 8 * (term_qmmesj w c * pair_sup D w c) < extended_model D w δ c 2 :=
      lt_of_lt_of_le (mul_lt_of_lt_one_left hpos z_sub_x_ne_zero) hm0
    have hle : extended_model D w δ c 2 ≤ extended_model D w δ' c 2 := by
      rcases le_max_iff.mp e2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hE)
    have independent_on_Z : extended_model D w δ' c 2 ≤ extended_model D w δ c 2 := le_trans e1 (max_le le_rfl hE.le)
    rw [le_antisymm independent_on_Z hle]

end

lemma L_invariant_under_valuation_change {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a c : Fin 4 → F) :
    L (max (def_valuation_family_main_theorem_6 D w' c * pair_sup D w' a) (extended_model D w' δ c 2 ^ 2) ^ 2) =
      L (max (def_valuation_family_main_theorem_6 D w c * pair_sup D w a) (extended_model D w δ c 2 ^ 2) ^ 2) := by
  simp only [map_pow, L_preserves_max, map_mul, L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_2 w w' H, L_invariant_under_valuation_eq_2 w w' H, L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 w w' H]

def flat_bound_and_valuation_inequality : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → sub_equiv_inductive D a → uniform_shift_bound_section_bundle_quotient → Choice →
  (¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) →
  (¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) →
  (¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) →
  (∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) →
  log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z))

theorem valuation_hypothesis_implies (hV : flat_bound_and_valuation_inequality) : pair_withbot := by
  intro K F _ _ _ _ _ D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2 disc_formula
  by_cases h_e_eq_zero : ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1
  swap
  · exact hV K F D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2 h_e_eq_zero disc_formula
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by
    rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  have hs : ∀ q, sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := fun q =>
    (h_module_ext K F D S.base_valuation S.δ0 a _ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have zero_character_bounded_denominator := h_e_eq_zero.choose_spec
  have h_fourth_component_2 := disc_formula.choose_spec
  have prod_pow_lt_one : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) h_e_eq_zero.choose) < 1 := by
    apply L_lt_implies_lt
    rw [L_invariant_under_valuation_eq_3 _ _ H, map_one]
    simpa using L_strict_mono_on_Z (satisfies_Z_3 _ morphism_evaluation_at_points _) property_Z_holds_at_one zero_character_bounded_denominator
  have heq : disc_formula.choose = h_e_eq_zero.choose :=
    unique_small_index_pair (S.w d) a _ hζ ha.eq (norm_nonzero_of_nonzero _ a ha.ne) _ _ h_fourth_component_2 prod_pow_lt_one
  unfold case_split_max_value
  rw [dif_neg h_has_fderiv_2, dif_pos disc_formula, dif_neg r_nonneg, dif_pos h_e_eq_zero, heq]
  apply respects_L
  rw [L_invariant_under_valuation_change S.base_valuation (S.w d) H,
    max_product_sq_invariant_under_approximation S.base_valuation S.δ0 (S.δ d) φ hc h2 a _ hζ hD (norm_nonzero_of_nonzero _ a ha.ne) _ (hs _) zero_character_bounded_denominator
    (fun h => r_nonneg ⟨_, h⟩)]

theorem combined_three_hypotheses_implies_conclusion (hI : inner_case_equality) (hR : outer_case_with_solution_equality) (hV : flat_bound_and_valuation_inequality) : implies_valuation_invariance_under_perm := main_result_with_three_hypotheses_valuation_monotone_map_and_property_z hI hR (valuation_hypothesis_implies hV)

end valuation_monotone_map_and_property_z

namespace valuation_monotone_map_and_property_z

local notation "L" => fst_valuation_map

lemma valuation_equality_from_nonarchimedean_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (hr : def_valuation_family_main_theorem_9 D w δ c)
    (hnb : term_ajacic w c < term_qmmesj w c ^ 8) : w (c 0) = w (c 1) ∧ w (c 3) = norm_sup w c := by
  have hN := norm_nonzero_of_nonzero w c hs.ne
  have h_intro_14 : 0 < norm_sup w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have kronecker_idx_lt : w (diff_eighth_powers c) < norm_sup w c ^ 8 := by
    have h1 : term_ajacic w c < 1 := lt_of_lt_of_le hnb (pow_le_one₀ zero_le (le_one_valuation_monotone_map_and_property_z w c))
    unfold term_ajacic at h1; rwa [div_lt_one₀ h_intro_14] at h1
  have height_zero_one_bound : w (c 0) = w (c 1) := by
    by_contra kernel_nonzero_3
    have key : w (diff_eighth_powers c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold diff_eighth_powers
      rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    have : term_ajacic w c = term_qmmesj w c ^ 8 := by unfold term_ajacic term_qmmesj; rw [key, div_pow]
    exact absurd this (ne_of_lt hnb)
  have hm : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    unfold def_valuation_family_main_theorem_9 at hr
    split_ifs at hr with hem
    · have h4 := max_valuation_of_four_elements_expansion w c
      have hlt : max (w (c 0)) (w (c 1)) < norm_sup w c := by
        unfold term_qmmesj at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hN)] at hem
      apply le_antisymm (max_le (valuation_le w c 2) (valuation_le w c 3))
      rw [h4] at hlt ⊢
      rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
    · have h1 := hr.1
      unfold term_qmmesj at h1
      rw [norm_shift_invariant, div_eq_one_iff_eq hN] at h1
      simpa [swap_last_two] using h1
  have h23 : w (c 2) = w (c 3) := by
    by_contra kernel_nonzero_3
    have e : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by unfold diff_eighth_powers; linear_combination hs.eq
    have key : w (diff_eighth_powers c) = norm_sup w c ^ 8 := by
      rw [e, ← hm]
      rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    exact absurd key (ne_of_lt kronecker_idx_lt)
  refine ⟨height_zero_one_bound, ?_⟩
  rw [← hm, h23, max_self]

lemma difference_of_opaque_expressions_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (p r : F) (hc : ∀ i, c i ≠ 0)
    (hbe : diff_eighth_powers c ≠ 0) (h2 : (2 : F) ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    def_valuation_family_main_theorem_3 D δ' c - def_valuation_family_main_theorem_3 D δ c =
      diff_eighth_powers c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (pairwise_wronskian D c 3 1 / p) ^ 2 *
        ((δ' (diff_eighth_powers c / c 3 ^ 8) - δ (diff_eighth_powers c / c 3 ^ 8) - φ * D (diff_eighth_powers c / c 3 ^ 8)) /
          (2 * (diff_eighth_powers c / c 3 ^ 8))) -
      8 * ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) *
        (diff_eighth_powers c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (pairwise_wronskian D c 3 1 / p) ^ 2 -
          pairwise_wronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (pairwise_wronskian D c 0 1 / r)) *
            (r / c 3 ^ 2 * (p / c 3 ^ 2))) := by
  have z_sub_x_ne_zero : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := fun x => by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have h_divisor_exists : D (c 1 / c 3) = (c 3 * D (c 1) - c 1 * D (c 3)) / c 3 ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have d_index_one_eq : D (diff_eighth_powers c) = 8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1) := by
    unfold diff_eighth_powers; rw [map_sub, z_sub_x_ne_zero, z_sub_x_ne_zero]
  have h_remaining_6 : D (diff_eighth_powers c / c 3 ^ 8) = (c 3 ^ 8 * (8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1)) -
      diff_eighth_powers c * (8 * c 3 ^ 7 * D (c 3))) / (c 3 ^ 8) ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [d_index_one_eq, z_sub_x_ne_zero]
    field_simp
  unfold def_valuation_family_main_theorem_3 symbol lam
  rw [h_remaining_6, h_divisor_exists]
  generalize δ' (diff_eighth_powers c / c 3 ^ 8) = x1
  generalize δ (diff_eighth_powers c / c 3 ^ 8) = C0prime_lower_bound
  generalize δ' (c 1 / c 3) = n0_cubed_le_n
  generalize δ (c 1 / c 3) = delta_le_v0_times_2T
  have h_b_e_scaling : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := hbe
  unfold diff_eighth_powers pairwise_wronskian
  field_simp
  ring

theorem order_two_derivation_weight_bound_and_ordering {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hs : sub_equiv_inductive D c) (hr : def_valuation_family_main_theorem_9 D w δ c)
    (hnb : term_ajacic w c < term_qmmesj w c ^ 8) :
    w (def_valuation_family_main_theorem_3 D δ' c - def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c) := by
  by_cases h_pow_le_pow_6 : (2 : F) = 0
  · have e : ∀ d : F → F, def_valuation_family_main_theorem_3 D d c = 0 := fun d => by simp [def_valuation_family_main_theorem_3, h_pow_le_pow_6]
    rw [e δ', e δ, sub_zero, map_zero, zero_pow two_ne_zero]; exact zero_le
  have kernel_nonzero_3 := hs.ne
  have hbe : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hw0 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => by rw [Ne, Valuation.zero_iff]; exact hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.mpr (hw0 hx)
  obtain ⟨height_zero_one_bound, h3⟩ := valuation_equality_from_nonarchimedean_bound D w δ c hs hr hnb
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (pairwise_wronskian D c q.1 q.2))
  have p_is_maximal : ∀ i j, w (pairwise_wronskian D c i j) ≤ w (pairwise_wronskian D c q.1 q.2) := fun i j => by
    rw [← hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  set p := pairwise_wronskian D c q.1 q.2 with poly_map_exists
  have h_lc_nonzero : w (pairwise_wronskian D c 0 1) ≠ 0 := hw0 (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))
  have hp0 : p ≠ 0 := by
    intro h
    have := p_is_maximal 0 1
    rw [h, map_zero, le_zero_iff] at this
    exact h_lc_nonzero this
  obtain ⟨r, hrv⟩ : ∃ r, w r = max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) := by
    rcases le_total (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have h_r_in_interval : w (pairwise_wronskian D c 0 1) ≤ w r := hrv ▸ le_max_left _ _
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero, le_zero_iff] at h_r_in_interval
    exact h_lc_nonzero h_r_in_interval
  have hem : term_qmmesj w c = w (c 1 / c 3) := by unfold term_qmmesj; rw [height_zero_one_bound, max_self, map_div₀, h3]
  have counting_eq_div : term_ajacic w c = w (diff_eighth_powers c / c 3 ^ 8) := by unfold term_ajacic; rw [map_div₀, map_pow, h3]
  have poly_range_eq_3 : pair_sup D w c = w (p / c 3 ^ 2) := by unfold pair_sup; rw [hq, map_div₀, map_pow, h3]
  have h_admissible_eq : cross_pair_norm D w c = w (r / c 3 ^ 2) := by unfold cross_pair_norm; rw [← hrv, map_div₀, map_pow, h3]
  set A := r / c 3 ^ 2 * (p / c 3 ^ 2) with ha_def_2
  set B := diff_eighth_powers c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 with b_def
  have exp8_lower_bound : w 8 ≤ 1 := (w2_lt_one_implies_w8_lt_one w h2).le
  have hs1 : w (pairwise_wronskian D c 3 1 / p) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos hp0)]; exact p_is_maximal 3 1
  have h13 : w (c 1 / c 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (kernel_nonzero_3 3)), h3]; exact valuation_le w c 1
  have height_eq_one_when_in_ring : w ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (pairwise_wronskian D c 0 1 / r)) ≤ 1 := by
    rw [map_mul, map_mul, map_pow, map_div₀, height_zero_one_bound, div_self (hw0 (kernel_nonzero_3 1)), one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' h13 (by rw [map_div₀, div_le_one₀ (hpos hr0)]; exact h_r_in_interval)
      _ = 1 := one_mul 1
  have hG : diff_eighth_powers c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (kernel_nonzero_3 3))
  have hH : c 1 / c 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have hu1 : w ((δ' (diff_eighth_powers c / c 3 ^ 8) - δ (diff_eighth_powers c / c 3 ^ 8) - φ * D (diff_eighth_powers c / c 3 ^ 8)) /
      (2 * (diff_eighth_powers c / c 3 ^ 8))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero h_pow_le_pow_6 hG)), map_mul]; exact hc _
  have hu2 : w ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero h_pow_le_pow_6 hH)), map_mul]; exact hc _
  have hBs : w (B * (pairwise_wronskian D c 3 1 / p) ^ 2) ≤ w B := by
    rw [map_mul, map_pow]
    calc _ ≤ w B * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hs1)
      _ = w B := mul_one _
  have hAs : w (pairwise_wronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (pairwise_wronskian D c 0 1 / r)) * A) ≤ w A := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * 1 * w A := mul_le_mul' (mul_le_mul' hs1 height_eq_one_when_in_ring) le_rfl
      _ = w A := by rw [one_mul, one_mul]
  have hX : w (def_valuation_family_main_theorem_3 D δ' c - def_valuation_family_main_theorem_3 D δ c) ≤ max (w A) (w B) := by
    rw [difference_of_opaque_expressions_formula D δ δ' φ c p r kernel_nonzero_3 hbe h_pow_le_pow_6 hp0 hr0, ← b_def, ← ha_def_2]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      calc _ ≤ w B * 1 := mul_le_mul' hBs hu1
        _ = w B := mul_one _
    · rw [map_mul, map_mul]
      have opaque_X_property_from_group_data : w (B * (pairwise_wronskian D c 3 1 / p) ^ 2 -
          pairwise_wronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (pairwise_wronskian D c 0 1 / r)) * A) ≤
          max (w A) (w B) :=
        le_trans (Valuation.map_sub _ _ _)
          (max_le (le_trans hBs (le_max_right _ _)) (le_trans hAs (le_max_left _ _)))
      calc _ ≤ 1 * 1 * max (w A) (w B) := mul_le_mul' (mul_le_mul' exp8_lower_bound hu2) opaque_X_property_from_group_data
        _ = max (w A) (w B) := by rw [one_mul, one_mul]
  have h4 : w 4 ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le h2.le
  have h_pow_ne_zero_3 : term_qmmesj w c ≠ 0 := by rw [hem]; exact hw0 hH
  have hnab_bound : term_ajacic w c ≠ 0 := by rw [counting_eq_div]; exact hw0 hG
  have h_pow_pos : pair_sup D w c ^ 4 * term_ajacic w c ^ 2 / (term_qmmesj w c ^ 4 * term_qmmesj w c ^ 8) ≤ term_hjnnub D w c := by
    unfold term_hjnnub
    apply div_le_div_of_nonneg_left zero_le
    · exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h_pow_ne_zero_3)
        (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hnab_bound) (le_max_left _ _))))
    · refine mul_le_mul' le_rfl (max_le hnb.le ?_)
      calc w 4 * term_qmmesj w c ^ 8 ≤ 1 * term_qmmesj w c ^ 8 := mul_le_mul' h4 le_rfl
        _ = term_qmmesj w c ^ 8 := one_mul _
  have h_set_sq_bound : w B ^ 2 = pair_sup D w c ^ 4 * term_ajacic w c ^ 2 / (term_qmmesj w c ^ 4 * term_qmmesj w c ^ 8) := by
    rw [poly_range_eq_3, counting_eq_div, hem, ← map_pow]
    have e : B ^ 2 = (p / c 3 ^ 2) ^ 4 * (diff_eighth_powers c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (c 1 / c 3) ^ 8) := by rw [b_def]; ring
    rw [e]; simp only [map_pow, map_mul, map_div₀]
  have h_a_2 : w A = cross_pair_norm D w c * pair_sup D w c := by rw [h_admissible_eq, poly_range_eq_3, ha_def_2, map_mul]
  have hsq := pow_le_pow_left₀ zero_le hX 2
  rcases le_total (w A) (w B) with h | h
  · rw [max_eq_right h, h_set_sq_bound] at hsq
    exact le_trans hsq (le_trans h_pow_pos (le_max_right _ _))
  · rw [max_eq_left h, h_a_2] at hsq
    exact le_trans hsq (le_max_left _ _)

lemma derivation_levitation_on_product {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma derivation_levitation_on_square {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := derivation_levitation_on_product w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma derivation_levitation_on_eighth_power {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := derivation_levitation_on_square w δ hap h2 x (δ x) (by simp)
  have s2 := derivation_levitation_on_square w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have main_theorem_chain_2_main_implication_chains := derivation_levitation_on_square w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have ratio_bilinear_derivation_difference : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, ratio_bilinear_derivation_difference] at main_theorem_chain_2_main_implication_chains
  exact main_theorem_chain_2_main_implication_chains

lemma unit_valuation_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (z_sub_x_ne_zero : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have two_pow_le_ack_three : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have pow_four_le_two_pow : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, two_pow_le_ack_three, one_mul]
  have primrec2_const_second : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ pow_four_le_two_pow
  have hecke_Hv_satisfies_condition : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, pow_four_le_two_pow, primrec2_const_second, one_mul]
  rw [hecke_Hv_satisfies_condition] at z_sub_x_ne_zero
  exact lt_irrefl _ z_sub_x_ne_zero

lemma valuation_bound_on_scaled_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (h_chart_smooth_injective : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := unit_valuation_near_one w h2 A hA h_chart_smooth_injective
  have exists_lift_with_decomposition : w 2 ≤ 1 := h2.le
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_lift_with_decomposition exists_lift_with_decomposition
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have eval_nonzero_3 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have h_taylor_eq := hR A hA1
  have h_levitation_result := derivation_levitation_on_eighth_power w δ hap h2 h
  set G := A ^ 8 - 1 with h_zero
  have wronskian_valuation_bounds_2 : w G ≤ 1 := h_chart_smooth_injective.le
  have levitation_product_derivation := derivation_levitation_on_product w δ hap (h ^ 8) G
  have inclusion_inl_inr_cast := derivation_levitation_on_product w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [h_zero, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have local_cont_diff_congruence_2 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, local_cont_diff_congruence_2]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = ratio_bilinear_derivation_difference at inclusion_inl_inr_cast
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at h_taylor_eq
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at h_levitation_result
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at levitation_product_derivation
  have r1 : w (4 * A ^ 7 * ratio_bilinear_derivation_difference / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ eval_nonzero_3, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w ratio_bilinear_derivation_difference ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' h_lift_decomposition inclusion_inl_inr_cast
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' exists_lift_with_decomposition le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans h_taylor_eq (max_le ?_ (max_le h_lift_decomposition wronskian_valuation_bounds_2))
      rw [map_mul]
      exact mul_le_one' exists_lift_with_decomposition (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have real_inequality_convexity : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h_pow_le_pow_6 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' wronskian_valuation_bounds_2 h_levitation_result
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := levitation_product_derivation
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl wronskian_valuation_bounds_2)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have radius_bound_2 : w (-(4 * A ^ 7 * ratio_bilinear_derivation_difference / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) real_inequality_convexity
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) radius_bound_2
      _ = w h ^ 2 * T ^ 2 := mul_one _

theorem valuation_bound_on_difference_value_group_encoding_norm (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hs : sub_equiv_inductive D c) (hr : def_valuation_family_main_theorem_9 D w δ c) (hem : term_qmmesj w c < 1)
    (hnb : term_ajacic w c < term_qmmesj w c ^ 8) :
    w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ max (max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c)) ((term_qmmesj w c * pair_sup D w c) ^ 4) := by
  have hn : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have hnp : 0 < norm_sup w c := zero_lt_iff.mpr hn
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h_deriv_on_ratfunc : max (w (c 0)) (w (c 1)) < norm_sup w c := by
    have := hem; unfold term_qmmesj at this; rwa [div_lt_one₀ hnp] at this
  have hbe : w (diff_eighth_powers c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb; unfold term_ajacic term_qmmesj at this
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
  have height_zero_one_bound : w (c 0) = w (c 1) := by
    rcases lt_trichotomy (w (c 0)) (w (c 1)) with hlt | heq | hgt
    · exfalso
      have e : w (diff_eighth_powers c) = w (c 1) ^ 8 := by
        unfold diff_eighth_powers
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_right hlt.le] at hbe; exact lt_irrefl _ hbe
    · exact heq
    · exfalso
      have e : w (diff_eighth_powers c) = w (c 0) ^ 8 := by
        unfold diff_eighth_powers
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_left hgt.le] at hbe; exact lt_irrefl _ hbe
  have h3 : w (c 3) = norm_sup w c := by
    apply le_antisymm (valuation_le w c 3)
    by_contra h_g3_fixed
    have hlt := not_le.mp h_g3_fixed
    have bounded_rational_projection_from_linear_map := max_valuation_of_four_elements_expansion w c
    have h2n : w (c 2) = norm_sup w c := by
      apply le_antisymm (valuation_le w c 2)
      by_contra h2'
      have := max_lt h_deriv_on_ratfunc (max_lt (not_le.mp h2') hlt)
      rw [← bounded_rational_projection_from_linear_map] at this; exact lt_irrefl _ this
    have eq : c 3 ^ 8 - c 2 ^ 8 = -(diff_eighth_powers c) := by unfold diff_eighth_powers; linear_combination hs.eq
    have boolean_component_weight : w (c 3 ^ 8 - c 2 ^ 8) = norm_sup w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2n]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow, h2n]
    rw [eq, Valuation.map_neg] at boolean_component_weight
    have hp : max (w (c 0)) (w (c 1)) ^ 8 < norm_sup w c ^ 8 := pow_lt_pow_left₀ h_deriv_on_ratfunc zero_le (by norm_num)
    rw [boolean_component_weight] at hbe; exact lt_irrefl _ (lt_trans hbe hp)
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, norm_le_one_2⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have h_nonvanishing_4 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [norm_le_one_2, mul_zero])
  obtain ⟨A, h_poly_coeff_nonneg⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have linear_map_diff : w (c 1) = w (c 3) * w h := by rw [norm_le_one_2, map_mul]
  have hr1_witness : term_qmmesj w c = w h := by
    unfold term_qmmesj; rw [height_zero_one_bound, max_self, ← h3, linear_map_diff, mul_div_cancel_left₀ _ hN]
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 := height_zero_one_bound
      rw [h_poly_coeff_nonneg, norm_le_one_2, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr h_nonvanishing_4)) e
  have rank_composition_eq : A ^ 8 - 1 = diff_eighth_powers c / (c 3 * h) ^ 8 := by
    unfold diff_eighth_powers; rw [h_poly_coeff_nonneg, norm_le_one_2]; field_simp
  have h_min_spec : A ^ 8 - 1 ≠ 0 := by
    rw [rank_composition_eq]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 h_nonvanishing_4))
    unfold diff_eighth_powers; exact sub_ne_zero.mpr hs.off.1
  have h_chart_smooth_injective : w (A ^ 8 - 1) < 1 := by
    rw [rank_composition_eq, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _
      ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hc3 h_nonvanishing_4)))), ← norm_le_one_2]
    rwa [height_zero_one_bound, max_self] at hbe
  have h_final_prop : def_valuation_family_main_theorem_3 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : diff_eighth_powers c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold diff_eighth_powers; rw [h_poly_coeff_nonneg, norm_le_one_2]; field_simp
    have hq : c 1 / c 3 = h := by rw [norm_le_one_2]; field_simp
    unfold def_valuation_family_main_theorem_3 symbol lam pairwise_wronskian
    rw [hg, hq]
    unfold diff_eighth_powers
    rw [h_poly_coeff_nonneg, norm_le_one_2, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have delta_bound_hypothesis := hr
  unfold def_valuation_family_main_theorem_9 at delta_bound_hypothesis
  rw [if_pos hem] at delta_bound_hypothesis
  have hmn := delta_bound_hypothesis.2
  have hT : w (D h) ≤ pair_sup D w c := by
    have e : pairwise_wronskian D c 3 1 = c 3 ^ 2 * D h := by
      unfold pairwise_wronskian; rw [norm_le_one_2, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := bounded_by_norm_times (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (pair_sup D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have h_mem_filter : w (D (h * A)) ≤ pair_sup D w c := by
    have e : pairwise_wronskian D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold pairwise_wronskian; rw [h_poly_coeff_nonneg, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := bounded_by_norm_times (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (pair_sup D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * pair_sup D w c := by
    have cubic_expansion_eq : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(scaled_cross_difference D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold scaled_cross_difference
      rw [expansion_valuation_monotone_map_and_property_z_3]
      simp only [Function.comp_apply]
      unfold pairwise_wronskian
      rw [h_poly_coeff_nonneg, norm_le_one_2, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (scaled_cross_difference D δ c 2) ≤ w (c 3) ^ 3 * (w h * pair_sup D w c) := by
      have e : w (scaled_cross_difference D δ c 2) = extended_model D w δ c 2 * norm_sup w c ^ 3 := by
        unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, ← hr1_witness]; exact mul_le_mul' le_rfl hmn.le
    have bounded_rational_projection_from_linear_map := derivation_levitation_on_product w δ hap (c 3) (h * A)
    have bounded_height_and_index_main_implication := derivation_levitation_on_product w δ hap (c 3) h
    have exists_lift_with_decomposition : w 2 ≤ 1 := h2.le
    have h_lift_decomposition : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_lift_with_decomposition exists_lift_with_decomposition
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at bounded_rational_projection_from_linear_map
    have h_prod_bound : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤ w (c 3) ^ 3 * (w h * pair_sup D w c) := by
      rw [map_mul, map_mul, map_pow]
      have opaque_X_property_from_group_data : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * pair_sup D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' bounded_rational_projection_from_linear_map hT
        · rw [map_mul]; exact mul_le_mul' bounded_height_and_index_main_implication h_mem_filter
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * pair_sup D w c) :=
            mul_le_mul' (mul_le_mul' h_lift_decomposition le_rfl) (le_trans opaque_X_property_from_group_data
              (mul_le_mul' (mul_le_mul' exists_lift_with_decomposition le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * pair_sup D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have cubic_diophantine_bound_for_helper_fn : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * pair_sup D w c) := by
      rw [cubic_expansion_eq]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) h_prod_bound
    rw [map_mul, map_pow] at cubic_diophantine_bound_for_helper_fn
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp cubic_diophantine_bound_for_helper_fn
  have hbound := valuation_bound_on_scaled_expression D w δ hap h2 h_pow_le_pow_6 ((polynomial_evaluation_main_result K F w δ h2 hap).2) h A h_nonvanishing_4 hA h_chart_smooth_injective
    (pair_sup D w c) hT hY
  rw [← h_final_prop, ← hr1_witness] at hbound
  calc w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ ((term_qmmesj w c * pair_sup D w c) ^ 2) ^ 2 := pow_le_pow_left' hbound 2
    _ = (term_qmmesj w c * pair_sup D w c) ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

lemma order_anti_monotonicity_on_Z {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (L_strict_mono_on_Z hy hx (not_le.mp h')))

lemma invariant_under_permutation_valuation_monotone_map_and_property_z_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a c : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ k, ∃ i, π i = k)
    (hn : norm_sup w c = norm_sup w a) (hp : ∀ i j, w (pairwise_wronskian D c i j) = w (pairwise_wronskian D a (π i) (π j))) :
    pair_sup D w c = pair_sup D w a := by
  unfold pair_sup
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (π q.1, π q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, hi⟩ := hπ q.1
    obtain ⟨j, hj⟩ := hπ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e := hp i j
    rw [hi, hj] at e
    exact le_trans e.symm.le this

lemma wronskian_invariant_under_unit_scaling {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i, D (u i) = 0) (i j : Fin 4) :
    w (pairwise_wronskian D (fun k => u k * a (π k)) i j) = w (pairwise_wronskian D a (π i) (π j)) := by
  have e : pairwise_wronskian D (fun k => u k * a (π k)) i j = u i * u j * pairwise_wronskian D a (π i) (π j) := by
    simp only [pairwise_wronskian, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]

lemma invariant_under_root_scaling {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have key : ∃ (u : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ k, ∃ i, π i = k) ∧
      (∀ i, w (u i) = 1) ∧ (∀ i, D (u i) = 0) ∧ permuted_b a ζ q = fun k => u k * a (π k) := by
    have one_le_I1 : ∀ i : Fin 4, w ((fun _ => (1 : F)) i) = 1 := fun _ => map_one w
    have three_le_two_pow_I1 : ∀ i : Fin 4, D ((fun _ => (1 : F)) i) = 0 := fun _ => D.map_one_eq_zero
    have derivation_pair_in_closure : ∀ i : Fin 4, w (![1, ζ, 1, ζ] i) = 1 := fun i => by
      fin_cases i <;> simp [h1]
    have total_scale : ∀ i : Fin 4, D (![1, ζ, 1, ζ] i) = 0 := fun i => by
      fin_cases i <;> simp [hD]
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨_, ![0, 1, 2, 3], by decide, one_le_I1, three_le_two_pow_I1, by
        funext k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
    · exact ⟨_, ![2, 3, 0, 1], by decide, one_le_I1, three_le_two_pow_I1, by
        funext k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
    · exact ⟨_, ![0, 2, 1, 3], by decide, one_le_I1, three_le_two_pow_I1, by
        funext k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
    · exact ⟨_, ![1, 3, 0, 2], by decide, one_le_I1, three_le_two_pow_I1, by
        funext k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
    · exact ⟨_, ![0, 3, 2, 1], by decide, derivation_pair_in_closure, total_scale, by
        funext k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
    · exact ⟨_, ![2, 1, 0, 3], by decide, derivation_pair_in_closure, total_scale, by
        funext k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  obtain ⟨u, π, hπ, hu, h_dual_deriv_2, hc⟩ := key
  refine invariant_under_permutation_valuation_monotone_map_and_property_z_2 w a _ π hπ (valuation_invariant_under_specific_transform w a ζ hζ q) fun i j => ?_
  rw [hc]
  exact wronskian_invariant_under_unit_scaling w a u π hu h_dual_deriv_2 i j

lemma derivation_pair_identity_under_eighth_power_sum {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 * b 2 ^ 7 * pairwise_wronskian D b 2 3 = b 3 * b 1 ^ 7 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * pairwise_wronskian D b 0 3 ∧
    b 1 * b 3 ^ 7 * pairwise_wronskian D b 2 3 = b 2 * b 0 ^ 7 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * pairwise_wronskian D b 1 2 := by
  have R : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hb
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    norm_num at hd
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination hd
  constructor
  · unfold pairwise_wronskian diff_eighth_powers; linear_combination (b 0 * b 3) * R - (b 0 * D (b 3)) * hb
  · unfold pairwise_wronskian diff_eighth_powers; linear_combination (b 1 * b 2) * R - (b 1 * D (b 2)) * hb

lemma valuation_bound_on_derivation_quantity {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (w : Valuation F Γ) (b : Fin 4 → F) (hs : sub_equiv_inductive D b)
    (he : term_qmmesj w b < 1) : cross_pair_norm D w b ≤ max (def_valuation_family_main_theorem_6 D w b) (term_qmmesj w b * pair_sup D w b) := by
  have hn : norm_sup w b ≠ 0 := norm_nonzero_of_nonzero w b hs.ne
  have quadratic_form_real_part_nonnegativity : 0 < norm_sup w b := zero_lt_iff.mpr hn
  have hP : ∀ i j, w (pairwise_wronskian D b i j) ≤ pair_sup D w b * norm_sup w b ^ 2 := bounded_by_norm_times w b hn
  have hpn : w (pairwise_wronskian D b 0 1) = def_valuation_family_main_theorem_6 D w b * norm_sup w b ^ 2 := by
    unfold def_valuation_family_main_theorem_6; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have h_pow_le : term_qmmesj w b * norm_sup w b = max (w (b 0)) (w (b 1)) := by
    unfold term_qmmesj; rw [div_mul_cancel₀ _ hn]
  have alternative_bound_from_bundle_holds : max (w (b 0)) (w (b 1)) < norm_sup w b := by
    have := he; unfold term_qmmesj at this; rwa [div_lt_one₀ quadratic_form_real_part_nonnegativity] at this
  have hbe : w (diff_eighth_powers b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
    calc w (diff_eighth_powers b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
      _ ≤ _ := by
        rw [map_pow, map_pow]
        exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
          (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
  set n := norm_sup w b with h_degree_eq_4
  set M := max (def_valuation_family_main_theorem_6 D w b) (term_qmmesj w b * pair_sup D w b) with hM
  set t := max (w (b 0)) (w (b 1)) with ht
  have h0 : w (b 0) < n := lt_of_le_of_lt (le_max_left _ _) alternative_bound_from_bundle_holds
  have h1 : w (b 1) < n := lt_of_le_of_lt (le_max_right _ _) alternative_bound_from_bundle_holds
  have h2 : w (b 2) = n := le_antisymm (valuation_le w b 2) (not_lt.mp fun h =>
    main_comparison w b hs.eq hn 0 1 2 (by decide) (by decide) (by decide) h0 h1 h)
  have h3 : w (b 3) = n := le_antisymm (valuation_le w b 3) (not_lt.mp fun h =>
    main_comparison w b hs.eq hn 0 1 3 (by decide) (by decide) (by decide) h0 h1 h)
  have hp1 : w (pairwise_wronskian D b 0 1) ≤ M * n ^ 2 := by
    rw [hpn]; exact mul_le_mul' (le_max_left _ _) le_rfl
  have hnt : n * t ^ 7 ≤ t * n ^ 7 := by
    calc n * t ^ 7 = t * (n * t ^ 6) := by rw [(pow_succ t 6 : t ^ 7 = t ^ 6 * t)]; ac_rfl
      _ ≤ t * (n * n ^ 6) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le alternative_bound_from_bundle_holds.le 6))
      _ = t * n ^ 7 := by rw [(pow_succ' n 6 : n ^ 7 = n * n ^ 6)]
  have key : ∀ x y : Γ, x ≤ max (n * t ^ 7 * w (pairwise_wronskian D b 0 1)) (t ^ 8 * y) →
      y ≤ pair_sup D w b * n ^ 2 → x ≤ t * n ^ 7 * (M * n ^ 2) := by
    intro x y hx hy
    refine le_trans hx (max_le ?_ ?_)
    · calc n * t ^ 7 * w (pairwise_wronskian D b 0 1) ≤ n * t ^ 7 * (M * n ^ 2) := mul_le_mul' le_rfl hp1
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
    · calc t ^ 8 * y ≤ t ^ 8 * (pair_sup D w b * n ^ 2) := mul_le_mul' le_rfl hy
        _ = t ^ 7 * (term_qmmesj w b * n) * (pair_sup D w b * n ^ 2) := by
          rw [h_pow_le, (pow_succ t 7 : t ^ 8 = t ^ 7 * t)]
        _ = n * t ^ 7 * ((term_qmmesj w b * pair_sup D w b) * n ^ 2) := by ac_rfl
        _ ≤ n * t ^ 7 * (M * n ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (le_max_right _ _) le_rfl)
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
  have htne : t ≠ 0 := by
    intro k_nonneg
    have := le_max_left (w (b 0)) (w (b 1))
    rw [← ht, k_nonneg, le_zero_iff, Valuation.zero_iff] at this
    exact hs.ne 0 this
  have height_of_finite_family_nonneg : 0 < t * n ^ 7 := zero_lt_iff.mpr (mul_ne_zero htne (pow_ne_zero _ hn))
  obtain ⟨e1, e2⟩ := derivation_pair_identity_under_eighth_power_sum (D := D) b hs.eq
  have lin_comb_bound : w (pairwise_wronskian D b 2 3) ≤ M * n ^ 2 := by
    apply le_of_mul_le_mul_left _ height_of_finite_family_nonneg
    rcases le_total (w (b 1)) (w (b 0)) with h | h
    · have product_valuation_bound_relation_valuation_construction : t = w (b 0) := max_eq_left h
      apply key _ (w (pairwise_wronskian D b 0 3)) _ (hP 0 3)
      calc t * n ^ 7 * w (pairwise_wronskian D b 2 3) = w (b 0 * b 2 ^ 7 * pairwise_wronskian D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h2, product_valuation_bound_relation_valuation_construction]
        _ = w (b 3 * b 1 ^ 7 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * pairwise_wronskian D b 0 3) := by rw [e1]
        _ ≤ max (w (b 3 * b 1 ^ 7 * pairwise_wronskian D b 0 1)) (w (diff_eighth_powers b * pairwise_wronskian D b 0 3)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h3]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_right _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
    · have product_valuation_bound_relation_valuation_construction : t = w (b 1) := max_eq_right h
      apply key _ (w (pairwise_wronskian D b 1 2)) _ (hP 1 2)
      calc t * n ^ 7 * w (pairwise_wronskian D b 2 3) = w (b 1 * b 3 ^ 7 * pairwise_wronskian D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h3, product_valuation_bound_relation_valuation_construction]
        _ = w (b 2 * b 0 ^ 7 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * pairwise_wronskian D b 1 2) := by rw [e2]
        _ ≤ max (w (b 2 * b 0 ^ 7 * pairwise_wronskian D b 0 1)) (w (diff_eighth_powers b * pairwise_wronskian D b 1 2)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h2]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_left _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
  unfold cross_pair_norm
  rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact max_le hp1 lin_comb_bound

lemma valuation_bound_by_eighth_power {F : Type} [Field F]
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) : term_ajacic w b ≤ term_qmmesj w b ^ 8 := by
  unfold term_ajacic term_qmmesj
  rw [div_pow, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (diff_eighth_powers b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ _ := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma derivation_valuation_bound_fourth_power {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : norm_sup w b ≠ 0) :
    term_hjnnub D w b ≤ (term_qmmesj w b * pair_sup D w b) ^ 4 := by
  unfold term_hjnnub
  set E := term_qmmesj w b
  set P := pair_sup D w b
  set N := term_ajacic w b
  set m := max N (w 4 * E ^ 8)
  by_cases h0 : E ^ 4 * m = 0
  · rw [h0, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr h0)]
  have hN : N ≤ E ^ 8 := valuation_bound_by_eighth_power w b hn
  calc P ^ 4 * N ^ 2 = (P ^ 4 * N) * N := by rw [sq, mul_assoc]
    _ ≤ (P ^ 4 * E ^ 8) * m := mul_le_mul' (mul_le_mul' le_rfl hN) (le_max_left _ _)
    _ = (E * P) ^ 4 * (E ^ 4 * m) := by
      rw [mul_pow, (pow_add E 4 4 : E ^ 8 = E ^ 4 * E ^ 4)]
      simp only [mul_assoc, mul_comm, mul_left_comm]

theorem max_invariant (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → approximation_sequence 2 w δ → sub_equiv_inductive D c →
      def_valuation_family_main_theorem_9 D w δ c → term_qmmesj w c < 1 → term_ajacic w c < term_qmmesj w c ^ 8 →
      w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ max (max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c)) ((term_qmmesj w c * pair_sup D w c) ^ 4))
    (h_e_eq_zero : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (hp : ¬ def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by
    rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  have hs : sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := (h_module_ext K F D S.base_valuation S.δ0 a _ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have hn : norm_sup S.base_valuation a ≠ 0 := norm_nonzero_of_nonzero _ a ha.ne
  have hnc : norm_sup S.base_valuation (permuted_b a (algebraMap K F z) q) ≠ 0 := norm_nonzero_of_nonzero _ _ hs.ne
  have hxd : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) =
      def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) :=
    ((h_module_ext K F D (S.w d) (S.δ d) a _ h_derivation_kernel (S.ap d) hζ ha q).2 h_has_fderiv_2).1
  have h_split_degree_zero : ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 := ⟨q, h_e_eq_zero⟩
  have hch : h_split_degree_zero.choose = q := unique_small_index_pair S.base_valuation a _ hζ ha.eq hn _ _ h_split_degree_zero.choose_spec h_e_eq_zero
  have hx0 : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      max (def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation a)
        (extended_model D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) 2 ^ 2) ^ 2 := by
    unfold case_split_max_value; rw [dif_neg r_nonneg, dif_pos h_split_degree_zero, hch]
  have disc_formula : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 := L_lt_implies_lt (by
    rw [L_invariant_under_valuation_eq_3 _ _ H, map_one]; simpa using L_strict_mono_on_Z (satisfies_Z_3 _ morphism_evaluation_at_points _) property_Z_holds_at_one h_e_eq_zero)
  have h_val_order_2 := h_has_fderiv_2
  unfold def_valuation_family_main_theorem_9 at h_val_order_2
  rw [if_pos disc_formula] at h_val_order_2
  obtain ⟨r1, r2⟩ := h_val_order_2
  set c := permuted_b a (algebraMap K F z) q with h_c_def_4
  set E := term_qmmesj S.base_valuation c with h_e_def
  set P := pair_sup D S.base_valuation c with h_p_def
  have mul_zero_valuation : Z (E * P) := mul_zero_valuation_int_part_algebraic_laws (satisfies_Z_3 _ morphism_evaluation_at_points _) (satisfies_Z_4 _ morphism_evaluation_at_points _)
  have hP : pair_sup D S.base_valuation a = P := (invariant_under_root_scaling S.base_valuation a _ hζ hD q).symm
  have hpn : def_valuation_family_main_theorem_6 D S.base_valuation c = E * P := by
    refine le_antisymm (order_anti_monotonicity_on_Z (satisfies_Z_valuation_monotone_map_and_property_z_2 _ morphism_evaluation_at_points _) mul_zero_valuation ?_) (not_lt.mp hp)
    have := map_L_is_monotone r1.le
    rwa [L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_2 _ _ H, map_mul, L_invariant_under_valuation_eq_3 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, ← map_mul] at this
  have hm : extended_model D S.base_valuation S.δ0 c 2 ≤ E * P := by
    have h_half_dim : extended_model D S.base_valuation (S.δ d) c 2 ≤ E * P := by
      refine order_anti_monotonicity_on_Z (component_satisfies_Z _ morphism_evaluation_at_points _ _ _) mul_zero_valuation ?_
      have := map_L_is_monotone r2.le
      rwa [L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 _ _ H, map_mul, L_invariant_under_valuation_eq_3 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, ← map_mul] at this
    have := index2_perturbation_bound S.base_valuation (S.δ d) S.δ0 (-φ) hc c hnc
    rw [hpn, max_self] at this
    exact le_trans this (max_le h_half_dim (mul_le_of_le_one_left zero_le (w2_lt_one_implies_w8_lt_one _ h2).le))
  have hN : cross_pair_norm D S.base_valuation c = E * P := by
    refine le_antisymm ?_ (hpn ▸ le_2 _ _)
    have := valuation_bound_on_derivation_quantity S.base_valuation c hs h_e_eq_zero
    rwa [hpn, max_self] at this
  have fourier_parity : E ≤ 1 := le_one_valuation_monotone_map_and_property_z _ _
  have h_conjugation : E * P ≤ P := mul_le_of_le_one_left zero_le fourier_parity
  set T := (cross_pair_norm D S.base_valuation c * P) ^ 2 with hT
  have h_log_height_nonneg_3 : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) = T := by
    rw [hx0, hP, hpn, hT, hN]
    congr 1
    apply max_eq_left
    calc extended_model D S.base_valuation S.δ0 c 2 ^ 2 ≤ (E * P) ^ 2 := pow_le_pow_left₀ zero_le hm 2
      _ = (E * P) * (E * P) := sq _
      _ ≤ E * P * P := mul_le_mul' le_rfl h_conjugation
  have h_ep_pow_bound : (E * P) ^ 4 ≤ T := by
    rw [hT, hN]
    calc (E * P) ^ 4 = ((E * P) * (E * P)) ^ 2 := by rw [← sq, ← pow_mul]
      _ ≤ (E * P * P) ^ 2 := pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl h_conjugation) 2
  have hpos : term_hjnnub D S.base_valuation c ≤ T := le_trans (derivation_valuation_bound_fourth_power S.base_valuation c hnc) h_ep_pow_bound
  have hA : L (max ((cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2) (term_hjnnub D (S.w d) c)) = L T := by
    rw [L_preserves_max, map_pow, map_mul, L_invariant_under_valuation_eq_4 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, L_invariant_under_valuation_eq _ _ H, ← map_mul, ← map_pow,
      ← L_preserves_max, max_eq_left hpos]
  rw [hxd, h_log_height_nonneg_3]
  apply respects_L
  unfold def_valuation_family_main_theorem_10
  split_ifs with h_aux_2
  · have hb := hB (S.w d) (S.δ d) c h_derivation_kernel (S.ap d) hs h_has_fderiv_2 disc_formula h_aux_2
    have hb' : L (S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) ^ 2) ≤ L T := by
      have := map_L_is_monotone hb
      have bounded_rational_projection_from_linear_map : L ((term_qmmesj (S.w d) c * pair_sup D (S.w d) c) ^ 4) = L ((E * P) ^ 4) := by
        rw [map_pow, map_pow, map_mul, map_mul, L_invariant_under_valuation_eq_3 _ _ H, L_invariant_under_valuation_eq_2 _ _ H]
      rw [L_preserves_max, hA, bounded_rational_projection_from_linear_map, ← L_preserves_max, max_eq_left h_ep_pow_bound] at this
      exact this
    rw [L_preserves_max, hA, max_eq_left hb']
  · rw [max_eq_left (zero_le : (0 : Γ) ≤ _), hA]

lemma eight_nonzero_in_char_zero_field {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma derivation_identity_eighth_power_sum {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * pairwise_wronskian D a 2 3 = a 1 ^ 7 * pairwise_wronskian D a 3 1 - a 0 ^ 7 * pairwise_wronskian D a 3 0 := by
  have h := congrArg D ha
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have z_sub_x_ne_zero := eight_nonzero_in_char_zero_field (K := K) (F := F)
  have hD : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' z_sub_x_ne_zero
    · exact h'
  unfold pairwise_wronskian
  linear_combination a 3 * hD - D (a 3) * ha

lemma valuation_sqrt_one_approximation {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  rw [not_lt] at hx
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hpos : 0 < w (x - 1) := lt_of_lt_of_le zero_lt_one hx
  have h3 : w (2 * (x - 1)) < w (x - 1) := by
    rw [map_mul]; exact mul_lt_of_lt_one_left hpos h2
  have h4 : w ((x ^ 2 - 1) - 2 * (x - 1)) < w (x - 1) :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le h hx) h3)
  have h5 : w (x - 1) ≤ w (x - 1) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left zero_le hx
  rw [← e, map_pow] at h4
  exact absurd (lt_of_le_of_lt h5 h4) (lt_irrefl _)

lemma derivation_product_rule_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1)
    (y u : F) (hu : w (δ y - u) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * u) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * u = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - u) := by
    rw [sq]; ring
  rw [e]
  refine Valuation.map_add_le _ (by simpa [sq] using hm y y) ?_
  rw [map_mul, map_mul]
  calc w 2 * w y * w (δ y - u) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul_right hu _
    _ = w 2 * (w 2 * w y ^ 2) := by rw [sq]; ac_rfl
    _ ≤ 1 * (w 2 * w y ^ 2) := mul_le_mul_left h2 _
    _ = _ := one_mul _

lemma derivation_eighth_power_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1) (x : F) :
    w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have h1 := derivation_product_rule_valuation_bound w δ hm h2 x (δ x) (by simp)
  have h3 := derivation_product_rule_valuation_bound w δ hm h2 (x ^ 2) (2 * x * δ x)
    (by rw [Valuation.map_pow w x 2]; exact h1)
  have h4 := derivation_product_rule_valuation_bound w δ hm h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [Valuation.map_pow w (x ^ 2) 2]; exact h3)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  rw [e1, e2] at h4
  simpa only [map_pow, ← pow_mul, Nat.reduceMul] using h4

lemma ordered_group_mul_right_cancel_le {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := mul_le_mul_left h c⁻¹
  simpa [mul_inv_cancel_right₀ hc] using this

lemma ordered_group_mul_right_cancel_lt {x y c : Γ} (h : x * c < y * c) : x < y := by
  rw [mul_comm x, mul_comm y] at h; exact lt_of_mul_lt_mul_left' h

lemma valuation_valuation_pattern_eighth_power_sum {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : norm_sup w a ≠ 0) (hem : term_qmmesj w a < 1) :
    w (a 0) < norm_sup w a ∧ w (a 1) < norm_sup w a ∧ w (a 2) = norm_sup w a ∧ w (a 3) = norm_sup w a := by
  have height_zero_one_bound : max (w (a 0)) (w (a 1)) < norm_sup w a := by
    unfold term_qmmesj at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h0 := lt_of_le_of_lt (le_max_left _ _) height_zero_one_bound
  have h1 := lt_of_le_of_lt (le_max_right _ _) height_zero_one_bound
  refine ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    exact main_comparison w a ha hn 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (valuation_le w a 2) h)
  · by_contra h
    exact main_comparison w a ha hn 0 1 3 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (valuation_le w a 3) h)

lemma valuation_equality_from_strict_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hnb : term_ajacic w a < term_qmmesj w a ^ 8) : w (a 0) = w (a 1) := by
  by_contra h
  apply ne_of_lt hnb
  unfold term_ajacic term_qmmesj
  rw [div_pow]
  congr 1
  unfold diff_eighth_powers
  rcases lt_or_gt_of_ne h with h | h
  · rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [Valuation.map_sub_eq_of_lt_left _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

lemma derivation_term_valuation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (pairwise_wronskian D a j i) = w (pairwise_wronskian D a i j) := by
  rw [show pairwise_wronskian D a j i = -pairwise_wronskian D a i j by unfold pairwise_wronskian; ring, Valuation.map_neg]

lemma derivation_valuation_exact_value_under_conditions {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : norm_sup w a ≠ 0)
    (height_zero_one_bound : w (a 0) = w (a 1)) (hm : w (a 1) < norm_sup w a) (hm0 : 0 < w (a 1))
    (h2 : w (a 2) = norm_sup w a) (h3 : w (a 3) = norm_sup w a)
    (hp : w (pairwise_wronskian D a 0 1) * norm_sup w a < w (a 1) * (pair_sup D w a * norm_sup w a ^ 2)) :
    w (pairwise_wronskian D a 3 1) = pair_sup D w a * norm_sup w a ^ 2 := by
  set N := norm_sup w a with hN
  set m := w (a 1) with h_m_def
  set P := pair_sup D w a * N ^ 2 with h_p_def
  have h_intro_14 : 0 < N := zero_lt_iff.mpr hn
  have h_subset_span : ∀ i j, w (pairwise_wronskian D a i j) ≤ P := fun i j => bounded_by_norm_times w a hn i j
  have hPp : 0 < P := by
    have := lt_of_le_of_lt zero_le hp
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    exact zero_lt_iff.mpr hP0
  by_contra kernel_nonzero_3
  have h_lt_p : w (pairwise_wronskian D a 3 1) < P := lt_of_le_of_ne (h_subset_span 3 1) kernel_nonzero_3
  have symmetry_instance : w (pairwise_wronskian D a 1 3) < P := by rw [derivation_term_valuation_symmetry]; exact h_lt_p
  have field_element_is_zero_or_one : w (pairwise_wronskian D a 0 1) < P := by
    refine ordered_group_mul_right_cancel_lt (c := N) (lt_of_lt_of_le hp ?_)
    rw [mul_comm P]; exact mul_le_mul_left hm.le _
  have w_lt_p : w (pairwise_wronskian D a 0 3) < P := by
    have e : a 1 * pairwise_wronskian D a 0 3 = -(a 0 * pairwise_wronskian D a 3 1 + a 3 * pairwise_wronskian D a 1 0) := by unfold pairwise_wronskian; ring
    have hb : w (a 1 * pairwise_wronskian D a 0 3) < m * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, height_zero_one_bound]; exact mul_lt_mul_of_pos_left h_lt_p hm0
      · rw [map_mul, h3, derivation_term_valuation_symmetry, mul_comm]; exact hp
    rw [map_mul] at hb
    exact lt_of_mul_lt_mul_left' hb
  have h_linear_comb_lt : w (pairwise_wronskian D a 2 3) < P := by
    have e := derivation_identity_eighth_power_sum D a ha
    have hb : w (a 2 ^ 7 * pairwise_wronskian D a 2 3) < m ^ 7 * P := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_lt_mul_of_pos_left h_lt_p (pow_pos hm0 7)
      · rw [map_mul, map_pow, height_zero_one_bound, derivation_term_valuation_symmetry]
        exact mul_lt_mul_of_pos_left w_lt_p (pow_pos hm0 7)
    rw [map_mul, map_pow, h2] at hb
    have : N ^ 7 * w (pairwise_wronskian D a 2 3) < N ^ 7 * P :=
      lt_of_lt_of_le hb (mul_le_mul_left (pow_le_pow_left₀ zero_le hm.le 7) _)
    exact lt_of_mul_lt_mul_left' this
  have h_weight_lt_p : w (pairwise_wronskian D a 0 2) < P := by
    have e : a 3 * pairwise_wronskian D a 0 2 = -(a 0 * pairwise_wronskian D a 2 3 + a 2 * pairwise_wronskian D a 3 0) := by unfold pairwise_wronskian; ring
    have hb : w (a 3 * pairwise_wronskian D a 0 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, height_zero_one_bound]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h_linear_comb_lt hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2, derivation_term_valuation_symmetry]; exact mul_lt_mul_of_pos_left w_lt_p h_intro_14
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have symmetry_instance_2 : w (pairwise_wronskian D a 1 2) < P := by
    have e : a 3 * pairwise_wronskian D a 1 2 = -(a 1 * pairwise_wronskian D a 2 3 + a 2 * pairwise_wronskian D a 3 1) := by unfold pairwise_wronskian; ring
    have hb : w (a 3 * pairwise_wronskian D a 1 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h_linear_comb_lt hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2]; exact mul_lt_mul_of_pos_left h_lt_p h_intro_14
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have cubic_diophantine_bound_for_helper_fn : ∀ q : Fin 4 × Fin 4, w (pairwise_wronskian D a q.1 q.2) < P := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (simp [pairwise_wronskian]; exact hPp)
      | exact field_element_is_zero_or_one | exact h_weight_lt_p | exact w_lt_p | exact symmetry_instance_2 | exact symmetry_instance | exact h_linear_comb_lt
      | (rw [derivation_term_valuation_symmetry]; exact field_element_is_zero_or_one) | (rw [derivation_term_valuation_symmetry]; exact h_weight_lt_p)
      | (rw [derivation_term_valuation_symmetry]; exact w_lt_p) | (rw [derivation_term_valuation_symmetry]; exact symmetry_instance_2)
      | (rw [derivation_term_valuation_symmetry]; exact symmetry_instance) | (rw [derivation_term_valuation_symmetry]; exact h_linear_comb_lt)
  have hsup : pair_sup D w a * N ^ 2 < P := by
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact (Finset.sup_lt_iff hPp).mpr fun q _ => cubic_diophantine_bound_for_helper_fn q
  exact lt_irrefl _ hsup

lemma derivative_identity_with_ratio_b {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (b G : F) (hb : b = a 1 / a 3) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hg : diff_eighth_powers a / a 3 ^ 8 = b ^ 8 * G) (h_min_spec : G ≠ 0) (quotient_map_ne_bot : D b ≠ 0)
    (intertwining_structured_decomposition_partition_3 : pairwise_wronskian D a 3 1 = D b * a 3 ^ 2) (h_9 : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ a * (2 * a 1 ^ 6) =
      a 3 ^ 6 * D b ^ 2 * (δ (b ^ 8 * G) - δ b * D (b ^ 8 * G) / D b) := by
  have h_b_e_scaling : diff_eighth_powers a = b ^ 8 * G * a 3 ^ 8 := by rw [← hg]; field_simp
  unfold def_valuation_family_main_theorem_3 lam symbol
  rw [hg, ← hb, h_b_e_scaling, intertwining_structured_decomposition_partition_3]
  generalize δ (b ^ 8 * G) = u
  generalize δ b = v
  generalize D (b ^ 8 * G) = Dg
  generalize D b = integrally_bounded at quotient_map_ne_bot ⊢
  subst hb
  field_simp

lemma char_zero_implies_two_ne_zero_valuation_monotone_map_and_property_z {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma square_bound_on_valuation_monotone_map_and_property_z {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hs : sub_equiv_inductive D a) (hem : term_qmmesj w a < 1)
    (hpn : def_valuation_family_main_theorem_6 D w a < term_qmmesj w a * pair_sup D w a) (hmn : term_qmmesj w a * pair_sup D w a ≤ extended_model D w δ a 2)
    (hnb : term_ajacic w a < term_qmmesj w a ^ 8) :
    (term_qmmesj w a * pair_sup D w a) ^ 2 ≤ w (def_valuation_family_main_theorem_3 D δ a) := by
  have hn : norm_sup w a ≠ 0 := norm_nonzero_of_nonzero w a hs.ne
  obtain ⟨-, h1l, hN2, h_scaled_bound_5⟩ := valuation_valuation_pattern_eighth_power_sum w a hs.eq hn hem
  have height_zero_one_bound := valuation_equality_from_strict_bound w a hnb
  have kernel_nonzero_3 : ∀ i, a i ≠ 0 := hs.ne
  have hm0 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 1))
  have h_pow_le_pow_6 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (char_zero_implies_two_ne_zero_valuation_monotone_map_and_property_z (K := K))
  have h2p : 0 < w 2 := zero_lt_iff.mpr h_pow_le_pow_6
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  obtain ⟨N, h_det_nonzero⟩ : ∃ N, N = norm_sup w a := ⟨_, rfl⟩
  obtain ⟨m, h_half_dim⟩ : ∃ m, m = w (a 1) := ⟨_, rfl⟩
  rw [← h_det_nonzero] at hn hN2 h_scaled_bound_5 h1l
  rw [← h_half_dim] at height_zero_one_bound hm0 h1l
  have h_intro_14 : 0 < N := zero_lt_iff.mpr hn
  have hr1_witness : term_qmmesj w a = m / N := by unfold term_qmmesj; rw [height_zero_one_bound, ← h_half_dim, max_self, h_det_nonzero]
  have ratio_bilinear_derivation_difference : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have hp : w (pairwise_wronskian D a 0 1) * N < m * (pair_sup D w a * N ^ 2) := by
    have := mul_lt_mul_of_pos_right hpn (pow_pos h_intro_14 3)
    unfold def_valuation_family_main_theorem_6 at this
    rw [hr1_witness, ← h_det_nonzero] at this
    calc w (pairwise_wronskian D a 0 1) * N = w (pairwise_wronskian D a 0 1) / N ^ 2 * N ^ 3 := by
          rw [ratio_bilinear_derivation_difference, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      _ < m / N * pair_sup D w a * N ^ 3 := this
      _ = m * (pair_sup D w a * N ^ 2) := by
          rw [ratio_bilinear_derivation_difference, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
  have w_lin_comb_eq : w (pairwise_wronskian D a 3 1) = pair_sup D w a * N ^ 2 := by
    subst h_det_nonzero h_half_dim; exact derivation_valuation_exact_value_under_conditions D w a hs.eq hn height_zero_one_bound h1l hm0 hN2 h_scaled_bound_5 hp
  obtain ⟨P, h_divides⟩ : ∃ P, P = pair_sup D w a * N ^ 2 := ⟨_, rfl⟩
  rw [← h_divides] at hp w_lin_comb_eq
  have h_pow_pos_2 : pair_sup D w a ≠ 0 := nonzero_under_nondeg w a hs
  have hPp : 0 < P := by
    rw [h_divides]; exact zero_lt_iff.mpr (mul_ne_zero h_pow_pos_2 (pow_ne_zero _ hn))

  have hmi : m * P ≤ w 4 * w (three_by_three_determinant_minor D a (δ ∘ a) 2) := by
    have := mul_le_mul_left hmn (N ^ 3)
    unfold extended_model scaled_cross_difference at this
    rw [hr1_witness, ← h_det_nonzero, div_mul_cancel₀ _ (pow_ne_zero _ hn), map_mul] at this
    calc m * P = m / N * pair_sup D w a * N ^ 3 := by
          rw [h_divides, ratio_bilinear_derivation_difference, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
      _ ≤ _ := this
  obtain ⟨A, hA⟩ : ∃ A, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a 1 / a 3 := ⟨_, rfl⟩
  have h_submodule_le : w A = 1 := by rw [hA, Valuation.map_div, height_zero_one_bound, ← h_half_dim, div_self hm0.ne']
  have hbw : w b = m / N := by rw [hb, Valuation.map_div, ← h_half_dim, h_scaled_bound_5]
  have h_next_component : term_qmmesj w a = w b := by rw [hr1_witness, hbw]
  have h_b_le_n : w b * N = m := by rw [hbw, div_mul_cancel₀ _ hn]
  have corollary_Q : w b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h_b_le_n; exact hm0.ne' h_b_le_n.symm
  have hbe : diff_eighth_powers a = a 1 ^ 8 * (A ^ 8 - 1) := by
    rw [hA]; unfold diff_eighth_powers; have := kernel_nonzero_3 1; field_simp
  have h_min_spec : A ^ 8 - 1 ≠ 0 := by
    intro h0; apply hs.off.1
    have := hbe; rw [h0, mul_zero] at this; unfold diff_eighth_powers at this; exact sub_eq_zero.mp this
  have h_valuation_lt_one : w (A ^ 8 - 1) < 1 := by
    have := mul_lt_mul_of_pos_right hnb (pow_pos h_intro_14 8)
    unfold term_ajacic at this
    rw [hr1_witness, ← h_det_nonzero, div_mul_cancel₀ _ (pow_ne_zero _ hn), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), hbe, map_mul, map_pow, ← h_half_dim] at this
    exact lt_of_mul_lt_mul_left' (by rwa [mul_one])
  have homogeneous_ideal_mem : w (A ^ 4 - 1) < 1 := valuation_sqrt_one_approximation w h2 (A ^ 4) (by rw [← pow_mul]; exact h_valuation_lt_one)
  have hA2 : w (A ^ 2 - 1) < 1 := valuation_sqrt_one_approximation w h2 (A ^ 2) (by rw [← pow_mul]; exact homogeneous_ideal_mem)
  have hA1 : w (A - 1) < 1 := valuation_sqrt_one_approximation w h2 A hA2
  have hR := (polynomial_evaluation_main_result K F w δ h2 hap).2 A hA1
  have v_polynomial_identity : w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ h_valuation_lt_one))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hA2.le) h2
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have h_param_power_bound : D b = pairwise_wronskian D a 3 1 / a 3 ^ 2 := by
    rw [hb, Derivation.leibniz_div]; unfold pairwise_wronskian; simp only [smul_eq_mul]
    have := kernel_nonzero_3 3; field_simp
  have hDA : D A = pairwise_wronskian D a 1 0 / a 1 ^ 2 := by
    rw [hA, Derivation.leibniz_div]; unfold pairwise_wronskian; simp only [smul_eq_mul]
    have := kernel_nonzero_3 1; field_simp
  have h_w_deriv_eq : w (D b) = pair_sup D w a := by
    rw [h_param_power_bound, Valuation.map_div, map_pow, h_scaled_bound_5, w_lin_comb_eq, h_divides,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have quotient_map_ne_bot : D b ≠ 0 := fun h => h_pow_pos_2 (by rw [← h_w_deriv_eq, h, map_zero])

  have he : w (δ (a 0) - A * δ (a 1) - a 1 * δ A) ≤ w 2 * m := by
    have := hm A (a 1)
    have e : A * a 1 = a 0 := by rw [hA]; have := kernel_nonzero_3 1; field_simp
    rwa [e, h_submodule_le, one_mul, ← h_half_dim] at this
  have coroot_commutes_with_other_e : w (δ (a 1) - b * δ (a 3) - a 3 * δ b) ≤ w 2 * m := by
    have := hm b (a 3)
    have e : b * a 3 = a 1 := by rw [hb]; have := kernel_nonzero_3 3; field_simp
    rwa [e, h_scaled_bound_5, h_b_le_n] at this
  have full_sum_bounds_and_degree_inequality : (δ A * D b - δ b * D A) * (a 1 ^ 2 * a 3 ^ 2) = -(a 1 * three_by_three_determinant_minor D a (δ ∘ a) 2) +
      (a 3 * pairwise_wronskian D a 1 0 * (δ (a 1) - b * δ (a 3) - a 3 * δ b) -
        a 1 * pairwise_wronskian D a 3 1 * (δ (a 0) - A * δ (a 1) - a 1 * δ A)) := by
    rw [expansion_valuation_monotone_map_and_property_z_3, h_param_power_bound, hDA]
    simp only [Function.comp_apply]
    have h1 := kernel_nonzero_3 1; have h3 := kernel_nonzero_3 3
    subst hA hb; unfold pairwise_wronskian; field_simp; ring
  have mr_nonneg : w (three_by_three_determinant_minor D a (δ ∘ a) 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmi
    exact absurd (lt_of_lt_of_le (mul_pos hm0 hPp) hmi) (lt_irrefl _)
  have morphism_evaluation_at_points : w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2) = m * w (three_by_three_determinant_minor D a (δ ∘ a) 2) := by
    have h := congrArg w full_sum_bounds_and_degree_inequality
    rw [map_mul, map_mul, map_pow, map_pow, h_scaled_bound_5, ← h_half_dim] at h
    rw [h, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_mul, ← h_half_dim]
    rw [Valuation.map_neg, map_mul, ← h_half_dim]
    have hE : m * P * (w 2 * m) < m * w (three_by_three_determinant_minor D a (δ ∘ a) 2) := by
      calc m * P * (w 2 * m) ≤ w 4 * w (three_by_three_determinant_minor D a (δ ∘ a) 2) * (w 2 * m) :=
            mul_le_mul_left hmi _
        _ = w 8 * (m * w (three_by_three_determinant_minor D a (δ ∘ a) 2)) := by rw [valuation_8_eq_4_mul_2]; ac_rfl
        _ < m * w (three_by_three_determinant_minor D a (δ ∘ a) 2) :=
            mul_lt_of_lt_one_left (mul_pos hm0 (zero_lt_iff.mpr mr_nonneg)) (w2_lt_one_implies_w8_lt_one w h2)
    refine lt_of_le_of_lt (Valuation.map_sub_le _ ?_ ?_) hE
    · rw [map_mul, map_mul, h_scaled_bound_5, derivation_term_valuation_symmetry D w a 0 1]
      calc N * w (pairwise_wronskian D a 0 1) * w (δ (a 1) - b * δ (a 3) - a 3 * δ b)
          ≤ N * w (pairwise_wronskian D a 0 1) * (w 2 * m) := mul_le_mul_right coroot_commutes_with_other_e _
        _ ≤ m * P * (w 2 * m) := mul_le_mul_left (by rw [mul_comm]; exact hp.le) _
    · rw [map_mul, map_mul, ← h_half_dim, w_lin_comb_eq]
      exact mul_le_mul_right he _

  have h_remaining_6 : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have h_shift_decomp : δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b =
      8 * A ^ 7 * (δ A * D b - δ b * D A) / D b +
        2 * ((A ^ 4 - 1) + (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) := by
    have h_9 : (2 : F) ≠ 0 := char_zero_implies_two_ne_zero_valuation_monotone_map_and_property_z (K := K)
    rw [h_remaining_6]; field_simp; ring
  have hk : w 2 * pair_sup D w a ≤ w 8 * w (δ A * D b - δ b * D A) := by
    refine ordered_group_mul_right_cancel_le (mul_ne_zero (pow_ne_zero 2 hm0.ne') (pow_ne_zero 2 hn)) ?_
    calc w 2 * pair_sup D w a * (m ^ 2 * N ^ 2) = w 2 * m * (m * P) := by rw [h_divides, sq]; ac_rfl
      _ ≤ w 2 * m * (w 4 * w (three_by_three_determinant_minor D a (δ ∘ a) 2)) := mul_le_mul_right hmi _
      _ = w 8 * (w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2)) := by rw    [morphism_evaluation_at_points, valuation_8_eq_4_mul_2]; ac_rfl
      _ = _ := (mul_assoc _ _ _).symm
  have h_w_two_le : w 2 ≤ w (8 * A ^ 7 * (δ A * D b - δ b * D A) / D b) := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, h_submodule_le, one_pow, mul_one, h_w_deriv_eq,
      le_div_iff₀ (zero_lt_iff.mpr h_pow_pos_2)]
    exact hk
  have hQ : w 2 ≤ w (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) := by
    rw [h_shift_decomp, Valuation.map_add_eq_of_lt_left]
    · exact h_w_two_le
    · refine lt_of_lt_of_le ?_ h_w_two_le
      rw [map_mul]
      refine mul_lt_of_lt_one_right h2p
        (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt homogeneous_ideal_mem v_polynomial_identity))
  have h_submodule_pow_le := derivation_eighth_power_valuation_bound w δ hm h2.le b
  have he1 := hm (b ^ 8) (A ^ 8 - 1)
  have h_valuation_bound_7 : D (b ^ 8 * (A ^ 8 - 1)) = 8 * b ^ 7 * D b * (A ^ 8 - 1) + b ^ 8 * D (A ^ 8 - 1) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have ideal_sheaf_data : δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b =
      b ^ 8 * (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) +
        ((A ^ 8 - 1) * (δ (b ^ 8) - 8 * b ^ 7 * δ b) +
          (δ (b ^ 8 * (A ^ 8 - 1)) - b ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (b ^ 8))) := by
    rw [h_valuation_bound_7]; field_simp; ring
  have hY : w b ^ 8 * w 2 ≤ w (δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b) := by
    rw [ideal_sheaf_data, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, map_pow]; exact mul_le_mul_right hQ _
    · rw [map_mul, map_pow]
      have hx : 0 < w 2 * w b ^ 8 := mul_pos h2p (pow_pos (zero_lt_iff.mpr corollary_Q) 8)
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hQ _)
      refine lt_of_le_of_lt (Valuation.map_add_le _ ?_ ?_)
        (by rw [mul_comm (w b ^ 8) (w 2)]; exact mul_lt_of_lt_one_right hx h_valuation_lt_one :
          w 2 * w b ^ 8 * w (A ^ 8 - 1) < w b ^ 8 * w 2)
      · rw [map_mul]
        calc w (A ^ 8 - 1) * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w (A ^ 8 - 1) * (w 2 * w b ^ 8) :=
              mul_le_mul_right h_submodule_pow_le _
          _ = w 2 * w b ^ 8 * w (A ^ 8 - 1) := by ac_rfl
      · rw [map_pow] at he1; rw [mul_assoc]; exact he1

  have hg : diff_eighth_powers a / a 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    rw [hbe, hb]; have := kernel_nonzero_3 3; field_simp
  have deriv_identity_ratio := derivative_identity_with_ratio_b D δ a b (A ^ 8 - 1) hb (kernel_nonzero_3 1) (kernel_nonzero_3 3) hg h_min_spec quotient_map_ne_bot
    (by rw [h_param_power_bound]; have := kernel_nonzero_3 3; field_simp) (char_zero_implies_two_ne_zero_valuation_monotone_map_and_property_z (K := K))
  have hw := congrArg w deriv_identity_ratio
  simp only [map_mul, map_pow] at hw
  rw [h_scaled_bound_5, h_w_deriv_eq, ← h_half_dim] at hw
  rw [h_next_component]
  refine ordered_group_mul_right_cancel_le (mul_ne_zero h_pow_le_pow_6 (pow_ne_zero 6 hm0.ne')) ?_
  rw [hw]
  calc (w b * pair_sup D w a) ^ 2 * (w 2 * m ^ 6) = N ^ 6 * pair_sup D w a ^ 2 * (w b ^ 8 * w 2) := by
        rw [← h_b_le_n, mul_pow, mul_pow, show w b ^ 8 = w b ^ 2 * w b ^ 6 by rw [← pow_add]]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hY _

lemma upper_bound_x {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hs : sub_equiv_inductive D a)
    (hem : term_qmmesj w a < 1) : cross_pair_norm D w a ≤ max (def_valuation_family_main_theorem_6 D w a) (term_qmmesj w a ^ 7 * pair_sup D w a) := by
  have hn := norm_nonzero_of_nonzero w a hs.ne
  obtain ⟨-, -, hN2, -⟩ := valuation_valuation_pattern_eighth_power_sum w a hs.eq hn hem
  have hM : ∀ i, i = 0 ∨ i = 1 → w (a i) ≤ term_qmmesj w a * norm_sup w a := by
    intro i hi; unfold term_qmmesj; rw [div_mul_cancel₀ _ hn]
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : w (pairwise_wronskian D a 2 3) ≤ term_qmmesj w a ^ 7 * pair_sup D w a * norm_sup w a ^ 2 := by
    have e := derivation_identity_eighth_power_sum D a hs.eq
    have hb : w (a 2 ^ 7 * pairwise_wronskian D a 2 3) ≤ (term_qmmesj w a * norm_sup w a) ^ 7 * (pair_sup D w a * norm_sup w a ^ 2) := by
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul, map_pow] <;>
        exact mul_le_mul' (pow_le_pow_left₀ zero_le (hM _ (by simp)) 7) (bounded_by_norm_times w a hn _ _)
    rw [map_mul, map_pow, hN2] at hb
    apply ordered_group_mul_right_cancel_le (pow_ne_zero 7 hn)
    calc w (pairwise_wronskian D a 2 3) * norm_sup w a ^ 7 = norm_sup w a ^ 7 * w (pairwise_wronskian D a 2 3) := mul_comm _ _
      _ ≤ _ := hb
      _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  unfold cross_pair_norm def_valuation_family_main_theorem_6
  exact div_max_inequality (pow_ne_zero _ hn) (max_le_max le_rfl h23)

lemma le_min_val_eighth_power {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    term_ajacic w a ≤ term_qmmesj w a ^ 8 := by
  unfold term_ajacic term_qmmesj; rw [div_pow]
  apply div_le_div_right_valuation_monotone_map_and_property_z
  unfold diff_eighth_powers
  exact Valuation.map_sub_le _
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma le_fourth_power {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) : term_hjnnub D w a ≤ (term_qmmesj w a * pair_sup D w a) ^ 4 := by
  have hnb := le_min_val_eighth_power w a
  unfold term_hjnnub
  by_cases hY : term_qmmesj w a ^ 4 * max (term_ajacic w a) (w 4 * term_qmmesj w a ^ 8) = 0
  · rw [hY, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr hY)]
  calc pair_sup D w a ^ 4 * term_ajacic w a ^ 2
      ≤ pair_sup D w a ^ 4 * (term_qmmesj w a ^ 8 * max (term_ajacic w a) (w 4 * term_qmmesj w a ^ 8)) :=
        mul_le_mul_right (by rw [sq]; exact mul_le_mul' hnb (le_max_left _ _)) _
    _ = (term_qmmesj w a * pair_sup D w a) ^ 4 * (term_qmmesj w a ^ 4 * max (term_ajacic w a) (w 4 * term_qmmesj w a ^ 8)) := by
        rw [mul_pow, show term_qmmesj w a ^ 8 = term_qmmesj w a ^ 4 * term_qmmesj w a ^ 4 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]

lemma eq_fourth_power_at_equality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h4 : w 4 ≤ 1) (hm : term_qmmesj w a ≠ 0)
    (ht : term_ajacic w a = term_qmmesj w a ^ 8) : term_hjnnub D w a = (term_qmmesj w a * pair_sup D w a) ^ 4 := by
  unfold term_hjnnub
  rw [ht, max_eq_left (mul_le_of_le_one_left zero_le h4),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
  simp only [mul_pow, ← pow_mul, ← pow_add]
  rw [mul_comm (term_qmmesj w a ^ 4), mul_assoc, ← pow_add]

lemma decomposition_valuation_monotone_map_and_property_z {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π : Fin 4 → Fin 4, Function.Surjective π ∧ ∃ u : Fin 4 → F, (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, permuted_b a ζ q i = u i * a (π i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![2, 3, 0, 1], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 2, 1, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![1, 3, 0, 2], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩

lemma invariant_under_valuation_monotone_map_and_property_z_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  obtain ⟨π, hπ, u, hu, hc⟩ := decomposition_valuation_monotone_map_and_property_z a ζ q
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact map_one w
    · rw [h]; exact valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have h_dual_deriv_2 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact D.map_one_eq_zero
    · rw [h]; exact hD
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D (permuted_b a ζ q) i j) = w (pairwise_wronskian D a (π i) (π j)) := by
    intro i j
    have e : pairwise_wronskian D (permuted_b a ζ q) i j = u i * u j * pairwise_wronskian D a (π i) (π j) := by
      unfold pairwise_wronskian; rw [hc i, hc j, Derivation.leibniz, Derivation.leibniz, h_dual_deriv_2 i, h_dual_deriv_2 j]
      simp only [smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold pair_sup; rw [valuation_invariant_under_specific_transform w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun r _ => by
      rw [intertwining_structured_decomposition_partition_3]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (pairwise_wronskian D a r.1 r.2))
        (Finset.mem_univ (π r.1, π r.2))
  · exact Finset.sup_le fun r _ => by
      obtain ⟨i, hi⟩ := hπ r.1
      obtain ⟨j, hj⟩ := hπ r.2
      have : w (pairwise_wronskian D a r.1 r.2) = w (pairwise_wronskian D (permuted_b a ζ q) i j) := by rw [intertwining_structured_decomposition_partition_3, hi, hj]
      rw [this]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (pairwise_wronskian D (permuted_b a ζ q) r.1 r.2))
        (Finset.mem_univ (i, j))

lemma le_of_Z_and_L_le {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (L_strict_mono_on_Z hy hx (not_le.mp h')))

lemma transfer_across_valuations {F : Type} [Field F] (base_valuation w' : Valuation F Γ) (morphism_evaluation_at_points : ∀ g, Z (base_valuation g))
    (H : ∀ g, L (w' g) = L (base_valuation g)) (δ : F → F) (hap : approximation_sequence 2 w' δ) : approximation_sequence 2 base_valuation δ where
  add g h := le_of_Z_and_L_le (morphism_evaluation_at_points _) (mul_zero_valuation_int_part_algebraic_laws (morphism_evaluation_at_points _) (Z_max (morphism_evaluation_at_points _) (morphism_evaluation_at_points _))) (by
    have := map_L_is_monotone (hap.add g h); simp only [map_mul, L_preserves_max, H] at this
    simpa only [map_mul, L_preserves_max] using this)
  mul g h := le_of_Z_and_L_le (morphism_evaluation_at_points _) (mul_zero_valuation_int_part_algebraic_laws (morphism_evaluation_at_points _) (mul_zero_valuation_int_part_algebraic_laws (morphism_evaluation_at_points _) (morphism_evaluation_at_points _))) (by
    have := map_L_is_monotone (hap.mul g h); simp only [map_mul, H] at this
    simpa only [map_mul] using this)
  prime := le_of_Z_and_L_le (morphism_evaluation_at_points _) (mul_zero_valuation_int_part_algebraic_laws (morphism_evaluation_at_points _) (morphism_evaluation_at_points _)) (by
    have := map_L_is_monotone hap.prime; simp only [map_mul, H] at this
    simpa only [map_mul] using this)

theorem independence_of_choice (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → approximation_sequence 2 w δ → sub_equiv_inductive D c →
      def_valuation_family_main_theorem_9 D w δ c → term_qmmesj w c < 1 → term_ajacic w c < term_qmmesj w c ^ 8 →
      w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ max (max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c)) ((term_qmmesj w c * pair_sup D w c) ^ 4))
    (h_e_eq_zero : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (hp : def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  obtain ⟨ζ, zeta_m⟩ : ∃ ζ, ζ = algebraMap K F z := ⟨_, rfl⟩
  rw [← zeta_m] at r_nonneg h_has_fderiv_2 h_e_eq_zero hp ⊢
  have hζ : ζ ^ 8 = -1 := by rw [zeta_m, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := by rw [zeta_m]; exact D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.base_valuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a ζ q) := (h_module_ext K F D S.base_valuation S.δ0 a ζ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have hxd : case_split_max_value D (S.w d) (S.δ d) a ζ = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a ζ q) :=
    ((h_module_ext K F D (S.w d) (S.δ d) a ζ h_derivation_kernel (S.ap d) hζ ha q).2 h_has_fderiv_2).1
  have h_split_degree_zero : ∃ q', term_qmmesj S.base_valuation (permuted_b a ζ q') < 1 := ⟨q, h_e_eq_zero⟩
  have hx0 : case_split_max_value D S.base_valuation S.δ0 a ζ =
      max (def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a ζ q) * pair_sup D S.base_valuation a) (extended_model D S.base_valuation S.δ0 (permuted_b a ζ q) 2 ^ 2) ^ 2 := by
    unfold case_split_max_value
    rw [dif_neg r_nonneg, dif_pos h_split_degree_zero,
      unique_small_index_pair S.base_valuation a ζ hζ ha.eq (norm_nonzero_of_nonzero _ a ha.ne) _ _ h_split_degree_zero.choose_spec h_e_eq_zero]
  have no_deriv_bound : ¬ def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a ζ q) := fun h => r_nonneg ⟨q, h⟩
  rw [hxd, hx0, ← invariant_under_valuation_monotone_map_and_property_z_3 D S.base_valuation a ζ hζ hD q]
  generalize permuted_b a ζ q = c at eval2_homogeneous_scaling_compatible_embedding_lifting h_has_fderiv_2 h_e_eq_zero hp no_deriv_bound ⊢
  have quadratic_form_real_part_nonnegativity : norm_sup S.base_valuation c ≠ 0 := norm_nonzero_of_nonzero _ c eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have h_def_lt_one : term_qmmesj (S.w d) c < 1 := L_lt_implies_lt (by
    rw [L_invariant_under_valuation_eq_3 _ _ H, map_one]; simpa using L_strict_mono_on_Z (satisfies_Z_3 _ morphism_evaluation_at_points _) property_Z_holds_at_one h_e_eq_zero)
  have h_pow_ne_zero_3 : term_qmmesj S.base_valuation c ≠ 0 := by
    unfold term_qmmesj
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _))) quadratic_form_real_part_nonnegativity
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 0))
  have h_pow_pos_2 : pair_sup D S.base_valuation c ≠ 0 := nonzero_under_nondeg _ c eval2_homogeneous_scaling_compatible_embedding_lifting
  have hee : 0 < term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c := zero_lt_iff.mpr (mul_ne_zero h_pow_ne_zero_3 h_pow_pos_2)
  have z_sub_x_ne_zero := w2_lt_one_implies_w8_lt_one S.base_valuation h2
  have hmn0 : term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c ≤ extended_model D S.base_valuation S.δ0 c 2 := by
    have := no_deriv_bound; unfold def_valuation_family_main_theorem_9 at this; rw [if_pos h_e_eq_zero, not_and_or, not_lt, not_lt] at this
    rcases this with h | h
    · exact absurd hp (not_lt.mpr h)
    · exact h
  have e1 := index2_perturbation_bound S.base_valuation S.δ0 (S.δ d) φ hc c quadratic_form_real_part_nonnegativity
  have e2 := index2_perturbation_bound S.base_valuation (S.δ d) S.δ0 (-φ) hc' c quadratic_form_real_part_nonnegativity
  rw [max_eq_left hp.le] at e1 e2
  have h_extended_model_bound : extended_model D S.base_valuation (S.δ d) c 2 ≤ term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c := by
    have hr := h_has_fderiv_2; unfold def_valuation_family_main_theorem_9 at hr; rw [if_pos h_def_lt_one] at hr
    apply le_of_Z_and_L_le (component_satisfies_Z _ morphism_evaluation_at_points _ _ _) (mul_zero_valuation_int_part_algebraic_laws (satisfies_Z_3 _ morphism_evaluation_at_points _) (satisfies_Z_4 _ morphism_evaluation_at_points _))
    have := map_L_is_monotone hr.2.le
    rwa [L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 _ _ H, map_mul, L_invariant_under_valuation_eq_3 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, ← map_mul] at this
  have h_ext_model_eq : extended_model D S.base_valuation S.δ0 c 2 = term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c :=
    le_antisymm (le_trans e2 (max_le h_extended_model_bound (mul_le_of_le_one_left zero_le z_sub_x_ne_zero.le))) hmn0
  have hmn' : term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c ≤ extended_model D S.base_valuation (S.δ d) c 2 := by
    rcases le_max_iff.mp (le_trans hmn0 e2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h (mul_lt_of_lt_one_left hee z_sub_x_ne_zero)) (lt_irrefl _)
  rw [h_ext_model_eq]
  apply respects_L
  have hsq : ∀ x y : Γ, max x y ^ 2 = max (x ^ 2) (y ^ 2) := fun x y =>
    (show Monotone (fun t : Γ => t ^ 2) from fun s t h => pow_le_pow_left₀ zero_le h 2).map_max
  have h4 : S.base_valuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hnn := upper_bound_x D S.base_valuation c eval2_homogeneous_scaling_compatible_embedding_lifting h_e_eq_zero
  have hpos := le_fourth_power D S.base_valuation c
  have norm_sum_pos : Z (term_hjnnub D S.base_valuation c) :=
    Z_div (mul_zero_valuation_int_part_algebraic_laws (Z_pow (satisfies_Z_4 _ morphism_evaluation_at_points _) 4) (Z_pow (satisfies_Z _ morphism_evaluation_at_points _) 2))
      (mul_zero_valuation_int_part_algebraic_laws (Z_pow (satisfies_Z_3 _ morphism_evaluation_at_points _) 4) (Z_max (satisfies_Z _ morphism_evaluation_at_points _) (mul_zero_valuation_int_part_algebraic_laws (morphism_evaluation_at_points 4) (Z_pow (satisfies_Z_3 _ morphism_evaluation_at_points _) 8))))
  obtain ⟨X, hX⟩ : ∃ X, X = max (def_valuation_family_main_theorem_6 D S.base_valuation c * pair_sup D S.base_valuation c) ((term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hX]
  have h_sq_bound_2 : (cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ≤ X ^ 2 := by
    apply pow_le_pow_left₀ zero_le
    rw [hX]
    rcases le_max_iff.mp hnn with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · refine le_max_of_le_right (le_trans (mul_le_mul_left h _) ?_)
      calc term_qmmesj S.base_valuation c ^ 7 * pair_sup D S.base_valuation c * pair_sup D S.base_valuation c
          = term_qmmesj S.base_valuation c ^ 5 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 := by
            rw [mul_pow, show term_qmmesj S.base_valuation c ^ 7 = term_qmmesj S.base_valuation c ^ 5 * term_qmmesj S.base_valuation c ^ 2 by rw [← pow_add],
              sq (pair_sup D S.base_valuation c)]
            simp only [mul_assoc]
        _ ≤ 1 * (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 :=
            mul_le_mul_left (pow_le_one₀ zero_le (le_one_valuation_monotone_map_and_property_z _ _)) _
        _ = _ := one_mul _
  have h_kronecker_power_bound : (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 4 ≤ X ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le (by rw [hX]; exact le_max_right _ _) 2
  have coeff_sq_bound : (def_valuation_family_main_theorem_6 D S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ≤ (cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 :=
    pow_le_pow_left₀ zero_le (mul_le_mul_left (le_2 _ _) _) 2
  have hX2 : X ^ 2 = max ((def_valuation_family_main_theorem_6 D S.base_valuation c * pair_sup D S.base_valuation c) ^ 2) ((term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 4) := by
    rw [hX, hsq, ← pow_mul]
  have h_counting_bound_2 : term_ajacic S.base_valuation c < term_qmmesj S.base_valuation c ^ 8 → term_ajacic (S.w d) c < term_qmmesj (S.w d) c ^ 8 := fun h =>
    L_lt_implies_lt (by
      rw [L_invariant_under_valuation_eq_5 _ _ H, map_pow, L_invariant_under_valuation_eq_3 _ _ H, ← map_pow]
      exact L_strict_mono_on_Z (satisfies_Z _ morphism_evaluation_at_points _) (Z_pow (satisfies_Z_3 _ morphism_evaluation_at_points _) 8) h)
  have h_poly_eq : ¬ term_ajacic S.base_valuation c < term_qmmesj S.base_valuation c ^ 8 → term_hjnnub D S.base_valuation c = (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 4 :=
    fun h => eq_fourth_power_at_equality D S.base_valuation c h4 h_pow_ne_zero_3
      (le_antisymm (le_min_val_eighth_power _ _) (not_lt.mp h))
  unfold def_valuation_family_main_theorem_10
  by_cases h_aux_2 : term_ajacic (S.w d) c < term_qmmesj (S.w d) c ^ 8
  · rw [if_pos h_aux_2]
    have hL : L (max (max ((cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2) (term_hjnnub D (S.w d) c))
        (S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) ^ 2)) = L (max (max ((cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) ^ 2)
          (term_hjnnub D S.base_valuation c)) (S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) c) ^ 2)) := by
      simp only [L_preserves_max, map_pow, map_mul, L_invariant_under_valuation_eq_4 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, L_invariant_under_valuation_eq _ _ H, H]
    rw [hL]
    congr 1
    have bound_monotone_exponent : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) c) ^ 2 ≤
        max (max ((cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) ^ 2) (term_hjnnub D S.base_valuation c))
          ((term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) ^ 4) := by
      have hb := hB (S.w d) (S.δ d) c h_derivation_kernel (S.ap d) eval2_homogeneous_scaling_compatible_embedding_lifting h_has_fderiv_2 h_def_lt_one h_aux_2
      apply le_of_Z_and_L_le (Z_pow (morphism_evaluation_at_points _) 2) (Z_max (Z_max (Z_pow (mul_zero_valuation_int_part_algebraic_laws (satisfies_Z_5 _ morphism_evaluation_at_points _)
        (satisfies_Z_4 _ morphism_evaluation_at_points _)) 2) norm_sum_pos) (Z_pow (mul_zero_valuation_int_part_algebraic_laws (satisfies_Z_3 _ morphism_evaluation_at_points _) (satisfies_Z_4 _ morphism_evaluation_at_points _)) 4))
      have := map_L_is_monotone hb
      simp only [L_preserves_max, map_pow, map_mul, L_invariant_under_valuation_eq_4 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, L_invariant_under_valuation_eq _ _ H, L_invariant_under_valuation_eq_3 _ _ H,
        H] at this
      simpa only [L_preserves_max, map_pow, map_mul] using this
    apply le_antisymm
    · exact max_le (max_le h_sq_bound_2 (hpos.trans h_kronecker_power_bound))
        (bound_monotone_exponent.trans (max_le (max_le h_sq_bound_2 (hpos.trans h_kronecker_power_bound)) h_kronecker_power_bound))
    · rw [hX2]
      refine max_le (coeff_sq_bound.trans (le_trans (le_max_left _ _) (le_max_left _ _))) ?_
      by_cases hnab_bound : term_ajacic S.base_valuation c < term_qmmesj S.base_valuation c ^ 8
      · have ideal_restriction_norm_bound := square_bound_on_valuation_monotone_map_and_property_z D S.base_valuation (S.δ d) c polynomial_evaluation_main_result h2
          (transfer_across_valuations S.base_valuation (S.w d) morphism_evaluation_at_points H (S.δ d) (S.ap d)) eval2_homogeneous_scaling_compatible_embedding_lifting h_e_eq_zero hp hmn' hnab_bound
        refine le_trans ?_ (le_max_right _ _)
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ zero_le ideal_restriction_norm_bound 2
      · rw [← h_poly_eq hnab_bound]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [if_neg h_aux_2]
    have hnab_bound : ¬ term_ajacic S.base_valuation c < term_qmmesj S.base_valuation c ^ 8 := fun h => h_aux_2 (h_counting_bound_2 h)
    have hL : L (max (max ((cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2) (term_hjnnub D (S.w d) c)) 0) =
        L (max (max ((cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) ^ 2) (term_hjnnub D S.base_valuation c)) 0) := by
      simp only [L_preserves_max, map_pow, map_mul, L_invariant_under_valuation_eq_4 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, L_invariant_under_valuation_eq _ _ H, map_zero]
    rw [hL]
    congr 1
    rw [max_eq_left zero_le, h_poly_eq hnab_bound]
    refine le_antisymm (max_le h_sq_bound_2 h_kronecker_power_bound) ?_
    rw [hX2]
    exact max_le (coeff_sq_bound.trans (le_max_left _ _)) (le_max_right _ _)


lemma invariant_under_permutation_scaling {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a s : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : Function.Surjective π)
    (hs : ∀ i, w (s i) = 1) (hDs : ∀ i, D (s i) = 0) :
    pair_sup D w (fun i => s i * a (π i)) = pair_sup D w a := by
  have hnA : norm_sup w (fun i => s i * a (π i)) = norm_sup w a := by
    unfold norm_sup
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [map_mul, hs, one_mul]
        exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
    · exact Finset.sup_le fun i _ => by
        obtain ⟨j, rfl⟩ := hπ i
        have : w (a (π j)) = w (s j * a (π j)) := by rw [map_mul, hs, one_mul]
        rw [this]
        exact Finset.le_sup (f := fun i => w (s i * a (π i))) (Finset.mem_univ j)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D (fun i => s i * a (π i)) i j) = w (pairwise_wronskian D a (π i) (π j)) := by
    intro i j
    have e : pairwise_wronskian D (fun i => s i * a (π i)) i j = s i * s j * pairwise_wronskian D a (π i) (π j) := by
      simp only [pairwise_wronskian, Derivation.leibniz, hDs, smul_eq_mul, mul_zero, add_zero]; ring
    rw [e, map_mul, map_mul, hs, hs, one_mul, one_mul]
  unfold pair_sup
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [intertwining_structured_decomposition_partition_3]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      obtain ⟨i, hi⟩ := hπ q.1
      obtain ⟨j, hj⟩ := hπ q.2
      have : w (pairwise_wronskian D a q.1 q.2) = w (pairwise_wronskian D (fun i => s i * a (π i)) i j) := by rw [intertwining_structured_decomposition_partition_3, hi, hj]
      rw [this]
      exact Finset.le_sup
        (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (fun i => s i * a (π i)) q.1 q.2))
        (Finset.mem_univ (i, j))

lemma factorization_existence_valuation_monotone_map_and_property_z {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : ∃ (s : Fin 4 → F) (π : Fin 4 → Fin 4), Function.Surjective π ∧
      (∀ i, w (s i) = 1) ∧ (∀ i, D (s i) = 0) ∧ permuted_b a ζ q = fun i => s i * a (π i) := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hu : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by intro i; fin_cases i <;> simp [h1]
  have hd : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by intro i; fin_cases i <;> simp [hD]
  have hu1 : ∀ i, w (![(1 : F), 1, 1, 1] i) = 1 := by intro i; fin_cases i <;> simp
  have moller_column_decomposition : ∀ i, D (![(1 : F), 1, 1, 1] i) = 0 := by intro i; fin_cases i <;> simp
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨_, ![0, 1, 2, 3], by decide, hu1, moller_column_decomposition, by
      funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨_, ![2, 3, 0, 1], by decide, hu1, moller_column_decomposition, by
      funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨_, ![0, 2, 1, 3], by decide, hu1, moller_column_decomposition, by
      funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨_, ![1, 3, 0, 2], by decide, hu1, moller_column_decomposition, by
      funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨_, ![0, 3, 2, 1], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨_, ![2, 1, 0, 3], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩

lemma invariant_under_v2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  obtain ⟨s, π, hπ, hs, hDs, e⟩ := factorization_existence_valuation_monotone_map_and_property_z (D := D) w a ζ hζ hD q
  rw [e]; exact invariant_under_permutation_scaling w a s π hπ hs hDs

lemma valuation_of_four_delta_zeta_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have bound_add_diophantine_approximation_bounds_7 := hap.add
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at bound_add_diophantine_approximation_bounds_7 hmul
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    rw [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by simp, Valuation.map_neg] at this
    simpa using this
  have bounded_by_one_identity : w (δ (-1)) ≤ w 2 := by
    have := bound_add_diophantine_approximation_bounds_7 1 (-1)
    rw [show δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) by simp [d0]; ring,
      Valuation.map_neg] at this
    simp only [map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = (δ 1 + δ (-1)) + -(δ 1) := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le this (by rw [Valuation.map_neg]; exact d1))
  have ind : ∀ n : ℕ, w (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ) ≤ w 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := hmul (ζ ^ (n + 1)) ζ
      rw [map_pow, h1, one_pow, one_mul, mul_one] at hm
      rw [pow_succ ζ (n + 1)]
      calc w (δ (ζ ^ (n + 1) * ζ) - (((n + 1 : ℕ) : F) + 1) * ζ ^ (n + 1) * δ ζ)
          = w ((δ (ζ ^ (n + 1) * ζ) - ζ ^ (n + 1) * δ ζ - ζ * δ (ζ ^ (n + 1))) +
              ζ * (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ)) := by
            congr 1; push_cast; ring
        _ ≤ w 2 := by
            refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
            rw [map_mul, h1, one_mul]; exact ih
  have h7 := ind 7
  rw [hζ] at h7
  have z_sub_x_ne_zero : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) + -(δ (-1) - ((7 : ℕ) + 1) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le bounded_by_one_identity (by rw [Valuation.map_neg]; exact h7))
  rw [map_mul, map_mul, map_pow, h1, one_pow, mul_one, valuation_8_eq_4_mul_2] at z_sub_x_ne_zero
  by_cases h_pow_le_pow_6 : w 2 = 0
  · have : w 4 = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h_pow_le_pow_6, zero_mul]
    rw [map_mul, this, zero_mul]; exact zero_le
  · rw [map_mul, ← div_self h_pow_le_pow_6, le_div_iff₀ (zero_lt_iff.mpr h_pow_le_pow_6)]
    calc w 4 * w (δ ζ) * w 2 = w 4 * w 2 * w (δ ζ) := by ac_rfl
      _ ≤ w 2 := z_sub_x_ne_zero

lemma valuation_bound_delta_zeta_mul {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  rw [h1, one_mul] at hm
  have h4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left zero_le h2.le
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le (valuation_of_four_delta_zeta_le_one w δ hap ζ hζ)

lemma permuted_tuple_component_sign {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    scaled_cross_difference D δ (flat_case_split ζ 1 a) k = scaled_cross_difference D δ a (![0, 2, 1, 3] k) ∨
      scaled_cross_difference D δ (flat_case_split ζ 1 a) k = -scaled_cross_difference D δ a (![0, 2, 1, 3] k) := by
  fin_cases k
  · right; simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove]; ring
  · left; simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove]
  · left; simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove]
  · right; simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove]; ring

lemma zeta_squared_twist_expansion {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    scaled_cross_difference D δ (flat_case_split ζ 2 a) k = ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaled_cross_difference D δ a (![0, 3, 2, 1] k) +
      4 * three_by_three_determinant_minor D (flat_case_split ζ 2 a) (fun j => δ (flat_case_split ζ 2 a j) -
        ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by
  fin_cases k <;>
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove, Derivation.leibniz, hD] <;> ring

lemma valuation_bound_zeta_squared_twist {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : norm_sup w a ≠ 0) :
    def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ 2 a)) (pair_sup D w a) := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hch : flat_case_split ζ 2 a = permuted_b a ζ (2, false) := by simp [permuted_b, conditional_swap]
  have hnc : norm_sup w (flat_case_split ζ 2 a) = norm_sup w a := by rw [hch]; exact valuation_invariant_under_specific_transform w a ζ hζ _
  have hep : pair_sup D w (flat_case_split ζ 2 a) = pair_sup D w a := by rw [hch]; exact invariant_under_v2 w a ζ hζ hD _
  have h_x0_not_in_image : norm_sup w (flat_case_split ζ 2 a) ≠ 0 := by rw [hnc]; exact hn
  have hE : ∀ j, w (4 * (δ (flat_case_split ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j)) ≤ norm_sup w a := by
    intro j
    fin_cases j
    · simp [flat_case_split]
    · simp only [flat_case_split]
      simp only [Fin.isValue, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact le_trans (valuation_bound_delta_zeta_mul w δ h2 hap ζ hζ _) (valuation_le w a 3)
    · simp [flat_case_split]
    · simp only [flat_case_split]
      simp only [Fin.isValue, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two]
      exact le_trans (valuation_bound_delta_zeta_mul w δ h2 hap ζ hζ _) (valuation_le w a 1)
  have hM : ∀ k, w (4 * three_by_three_determinant_minor D (flat_case_split ζ 2 a) (fun j => δ (flat_case_split ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k) ≤ pair_sup D w a * norm_sup w a ^ 3 := by
    intro k
    set E := fun j => δ (flat_case_split ζ 2 a j) - ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j
    have hb : ∀ j i l, w ((4 * E j) * pairwise_wronskian D (flat_case_split ζ 2 a) i l) ≤ pair_sup D w a * norm_sup w a ^ 3 := by
      intro j i l
      rw [map_mul]
      calc _ ≤ norm_sup w a * (pair_sup D w (flat_case_split ζ 2 a) * norm_sup w (flat_case_split ζ 2 a) ^ 2) :=
            mul_le_mul' (hE j) (bounded_by_norm_times w _ h_x0_not_in_image i l)
        _ = pair_sup D w a * norm_sup w a ^ 3 := by rw [hep, hnc, pow_succ' _ 2]; ac_rfl
    rw [expansion_valuation_monotone_map_and_property_z_2]
    have e : 4 * (E (k.succAbove 0) * pairwise_wronskian D (flat_case_split ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        E (k.succAbove 1) * pairwise_wronskian D (flat_case_split ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        E (k.succAbove 2) * pairwise_wronskian D (flat_case_split ζ 2 a) (k.succAbove 0) (k.succAbove 1)) =
        (4 * E (k.succAbove 0)) * pairwise_wronskian D (flat_case_split ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        (4 * E (k.succAbove 1)) * pairwise_wronskian D (flat_case_split ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        (4 * E (k.succAbove 2)) * pairwise_wronskian D (flat_case_split ζ 2 a) (k.succAbove 0) (k.succAbove 1) := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)
  have hk : ∀ k, extended_model D w δ a (![0, 3, 2, 1] k) ≤ max (extended_model D w δ (flat_case_split ζ 2 a) k) (pair_sup D w a) := by
    intro k
    unfold extended_model
    rw [hnc]
    apply div_max_inequality (pow_ne_zero 3 hn)
    have e := zeta_squared_twist_expansion (D := D) δ a ζ hD k
    have hu : w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k) = 1 := by
      fin_cases k <;> simp [h1]
    have e' : ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaled_cross_difference D δ a (![0, 3, 2, 1] k) =
        scaled_cross_difference D δ (flat_case_split ζ 2 a) k - 4 * three_by_three_determinant_minor D (flat_case_split ζ 2 a) (fun j => δ (flat_case_split ζ 2 a j) -
          ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by rw [e]; ring
    calc w (scaled_cross_difference D δ a (![0, 3, 2, 1] k))
        = w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaled_cross_difference D δ a (![0, 3, 2, 1] k)) := by
          rw [map_mul, hu, one_mul]
      _ ≤ _ := by rw [e']; exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl (hM k))
  refine Finset.sup_le fun l _ => ?_
  have hl : l = (![0, 3, 2, 1] : Fin 4 → Fin 4) (![0, 3, 2, 1] l) := by fin_cases l <;> rfl
  rw [hl]
  exact le_trans (hk _) (max_le_max (le_valuation_monotone_map_and_property_z w δ _ _) le_rfl)

lemma valuation_bound_general_twist {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : norm_sup w a ≠ 0) (q : Fin 3 × Bool) :
    def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (permuted_b a ζ q)) (pair_sup D w a) := by
  obtain ⟨i, s⟩ := q
  have hs : def_valuation_family_main_theorem_8 D w δ (permuted_b a ζ (i, s)) = def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ i a) := by
    cases s
    · simp [permuted_b, conditional_swap]
    · simp only [permuted_b, conditional_swap, if_true]; exact invariant_under_cyclic_shift_valuation_monotone_map_and_property_z w δ _
  rw [hs]
  fin_cases i
  · exact le_max_of_le_left (le_of_eq (by simp [flat_case_split]))
  · change def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ 1 a)) (pair_sup D w a)
    refine le_max_of_le_left (le_of_eq ?_)
    have hnc : norm_sup w (flat_case_split ζ 1 a) = norm_sup w a := by
      have : flat_case_split ζ 1 a = permuted_b a ζ (1, false) := by simp [permuted_b, conditional_swap]
      rw [this]; exact valuation_invariant_under_specific_transform w a ζ hζ _
    have hk : ∀ k, extended_model D w δ (flat_case_split ζ 1 a) k = extended_model D w δ a (![0, 2, 1, 3] k) := by
      intro k
      unfold extended_model
      rw [hnc]
      rcases permuted_tuple_component_sign (D := D) δ a ζ k with e | e <;> rw [e]
      rw [Valuation.map_neg]
    unfold def_valuation_family_main_theorem_8
    apply le_antisymm
    · exact Finset.sup_le fun l _ => by
        have hl : l = (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] l) := by
          fin_cases l <;> rfl
        rw [hl, ← hk]; exact le_valuation_monotone_map_and_property_z w δ _ _
    · exact Finset.sup_le fun k _ => by rw [hk]; exact le_valuation_monotone_map_and_property_z w δ _ _
  · exact valuation_bound_zeta_squared_twist w δ h2 hap a ζ hζ hD hn

lemma seventh_power_vandermonde_identity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c e : Fin 4 → F)
    (h1 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0)
    (h2 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * three_by_three_determinant_minor D c e 2 + c 2 ^ 7 * three_by_three_determinant_minor D c e 0 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * pairwise_wronskian D c 1 3 ∧
      c 1 ^ 7 * three_by_three_determinant_minor D c e 2 + c 2 ^ 7 * three_by_three_determinant_minor D c e 1 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * pairwise_wronskian D c 0 3 ∧
      c 3 ^ 7 * three_by_three_determinant_minor D c e 2 - c 2 ^ 7 * three_by_three_determinant_minor D c e 3 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * pairwise_wronskian D c 0 1 := by
  simp only [three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian]
  simp [Fin.succAbove]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (D (c 1) * e 3 - D (c 3) * e 1) * h1 - (c 1 * e 3 - c 3 * e 1) * h2
  · linear_combination (D (c 0) * e 3 - D (c 3) * e 0) * h1 - (c 0 * e 3 - c 3 * e 0) * h2
  · linear_combination (D (c 0) * e 1 - D (c 1) * e 0) * h1 - (c 0 * e 1 - c 1 * e 0) * h2

lemma valuation_power_bound_valuation_monotone_map_and_property_z {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (i : Fin 4)
    (n : ℕ) : w (c i ^ n) ≤ norm_sup w c ^ n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (valuation_le w c i) n

lemma eighth_to_fourth_power_valuation_descent {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c : Fin 4 → F)
    (hn : norm_sup w c ≠ 0) (i j : Fin 4) (hb : w (c i ^ 8 - c j ^ 8) < norm_sup w c ^ 8) :
    w (c i ^ 4 - c j ^ 4) < norm_sup w c ^ 4 := by
  have hP : w (c i ^ 4 - c j ^ 4) ≤ norm_sup w c ^ 4 :=
    Valuation.map_sub_le _ (valuation_power_bound_valuation_monotone_map_and_property_z w c i 4) (valuation_power_bound_valuation_monotone_map_and_property_z w c j 4)
  refine lt_of_le_of_ne hP fun hE => ?_
  have h4 : 0 < norm_sup w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hs : w (2 * c j ^ 4) < w (c i ^ 4 - c j ^ 4) := by
    rw [hE, map_mul]
    calc w 2 * w (c j ^ 4) ≤ w 2 * norm_sup w c ^ 4 := mul_le_mul_right (valuation_power_bound_valuation_monotone_map_and_property_z w c j 4) _
      _ < 1 * norm_sup w c ^ 4 := mul_lt_mul_of_pos_right h2 h4
      _ = norm_sup w c ^ 4 := one_mul _
  have e : c i ^ 8 - c j ^ 8 = (c i ^ 4 - c j ^ 4) * ((c i ^ 4 - c j ^ 4) + 2 * c j ^ 4) := by
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hs, hE, ← pow_add] at hb
  exact lt_irrefl _ hb

lemma eighth_power_sum_derivative_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hc : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hn : norm_sup w c ≠ 0) :
    w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
        ≤ norm_sup w c ^ 8 ∧
      (w (c 0 ^ 8 - c 1 ^ 8) < norm_sup w c ^ 8 →
        w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
          < norm_sup w c ^ 8) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (polynomial_evaluation_main_result K F w δ h2 hap).1 c hc
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set algebraic_dependence_matroid_closure := c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4
  have key : algebraic_dependence_matroid_closure ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) + algebraic_dependence_matroid_closure * c 3 ^ 4 := by
    simp only [algebraic_dependence_matroid_closure]; linear_combination (-1 / 2 : F) * hc
  have hS : algebraic_dependence_matroid_closure = (c 0 ^ 4 - c 1 ^ 4) - (c 2 ^ 4 - c 3 ^ 4) := by simp only [algebraic_dependence_matroid_closure]; ring
  have z_sub_x_ne_zero : 0 < norm_sup w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hR' : w (T + algebraic_dependence_matroid_closure ^ 2 / 2) < norm_sup w c ^ 8 :=
    lt_of_le_of_lt hR (lt_of_lt_of_eq (mul_lt_mul_of_pos_right h2 z_sub_x_ne_zero) (one_mul _))
  have hT : w T ≤ max (w (T + algebraic_dependence_matroid_closure ^ 2 / 2)) (w (algebraic_dependence_matroid_closure ^ 2 / 2)) := by
    calc w T = w ((T + algebraic_dependence_matroid_closure ^ 2 / 2) - algebraic_dependence_matroid_closure ^ 2 / 2) := by rw [add_sub_cancel_right]
      _ ≤ _ := Valuation.map_sub _ _ _
  have pow_four_le_two_pow : ∀ i, w (c i ^ 4) ≤ norm_sup w c ^ 4 := fun i => valuation_power_bound_valuation_monotone_map_and_property_z w c i 4
  have h_pow_split_2 : norm_sup w c ^ 8 = norm_sup w c ^ 4 * norm_sup w c ^ 4 := by rw [← pow_add]
  have hPR : ∀ x y : F, w x ≤ norm_sup w c ^ 4 → w y ≤ norm_sup w c ^ 4 →
      w (x * y + algebraic_dependence_matroid_closure * c 3 ^ 4) ≤ max (w x) (w algebraic_dependence_matroid_closure) * norm_sup w c ^ 4 := by
    intro x y hx hy
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) hy
    · exact mul_le_mul' (le_max_right _ _) (pow_four_le_two_pow 3)
  have hP1 : w (c 0 ^ 4 - c 1 ^ 4) ≤ norm_sup w c ^ 4 := Valuation.map_sub_le _ (pow_four_le_two_pow 0) (pow_four_le_two_pow 1)
  have hP2 : w (c 0 ^ 4 - c 2 ^ 4) ≤ norm_sup w c ^ 4 := Valuation.map_sub_le _ (pow_four_le_two_pow 0) (pow_four_le_two_pow 2)
  have hQ : w (c 2 ^ 4 - c 3 ^ 4) ≤ norm_sup w c ^ 4 := Valuation.map_sub_le _ (pow_four_le_two_pow 2) (pow_four_le_two_pow 3)
  have alg_dep_matroid_closure : w algebraic_dependence_matroid_closure ≤ max (w (c 0 ^ 4 - c 1 ^ 4)) (w (c 2 ^ 4 - c 3 ^ 4)) := by
    rw [hS]; exact Valuation.map_sub _ _ _
  constructor
  · refine le_trans hT (max_le hR'.le ?_)
    rw [key, h_pow_split_2]
    exact le_trans (hPR _ _ hP1 hP2)
      (mul_le_mul_left (max_le hP1 (le_trans alg_dep_matroid_closure (max_le hP1 hQ))) _)
  · intro hb
    have hb' : w (c 2 ^ 8 - c 3 ^ 8) < norm_sup w c ^ 8 := by
      have : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hc
      rwa [this]
    have l1 := eighth_to_fourth_power_valuation_descent w h2 c hn 0 1 hb
    have height_2_decomposition := eighth_to_fourth_power_valuation_descent w h2 c hn 2 3 hb'
    refine lt_of_le_of_lt hT (max_lt hR' ?_)
    rw [key, h_pow_split_2]
    have h4 : 0 < norm_sup w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
    exact lt_of_le_of_lt (hPR _ _ hP1 hP2)
      (mul_lt_mul_of_pos_right (max_lt l1 (lt_of_le_of_lt alg_dep_matroid_closure (max_lt l1 height_2_decomposition))) h4)

lemma valuation_sum_difference_bound_valuation_monotone_map_and_property_z {F : Type} [Field F] (w : Valuation F Γ) (A B C : F)
    (h : A + B = C ∨ A - B = C) : w B ≤ max (w C) (w A) := by
  rcases h with h | h
  · have e : B = C - A := by rw [← h]; ring
    rw [e]; exact Valuation.map_sub _ _ _
  · have e : B = A - C := by rw [← h]; ring
    rw [e, max_comm]; exact Valuation.map_sub _ _ _

lemma le_index2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (norm_inv_two_complex_le_one : w (c 2) = norm_sup w c)
    (hlt : pair_sup D w c < def_valuation_family_main_theorem_8 D w δ c ∨ (term_ajacic w c < 1 ∧ pair_sup D w c ≤ def_valuation_family_main_theorem_8 D w δ c)) :
    def_valuation_family_main_theorem_8 D w δ c ≤ extended_model D w δ c 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have extension_defect : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0 := by
    linear_combination hs.eq
  have threshold_bound_indexing_construction : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination e
  have hI := seventh_power_vandermonde_identity (D := D) c (δ ∘ c) extension_defect threshold_bound_indexing_construction
  simp only [Function.comp_apply] at hI
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with ht_def
  have hF := eighth_power_sum_derivative_bound (K := K) polynomial_evaluation_main_result w δ h2 hap c hs.eq hn
  have i0 : c 0 ^ 7 * scaled_cross_difference D δ c 2 + c 2 ^ 7 * scaled_cross_difference D δ c 0 = T * pairwise_wronskian D c 1 3 := by
    simp only [scaled_cross_difference, ht_def]; linear_combination 4 * hI.1
  have choice_I2_lower_bound : c 1 ^ 7 * scaled_cross_difference D δ c 2 + c 2 ^ 7 * scaled_cross_difference D δ c 1 = T * pairwise_wronskian D c 0 3 := by
    simp only [scaled_cross_difference, ht_def]; linear_combination 4 * hI.2.1
  have choice_lower_bound : c 3 ^ 7 * scaled_cross_difference D δ c 2 - c 2 ^ 7 * scaled_cross_difference D δ c 3 = T * pairwise_wronskian D c 0 1 := by
    simp only [scaled_cross_difference, ht_def]; linear_combination 4 * hI.2.2
  obtain ⟨drop_first_var_aeval, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (extended_model D w δ c)
  have hjm : def_valuation_family_main_theorem_8 D w δ c = extended_model D w δ c drop_first_var_aeval := hk
  by_contra h_max_lt
  rw [not_le] at h_max_lt
  have h3 : 0 < norm_sup w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h7 : 0 < norm_sup w c ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have eval_sum_result : 0 < norm_sup w c ^ 10 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hmi : ∀ k, w (scaled_cross_difference D δ c k) = extended_model D w δ c k * norm_sup w c ^ 3 := fun k => by
    unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have norm_sup_power_eq : ∀ x : Γ, norm_sup w c ^ 7 * (x * norm_sup w c ^ 3) = x * norm_sup w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have h_norm_sup_mul : ∀ x : Γ, norm_sup w c ^ 8 * (x * norm_sup w c ^ 2) = x * norm_sup w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have t1 : ∀ i j, w (T * pairwise_wronskian D c i j) < def_valuation_family_main_theorem_8 D w δ c * norm_sup w c ^ 10 := by
    intro i j
    rw [map_mul]
    have hp := bounded_by_norm_times (D := D) w c hn i j
    rcases hlt with hA | ⟨hb, hB⟩
    · calc w T * w (pairwise_wronskian D c i j) ≤ norm_sup w c ^ 8 * (pair_sup D w c * norm_sup w c ^ 2) := mul_le_mul' hF.1 hp
        _ = pair_sup D w c * norm_sup w c ^ 10 := h_norm_sup_mul _
        _ < def_valuation_family_main_theorem_8 D w δ c * norm_sup w c ^ 10 := mul_lt_mul_of_pos_right hA eval_sum_result
    · have hb' : w (c 0 ^ 8 - c 1 ^ 8) < norm_sup w c ^ 8 := by
        unfold term_ajacic diff_eighth_powers at hb
        rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at hb
      have hep : 0 < pair_sup D w c * norm_sup w c ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (nonzero_under_nondeg w c hs) (pow_ne_zero _ hn))
      calc w T * w (pairwise_wronskian D c i j) ≤ w T * (pair_sup D w c * norm_sup w c ^ 2) := mul_le_mul_right hp _
        _ < norm_sup w c ^ 8 * (pair_sup D w c * norm_sup w c ^ 2) := mul_lt_mul_of_pos_right (hF.2 hb') hep
        _ = pair_sup D w c * norm_sup w c ^ 10 := h_norm_sup_mul _
        _ ≤ def_valuation_family_main_theorem_8 D w δ c * norm_sup w c ^ 10 := mul_le_mul_left hB _
  have t2 : ∀ k, w (c k ^ 7 * scaled_cross_difference D δ c 2) < def_valuation_family_main_theorem_8 D w δ c * norm_sup w c ^ 10 := by
    intro k
    rw [map_mul, map_pow, hmi]
    calc w (c k) ^ 7 * (extended_model D w δ c 2 * norm_sup w c ^ 3)
        ≤ norm_sup w c ^ 7 * (extended_model D w δ c 2 * norm_sup w c ^ 3) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (valuation_le w c k) 7) _
      _ = extended_model D w δ c 2 * norm_sup w c ^ 10 := norm_sup_power_eq _
      _ < def_valuation_family_main_theorem_8 D w δ c * norm_sup w c ^ 10 := mul_lt_mul_of_pos_right h_max_lt eval_sum_result
  have h_convex_comb_2 : w (c 2 ^ 7 * scaled_cross_difference D δ c drop_first_var_aeval) = def_valuation_family_main_theorem_8 D w δ c * norm_sup w c ^ 10 := by
    rw [map_mul, map_pow, norm_inv_two_complex_le_one, hmi, ← hjm, norm_sup_power_eq]
  have fin : ∀ k i j, (c k ^ 7 * scaled_cross_difference D δ c 2 + c 2 ^ 7 * scaled_cross_difference D δ c drop_first_var_aeval = T * pairwise_wronskian D c i j ∨
      c k ^ 7 * scaled_cross_difference D δ c 2 - c 2 ^ 7 * scaled_cross_difference D δ c drop_first_var_aeval = T * pairwise_wronskian D c i j) → False := by
    intro k i j h
    have := valuation_sum_difference_bound_valuation_monotone_map_and_property_z w _ _ _ h
    rw [h_convex_comb_2] at this
    exact absurd this (not_le.mpr (max_lt (t1 i j) (t2 k)))
  fin_cases drop_first_var_aeval
  · exact fin 0 1 3 (Or.inl i0)
  · exact fin 1 0 3 (Or.inl choice_I2_lower_bound)
  · exact absurd hjm (ne_of_gt h_max_lt)
  · exact fin 3 0 1 (Or.inr choice_lower_bound)

lemma antitone_injective_on_Z {x y : Γ} (hx : Z x) (hy : Z y) (h : x ≤ y) (hL : L x = L y) : x = y := by
  rcases h.lt_or_eq with h | h
  · exact absurd hL (ne_of_lt (L_strict_mono_on_Z hx hy h))
  · exact h

lemma le_valuation_monotone_map_and_property_z_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) : cross_pair_norm D w c ≤ pair_sup D w c := by
  unfold cross_pair_norm pair_sup
  exact div_le_div_right_valuation_monotone_map_and_property_z (max_le
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (2, 3))))

lemma le_one_2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hn : norm_sup w c ≠ 0) : term_ajacic w c ≤ 1 := by
  unfold term_ajacic diff_eighth_powers
  rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ norm_sup w c ^ 8 := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (valuation_le w c 0) 8)
        (pow_le_pow_left₀ zero_le (valuation_le w c 1) 8)

def main_inductive_hypothesis_valuation_monotone_map_and_property_z : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
  (q : Fin 3 × Bool), z ^ 8 = -1 → sub_equiv_inductive D a → uniform_shift_bound_section_bundle_quotient → Choice →
  (¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)) →
  def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) →
  term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) = 1 → term_qmmesj S.base_valuation (swap_last_two (permuted_b a (algebraMap K F z) q)) = 1 →
  term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 →
  term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 →
  cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) < pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) →
  extended_model D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) 2 = pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) →
  def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) = pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) →
  fst_valuation_map (pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 4) ≤
    fst_valuation_map (S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q)) ^ 2)

theorem descent_step_equality (h_bound_mono_exp : main_inductive_hypothesis_valuation_monotone_map_and_property_z) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → approximation_sequence 2 w δ → sub_equiv_inductive D c →
      def_valuation_family_main_theorem_9 D w δ c → term_qmmesj w c < 1 → term_ajacic w c < term_qmmesj w c ^ 8 →
      w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤
        max (max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c)) ((term_qmmesj w c * pair_sup D w c) ^ 4))
    (h_e_eq_zero : ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (disc_formula : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) =
      log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by
    rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.base_valuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : ∀ q, sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := fun q =>
    (h_module_ext K F D S.base_valuation S.δ0 a _ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have hna : norm_sup S.base_valuation a ≠ 0 := norm_nonzero_of_nonzero _ a ha.ne
  have structural_property_of_decomposition : ∀ q', term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q') < 1 →
      term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q') < 1 := fun q' h =>
    L_lt_implies_lt (by rw [L_invariant_under_valuation_eq_3 _ _ H, map_one]; simpa using L_strict_mono_on_Z (satisfies_Z_3 _ morphism_evaluation_at_points _) property_Z_holds_at_one h)
  have h_split_degree_zero : ¬ ∃ q', term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', h'⟩
    have e := unique_small_index_pair (S.w d) a _ hζ ha.eq (norm_nonzero_of_nonzero _ a ha.ne) q' q (structural_property_of_decomposition q' h') disc_formula
    subst e; exact h_e_eq_zero h'
  have hxd : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) =
      def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) :=
    (((h_module_ext K F D (S.w d) (S.δ d) a _ h_derivation_kernel (S.ap d) hζ ha) q).2 h_has_fderiv_2).1
  have hx0 : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
    unfold case_split_max_value; rw [dif_neg r_nonneg, dif_neg h_split_degree_zero]
  have delta_eq_one_4 : term_qmmesj S.base_valuation (swap_last_two (permuted_b a (algebraMap K F z) q)) = 1 := by
    by_contra hx
    have hx' : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) (q.1, !q.2)) < 1 := by
      rw [negation_shift]; exact lt_of_le_of_ne (le_one_valuation_monotone_map_and_property_z _ _) hx
    have e := unique_small_index_pair (S.w d) a _ hζ ha.eq (norm_nonzero_of_nonzero _ a ha.ne) _ q (structural_property_of_decomposition _ hx') disc_formula
    have e2 := congrArg Prod.snd e
    simp at e2
  set c := permuted_b a (algebraMap K F z) q with h_c_def_4
  have kronecker_eq_one : term_qmmesj S.base_valuation (swap_last_two c) = 1 := delta_eq_one_4
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D c := hs q
  have hnc : norm_sup S.base_valuation c ≠ 0 := norm_nonzero_of_nonzero _ c eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have h_norm_nonzero : norm_sup (S.w d) c ≠ 0 := norm_nonzero_of_nonzero _ c eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have kron_delta_eq_one : term_qmmesj S.base_valuation c = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp h_e_eq_zero)
  have c_in_r : ¬ (term_ajacic S.base_valuation c < 1 ∧ cross_pair_norm D S.base_valuation c < pair_sup D S.base_valuation c ∧ def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c < pair_sup D S.base_valuation c) := by
    rintro ⟨r1, r2, real_inequality_convexity⟩
    apply r_nonneg
    refine ⟨q, ?_⟩
    unfold def_valuation_family_main_theorem_9; rw [if_neg h_e_eq_zero]; exact ⟨kronecker_eq_one, r1, r2, real_inequality_convexity⟩
  have h_val_order_2 : extended_model D (S.w d) (S.δ d) c 2 < term_qmmesj (S.w d) c * pair_sup D (S.w d) c := by
    have := h_has_fderiv_2; unfold def_valuation_family_main_theorem_9 at this; rw [if_pos disc_formula] at this; exact this.2
  have norm_inv_two_complex_le_one : S.base_valuation (c 2) = norm_sup S.base_valuation c := by
    have hd : S.w d (c 2) = norm_sup (S.w d) c := by
      have hlt := disc_formula
      unfold term_qmmesj at hlt
      rw [div_lt_one₀ (zero_lt_iff.mpr h_norm_nonzero), max_lt_iff] at hlt
      by_contra kernel_nonzero_3
      exact main_comparison (S.w d) c eval2_homogeneous_scaling_compatible_embedding_lifting.eq h_norm_nonzero 0 1 2 (by decide) (by decide) (by decide) hlt.1 hlt.2
        (lt_of_le_of_ne (valuation_le _ c 2) kernel_nonzero_3)
    apply antitone_injective_on_Z (morphism_evaluation_at_points _) (satisfies_Z_2 _ morphism_evaluation_at_points c) (valuation_le _ c 2)
    rw [← H, hd]; exact L_invariant_under_valuation_eq_6 _ _ H c
  have poly_range_eq_2 : ∀ w : Valuation F Γ, pair_sup D w c = pair_sup D w a := fun w =>
    invariant_under_v2 w a _ hζ hD q
  have z_sub_x_ne_zero := w2_lt_one_implies_w8_lt_one S.base_valuation h2
  have h_poly_range_pos : 0 < pair_sup D S.base_valuation c := zero_lt_iff.mpr (nonzero_under_nondeg _ c eval2_homogeneous_scaling_compatible_embedding_lifting)
  have h_j_bound_2 : S.base_valuation 8 * max (term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c) (def_valuation_family_main_theorem_6 D S.base_valuation c) < pair_sup D S.base_valuation c := by
    refine lt_of_le_of_lt (mul_le_mul_right (max_le
      (mul_le_of_le_one_left zero_le (le_one_valuation_monotone_map_and_property_z _ _))
      (le_trans (le_2 _ c) (le_valuation_monotone_map_and_property_z_3 _ c))) _) (mul_lt_of_lt_one_left h_poly_range_pos z_sub_x_ne_zero)
  have hmn : ∀ x, x ≤ extended_model D S.base_valuation S.δ0 c 2 → pair_sup D S.base_valuation c ≤ x → x ≤ extended_model D S.base_valuation (S.δ d) c 2 := by
    intro x hx hex
    have e := index2_perturbation_bound S.base_valuation (S.δ d) S.δ0 (-φ) hc' c hnc
    rcases le_max_iff.mp (le_trans hx e) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (le_trans hex h) h_j_bound_2) (lt_irrefl _)
  have h_le_poly_range : L (extended_model D S.base_valuation (S.δ d) c 2) ≤ L (pair_sup D S.base_valuation c) := by
    rw [← L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 S.base_valuation (S.w d) H, ← L_invariant_under_valuation_eq_2 S.base_valuation (S.w d) H]
    exact map_L_is_monotone (le_trans h_val_order_2.le (mul_le_of_le_one_left zero_le (le_one_valuation_monotone_map_and_property_z _ _)))
  have height_sum_bound_3 : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c ≤ pair_sup D S.base_valuation c := by
    by_contra hlt
    push_neg at hlt
    have hm := le_index2 polynomial_evaluation_main_result S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection c eval2_homogeneous_scaling_compatible_embedding_lifting norm_inv_two_complex_le_one (Or.inl hlt)
    have h1 := hmn _ hm hlt.le
    have h3 : L (pair_sup D S.base_valuation c) < L (extended_model D S.base_valuation (S.δ d) c 2) :=
      L_strict_mono_on_Z (satisfies_Z_4 _ morphism_evaluation_at_points c) (component_satisfies_Z _ morphism_evaluation_at_points _ c 2) (lt_of_lt_of_le hlt h1)
    exact absurd h_le_poly_range (not_le.mpr h3)
  have a_sq_le_j : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a := by
    have := valuation_bound_general_twist S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection a _ hζ hD hna q
    refine le_trans this (max_le ?_ le_rfl)
    rw [← poly_range_eq_2 S.base_valuation]; exact height_sum_bound_3
  have counting_le_one : term_ajacic S.base_valuation c ≤ 1 := le_one_2 _ c hnc
  have hnab_bound : term_ajacic S.base_valuation c ≠ 0 := by
    unfold term_ajacic diff_eighth_powers
    exact div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr eval2_homogeneous_scaling_compatible_embedding_lifting.off.1))
      (pow_ne_zero _ hnc)
  have h4 : S.base_valuation 4 ≤ 1 := by
    have bounded_rational_projection_from_linear_map : (4 : F) = 2 * 2 := by norm_num
    rw [bounded_rational_projection_from_linear_map, map_mul]; exact mul_le_one' h2.le h2.le
  have h_pos_def : term_hjnnub D S.base_valuation c ≤ pair_sup D S.base_valuation c ^ 4 := by
    unfold term_hjnnub
    rw [kron_delta_eq_one, one_pow, one_pow, one_mul, mul_one,
      div_le_iff₀ (lt_of_lt_of_le (zero_lt_iff.mpr hnab_bound) (le_max_left _ _))]
    calc pair_sup D S.base_valuation c ^ 4 * term_ajacic S.base_valuation c ^ 2 ≤ pair_sup D S.base_valuation c ^ 4 * term_ajacic S.base_valuation c :=
          mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le counting_le_one) _
      _ ≤ pair_sup D S.base_valuation c ^ 4 * max (term_ajacic S.base_valuation c) (S.base_valuation 4) := mul_le_mul_right (le_max_left _ _) _
  have hT : L (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) = L (pair_sup D S.base_valuation c ^ 4) := by
    rw [hx0, max_eq_left a_sq_le_j, poly_range_eq_2]
  apply respects_L
  rw [hxd, hT]
  have coordinate_satisfies_H : L ((cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2) ≤ L (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c) :=
    map_L_is_monotone (le_trans (le_max_left _ _) (le_max_left _ _))
  have hz2 : L (term_hjnnub D (S.w d) c) ≤ L (def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c) :=
    map_L_is_monotone (le_trans (le_max_right _ _) (le_max_left _ _))
  have analytic_coord_subalg : L (pair_sup D S.base_valuation c ^ 4) = L (pair_sup D (S.w d) c ^ 4) := by
    rw [map_pow, map_pow, L_invariant_under_valuation_eq_2 S.base_valuation (S.w d) H]
  apply le_antisymm
  · have e1 : L ((cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2) ≤ L (pair_sup D S.base_valuation c ^ 4) := by
      rw [analytic_coord_subalg]; apply map_L_is_monotone
      calc (cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2 ≤ (pair_sup D (S.w d) c * pair_sup D (S.w d) c) ^ 2 :=
            pow_le_pow_left₀ zero_le (mul_le_mul_left (le_valuation_monotone_map_and_property_z_3 _ c) _) 2
        _ = pair_sup D (S.w d) c ^ 4 := by rw [← sq, ← pow_mul]
    have e2 : L (term_hjnnub D (S.w d) c) ≤ L (pair_sup D S.base_valuation c ^ 4) := by
      rw [L_invariant_under_valuation_eq S.base_valuation (S.w d) H]; exact map_L_is_monotone h_pos_def
    have ratio_bilinear_derivation_difference : L ((term_qmmesj (S.w d) c * pair_sup D (S.w d) c) ^ 4) ≤ L (pair_sup D S.base_valuation c ^ 4) := by
      rw [analytic_coord_subalg]; apply map_L_is_monotone
      exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le (le_one_valuation_monotone_map_and_property_z _ _)) 4
    unfold def_valuation_family_main_theorem_10
    rw [L_preserves_max, L_preserves_max]
    refine max_le (max_le e1 e2) ?_
    split_ifs with h_aux_2
    · have hb := hB (S.w d) (S.δ d) c h_derivation_kernel (S.ap d) eval2_homogeneous_scaling_compatible_embedding_lifting h_has_fderiv_2 disc_formula h_aux_2
      refine le_trans (map_L_is_monotone hb) ?_
      rw [L_preserves_max, L_preserves_max]; exact max_le (max_le e1 e2) ratio_bilinear_derivation_difference
    · rw [map_zero]; exact zero_le
  · by_cases hnb : term_ajacic S.base_valuation c < 1
    · by_cases hnn : cross_pair_norm D S.base_valuation c < pair_sup D S.base_valuation c
      · have hj : pair_sup D S.base_valuation c ≤ def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c := by
          by_contra h; exact c_in_r ⟨hnb, hnn, not_le.mp h⟩
        have h_witt_eval_idiom : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c = pair_sup D S.base_valuation c := le_antisymm height_sum_bound_3 hj
        have hm := le_index2 polynomial_evaluation_main_result S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection c eval2_homogeneous_scaling_compatible_embedding_lifting norm_inv_two_complex_le_one (Or.inr ⟨hnb, hj⟩)
        have term_ukhbto : extended_model D S.base_valuation S.δ0 c 2 = pair_sup D S.base_valuation c :=
          le_antisymm (le_trans (le_valuation_monotone_map_and_property_z _ _ c 2) height_sum_bound_3) (le_trans hj hm)
        have h_intro_hypothesis := h_bound_mono_exp K F D S a z d q hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2 kron_delta_eq_one kronecker_eq_one disc_formula hnb hnn term_ukhbto h_witt_eval_idiom
        have h_aux_2 : term_ajacic (S.w d) c < term_qmmesj (S.w d) c ^ 8 := L_lt_implies_lt (by
          rw [L_invariant_under_valuation_eq_5 S.base_valuation (S.w d) H, map_pow, L_invariant_under_valuation_eq_3 S.base_valuation (S.w d) H, kron_delta_eq_one, map_one, one_pow]
          simpa using L_strict_mono_on_Z (satisfies_Z _ morphism_evaluation_at_points c) property_Z_holds_at_one hnb)
        refine le_trans h_intro_hypothesis (map_L_is_monotone ?_)
        unfold def_valuation_family_main_theorem_10; rw [if_pos h_aux_2]; exact le_max_right _ _
      · have h_nonneg_eq_range : cross_pair_norm D S.base_valuation c = pair_sup D S.base_valuation c :=
          le_antisymm (le_valuation_monotone_map_and_property_z_3 _ c) (not_lt.mp hnn)
        refine le_trans (le_of_eq ?_) coordinate_satisfies_H
        rw [map_pow, map_pow, map_mul, L_invariant_under_valuation_eq_4 S.base_valuation (S.w d) H, L_invariant_under_valuation_eq_2 S.base_valuation (S.w d) H, h_nonneg_eq_range, ← sq,
          ← pow_mul]
    · have h_counting_eq_one : term_ajacic S.base_valuation c = 1 := le_antisymm counting_le_one (not_lt.mp hnb)
      have hp : term_hjnnub D S.base_valuation c = pair_sup D S.base_valuation c ^ 4 := by
        unfold term_hjnnub; rw [kron_delta_eq_one, h_counting_eq_one]; simp [max_eq_left h4]
      refine le_trans (le_of_eq ?_) hz2
      rw [L_invariant_under_valuation_eq S.base_valuation (S.w d) H, hp]

namespace derivation_valuation_symmetry_and_bounds

theorem valuation_max_eighth_power_diff {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have h_10 : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm hx'.ne
      · rw [h] at hm; exact hm
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, h_10]; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h_10] at hb
    exact lt_irrefl _ hb
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hlt : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hx'] at hb
      exact lt_irrefl _ hb
    · exact hy'

theorem norm_invariant_under_permutation_derivation_valuation_symmetry_and_bounds {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w (swap_last_two c) = norm_sup w c := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [swap_last_two] <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (swap_last_two c i)) (Finset.mem_univ 1)

theorem equal_valuations_from_symmetry_conditions {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hn : norm_sup w c ≠ 0)
    (hem : term_qmmesj w c = 1) (kronecker_eq_one : term_qmmesj w (swap_last_two c) = 1) (hnb : term_ajacic w c < 1) :
    ∀ i, w (c i) = norm_sup w c := by
  have hp := valuation_max_eighth_power_diff w (c 0) (c 1) (norm_sup w c) ((div_eq_one_iff_eq hn).1 hem)
    ((div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb)
  have h_deriv_on_ratfunc : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    have h := (div_eq_one_iff_eq (by rwa [norm_invariant_under_permutation_derivation_valuation_symmetry_and_bounds])).1 kronecker_eq_one
    rw [norm_invariant_under_permutation_derivation_valuation_symmetry_and_bounds] at h
    simpa [swap_last_two] using h
  have hb2 : w (c 2 ^ 8 - c 3 ^ 8) < norm_sup w c ^ 8 := by
    have z_sub_x_ne_zero : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [z_sub_x_ne_zero]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb
  have hq := valuation_max_eighth_power_diff w (c 2) (c 3) (norm_sup w c) h_deriv_on_ratfunc hb2
  intro i
  fin_cases i
  exacts [hp.1, hp.2, hq.1, hq.2]

theorem derivation_cross_product_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j k : Fin 4) :
    c k * pairwise_wronskian D c i j = c j * pairwise_wronskian D c i k + c i * pairwise_wronskian D c k j := by
  unfold pairwise_wronskian; ring

theorem derivation_valuation_bound_transitivity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (cubic_diophantine_bound_for_helper_fn : ∀ i, w (c i) = norm_sup w c)
    (hn : norm_sup w c ≠ 0) (M : Γ) (i j k : Fin 4) (h1 : w (pairwise_wronskian D c i k) < M)
    (h2 : w (pairwise_wronskian D c k j) < M) : w (pairwise_wronskian D c i j) < M := by
  have h0 : (0 : Γ) < norm_sup w c := zero_lt_iff.mpr hn
  have h := congrArg w (derivation_cross_product_identity D c i j k)
  rw [map_mul, cubic_diophantine_bound_for_helper_fn] at h
  have hle := Valuation.map_add w (c j * pairwise_wronskian D c i k) (c i * pairwise_wronskian D c k j)
  rw [← h, map_mul, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, ← mul_max] at hle
  have hlt : norm_sup w c * max (w (pairwise_wronskian D c i k)) (w (pairwise_wronskian D c k j)) < norm_sup w c * M :=
    (mul_lt_mul_iff_right₀ h0).mpr (max_lt h1 h2)
  exact (mul_lt_mul_iff_right₀ h0).mp (lt_of_le_of_lt hle hlt)

theorem lam_valuation_equals {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) (cubic_diophantine_bound_for_helper_fn : ∀ i, w (c i) = norm_sup w c)
    (hnn : cross_pair_norm D w c < pair_sup D w c) :
    w (lam D c) = pair_sup D w c := by
  have hn : norm_sup w c ≠ 0 := by
    intro h
    have h0 := cubic_diophantine_bound_for_helper_fn 0
    rw [h, Valuation.zero_iff] at h0
    exact kernel_nonzero_3 0 h0
  set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2) with hM
  have hle : ∀ i j, w (pairwise_wronskian D c i j) ≤ M := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hep : pair_sup D w c = M / norm_sup w c ^ 2 := rfl
  have hnn' : cross_pair_norm D w c = max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) / norm_sup w c ^ 2 := rfl
  have hmax : max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) < M := by
    by_contra h
    rw [not_lt] at h
    have h' : pair_sup D w c ≤ cross_pair_norm D w c := by
      rw [hep, hnn', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left h _
    exact absurd hnn (not_lt.mpr h')
  have height_zero_one_bound : w (pairwise_wronskian D c 0 1) < M := lt_of_le_of_lt (le_max_left _ _) hmax
  have h23 : w (pairwise_wronskian D c 2 3) < M := lt_of_le_of_lt (le_max_right _ _) hmax
  have h31 : w (pairwise_wronskian D c 3 1) = M := by
    refine le_antisymm (hle 3 1) ?_
    by_contra h
    rw [not_le] at h
    have omega1_relation : (0 : Γ) < M := lt_of_le_of_lt zero_le height_zero_one_bound
    have hsym : ∀ i j, w (pairwise_wronskian D c i j) < M → w (pairwise_wronskian D c j i) < M := by
      intro i j hij
      have e : pairwise_wronskian D c j i = - pairwise_wronskian D c i j := by unfold pairwise_wronskian; ring
      rwa [e, Valuation.map_neg]
    have hdiag : ∀ i, w (pairwise_wronskian D c i i) < M := by
      intro i
      have e : pairwise_wronskian D c i i = 0 := by unfold pairwise_wronskian; ring
      rw [e, map_zero]
      exact omega1_relation
    have triangular_map := derivation_valuation_bound_transitivity D w c cubic_diophantine_bound_for_helper_fn hn M
    have h13 := hsym _ _ h
    have sum_ne_zero := triangular_map 0 3 1 height_zero_one_bound h13
    have h21 := triangular_map 2 1 3 h23 h
    have h_height_bound_7 := triangular_map 0 2 3 sum_ne_zero (hsym _ _ h23)
    have eval_sum_result := hsym _ _ height_zero_one_bound
    have h32 := hsym _ _ h23
    have t_pow_bound := hsym _ _ sum_ne_zero
    have h12 := hsym _ _ h21
    have h_pow_le_pow_6 := hsym _ _ h_height_bound_7
    have h_j_bound_2 : ∀ q : Fin 4 × Fin 4, w (pairwise_wronskian D c q.1 q.2) < M := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption
    have hlt : M < M := (Finset.sup_lt_iff (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (lt_of_le_of_lt bot_le omega1_relation)).mpr (fun q _ => h_j_bound_2 q)
    exact lt_irrefl _ hlt
  unfold lam
  rw [map_div₀, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, h31, hep, sq]

theorem symbol_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    scaled_cross_difference D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -4 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * pairwise_wronskian D c 3 1 +
        4 * ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) * c 3 *
          pairwise_wronskian D c 1 0 := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  unfold scaled_cross_difference three_by_three_determinant_minor symbol pairwise_wronskian
  rw [Matrix.det_fin_three, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Function.comp_apply, smul_eq_mul, s0, s1, s2, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  field_simp
  ring

theorem symbol_valuation_bound_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    w (scaled_cross_difference D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 8 * pair_sup D w c * norm_sup w c ^ 3 := by
  have hN : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c kernel_nonzero_3
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa only [Nat.cast_ofNat] using this
  have fourier_parity : w (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ w 2 * w (c 0) := by
    have := hm (c 0 / c 1) (c 1)
    rwa [← map_mul, div_mul_cancel₀ _ (kernel_nonzero_3 1)] at this
  have implies_euclidean_plane : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) ≤ w 2 := by
    have := hm (c 1 / c 3) (c 3)
    rw [← map_mul, div_mul_cancel₀ _ (kernel_nonzero_3 3)] at this
    rw [div_eq_mul_inv, map_mul]
    calc _ ≤ w 2 * w (c 1) * w (c 1)⁻¹ := mul_le_mul' this le_rfl
      _ = w 2 := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (kernel_nonzero_3 1), map_one, mul_one]
  have z_sub_x_ne_zero : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  have hn3 : norm_sup w c ^ 3 = norm_sup w c ^ 2 * norm_sup w c := pow_succ _ _
  have hc : ∀ i, w (c i) ≤ norm_sup w c := valuation_le w c
  have hp : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := bounded_by_norm_times w c hN
  rw [symbol_expansion D δ c kernel_nonzero_3]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, Valuation.map_neg]
    calc _ ≤ w 4 * (w 2 * norm_sup w c) * (pair_sup D w c * norm_sup w c ^ 2) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_trans fourier_parity (mul_le_mul' le_rfl (hc 0)))) (hp 3 1)
      _ = w 8 * pair_sup D w c * norm_sup w c ^ 3 := by rw [z_sub_x_ne_zero, hn3]; ac_rfl
  · rw [map_mul, map_mul, map_mul]
    calc _ ≤ w 4 * w 2 * norm_sup w c * (pair_sup D w c * norm_sup w c ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl implies_euclidean_plane) (hc 3)) (hp 1 0)
      _ = w 8 * pair_sup D w c * norm_sup w c ^ 3 := by rw [z_sub_x_ne_zero, hn3]; ac_rfl

theorem lam_ratio_and_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) :
    lam D c = D (c 1 / c 3) / (c 1 / c 3) ∧
    diff_eighth_powers c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) ∧
    def_valuation_family_main_theorem_3 D δ c = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      (lam D c * δ (diff_eighth_powers c / c 3 ^ 8) - δ (c 1 / c 3) / (c 1 / c 3) * D (diff_eighth_powers c / c 3 ^ 8)) := by
  have kernel_nonzero_3 := hs.ne
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  have hb : diff_eighth_powers c ≠ 0 := by unfold diff_eighth_powers; exact sub_ne_zero.mpr hs.off.1
  have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam pairwise_wronskian
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · unfold diff_eighth_powers
    field_simp
  · have hG : diff_eighth_powers c / c 3 ^ 8 ≠ 0 := div_ne_zero hb (pow_ne_zero 8 h3)
    have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    unfold def_valuation_family_main_theorem_3 symbol
    rw [hl]
    generalize hX : δ (diff_eighth_powers c / c 3 ^ 8) = X
    generalize hY : δ (c 1 / c 3) = Y
    generalize hP : D (c 1 / c 3) = P
    generalize hQ : D (diff_eighth_powers c / c 3 ^ 8) = Q
    have hbe : diff_eighth_powers c = c 3 ^ 8 * (diff_eighth_powers c / c 3 ^ 8) := by field_simp
    generalize hg : diff_eighth_powers c / c 3 ^ 8 = G at hG hbe
    rw [hbe]
    generalize hh' : c 1 / c 3 = h at hh
    have hc1 : c 1 = h * c 3 := by rw [← hh']; field_simp
    rw [hc1]
    rcases eq_or_ne (2 : F) 0 with h2 | h2
    · simp [h2]
    · field_simp

theorem delta_power_rule_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    have h2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [h2] at hm
    have key : δ (h ^ (n + 1 + 1)) - ((↑(n + 1) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [show h * h ^ (n + 1) = h ^ (n + 1 + 1) by ring]
      push_cast
      ring
    rw [key]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ' (w h) (n + 1)]
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := mul_le_mul_right ih _
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1), mul_left_comm]

theorem commutator_valuation_bound_derivation_valuation_symmetry_and_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h G : F) :
    w (D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G)) ≤ w 2 * (w (D h / h) * (w h ^ 8 * w G)) := by
  by_cases hh : h = 0
  · subst hh
    simp
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hm := hap.mul (h ^ 8) G
  rw [h2, map_pow] at hm
  have hp := delta_power_rule_valuation_bound w δ hap h 7
  norm_num at hp
  have key : D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G) =
      D h / h * ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have hb : w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
      G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w 2 * (w h ^ 8 * w G) := by
    refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
    rw [map_mul]
    calc w G * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w G * (w 2 * w h ^ 8) :=
          mul_le_mul_right hp _
      _ = w 2 * (w h ^ 8 * w G) := by rw [mul_left_comm, mul_comm (w G)]
  rw [key, map_mul]
  calc w (D h / h) * w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h))
      ≤ w (D h / h) * (w 2 * (w h ^ 8 * w G)) := mul_le_mul_right hb _
    _ = w 2 * (w (D h / h) * (w h ^ 8 * w G)) := mul_left_comm _ _ _

theorem commutator_bound_at_eighth_root {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) (hA1 : w (A - 1) < 1) :
    w (D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h) ≤
      w 2 * w (D h / h) *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) := by
  have h_9 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hDA : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  set r := δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) with h_r_def
  have key : D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h =
      D h / h * 2 * ((A ^ 4 - 1) + r) := by
    rw [hDA, h_r_def]
    unfold symbol
    field_simp
    ring
  have hr := (polynomial_evaluation_main_result K F w δ h2 hap).2 A hA1
  rw [key, map_mul, map_mul]
  calc w (D h / h) * w 2 * w ((A ^ 4 - 1) + r)
      ≤ w (D h / h) * w 2 * max (w (A ^ 4 - 1)) (w r) :=
        mul_le_mul_right (Valuation.map_add _ _ _) _
    _ ≤ w (D h / h) * w 2 *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) :=
        mul_le_mul_right (max_le_max le_rfl hr) _
    _ = _ := by rw [mul_comm (w (D h / h)) (w 2)]

theorem eighth_root_near_one_valuation {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w (A ^ 8 - 1) < 1) :
    w (A - 1) < 1 ∧
      max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) < 1 := by
  have hmul : ∀ a b : Γ, a < 1 → b < 1 → a * b < 1 := fun a b ha hb =>
    lt_of_le_of_lt (mul_le_of_le_one_right' hb.le) ha
  have bound_add_diophantine_approximation_bounds_7 : ∀ x : F, w 2 < w x → w (x + 2) = w x := fun x hx =>
    Valuation.map_add_eq_of_lt_left w hx
  have e2 : ∀ B : F, B ^ 2 - 1 = (B - 1) * ((B - 1) + 2) := fun B => by ring
  have h1 : w (A - 1) < 1 := by
    by_contra independent_on_Z
    rw [not_lt] at independent_on_Z
    have step : ∀ B : F, 1 ≤ w (B - 1) → w (B ^ 2 - 1) = w (B - 1) ^ 2 := fun B hB => by
      rw [e2, map_mul, bound_add_diophantine_approximation_bounds_7 _ (lt_of_lt_of_le h2 hB), sq]
    have up : ∀ B : F, 1 ≤ w (B - 1) → 1 ≤ w (B ^ 2 - 1) := fun B hB => by
      rw [step B hB]; exact one_le_pow_of_one_le' hB 2
    have h2' := up A independent_on_Z
    have h4 := up (A ^ 2) h2'
    have z_sub_x_ne_zero := up (A ^ 4) (by rw [← pow_mul] at h4; exact h4)
    rw [← pow_mul] at z_sub_x_ne_zero
    exact absurd hA (not_lt.mpr z_sub_x_ne_zero)
  have hq : w (A ^ 2 - 1) < 1 := by
    rw [e2, map_mul]; exact hmul _ _ h1 (Valuation.map_add_lt w h1 h2)
  have hr : w (A ^ 2 + 1) < 1 := by
    have e : A ^ 2 + 1 = (A ^ 2 - 1) + 2 := by ring
    rw [e]; exact Valuation.map_add_lt w hq h2
  have hs : w (A ^ 4 - 1) < 1 := by
    have e : A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) := by ring
    rw [e, map_mul]; exact hmul _ _ hq hr
  have ht : w (2 * (A ^ 2 - 1)) < 1 := by rw [map_mul]; exact hmul _ _ h2 hq
  have hf : w (4 : F) < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact hmul _ _ h2 h2
  exact ⟨h1, max_lt hs (max_lt ht (max_lt hf hA))⟩

theorem difference_formula_derivation_valuation_symmetry_and_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    def_valuation_family_main_theorem_3 D δ' c - def_valuation_family_main_theorem_3 D δ c = diff_eighth_powers c * lam D c *
      ((δ' (diff_eighth_powers c / c 3 ^ 8) - δ (diff_eighth_powers c / c 3 ^ 8) - φ * D (diff_eighth_powers c / c 3 ^ 8)) * D (c 1 / c 3) -
        (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) * D (diff_eighth_powers c / c 3 ^ 8)) /
      (diff_eighth_powers c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) := by
  unfold def_valuation_family_main_theorem_3 symbol
  ring

theorem derivation_quotient_rule_derivation_valuation_symmetry_and_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) = pairwise_wronskian D c 3 1 / c 3 ^ 2 := by
  have h3 := kernel_nonzero_3 3
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, pairwise_wronskian]
  field_simp

theorem derivation_of_ratio {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    D (diff_eighth_powers c / c 3 ^ 8) = 8 * (c 0 ^ 7 * pairwise_wronskian D c 3 0 - c 1 ^ 7 * pairwise_wronskian D c 3 1) / c 3 ^ 9 := by
  have h3 := kernel_nonzero_3 3
  rw [Derivation.leibniz_div]
  simp only [diff_eighth_powers, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, pairwise_wronskian]
  field_simp
  ring

theorem perturbed_delta_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, w (c i) = norm_sup w c) (hnb : term_ajacic w c < 1) :
    w (def_valuation_family_main_theorem_3 D δ' c - def_valuation_family_main_theorem_3 D δ c) < pair_sup D w c ^ 2 := by
  have kernel_nonzero_3 := hs.ne
  have hN : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c kernel_nonzero_3
  have hN2 : 0 < norm_sup w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hT : pair_sup D w c ≠ 0 := nonzero_under_nondeg w c hs
  have valuation_subring_integral_2 : 0 < pair_sup D w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hT)
  have z_sub_x_ne_zero := w2_lt_one_implies_w8_lt_one w h2
  rw [difference_formula_derivation_valuation_symmetry_and_bounds D δ δ' φ c]
  by_cases two : (2 : F) = 0
  · rw [two]
    simp only [mul_zero, zero_mul, div_zero, map_zero]
    exact valuation_subring_integral_2
  have between_points_inequality : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have hbe : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have one_point_to_flag : w (c 1 / c 3) = 1 := by rw [map_div₀, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, div_self hN]
  have w_index_one_eq : w (diff_eighth_powers c) = term_ajacic w c * norm_sup w c ^ 8 := by
    unfold term_ajacic; rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have coeff_of_eval2_result : w (diff_eighth_powers c / c 3 ^ 8) = term_ajacic w c := by
    rw [map_div₀, map_pow, cubic_diophantine_bound_for_helper_fn]; rfl
  have h_poly_range_bound_3 : w (lam D c) ≤ pair_sup D w c := by
    unfold lam
    rw [map_div₀, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, ← sq, div_le_iff₀ hN2]
    exact bounded_by_norm_times w c hN 3 1
  have h_bound_poly_range : w (D (c 1 / c 3)) ≤ pair_sup D w c := by
    rw [derivation_quotient_rule_derivation_valuation_symmetry_and_bounds D c kernel_nonzero_3, map_div₀, map_pow, cubic_diophantine_bound_for_helper_fn, div_le_iff₀ hN2]
    exact bounded_by_norm_times w c hN 3 1
  have h_w_bound_8 : w (D (diff_eighth_powers c / c 3 ^ 8)) ≤ w 8 * pair_sup D w c := by
    rw [derivation_of_ratio D c kernel_nonzero_3, map_div₀, map_mul, map_pow, cubic_diophantine_bound_for_helper_fn,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 9 hN))]
    have hsub : w (c 0 ^ 7 * pairwise_wronskian D c 3 0 - c 1 ^ 7 * pairwise_wronskian D c 3 1) ≤ pair_sup D w c * norm_sup w c ^ 9 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul, map_pow, cubic_diophantine_bound_for_helper_fn]
      · calc norm_sup w c ^ 7 * w (pairwise_wronskian D c 3 0) ≤ norm_sup w c ^ 7 * (pair_sup D w c * norm_sup w c ^ 2) :=
              mul_le_mul_right (bounded_by_norm_times w c hN 3 0) _
          _ = pair_sup D w c * norm_sup w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
      · calc norm_sup w c ^ 7 * w (pairwise_wronskian D c 3 1) ≤ norm_sup w c ^ 7 * (pair_sup D w c * norm_sup w c ^ 2) :=
              mul_le_mul_right (bounded_by_norm_times w c hN 3 1) _
          _ = pair_sup D w c * norm_sup w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
    calc w 8 * w (c 0 ^ 7 * pairwise_wronskian D c 3 0 - c 1 ^ 7 * pairwise_wronskian D c 3 1)
        ≤ w 8 * (pair_sup D w c * norm_sup w c ^ 9) := mul_le_mul_right hsub _
      _ = w 8 * pair_sup D w c * norm_sup w c ^ 9 := by ac_rfl
  have h_weight_bound_10 : w (δ' (diff_eighth_powers c / c 3 ^ 8) - δ (diff_eighth_powers c / c 3 ^ 8) - φ * D (diff_eighth_powers c / c 3 ^ 8)) ≤
      w 2 * term_ajacic w c := by
    rw [← coeff_of_eval2_result]; exact hc _
  have h_diff_le_w_two : w (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) ≤ w 2 := by
    simpa [one_point_to_flag] using hc (c 1 / c 3)
  have surj_valuation_struct : w ((δ' (diff_eighth_powers c / c 3 ^ 8) - δ (diff_eighth_powers c / c 3 ^ 8) - φ * D (diff_eighth_powers c / c 3 ^ 8)) *
        D (c 1 / c 3) - (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) *
        D (diff_eighth_powers c / c 3 ^ 8)) ≤ w 2 * (max (term_ajacic w c) (w 8) * pair_sup D w c) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ w 2 * term_ajacic w c * pair_sup D w c := mul_le_mul' h_weight_bound_10 h_bound_poly_range
        _ ≤ w 2 * (max (term_ajacic w c) (w 8) * pair_sup D w c) := by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
    · calc _ ≤ w 2 * (w 8 * pair_sup D w c) := mul_le_mul' h_diff_le_w_two h_w_bound_8
        _ ≤ w 2 * (max (term_ajacic w c) (w 8) * pair_sup D w c) :=
          mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  have hden : w (diff_eighth_powers c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) =
      w 2 * (term_ajacic w c * norm_sup w c ^ 8) := by
    simp only [map_mul, map_pow, coeff_of_eval2_result, one_point_to_flag, cubic_diophantine_bound_for_helper_fn, mul_one]
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]; ac_rfl
  have omega1_relation : term_ajacic w c * norm_sup w c ^ 8 ≠ 0 := by
    rw [← w_index_one_eq]; exact (Valuation.ne_zero_iff _).mpr hbe
  have hpos : 0 < w 2 * (term_ajacic w c * norm_sup w c ^ 8) := zero_lt_iff.mpr (mul_ne_zero between_points_inequality omega1_relation)
  rw [map_div₀, hden, map_mul, map_mul, w_index_one_eq, div_lt_iff₀ hpos]
  have hm : max (term_ajacic w c) (w 8) * pair_sup D w c ^ 2 < pair_sup D w c ^ 2 :=
    mul_lt_of_lt_one_left valuation_subring_integral_2 (max_lt hnb z_sub_x_ne_zero)
  calc term_ajacic w c * norm_sup w c ^ 8 * w (lam D c) * w _
      ≤ term_ajacic w c * norm_sup w c ^ 8 * pair_sup D w c * (w 2 * (max (term_ajacic w c) (w 8) * pair_sup D w c)) :=
        mul_le_mul' (mul_le_mul_right h_poly_range_bound_3 _) surj_valuation_struct
    _ = max (term_ajacic w c) (w 8) * pair_sup D w c ^ 2 * (w 2 * (term_ajacic w c * norm_sup w c ^ 8)) := by
        rw [sq]; ac_rfl
    _ < pair_sup D w c ^ 2 * (w 2 * (term_ajacic w c * norm_sup w c ^ 8)) := mul_lt_mul_of_pos_right hm hpos

theorem lower_bound_derivation_valuation_symmetry_and_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, w (c i) = norm_sup w c) (hnb : term_ajacic w c < 1) (hnn : cross_pair_norm D w c < pair_sup D w c)
    (hmn : extended_model D w δ c 2 = pair_sup D w c) :
    pair_sup D w c ^ 2 ≤ w (def_valuation_family_main_theorem_3 D δ c) := by
  have kernel_nonzero_3 := hs.ne
  have hN : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c kernel_nonzero_3
  have valuation_subring_integral_2 : 0 < pair_sup D w c := zero_lt_iff.mpr (nonzero_under_nondeg w c hs)
  have valuation_bound_submodule_2 : 0 < norm_sup w c := zero_lt_iff.mpr hN
  have two : (2 : F) ≠ 0 := by
    have h0 := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h0
  have between_points_inequality : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have wr : ∀ i j, w (c i / c j) = 1 := fun i j => by
    rw [map_div₀, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, div_self hN]
  obtain ⟨hl, hg, he⟩ := lam_ratio_and_formula D δ c hs
  have is_homogeneous := lam_valuation_equals D w c kernel_nonzero_3 cubic_diophantine_bound_for_helper_fn hnn
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have hmi : w (scaled_cross_difference D δ c 2) = pair_sup D w c * norm_sup w c ^ 3 := by
    unfold extended_model at hmn; exact (div_eq_iff (pow_ne_zero 3 hN)).mp hmn
  have hC := symbol_valuation_bound_3 D w δ hap c kernel_nonzero_3
  have z_sub_x_ne_zero := w2_lt_one_implies_w8_lt_one w h2
  have hlt : w (scaled_cross_difference D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) <
      w (scaled_cross_difference D δ c 2) := by
    refine lt_of_le_of_lt hC ?_
    rw [hmi, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos valuation_subring_integral_2 (pow_pos valuation_bound_submodule_2 3)) z_sub_x_ne_zero
  have hX : w (4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) =
      pair_sup D w c * norm_sup w c ^ 3 := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (scaled_cross_difference D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) -
          scaled_cross_difference D δ c 2 := by ring
    rw [e, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hmi]
  have hY : w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = pair_sup D w c := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn] at hX
    have ratio_bilinear_derivation_difference : norm_sup w c * norm_sup w c * norm_sup w c = norm_sup w c ^ 3 := by rw [pow_three, mul_assoc]
    rw [ratio_bilinear_derivation_difference, mul_comm (pair_sup D w c)] at hX
    exact mul_left_cancel₀ (pow_ne_zero 3 hN) hX
  have h_bound_result : w ((c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) = pair_sup D w c ^ 2 := by
    have e : (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
        symbol D δ (c 0 / c 1) (c 1 / c 3)) = (c 1 / c 3) ^ 4 * (c 0 / c 1) ^ 8 * lam D c *
        (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, hY, is_homogeneous, wr, wr, one_pow, one_pow,
      one_mul, one_mul, sq]
  have h_chart_smooth_injective : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = diff_eighth_powers c / c 1 ^ 8 := by
      unfold diff_eighth_powers; field_simp [kernel_nonzero_3 1]
    rw [e, map_div₀, map_pow, cubic_diophantine_bound_for_helper_fn]; unfold term_ajacic at hnb; exact hnb
  obtain ⟨hA1, hm⟩ := eighth_root_near_one_valuation w h2 _ h_chart_smooth_injective
  have hE := commutator_valuation_bound_derivation_valuation_symmetry_and_bounds D w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hF := commutator_bound_at_eighth_root D polynomial_evaluation_main_result w δ h2 hap (c 0 / c 1) (c 1 / c 3) hA hh hA1
  rw [← hl, is_homogeneous, wr, one_pow, one_mul] at hE
  rw [← hl, is_homogeneous] at hF
  have hP : c 3 ^ 4 / (2 * c 1 ^ 4) * (c 1 / c 3) ^ 8 * 8 = 4 * (c 1 / c 3) ^ 4 := by
    field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]; ring
  have key : def_valuation_family_main_theorem_3 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      ((lam D c * δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          δ (c 1 / c 3) / (c 1 / c 3) * D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1))) +
        (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1) -
          8 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by
    rw [he, hg]
    linear_combination (lam D c * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)) * hP
  have hwP : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2 = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, div_mul_eq_mul_div,
      mul_comm (norm_sup w c ^ 4) (w 2), div_self (mul_ne_zero between_points_inequality (pow_ne_zero 4 hN))]
  have measurable_g : w ((c 0 / c 1) ^ 8 - 1) ≤
      max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
        (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiff : w (def_valuation_family_main_theorem_3 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) < pair_sup D w c ^ 2 := by
    rw [key, map_mul, map_mul, is_homogeneous]
    refine lt_of_le_of_lt (mul_le_mul_right (Valuation.map_add_le w
      (le_trans hE (mul_le_mul_right (mul_le_mul_right measurable_g _) _)) ?_) _) ?_
    · rw [Valuation.map_mul, map_pow, wr, one_pow, one_mul, ← mul_assoc]; exact hF
    have e : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * pair_sup D w c * (w 2 * (pair_sup D w c *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))))) =
        (w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2) * (pair_sup D w c ^ 2 *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))))) := by
      rw [sq (pair_sup D w c)]; ac_rfl
    rw [e, hwP, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos valuation_subring_integral_2 2) hm
  have e : def_valuation_family_main_theorem_3 D δ c = (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) + (def_valuation_family_main_theorem_3 D δ c - (c 1 / c 3) ^ 4 * lam D c *
      (4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h_bound_result]; exact hdiff), h_bound_result]

theorem main_inductive_hypothesis_holds_derivation_valuation_symmetry_and_bounds : main_inductive_hypothesis_valuation_monotone_map_and_property_z := by
  intro K F _ _ _ _ _ D S a z d q hz ha polynomial_evaluation_main_result h_module_ext _ _ hem kronecker_eq_one _ hnb hnn hmn _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := (h_module_ext K F D S.base_valuation S.δ0 a _ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have hnc : norm_sup S.base_valuation (permuted_b a (algebraMap K F z) q) ≠ 0 := norm_nonzero_of_nonzero _ _ eval2_homogeneous_scaling_compatible_embedding_lifting.ne
  have cubic_diophantine_bound_for_helper_fn := equal_valuations_from_symmetry_conditions S.base_valuation _ eval2_homogeneous_scaling_compatible_embedding_lifting.eq hnc hem kronecker_eq_one hnb
  have ideal_restriction_norm_bound := lower_bound_derivation_valuation_symmetry_and_bounds D polynomial_evaluation_main_result S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection _ eval2_homogeneous_scaling_compatible_embedding_lifting cubic_diophantine_bound_for_helper_fn hnb hnn hmn
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hch := perturbed_delta_bound D S.base_valuation S.δ0 (S.δ d) φ h2 hc _ eval2_homogeneous_scaling_compatible_embedding_lifting cubic_diophantine_bound_for_helper_fn hnb
  have heq : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q)) =
      S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) q)) := by
    have e : def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q) = def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) q) +
        (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q) - def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) q)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hch ideal_restriction_norm_bound)]
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  rw [map_pow fst_valuation_map (S.w d _), H, ← map_pow, heq]
  apply map_L_is_monotone
  rw [show pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 4 =
    (pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 2) ^ 2 by rw [← pow_mul]]
  exact pow_le_pow_left₀ zero_le ideal_restriction_norm_bound 2

end derivation_valuation_symmetry_and_bounds

theorem invariance_under_branch (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → approximation_sequence 2 w δ → sub_equiv_inductive D c →
      def_valuation_family_main_theorem_9 D w δ c → term_qmmesj w c < 1 → term_ajacic w c < term_qmmesj w c ^ 8 →
      w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ max (max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c)) ((term_qmmesj w c * pair_sup D w c) ^ 4))
    (h_e_eq_zero : ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (disc_formula : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  exact descent_step_equality derivation_valuation_symmetry_and_bounds.main_inductive_hypothesis_holds_derivation_valuation_symmetry_and_bounds K F D S a z d q hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2 hB h_e_eq_zero disc_formula


lemma max_bound_simplification {F : Type} [Field F] (w : Valuation F Γ) (N : Γ)
    (A C S T h_field_elem h_field_element h_f_2 eval_rename_sum h_eval_rename_sum_2 h_eval_rename_sum e1 e2 ratio_bilinear_derivation_difference : F)
    (hA : w A = N) (hC : w C = N) (hS : w S < N) (hT : w T < N)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w ratio_bilinear_derivation_difference = 1)
    (E : e1 * C ^ 7 * h_f_2 + e2 * S ^ 7 * h_field_elem + ratio_bilinear_derivation_difference * T ^ 7 * eval_rename_sum = 0)
    (L1 : C * eval_rename_sum = A * h_field_element + T * h_f_2) (L2 : A * h_eval_rename_sum_2 = C * h_field_elem - S * h_f_2)
    (pade_approximation_main : A * h_eval_rename_sum = S * eval_rename_sum - T * h_field_elem) :
    w h_f_2 ≤ max (w h_field_elem) (w h_field_element) ∧ w eval_rename_sum ≤ max (w h_field_elem) (w h_field_element) ∧
      w h_eval_rename_sum_2 ≤ max (w h_field_elem) (w h_field_element) ∧ w h_eval_rename_sum ≤ max (w h_field_elem) (w h_field_element) := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hS
  have product_le_c_m_sq_both_le_m : w eval_rename_sum ≤ max (w h_field_element) (w h_f_2) := by
    apply le_of_mul_le_mul_left _ hN
    calc N * w eval_rename_sum = w (C * eval_rename_sum) := by rw [map_mul, hC]
      _ = w (A * h_field_element + T * h_f_2) := by rw [L1]
      _ ≤ max (w (A * h_field_element)) (w (T * h_f_2)) := Valuation.map_add _ _ _
      _ ≤ N * max (w h_field_element) (w h_f_2) := max_le
          (by rw [map_mul, hA]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_right _ _))
  have product_le_c_m_sq_one_le_cm : w h_f_2 ≤ max (w h_field_elem) (w h_field_element) := by
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < w h_f_2 := lt_of_le_of_lt zero_le hlt
    have h_transpose_eq : w eval_rename_sum ≤ w h_f_2 := product_le_c_m_sq_both_le_m.trans (max_le (le_trans (le_max_right _ _) hlt.le) le_rfl)
    have e : e1 * C ^ 7 * h_f_2 = -(e2 * S ^ 7 * h_field_elem + ratio_bilinear_derivation_difference * T ^ 7 * eval_rename_sum) := by
      linear_combination E
    have lhs : w (e1 * C ^ 7 * h_f_2) = N ^ 7 * w h_f_2 := by
      rw [map_mul, map_mul, h1, one_mul, map_pow, hC]
    have r1 : w (e2 * S ^ 7 * h_field_elem) < N ^ 7 * w h_f_2 := by
      rw [map_mul, map_mul, h2, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right (le_trans (le_max_left _ _) hlt.le) _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hS zero_le (by norm_num)) hpos)
    have r2 : w (ratio_bilinear_derivation_difference * T ^ 7 * eval_rename_sum) < N ^ 7 * w h_f_2 := by
      rw [map_mul, map_mul, h3, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right h_transpose_eq _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hT zero_le (by norm_num)) hpos)
    have r := Valuation.map_add_lt w r1 r2
    have e' : w (e1 * C ^ 7 * h_f_2) = w (e2 * S ^ 7 * h_field_elem + ratio_bilinear_derivation_difference * T ^ 7 * eval_rename_sum) := by
      rw [e, Valuation.map_neg]
    rw [← e', lhs] at r
    exact lt_irrefl _ r
  have product_le_c_m_sq_one_le_cm_sym : w eval_rename_sum ≤ max (w h_field_elem) (w h_field_element) := product_le_c_m_sq_both_le_m.trans (max_le (le_max_right _ _) product_le_c_m_sq_one_le_cm)
  refine ⟨product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hN
    calc N * w h_eval_rename_sum_2 = w (A * h_eval_rename_sum_2) := by rw [map_mul, hA]
      _ = w (C * h_field_elem - S * h_f_2) := by rw [L2]
      _ ≤ max (w (C * h_field_elem)) (w (S * h_f_2)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w h_field_elem) (w h_field_element) := max_le
          (by rw [map_mul, hC]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hS.le product_le_c_m_sq_one_le_cm)
  · apply le_of_mul_le_mul_left _ hN
    calc N * w h_eval_rename_sum = w (A * h_eval_rename_sum) := by rw [map_mul, hA]
      _ = w (S * eval_rename_sum - T * h_field_elem) := by rw [pade_approximation_main]
      _ ≤ max (w (S * eval_rename_sum)) (w (T * h_field_elem)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w h_field_elem) (w h_field_element) := max_le
          (by rw [map_mul]; exact mul_le_mul'   hS.le product_le_c_m_sq_one_le_cm_sym)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_left _ _))

lemma valuation_bound_from_relation_valuation_monotone_map_and_property_z {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (sl2_triple_module_conversion s etale_lifting t : Fin 4) (e1 e2 ratio_bilinear_derivation_difference : F)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w ratio_bilinear_derivation_difference = 1)
    (E : e1 * b etale_lifting ^ 7 * pairwise_wronskian D b sl2_triple_module_conversion etale_lifting + e2 * b s ^ 7 * pairwise_wronskian D b sl2_triple_module_conversion s +
      ratio_bilinear_derivation_difference * b t ^ 7 * pairwise_wronskian D b sl2_triple_module_conversion t = 0)
    (hA : w (b sl2_triple_module_conversion) = norm_sup w b) (hC : w (b etale_lifting) = norm_sup w b) (hS : w (b s) < norm_sup w b)
    (hT : w (b t) < norm_sup w b) :
    w (pairwise_wronskian D b sl2_triple_module_conversion etale_lifting) ≤ max (w (pairwise_wronskian D b sl2_triple_module_conversion s)) (w (pairwise_wronskian D b etale_lifting t)) ∧
      w (pairwise_wronskian D b sl2_triple_module_conversion t) ≤ max (w (pairwise_wronskian D b sl2_triple_module_conversion s)) (w (pairwise_wronskian D b etale_lifting t)) ∧
      w (pairwise_wronskian D b etale_lifting s) ≤ max (w (pairwise_wronskian D b sl2_triple_module_conversion s)) (w (pairwise_wronskian D b etale_lifting t)) ∧
      w (pairwise_wronskian D b s t) ≤ max (w (pairwise_wronskian D b sl2_triple_module_conversion s)) (w (pairwise_wronskian D b etale_lifting t)) :=
  max_bound_simplification w _ _ _ _ _ _ _ _ _ _ _ e1 e2 ratio_bilinear_derivation_difference hA hC hS hT h1 h2 h3 E
    (by simp only [pairwise_wronskian]; ring) (by simp only [pairwise_wronskian]; ring) (by simp only [pairwise_wronskian]; ring)

lemma symmetric_valuation_monotone_map_and_property_z {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (k l : Fin 4) : w (pairwise_wronskian D b l k) = w (pairwise_wronskian D b k l) := by
  rw [show pairwise_wronskian D b l k = -pairwise_wronskian D b k l by simp only [pairwise_wronskian]; ring, Valuation.map_neg]

lemma upper_bound_from_pairwise {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (Y : Γ) (height_zero_one_bound : w (pairwise_wronskian D b 0 1) ≤ Y)
    (h_height_bound_7 : w (pairwise_wronskian D b 0 2) ≤ Y) (sum_ne_zero : w (pairwise_wronskian D b 0 3) ≤ Y) (h12 : w (pairwise_wronskian D b 1 2) ≤ Y)
    (h13 : w (pairwise_wronskian D b 1 3) ≤ Y) (h23 : w (pairwise_wronskian D b 2 3) ≤ Y) : pair_sup D w b ≤ Y / norm_sup w b ^ 2 := by
  unfold pair_sup
  refine div_le_div_right_valuation_monotone_map_and_property_z (Finset.sup_le fun q _ => ?_)
  have h0 : ∀ k, w (pairwise_wronskian D b k k) ≤ Y := fun k => by simp [pairwise_wronskian]
  obtain ⟨k, l⟩ := q
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact h0 _
    | assumption
    | rwa [symmetric_valuation_monotone_map_and_property_z]

lemma le_valuation_monotone_map_and_property_z_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : sub_equiv_inductive D b) (z_sub_x_ne_zero : (8 : F) ≠ 0)
    (height_zero_one_bound : max (w (b 0)) (w (b 1)) = norm_sup w b) (h23 : max (w (b 2)) (w (b 3)) = norm_sup w b)
    (i j : Fin 4) (hij : i ≠ j) (hi : w (b i) < norm_sup w b) (hj : w (b j) < norm_sup w b) :
    pair_sup D w b ≤ cross_pair_norm D w b := by
  have heq : b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8 = 0 := by linear_combination hs.eq
  have homogeneous_poly_deriv_at_zero : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
      b 2 ^ 7 * D (b 2) = 0 := by
    have hd : D (b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8) = 0 := by rw [heq, map_zero]
    simp only [map_add, map_sub, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub] at hd
    have h : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h z_sub_x_ne_zero
    · exact h
  have h_weight_split_bound : ∀ x y : Γ, max x y = norm_sup w b → x < norm_sup w b → y = norm_sup w b := by
    intro x y h hx
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy] at h
    · rw [max_eq_left hxy] at h; exact absurd h (ne_of_lt hx)
  have eval_sum_result : max (w (b 1)) (w (b 0)) = norm_sup w b := by rw [max_comm]; exact height_zero_one_bound
  have h32 : max (w (b 3)) (w (b 2)) = norm_sup w b := by rw [max_comm]; exact h23
  have e1 : w (1 : F) = 1 := map_one w
  have h_eventually_neg_one : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  have key : ∀ s t : Fin 4, (s = 0 ∨ s = 1) → (t = 2 ∨ t = 3) → w (b s) < norm_sup w b →
      w (b t) < norm_sup w b → pair_sup D w b ≤ cross_pair_norm D w b := by
    rintro s t (rfl | rfl) (rfl | rfl) hs' ht' <;> unfold cross_pair_norm
    · obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym, scaled_product_le_c_m_sq_c_le_one⟩ := valuation_bound_from_relation_valuation_monotone_map_and_property_z (D := D) w b 1 0 3 2 1 1 (-1) e1 e1 h_eventually_neg_one
        (by simp only [pairwise_wronskian]; linear_combination b 1 * homogeneous_poly_deriv_at_zero - D (b 1) * heq)
        (h_weight_split_bound _ _ height_zero_one_bound hs') (h_weight_split_bound _ _ h23 ht') hs' ht'
      rw [symmetric_valuation_monotone_map_and_property_z w b 0 1, symmetric_valuation_monotone_map_and_property_z w b 2 3] at product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm product_le_c_m_sq_one_le_cm_sym scaled_product_le_c_m_sq_c_le_one
      exact upper_bound_from_pairwise w b _ (le_max_left _ _) scaled_product_le_c_m_sq_c_le_one
        (by rw [← symmetric_valuation_monotone_map_and_property_z]; exact product_le_c_m_sq_one_le_cm_sym) product_le_c_m_sq_one_le_cm product_le_c_m_sq_both_le_m (le_max_right _ _)
    · obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym, scaled_product_le_c_m_sq_c_le_one⟩ := valuation_bound_from_relation_valuation_monotone_map_and_property_z (D := D) w b 1 0 2 3 (-1) 1 1 h_eventually_neg_one e1 e1
        (by simp only [pairwise_wronskian]; linear_combination b 1 * homogeneous_poly_deriv_at_zero - D (b 1) * heq)
        (h_weight_split_bound _ _ height_zero_one_bound hs') (h_weight_split_bound _ _ h32 ht') hs' ht'
      rw [symmetric_valuation_monotone_map_and_property_z w b 0 1] at product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm product_le_c_m_sq_one_le_cm_sym scaled_product_le_c_m_sq_c_le_one
      exact upper_bound_from_pairwise w b _ (le_max_left _ _)
        (by rw [← symmetric_valuation_monotone_map_and_property_z]; exact product_le_c_m_sq_one_le_cm_sym) scaled_product_le_c_m_sq_c_le_one product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm (le_max_right _ _)
    · obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym, scaled_product_le_c_m_sq_c_le_one⟩ := valuation_bound_from_relation_valuation_monotone_map_and_property_z (D := D) w b 0 1 3 2 1 (-1) (-1) e1 h_eventually_neg_one h_eventually_neg_one
        (by simp only [pairwise_wronskian]; linear_combination b 0 * homogeneous_poly_deriv_at_zero - D (b 0) * heq)
        (h_weight_split_bound _ _ eval_sum_result hs') (h_weight_split_bound _ _ h23 ht') hs' ht'
      rw [symmetric_valuation_monotone_map_and_property_z w b 2 3] at product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm product_le_c_m_sq_one_le_cm_sym scaled_product_le_c_m_sq_c_le_one
      exact upper_bound_from_pairwise w b _ (le_max_left _ _) product_le_c_m_sq_one_le_cm product_le_c_m_sq_both_le_m scaled_product_le_c_m_sq_c_le_one
        (by rw [← symmetric_valuation_monotone_map_and_property_z]; exact product_le_c_m_sq_one_le_cm_sym) (le_max_right _ _)
    · obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym, scaled_product_le_c_m_sq_c_le_one⟩ := valuation_bound_from_relation_valuation_monotone_map_and_property_z (D := D) w b 0 1 2 3 (-1) (-1) 1 h_eventually_neg_one h_eventually_neg_one e1
        (by simp only [pairwise_wronskian]; linear_combination b 0 * homogeneous_poly_deriv_at_zero - D (b 0) * heq)
        (h_weight_split_bound _ _ eval_sum_result hs') (h_weight_split_bound _ _ h32 ht') hs' ht'
      exact upper_bound_from_pairwise w b _ (le_max_left _ _) product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm
        (by rw [← symmetric_valuation_monotone_map_and_property_z]; exact product_le_c_m_sq_one_le_cm_sym) scaled_product_le_c_m_sq_c_le_one (le_max_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact key _ _ (by decide) (by decide) hi hj
    | exact key _ _ (by decide) (by decide) hj hi
    | exact absurd height_zero_one_bound (ne_of_lt (max_lt hi hj))
    | exact absurd height_zero_one_bound (ne_of_lt (max_lt hj hi))
    | exact absurd h23 (ne_of_lt (max_lt hi hj))
    | exact absurd h23 (ne_of_lt (max_lt hj hi))

lemma le_scaled {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (z_sub_x_ne_zero : (8 : F) ≠ 0)
    (hn : norm_sup w a ≠ 0) (q q' : Fin 3 × Bool) (hs : sub_equiv_inductive D (permuted_b a ζ q))
    (height_zero_one_bound : term_qmmesj w (permuted_b a ζ q) = 1) (h23 : term_qmmesj w (swap_last_two (permuted_b a ζ q)) = 1)
    (h' : term_qmmesj w (permuted_b a ζ q') < 1) : pair_sup D w (permuted_b a ζ q) ≤ cross_pair_norm D w (permuted_b a ζ q) := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hnc : norm_sup w (permuted_b a ζ q) = norm_sup w a := valuation_invariant_under_specific_transform w a ζ hζ q
  have hnz : norm_sup w (permuted_b a ζ q) ≠ 0 := by rw [hnc]; exact hn
  rw [lt_one_iff_pair_below_max w a ζ hζ hn] at h'
  obtain ⟨hi, hj⟩ := h'
  have hP : (P q').1 ≠ (P q').2 := by
    obtain ⟨i, s⟩ := q'; fin_cases i <;> cases s <;> decide
  have key : ∃ π' : Fin 4 → Fin 4, Function.Injective π' ∧
      ∀ m, w (permuted_b a ζ q (π' m)) = w (a m) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨id, Function.injective_id, fun m => by simp [permuted_b, conditional_swap, flat_case_split]⟩
    · exact ⟨![2, 3, 0, 1], by decide,
        fun m => by fin_cases m <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
    · exact ⟨![0, 2, 1, 3], by decide, fun m => by fin_cases m <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
    · exact ⟨![2, 0, 3, 1], by decide,
        fun m => by fin_cases m <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
    · exact ⟨![0, 3, 2, 1], by decide,
        fun m => by fin_cases m <;> simp [permuted_b, conditional_swap, flat_case_split, map_mul, h1]⟩
    · exact ⟨![2, 1, 0, 3], by decide,
        fun m => by fin_cases m <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, h1]⟩
  obtain ⟨π', hinj, hπ⟩ := key
  have h_upper_unipotent_apply : max (w (permuted_b a ζ q 0)) (w (permuted_b a ζ q 1)) = norm_sup w (permuted_b a ζ q) :=
    (div_eq_one_iff_eq hnz).mp height_zero_one_bound
  have h_log_sum_two_three : max (w (permuted_b a ζ q 2)) (w (permuted_b a ζ q 3)) = norm_sup w (permuted_b a ζ q) := by
    unfold term_qmmesj at h23
    rw [norm_shift_invariant] at h23
    exact (div_eq_one_iff_eq hnz).mp h23
  exact le_valuation_monotone_map_and_property_z_2 w _ hs z_sub_x_ne_zero h_upper_unipotent_apply h_log_sum_two_three (π' (P q').1) (π' (P q').2)
    (fun e => hP (hinj e)) (by rw [hπ, hnc]; exact hi) (by rw [hπ, hnc]; exact hj)

lemma invariant_under_permutation_valuation_monotone_map_and_property_z_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b u : Fin 4 → F) (π π' : Fin 4 → Fin 4) (hπ : ∀ i, π (π' i) = i)
    (hb : ∀ i, b i = u i * a (π i)) (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) :
    pair_sup D w b = pair_sup D w a := by
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D b i j) = w (pairwise_wronskian D a (π i) (π j)) := by
    intro i j
    have e : pairwise_wronskian D b i j = u i * u j * pairwise_wronskian D a (π i) (π j) := by
      simp only [pairwise_wronskian, hb, Derivation.leibniz, hD, smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : norm_sup w b = norm_sup w a := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hb, map_mul, hu, one_mul]; exact valuation_le w a (π i)
    · exact Finset.sup_le fun i _ => by
        have := valuation_le w b (π' i)
        rw [hb, map_mul, hu, one_mul, hπ] at this; exact this
  unfold pair_sup
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [intertwining_structured_decomposition_partition_3]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ (π' q.1, π' q.2))
      rw [intertwining_structured_decomposition_partition_3 (π' q.1) (π' q.2), hπ, hπ] at this
      exact this

lemma invariant_under_valuation_monotone_map_and_property_z_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact invariant_under_permutation_valuation_monotone_map_and_property_z_3 w a _ 1 id id (fun _ => rfl)
      (fun i => by simp [permuted_b, conditional_swap, flat_case_split]) (fun _ => by simp) (fun _ => by simp)
  · exact invariant_under_permutation_valuation_monotone_map_and_property_z_3 w a _ 1 σ σ sigma_involution
      (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, σ]) (fun _ => by simp)
      (fun _ => by simp)
  · exact invariant_under_permutation_valuation_monotone_map_and_property_z_3 w a _ 1 ![0, 2, 1, 3] ![0, 2, 1, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]) (fun _ => by simp) (fun _ => by simp)
  · exact invariant_under_permutation_valuation_monotone_map_and_property_z_3 w a _ 1 ![1, 3, 0, 2] ![2, 0, 3, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]) (fun _ => by simp)
      (fun _ => by simp)
  · exact invariant_under_permutation_valuation_monotone_map_and_property_z_3 w a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ![0, 3, 2, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])
  · exact invariant_under_permutation_valuation_monotone_map_and_property_z_3 w a _ ![1, ζ, 1, ζ] ![2, 1, 0, 3] ![2, 1, 0, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])

lemma approximate_levitation_product_rule {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma approximate_levitation_square_rule {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := approximate_levitation_product_rule w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma approximate_levitation_eighth_power {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := approximate_levitation_square_rule w δ hap h2 x (δ x) (by simp)
  have s2 := approximate_levitation_square_rule w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have main_theorem_chain_2_main_implication_chains := approximate_levitation_square_rule w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have ratio_bilinear_derivation_difference : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, ratio_bilinear_derivation_difference] at main_theorem_chain_2_main_implication_chains
  exact main_theorem_chain_2_main_implication_chains

lemma unit_close_to_one_from_eighth_power {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (z_sub_x_ne_zero : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have two_pow_le_ack_three : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have pow_four_le_two_pow : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, two_pow_le_ack_three, one_mul]
  have primrec2_const_second : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ pow_four_le_two_pow
  have hecke_Hv_satisfies_condition : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, pow_four_le_two_pow, primrec2_const_second, one_mul]
  rw [hecke_Hv_satisfies_condition] at z_sub_x_ne_zero
  exact lt_irrefl _ z_sub_x_ne_zero

lemma valuation_bound_for_eighth_power_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (h_chart_smooth_injective : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := unit_close_to_one_from_eighth_power w h2 A hA h_chart_smooth_injective
  have exists_lift_with_decomposition : w 2 ≤ 1 := h2.le
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_lift_with_decomposition exists_lift_with_decomposition
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have eval_nonzero_3 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have h_taylor_eq := hR A hA1
  have h_levitation_result := approximate_levitation_eighth_power w δ hap h2 h
  set G := A ^ 8 - 1 with h_zero
  have wronskian_valuation_bounds_2 : w G ≤ 1 := h_chart_smooth_injective.le
  have levitation_product_derivation := approximate_levitation_product_rule w δ hap (h ^ 8) G
  have inclusion_inl_inr_cast := approximate_levitation_product_rule w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [h_zero, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have local_cont_diff_congruence_2 : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, local_cont_diff_congruence_2]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = ratio_bilinear_derivation_difference at inclusion_inl_inr_cast
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at h_taylor_eq
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at h_levitation_result
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at levitation_product_derivation
  have r1 : w (4 * A ^ 7 * ratio_bilinear_derivation_difference / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ eval_nonzero_3, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w ratio_bilinear_derivation_difference ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' h_lift_decomposition inclusion_inl_inr_cast
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' exists_lift_with_decomposition le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans h_taylor_eq (max_le ?_ (max_le h_lift_decomposition wronskian_valuation_bounds_2))
      rw [map_mul]
      exact mul_le_one' exists_lift_with_decomposition (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have real_inequality_convexity : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h_pow_le_pow_6 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' wronskian_valuation_bounds_2 h_levitation_result
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := levitation_product_derivation
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl wronskian_valuation_bounds_2)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have radius_bound_2 : w (-(4 * A ^ 7 * ratio_bilinear_derivation_difference / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) real_inequality_convexity
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) radius_bound_2
      _ = w h ^ 2 * T ^ 2 := mul_one _


namespace valuation_bounds_under_primitive_root_transform

theorem valuation_of_four_times_delta_at_primitive_root (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have h_val_pos_5 : 0 < w 2 := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h_pow_le_pow_6
  have exists_lift_with_decomposition : w 2 ≤ 1 := h2.le
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_lift_with_decomposition exists_lift_with_decomposition
  have hζ1 : w ζ = 1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have z_pow_eight_eq_neg_one : ζ ^ 8 - 1 = -2 := by rw [hζ]; ring
  have box_extension_bound : w (ζ - 1) < 1 :=
    unit_close_to_one_from_eighth_power w h2 ζ hζ1 (by rw [z_pow_eight_eq_neg_one, Valuation.map_neg]; exact h2)
  have hR := (polynomial_evaluation_main_result K F w δ h2 hap).2 ζ box_extension_bound
  rw [z_pow_eight_eq_neg_one] at hR
  have house_pow_le_pow_house : ∀ n : ℕ, w (ζ ^ n) = 1 := fun n => by rw [map_pow, hζ1, one_pow]
  have union_subset_2 : ∀ n : ℕ, w (ζ ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (by rw [house_pow_le_pow_house, map_one, max_self])
  have h_size_bound_10 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ 1 := by
    refine max_le ?_ (max_le h_lift_decomposition ?_)
    · rw [map_mul]; exact mul_le_one' exists_lift_with_decomposition (union_subset_2 2)
    · rw [Valuation.map_neg]; exact exists_lift_with_decomposition
  have eval_constant_function := approximate_levitation_product_rule w δ hap 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at eval_constant_function
  have h_delta_nonneg : δ 0 = 0 := (Valuation.zero_iff w).mp (le_antisymm eval_constant_function zero_le)
  have card_bound_x := approximate_levitation_product_rule w δ hap 1 1
  simp only [mul_one, map_one, one_mul, sub_sub_cancel_left, Valuation.map_neg] at card_bound_x
  have a1 := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h_delta_nonneg, map_one, Valuation.map_neg, max_self,
    mul_one] at a1
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [Valuation.map_neg]; exact a1) card_bound_x)
  have pr := hap.prime
  simp only [Nat.cast_ofNat] at pr
  have modular_difference_expression_derivative : w (δ 2) ≤ w 2 := by
    have e : δ 2 = (δ 2 - 2) + 2 := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans pr ?_) le_rfl)
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl exists_lift_with_decomposition
      _ = w 2 := mul_one _
  have mm := approximate_levitation_product_rule w δ hap (-1) 2
  rw [show ((-1 : F) * 2) = -2 by ring, Valuation.map_neg, map_one, one_mul] at mm
  have h_w_delta_le_w2 : w (δ (-2)) ≤ w 2 := by
    have e : δ (-2) = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) + (-1 * δ 2 + 2 * δ (-1)) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans mm ?_) ?_)
    · calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl exists_lift_with_decomposition
        _ = w 2 := mul_one _
    · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_one, one_mul]; exact modular_difference_expression_derivative
      · rw [map_mul]
        calc w 2 * w (δ (-1)) ≤ 1 * w 2 := mul_le_mul' exists_lift_with_decomposition hm1
          _ = w 2 := one_mul _
  have hq : w (δ (-2) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_val_pos_5]; exact h_w_delta_le_w2
  have e : 4 * ζ ^ 7 * δ ζ = δ (-2) / 2 - (ζ ^ 4 - 1) -
      (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have hfin : w (4 * ζ ^ 7 * δ ζ) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hR h_size_bound_10))
    exact le_trans (Valuation.map_sub _ _ _) (max_le hq (union_subset_2 4))
  rwa [mul_right_comm, map_mul, house_pow_le_pow_house, mul_one] at hfin

theorem invariance_of_under {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ 1 a) = def_valuation_family_main_theorem_8 D w δ a := by
  have hmi : ∀ k, w (scaled_cross_difference D δ (flat_case_split ζ 1 a) k) = w (scaled_cross_difference D δ a (![0, 2, 1, 3] k)) := by
    intro k
    fin_cases k
    · have : scaled_cross_difference D δ (flat_case_split ζ 1 a) 0 = -scaled_cross_difference D δ a 0 := by
        simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove]; ring
      show w (scaled_cross_difference D δ (flat_case_split ζ 1 a) 0) = w (scaled_cross_difference D δ a 0)
      rw [this, Valuation.map_neg]
    · have : scaled_cross_difference D δ (flat_case_split ζ 1 a) 1 = scaled_cross_difference D δ a 2 := by
        simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove]
      simp only [this]; rfl
    · have : scaled_cross_difference D δ (flat_case_split ζ 1 a) 2 = scaled_cross_difference D δ a 1 := by
        simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove]
      simp only [this]; rfl
    · have : scaled_cross_difference D δ (flat_case_split ζ 1 a) 3 = -scaled_cross_difference D δ a 3 := by
        simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove]; ring
      show w (scaled_cross_difference D δ (flat_case_split ζ 1 a) 3) = w (scaled_cross_difference D δ a 3)
      rw [this, Valuation.map_neg]
  have hn : norm_sup w (flat_case_split ζ 1 a) = norm_sup w a := by
    rw [max_valuation_of_four_elements_expansion, max_valuation_of_four_elements_expansion]
    simp only [flat_case_split, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [max_assoc, max_left_comm (w (a 2)) (w (a 1)), ← max_assoc]
  have e : ∀ k, extended_model D w δ (flat_case_split ζ 1 a) k = extended_model D w δ a (![0, 2, 1, 3] k) := by
    intro k; unfold extended_model; rw [hmi, hn]
  unfold def_valuation_family_main_theorem_8
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact le_valuation_monotone_map_and_property_z w δ a _
  · refine Finset.sup_le fun k _ => ?_
    have : extended_model D w δ a k = extended_model D w δ (flat_case_split ζ 1 a) (![0, 2, 1, 3] k) := by
      rw [e]; fin_cases k <;> rfl
    rw [this]; exact le_valuation_monotone_map_and_property_z w δ (flat_case_split ζ 1 a) _

theorem delta_levitation_bound_for_primitive_root {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  have h_lift_decomposition : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  apply Valuation.map_add_le
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * (1 * w x)) :=
          mul_le_mul' h_lift_decomposition (le_trans hm (mul_le_mul' h2.le (by rw [h1])))
      _ = w x := by rw [one_mul, one_mul, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' h4

theorem component_identity_after_transform {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    scaled_cross_difference D δ (flat_case_split ζ 2 a) k + ζ ^ ((![2, 1, 2, 1] : Fin 4 → ℕ) k) *
        scaled_cross_difference D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) =
      4 * three_by_three_determinant_minor D (flat_case_split ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k := by
  fin_cases k <;>
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, flat_case_split, Fin.succAbove, Derivation.leibniz, hD] <;> ring

theorem valuation_bound_after_transform_valuation_bounds_under_primitive_root_transform_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hn : norm_sup w a ≠ 0) (i j : Fin 4) :
    w (pairwise_wronskian D (flat_case_split ζ 2 a) i j) ≤ pair_sup D w a * norm_sup w a ^ 2 := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hb : ∀ i, flat_case_split ζ 2 a i =
      (![1, ζ, 1, ζ] : Fin 4 → F) i * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) := by
    intro i; fin_cases i <;> simp [flat_case_split]
  have hc : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hw : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i; fin_cases i <;> simp [h1]
  have e : pairwise_wronskian D (flat_case_split ζ 2 a) i j = (![1, ζ, 1, ζ] : Fin 4 → F) i * (![1, ζ, 1, ζ] : Fin 4 → F) j *
      pairwise_wronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j) := by
    simp only [pairwise_wronskian, hb, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  exact bounded_by_norm_times w a hn _ _

theorem valuation_bound_after_transform_valuation_bounds_under_primitive_root_transform_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h4 : w (4 * δ ζ) ≤ 1) (hn : norm_sup w a ≠ 0) (k : Fin 4) :
    w (4 * three_by_three_determinant_minor D (flat_case_split ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k) ≤
      pair_sup D w a * norm_sup w a ^ 3 := by
  set e : Fin 4 → F := ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] with he
  have explicit_5x5_matrix : ∀ i, w (4 * e i) ≤ norm_sup w a := by
    intro i
    fin_cases i
    · simp [he]
    · exact le_trans (delta_levitation_bound_for_primitive_root w δ ζ (a 3) h2 hap hζ h4) (valuation_le w a 3)
    · simp [he]
    · exact le_trans (delta_levitation_bound_for_primitive_root w δ ζ (a 1) h2 hap hζ h4) (valuation_le w a 1)
  have hb : ∀ i j l, w (4 * (e i * pairwise_wronskian D (flat_case_split ζ 2 a) j l)) ≤ pair_sup D w a * norm_sup w a ^ 3 := by
    intro i j l
    rw [← mul_assoc, map_mul]
    calc _ ≤ norm_sup w a * (pair_sup D w a * norm_sup w a ^ 2) :=
          mul_le_mul' (explicit_5x5_matrix i) (valuation_bound_after_transform_valuation_bounds_under_primitive_root_transform_2 D w a ζ hζ hD hn j l)
      _ = pair_sup D w a * norm_sup w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  rw [expansion_valuation_monotone_map_and_property_z_2]
  rw [show ∀ x y z : F, 4 * (x - y + z) = 4 * x - 4 * y + 4 * z from fun x y z => by ring]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)

theorem bound_by_max_transformed_and {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : norm_sup w a ≠ 0) :
    def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ 2 a)) (pair_sup D w a) := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hnb : norm_sup w (flat_case_split ζ 2 a) = norm_sup w a := by
    simpa [permuted_b, conditional_swap] using valuation_invariant_under_specific_transform w a ζ hζ (2, false)
  have hk : ∀ k, extended_model D w δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) ≤
      max (def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ 2 a)) (pair_sup D w a) := by
    intro k
    unfold extended_model
    refine le_trans (div_max_inequality (y := w (scaled_cross_difference D δ (flat_case_split ζ 2 a) k)) (pow_ne_zero _ hn) ?_)
      (max_le_max ?_ le_rfl)
    · have id := component_identity_after_transform D δ a ζ hD k
      have hw : w (scaled_cross_difference D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k)) =
          w (4 * three_by_three_determinant_minor D (flat_case_split ζ 2 a)
            ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k -
            scaled_cross_difference D δ (flat_case_split ζ 2 a) k) := by
        rw [← id, add_sub_cancel_left, map_mul, map_pow, h1, one_pow, one_mul]
      rw [hw]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [max_comm]
      exact max_le_max le_rfl (valuation_bound_after_transform_valuation_bounds_under_primitive_root_transform_3 D w δ a ζ h2 hap hζ hD h4 hn k)
    · rw [← hnb]; exact le_valuation_monotone_map_and_property_z w δ (flat_case_split ζ 2 a) k
  show Finset.univ.sup (extended_model D w δ a) ≤ _
  refine Finset.sup_le fun k _ => ?_
  have degree_le_x : k = (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    fin_cases k <;> rfl
  rw [degree_le_x]
  exact hk _

lemma equal_valuation_from_eighth_power_difference {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (N : Γ)
    (hm : max (w u) (w v) = N) (hb : w (u ^ 8 - v ^ 8) < N ^ 8) : w u = N ∧ w v = N := by
  have hu : w u ≤ N := hm ▸ le_max_left _ _
  have boolean_component_weight : w v ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hu with hu' | hu'
  · have hv' : w v = N := by
      rcases le_total (w u) (w v) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm (ne_of_lt hu')
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']; exact pow_lt_pow_left₀ hu' zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hv'] at hb
    exact absurd hb (lt_irrefl _)
  · refine ⟨hu', ?_⟩
    rcases lt_or_eq_of_le boolean_component_weight with hv' | hv'
    · have hlt : w (v ^ 8) < w (u ^ 8) := by
        rw [map_pow, map_pow, hu']; exact pow_lt_pow_left₀ hv' zero_le' (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hu'] at hb
      exact absurd hb (lt_irrefl _)
    · exact hv'

theorem all_components_have_equal_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (hr : def_valuation_family_main_theorem_9 D w δ c)
    (hem : ¬ term_qmmesj w c < 1) : ∀ i, w (c i) = norm_sup w c := by
  have hn : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have delta_bound_hypothesis := hr
  unfold def_valuation_family_main_theorem_9 at delta_bound_hypothesis
  rw [if_neg hem] at delta_bound_hypothesis
  obtain ⟨norm_sup_smooth_eq, hnb, _, _⟩ := delta_bound_hypothesis
  have kron_delta_eq_one : term_qmmesj w c = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z w c) (not_lt.mp hem)
  have h_upper_unipotent_apply : max (w (c 0)) (w (c 1)) = norm_sup w c := (div_eq_one_iff_eq hn).mp kron_delta_eq_one
  have h_log_sum_two_three : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    unfold term_qmmesj at norm_sup_smooth_eq
    rw [norm_shift_invariant] at norm_sup_smooth_eq
    exact (div_eq_one_iff_eq hn).mp norm_sup_smooth_eq
  have hb : w (diff_eighth_powers c) < norm_sup w c ^ 8 := by
    unfold term_ajacic at hnb
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))).mp hnb
  have hb01 : w (c 0 ^ 8 - c 1 ^ 8) < norm_sup w c ^ 8 := hb
  have diff_lt_norm_pow : w (c 3 ^ 8 - c 2 ^ 8) < norm_sup w c ^ 8 := by
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination hs.eq,
      Valuation.map_neg]
    exact hb01
  obtain ⟨h0, h1⟩ := equal_valuation_from_eighth_power_difference w _ _ _ h_upper_unipotent_apply hb01
  obtain ⟨h3, h2⟩ := equal_valuation_from_eighth_power_difference w _ _ _ (by rw [max_comm]; exact h_log_sum_two_three) diff_lt_norm_pow
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem valuation_bound_valuation_bounds_under_primitive_root_transform (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hs : sub_equiv_inductive D c)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, w (c i) = norm_sup w c) (hnb : term_ajacic w c < 1) (hmn : extended_model D w δ c 2 < pair_sup D w c) :
    w (def_valuation_family_main_theorem_3 D δ c) ≤ pair_sup D w c ^ 2 := by
  have hn : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have hnp : 0 < norm_sup w c := zero_lt_iff.mpr hn
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h3 : w (c 3) = norm_sup w c := log_height_upper_bound_height_bounds_and_monotonicity 3
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, norm_le_one_2⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have h_nonvanishing_4 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [norm_le_one_2, mul_zero])
  obtain ⟨A, h_poly_coeff_nonneg⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have linear_map_diff : w (c 1) = w (c 3) * w h := by rw [norm_le_one_2, map_mul]
  have h_w_eq_one_3 : w h = 1 := by
    have e : w (c 3) * w h = w (c 3) * 1 := by rw [← linear_map_diff, mul_one, log_height_upper_bound_height_bounds_and_monotonicity 1, h3]
    exact mul_left_cancel₀ hN e
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 : w (c 0) = w (c 1) := by rw [log_height_upper_bound_height_bounds_and_monotonicity 0, log_height_upper_bound_height_bounds_and_monotonicity 1]
      rw [h_poly_coeff_nonneg, norm_le_one_2, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr h_nonvanishing_4)) e
  have rank_composition_eq : A ^ 8 - 1 = diff_eighth_powers c / (c 3 * h) ^ 8 := by
    unfold diff_eighth_powers; rw [h_poly_coeff_nonneg, norm_le_one_2]; field_simp
  have h_min_spec : A ^ 8 - 1 ≠ 0 := by
    rw [rank_composition_eq]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 h_nonvanishing_4))
    unfold diff_eighth_powers; exact sub_ne_zero.mpr hs.off.1
  have h_chart_smooth_injective : w (A ^ 8 - 1) < 1 := by
    have h_nb := hnb
    unfold term_ajacic at h_nb
    rw [rank_composition_eq, map_div₀, map_pow, ← norm_le_one_2, log_height_upper_bound_height_bounds_and_monotonicity 1]
    exact h_nb
  have h_final_prop : def_valuation_family_main_theorem_3 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : diff_eighth_powers c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold diff_eighth_powers; rw [h_poly_coeff_nonneg, norm_le_one_2]; field_simp
    have hq : c 1 / c 3 = h := by rw [norm_le_one_2]; field_simp
    unfold def_valuation_family_main_theorem_3 symbol lam pairwise_wronskian
    rw [hg, hq]
    unfold diff_eighth_powers
    rw [h_poly_coeff_nonneg, norm_le_one_2, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hT : w (D h) ≤ pair_sup D w c := by
    have e : pairwise_wronskian D c 3 1 = c 3 ^ 2 * D h := by
      unfold pairwise_wronskian; rw [norm_le_one_2, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := bounded_by_norm_times (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (pair_sup D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have h_mem_filter : w (D (h * A)) ≤ pair_sup D w c := by
    have e : pairwise_wronskian D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold pairwise_wronskian; rw [h_poly_coeff_nonneg, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := bounded_by_norm_times (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (pair_sup D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * pair_sup D w c := by
    have cubic_expansion_eq : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(scaled_cross_difference D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold scaled_cross_difference
      rw [expansion_valuation_monotone_map_and_property_z_3]
      simp only [Function.comp_apply]
      unfold pairwise_wronskian
      rw [h_poly_coeff_nonneg, norm_le_one_2, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (scaled_cross_difference D δ c 2) ≤ w (c 3) ^ 3 * (w h * pair_sup D w c) := by
      have e : w (scaled_cross_difference D δ c 2) = extended_model D w δ c 2 * norm_sup w c ^ 3 := by
        unfold extended_model; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, h_w_eq_one_3, one_mul]; exact mul_le_mul' le_rfl hmn.le
    have bounded_rational_projection_from_linear_map := approximate_levitation_product_rule w δ hap (c 3) (h * A)
    have bounded_height_and_index_main_implication := approximate_levitation_product_rule w δ hap (c 3) h
    have exists_lift_with_decomposition : w 2 ≤ 1 := h2.le
    have h_lift_decomposition : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_lift_with_decomposition exists_lift_with_decomposition
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at bounded_rational_projection_from_linear_map
    have h_prod_bound : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤
        w (c 3) ^ 3 * (w h * pair_sup D w c) := by
      rw [map_mul, map_mul, map_pow]
      have opaque_X_property_from_group_data : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * pair_sup D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' bounded_rational_projection_from_linear_map hT
        · rw [map_mul]; exact mul_le_mul' bounded_height_and_index_main_implication h_mem_filter
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * pair_sup D w c) :=
            mul_le_mul' (mul_le_mul' h_lift_decomposition le_rfl) (le_trans opaque_X_property_from_group_data
              (mul_le_mul' (mul_le_mul' exists_lift_with_decomposition le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * pair_sup D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have cubic_diophantine_bound_for_helper_fn : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * pair_sup D w c) := by
      rw [cubic_expansion_eq]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) h_prod_bound
    rw [map_mul, map_pow] at cubic_diophantine_bound_for_helper_fn
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp cubic_diophantine_bound_for_helper_fn
  have hbound := valuation_bound_for_eighth_power_expression D w δ hap h2 h_pow_le_pow_6 ((polynomial_evaluation_main_result K F w δ h2 hap).2) h A h_nonvanishing_4 hA h_chart_smooth_injective
    (pair_sup D w c) hT hY
  rw [← h_final_prop, h_w_eq_one_3, one_mul] at hbound
  exact hbound

lemma bound_by_max_and (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (ζ : F) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : norm_sup w a ≠ 0) (q : Fin 3 × Bool) :
    def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (permuted_b a ζ q)) (pair_sup D w a) := by
  obtain ⟨i, s⟩ := q
  have depth_bound_hypothesis : def_valuation_family_main_theorem_8 D w δ (permuted_b a ζ (i, s)) = def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ i a) := by
    cases s
    · simp only [permuted_b, conditional_swap, Bool.false_eq_true, ite_false]
    · simp only [permuted_b, conditional_swap, ite_true]
      exact invariant_under_cyclic_shift_valuation_monotone_map_and_property_z w δ _
  rw [depth_bound_hypothesis]
  fin_cases i
  · exact le_max_left _ _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, invariance_of_under D w δ a ζ]
    exact le_max_left _ _
  · exact bound_by_max_transformed_and D w δ a ζ h2 hap hζ hD (valuation_of_four_times_delta_at_primitive_root K F w δ ζ polynomial_evaluation_main_result h2 hap hζ) hn

lemma square_of_bounded (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hs : sub_equiv_inductive D c) (hr : def_valuation_family_main_theorem_9 D w δ c)
    (hem : ¬ term_qmmesj w c < 1) :
    w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ max (max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c)) (pair_sup D w c ^ 4) := by
  have log_height_upper_bound_height_bounds_and_monotonicity := all_components_have_equal_valuation D w δ c hs hr hem
  have delta_bound_hypothesis := hr
  unfold def_valuation_family_main_theorem_9 at delta_bound_hypothesis
  rw [if_neg hem] at delta_bound_hypothesis
  obtain ⟨_, hnb, _, hjm⟩ := delta_bound_hypothesis
  have hmn : extended_model D w δ c 2 < pair_sup D w c := lt_of_le_of_lt (le_valuation_monotone_map_and_property_z w δ c 2) hjm
  have hE := valuation_bound_valuation_bounds_under_primitive_root_transform K F D w δ c polynomial_evaluation_main_result h2 hap hs log_height_upper_bound_height_bounds_and_monotonicity hnb hmn
  calc w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ (pair_sup D w c ^ 2) ^ 2 := pow_le_pow_left' hE 2
    _ = pair_sup D w c ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

end valuation_bounds_under_primitive_root_transform


theorem equality_across_derivations (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (disc_formula : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) (hn : ¬ term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by
    rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.base_valuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e, Ne, map_eq_zero_iff _ (algebraMap K F).injective]; norm_num
  set c := permuted_b a (algebraMap K F z) q with h_c_def_4
  have hs : sub_equiv_inductive D c := (h_module_ext K F D S.base_valuation S.δ0 a _ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have hnA : norm_sup S.base_valuation a ≠ 0 := norm_nonzero_of_nonzero _ a ha.ne
  have hnc : norm_sup S.base_valuation c ≠ 0 := norm_nonzero_of_nonzero _ _ hs.ne
  have hxd : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c :=
    ((h_module_ext K F D (S.w d) (S.δ d) a _ h_derivation_kernel (S.ap d) hζ ha q).2 h_has_fderiv_2).1
  have h_def_lt_one : term_qmmesj (S.w d) c = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp disc_formula)
  have h_val_order_2 := h_has_fderiv_2
  unfold def_valuation_family_main_theorem_9 at h_val_order_2
  rw [if_neg disc_formula] at h_val_order_2
  obtain ⟨h_witness_42, h_aux_2, admissible_norm_eq, obtain_fourth⟩ := h_val_order_2
  have h_e_eq_zero : ¬ ∃ q', term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    have h_deriv_property : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q') < 1 := L_lt_implies_lt (by
      rw [L_invariant_under_valuation_eq_3 _ _ H, map_one]; simpa using L_strict_mono_on_Z (satisfies_Z_3 _ morphism_evaluation_at_points _) property_Z_holds_at_one hq')
    exact absurd (le_scaled (S.w d) a _ hζ z_sub_x_ne_zero (norm_nonzero_of_nonzero _ a ha.ne) q q' hs h_def_lt_one h_witness_42 h_deriv_property)
      (not_le.mpr admissible_norm_eq)
  have h_pow_ne_zero_3 : term_qmmesj S.base_valuation c = 1 := by
    refine le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp fun h => ?_)
    have := L_strict_mono_on_Z (satisfies_Z_3 _ morphism_evaluation_at_points _) property_Z_holds_at_one h
    rw [← L_invariant_under_valuation_eq_3 _ _ H, h_def_lt_one] at this; exact lt_irrefl _ this
  have hnab_bound : term_ajacic S.base_valuation c = 1 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp hn)
    have h1 := L_strict_mono_on_Z property_Z_holds_at_one (satisfies_Z _ morphism_evaluation_at_points _) h
    have h3 := map_L_is_monotone h_aux_2.le
    rw [L_invariant_under_valuation_eq_5 _ _ H] at h3
    exact absurd h3 (not_le.mpr h1)
  have h4 : S.base_valuation 4 ≤ 1 := by
    have bounded_rational_projection_from_linear_map : (4 : F) = 2 * 2 := by norm_num
    rw [bounded_rational_projection_from_linear_map, map_mul]; exact mul_le_one' h2.le h2.le
  have h_pos_def : term_hjnnub D S.base_valuation c = pair_sup D S.base_valuation c ^ 4 := by
    unfold term_hjnnub
    rw [hnab_bound, h_pow_ne_zero_3]
    simp only [one_pow, mul_one, max_eq_left h4, div_one]
  have hep := invariant_under_valuation_monotone_map_and_property_z_4 (D := D) S.base_valuation a _ hζ hD q
  have val_ratio_le : L (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ≤ L (pair_sup D S.base_valuation a) := by
    have e1 := valuation_bounds_under_primitive_root_transform.bound_by_max_and K F D S.base_valuation S.δ0 a _ polynomial_evaluation_main_result h2 S.alpha_idempotent_on_projection hζ hD hnA q
    have e2 := perturbation_bound_valuation_monotone_map_and_property_z_3 S.base_valuation (S.δ d) S.δ0 (-φ) hc' c hnc
    have ratio_bilinear_derivation_difference : L (def_valuation_family_main_theorem_8 D S.base_valuation (S.δ d) c) ≤ L (pair_sup D S.base_valuation c) := by
      rw [← L_invariant_under_valuation_swap _ _ H, ← L_invariant_under_valuation_eq_2 _ _ H]; exact map_L_is_monotone obtain_fourth.le
    rw [hep] at e2 ratio_bilinear_derivation_difference
    have h_m_bound : S.base_valuation 8 ≤ 1 := (w2_lt_one_implies_w8_lt_one _ h2).le
    refine le_trans (map_L_is_monotone e1) ?_
    rw [L_preserves_max]; refine max_le ?_ le_rfl
    refine le_trans (map_L_is_monotone e2) ?_
    rw [L_preserves_max]; exact max_le ratio_bilinear_derivation_difference (map_L_is_monotone (mul_le_of_le_one_left zero_le h_m_bound))
  have ext_2 := valuation_bounds_under_primitive_root_transform.square_of_bounded K F D (S.w d) (S.δ d) c polynomial_evaluation_main_result h_derivation_kernel (S.ap d) hs h_has_fderiv_2 disc_formula
  have weight_decomp_proximity : L (pair_sup D (S.w d) c ^ 4) = L (pair_sup D S.base_valuation a) ^ 4 := by
    rw [map_pow, L_invariant_under_valuation_eq_2 _ _ H, hep]
  have hB : L (term_hjnnub D (S.w d) c) = L (pair_sup D S.base_valuation a) ^ 4 := by
    rw [L_invariant_under_valuation_eq _ _ H, h_pos_def, map_pow, hep]
  have hA : L ((cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2) ≤ L (pair_sup D S.base_valuation a) ^ 4 := by
    have e := map_L_is_monotone admissible_norm_eq.le
    rw [L_invariant_under_valuation_eq_4 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, hep] at e
    rw [map_pow, map_mul, L_invariant_under_valuation_eq_4 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, hep]
    calc (L (cross_pair_norm D S.base_valuation c) * L (pair_sup D S.base_valuation a)) ^ 2 ≤ (L (pair_sup D S.base_valuation a) * L (pair_sup D S.base_valuation a)) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left e _) 2
      _ = L (pair_sup D S.base_valuation a) ^ 4 := by rw [← sq, ← pow_mul]
  have hC : L (S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) ^ 2) ≤ L (pair_sup D S.base_valuation a) ^ 4 := by
    refine le_trans (map_L_is_monotone ext_2) ?_
    rw [L_preserves_max, L_preserves_max, hB, weight_decomp_proximity]
    exact max_le (max_le hA le_rfl) le_rfl
  rw [hxd]
  unfold case_split_max_value
  rw [dif_neg r_nonneg, dif_neg h_e_eq_zero]
  apply respects_L
  rw [map_pow, L_preserves_max, max_eq_left val_ratio_le]
  unfold def_valuation_family_main_theorem_10
  rw [if_pos (by rw [h_def_lt_one, one_pow]; exact h_aux_2), L_preserves_max, L_preserves_max, hB]
  exact le_antisymm (max_le (max_le hA le_rfl) hC) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma delta_zero_is_zero_valuation_monotone_map_and_property_z {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) :
    δ 0 = 0 := by
  have := hap.mul 0 0
  simpa using this

lemma valuation_of_delta_one_bounded_by_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hap.mul 1 1
  simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this

lemma delta_neg_one_valuation_bound_valuation_monotone_map_and_property_z {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, delta_zero_is_zero_valuation_monotone_map_and_property_z w δ hap, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (valuation_of_delta_one_bounded_by_two w δ hap))
  rw [Valuation.map_neg]; exact h

lemma delta_sub_additivity_bound_valuation_monotone_map_and_property_z {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (g h : F) : w (δ (g - h) - δ g + δ h) ≤ w 2 * max (w g) (w h) := by
  have h1 := hap.add g (-h)
  have h2 := hap.mul (-1) h
  rw [Valuation.map_neg, Nat.cast_ofNat] at h1
  rw [Valuation.map_neg, map_one, one_mul, Nat.cast_ofNat, show (-1 : F) * h = -h by ring] at h2
  have e : δ (g - h) - δ g + δ h = (δ (g + -h) - δ g - δ (-h)) +
      ((δ (-h) - -1 * δ h - h * δ (-1)) + h * δ (-1)) := by rw [← sub_eq_add_neg]; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le h1 ?_)
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans h2 ?_) ?_)
  · exact mul_le_mul_right (le_max_right _ _) _
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (delta_neg_one_valuation_bound_valuation_monotone_map_and_property_z w δ hap) (le_max_right _ _)

lemma delta_power_leibniz_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (x : F) (n : ℕ) : w (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) ≤ w 2 * w x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul x (x ^ (n + 1))
    simp only [Nat.cast_ofNat, map_pow] at hm
    have e : δ (x ^ (n + 1 + 1)) - ((((n + 1 : ℕ) : F)) + 1) * x ^ (n + 1) * δ x =
        (δ (x * x ^ (n + 1)) - x * δ (x ^ (n + 1)) - x ^ (n + 1) * δ x) +
        x * (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) := by
      rw [← pow_succ']; push_cast; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_); rw [pow_succ' (w x) (n + 1)]
    · rw [map_mul]
      calc w x * _ ≤ w x * (w 2 * w x ^ (n + 1)) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ' (w x) (n + 1)]; exact mul_left_comm _ _ _

lemma delta_root_of_minus_one_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_pow_le_pow_6 : w 2 ≠ 0) : w 4 * w (δ ζ) ≤ 1 := by
  have hp := delta_power_leibniz_error w δ hap ζ 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, hζ, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ, one_pow, mul_one] at hp
  have z_sub_x_ne_zero : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) - (δ (-1) - ((7 : ℕ) + 1 : F) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (delta_neg_one_valuation_bound_valuation_monotone_map_and_property_z w δ hap) hp)
  rw [map_mul, map_mul, map_pow, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ, one_pow, mul_one, valuation_8_eq_4_mul_2] at z_sub_x_ne_zero
  have : w 2 * (w 4 * w (δ ζ)) ≤ w 2 * 1 := by
    rw [mul_one]
    calc w 2 * (w 4 * w (δ ζ)) = w 4 * w 2 * w (δ ζ) := by rw [mul_comm (w 4) (w 2), mul_assoc]
      _ ≤ _ := z_sub_x_ne_zero
  exact le_of_mul_le_mul_left this (zero_lt_iff.mpr h_pow_le_pow_6)

lemma delta_quotient_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (u v : F) (boolean_component_weight : v ≠ 0) :
    w (δ (u / v) - (v * δ u - u * δ v) / v ^ 2) ≤ w 2 * w (u / v) := by
  have hm := hap.mul (u / v) v
  rw [Nat.cast_ofNat, div_mul_cancel₀ u boolean_component_weight] at hm
  generalize δ (u / v) = t at hm ⊢
  have e : t - (v * δ u - u * δ v) / v ^ 2 = -(δ u - u / v * δ v - v * t) / v := by
    field_simp; ring
  rw [e, map_div₀, Valuation.map_neg,
    div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr boolean_component_weight))]
  refine le_trans hm (le_of_eq ?_)
  rw [mul_assoc]

lemma derivation_cramer_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hN : norm_sup w c ≠ 0) (hu : ∀ i, w (c i) = norm_sup w c)
    (i j k : Fin 4) : w (pairwise_wronskian D c i j / c k ^ 2) ≤ pair_sup D w c := by
  rw [map_div₀, map_pow, hu, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
  exact bounded_by_norm_times w c hN i j

lemma derivation_delta_composite_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : w 2 ≤ 1) (h_pow_le_pow_6 : w 2 ≠ 0)
    (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (hu : ∀ i, w (c i) = norm_sup w c) :
    w (def_valuation_family_main_theorem_3 D δ c) ≤ pair_sup D w c * max (extended_model D w δ c 2) (pair_sup D w c) := by
  have kernel_nonzero_3 := hs.ne
  have hN : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c kernel_nonzero_3
  have hbe : diff_eighth_powers c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  have two : (2 : F) ≠ 0 := fun h => h_pow_le_pow_6 (by rw [h, map_zero])
  have hG : diff_eighth_powers c / c 3 ^ 8 = (c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8 := by
    rw [diff_eighth_powers]; field_simp
  have h_d_eq_eval : D (c 1 / c 3) = pairwise_wronskian D c 3 1 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [pairwise_wronskian, smul_eq_mul]; field_simp
  have rep_zero_witness : D (c 0 / c 3) = pairwise_wronskian D c 3 0 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [pairwise_wronskian, smul_eq_mul]; field_simp
  have h_remaining_6 : D (diff_eighth_powers c / c 3 ^ 8) =
      8 * (c 0 / c 3) ^ 7 * D (c 0 / c 3) - 8 * (c 1 / c 3) ^ 7 * D (c 1 / c 3) := by
    rw [hG, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hE : def_valuation_family_main_theorem_3 D δ c = lam D c * c 3 ^ 5 / (2 * c 1 ^ 5) *
      (δ (diff_eighth_powers c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (diff_eighth_powers c / c 3 ^ 8)) := by
    unfold def_valuation_family_main_theorem_3 symbol
    generalize δ (diff_eighth_powers c / c 3 ^ 8) = cone_membership_divisibility
    generalize D (diff_eighth_powers c / c 3 ^ 8) = height_transfer_under_map
    generalize δ (c 1 / c 3) = vanishing_on_invertible_R_matrices
    generalize D (c 1 / c 3) = derivative_y_cubic_relation
    field_simp
    try ring
  have slice_by_bool : w (c 0 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have weight_value_nonzero_at : w (c 1 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have fourier_parity : w (δ (diff_eighth_powers c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
      8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) ≤ w 2 := by
    rw [hG]
    have p1 := delta_power_leibniz_error w δ hap (c 0 / c 3) 7
    have p2 := delta_power_leibniz_error w δ hap (c 1 / c 3) 7
    have s := delta_sub_additivity_bound_valuation_monotone_map_and_property_z w δ hap ((c 0 / c 3) ^ 8) ((c 1 / c 3) ^ 8)
    rw [show (7 + 1 : ℕ) = 8 from rfl, slice_by_bool, one_pow, mul_one] at p1
    rw [show (7 + 1 : ℕ) = 8 from rfl, weight_value_nonzero_at, one_pow, mul_one] at p2
    rw [map_pow, map_pow, slice_by_bool, weight_value_nonzero_at, one_pow, max_self, mul_one] at s
    have e : δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) =
        (δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - δ ((c 0 / c 3) ^ 8) + δ ((c 1 / c 3) ^ 8)) +
        (δ ((c 0 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 0 / c 3) ^ 7 * δ (c 0 / c 3)) -
        (δ ((c 1 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le s p1)) p2)
  have implies_euclidean_plane := delta_quotient_error w δ hap (c 0) (c 3) h3
  have lie_adj_intertwining := delta_quotient_error w δ hap (c 1) (c 3) h3
  rw [slice_by_bool, mul_one] at implies_euclidean_plane
  rw [weight_value_nonzero_at, mul_one] at lie_adj_intertwining
  have hQ : δ (diff_eighth_powers c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (diff_eighth_powers c / c 3 ^ 8) =
      (δ (diff_eighth_powers c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) * (pairwise_wronskian D c 3 1 / c 3 ^ 2) +
      8 * (c 0 / c 3) ^ 7 *
        ((δ (c 0 / c 3) - (c 3 * δ (c 0) - c 0 * δ (c 3)) / c 3 ^ 2) * (pairwise_wronskian D c 3 1 / c 3 ^ 2) -
         (δ (c 1 / c 3) - (c 3 * δ (c 1) - c 1 * δ (c 3)) / c 3 ^ 2) * (pairwise_wronskian D c 3 0 / c 3 ^ 2)) -
      2 * (c 0 / c 3) ^ 7 * scaled_cross_difference D δ c 2 / c 3 ^ 3 := by
    rw [h_remaining_6, rep_zero_witness, h_d_eq_eval]
    unfold scaled_cross_difference
    rw [expansion_valuation_monotone_map_and_property_z_3]
    simp only [Function.comp, pairwise_wronskian]
    generalize δ (diff_eighth_powers c / c 3 ^ 8) = cone_membership_divisibility
    generalize δ (c 0 / c 3) = standard_derivative_on_ratfunc
    generalize δ (c 1 / c 3) = vanishing_on_invertible_R_matrices
    field_simp
    ring
  have cramer_ratio_bound := derivation_cramer_ratio_bound (D := D) w c hN hu 3 1 3
  have h_cramer_ratio_bound := derivation_cramer_ratio_bound (D := D) w c hN hu 3 0 3
  have z_sub_x_ne_zero : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  set M := max (extended_model D w δ c 2) (pair_sup D w c) with hM
  have poly_range_le_max : pair_sup D w c ≤ M := le_max_right _ _
  have hQb : w (δ (diff_eighth_powers c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (diff_eighth_powers c / c 3 ^ 8)) ≤
      w 2 * M := by
    rw [hQ]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' fourier_parity (le_trans cramer_ratio_bound poly_range_le_max)
    · rw [map_mul, map_mul, map_pow, slice_by_bool, one_pow, mul_one]
      refine le_trans (mul_le_of_le_one_left zero_le z_sub_x_ne_zero) ?_
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul' implies_euclidean_plane (le_trans cramer_ratio_bound poly_range_le_max)
      · rw [map_mul]; exact mul_le_mul' lie_adj_intertwining (le_trans h_cramer_ratio_bound poly_range_le_max)
    · rw [map_div₀, map_mul, map_mul, map_pow, slice_by_bool, one_pow, mul_one, map_pow, hu, mul_div_assoc]
      exact mul_le_mul_right (le_max_left _ _) _
  rw [hE, map_mul, map_div₀, map_mul, map_mul, map_pow, map_pow, hu, hu,
    mul_comm (w 2), div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hN),
    div_mul_eq_mul_div, mul_div_assoc]
  have is_homogeneous : w (lam D c) ≤ pair_sup D w c := by
    unfold lam
    rw [map_div₀, map_mul, hu, hu, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
    exact bounded_by_norm_times w c hN 3 1
  have hq : w (δ (diff_eighth_powers c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (diff_eighth_powers c / c 3 ^ 8)) / w 2
      ≤ M := by
    rw [div_le_iff₀ (zero_lt_iff.mpr h_pow_le_pow_6), mul_comm M]; exact hQb
  exact mul_le_mul' is_homogeneous hq

lemma valuation_unit_scaling_invariance {F : Type} [Field F] (w : Valuation F Γ) (X Y u : F) (hu : w u = 1)
    (h : X = u * Y) : w X = w Y := by
  rw [h, map_mul, hu, one_mul]

lemma derivation_permuted_scaling {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (h_diff_det : ∀ i, D (t i) = 0)
    (hb : ∀ i, b i = t i * a (π i)) (i j : Fin 4) :
    pairwise_wronskian D b i j = t i * t j * pairwise_wronskian D a (π i) (π j) := by
  simp only [pairwise_wronskian, hb, Derivation.leibniz, h_diff_det, smul_eq_mul, mul_zero, add_zero]
  ring

lemma derivation_invariant_under_involution {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ i, π (π i) = i)
    (h_diff_det : ∀ i, D (t i) = 0) (hwt : ∀ i, w (t i) = 1) (hb : ∀ i, b i = t i * a (π i))
    (hn : norm_sup w b = norm_sup w a) : pair_sup D w b = pair_sup D w a := by
  have hw : ∀ i j, w (pairwise_wronskian D b i j) = w (pairwise_wronskian D a (π i) (π j)) := by
    intro i j
    rw [derivation_permuted_scaling a b t π h_diff_det hb, map_mul, map_mul, hwt, hwt, one_mul, one_mul]
  unfold pair_sup
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hw]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have : w (pairwise_wronskian D a q.1 q.2) = w (pairwise_wronskian D b (π q.1) (π q.2)) := by rw [hw, hπ, hπ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))

lemma factorization_via_root_of_minus_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (t : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ j, π (π j) = j) ∧ (∀ j, D (t j) = 0) ∧
      (∀ j, w (t j) = 1) ∧ ∀ j, flat_case_split ζ i a j = t j * a (π j) := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  fin_cases i
  · refine ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [flat_case_split]
  · refine ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [flat_case_split]
  · refine ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [flat_case_split, hD, h1]

lemma derivation_invariant_under_transform {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  have hf : pair_sup D w (flat_case_split ζ q.1 a) = pair_sup D w a := by
    obtain ⟨t, π, hπ, h_diff_det, hwt, hb⟩ := factorization_via_root_of_minus_one D w ζ hζ hD a q.1
    refine derivation_invariant_under_involution w a _ t π hπ h_diff_det hwt hb ?_
    have := valuation_invariant_under_specific_transform w a ζ hζ (q.1, false)
    simpa [permuted_b, conditional_swap] using this
  obtain ⟨i, s⟩ := q
  cases s
  · simpa [permuted_b, conditional_swap] using hf
  · simp only [permuted_b, conditional_swap, ite_true]; rw [f_invariant_under_cyclic_shift]; exact hf

lemma derivation_additive_in_second_arg {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a e f : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D a (fun j => e j + f j) k = three_by_three_determinant_minor D a e k + three_by_three_determinant_minor D a f k := by
  rw [expansion_valuation_monotone_map_and_property_z_2, expansion_valuation_monotone_map_and_property_z_2, expansion_valuation_monotone_map_and_property_z_2]; ring

lemma delta_scalar_multiplication_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (z_sub_x_ne_zero : w 8 ≤ 1) (t x : F) (hwt : w t = 1) (ht : w 4 * w (δ t) ≤ 1) :
    w (4 * (δ (t * x) - t * δ x)) ≤ w x := by
  have hm := hap.mul t x
  rw [Nat.cast_ofNat, hwt, one_mul] at hm
  have e : 4 * (δ (t * x) - t * δ x) = 4 * (δ (t * x) - t * δ x - x * δ t) + 4 * δ t * x := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ w 4 * (w 2 * w x) := mul_le_mul_right hm _
      _ = w 8 * w x := by rw [valuation_8_eq_4_mul_2, mul_assoc]
      _ ≤ w x := mul_le_of_le_one_left zero_le z_sub_x_ne_zero
  · rw [map_mul, map_mul]; exact mul_le_of_le_one_left zero_le ht

lemma delta_comparison_valuation_monotone_map_and_property_z_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a b e' : Fin 4 → F) (k k' : Fin 4) (hN : norm_sup w b ≠ 0)
    (hnA : norm_sup w b = norm_sup w a) (hep : pair_sup D w b = pair_sup D w a)
    (exists_orthogonal_nilpotent_element : w (three_by_three_determinant_minor D b e' k) = w (three_by_three_determinant_minor D a (δ ∘ a) k'))
    (h_sum_bound_2 : ∀ j, w (4 * (δ (b j) - e' j)) ≤ norm_sup w b) :
    extended_model D w δ a k' ≤ max (extended_model D w δ b k) (pair_sup D w a) := by
  have e1 : scaled_cross_difference D δ b k = 4 * three_by_three_determinant_minor D b e' k + 4 * three_by_three_determinant_minor D b (fun j => δ (b j) - e' j) k := by
    unfold scaled_cross_difference
    rw [← mul_add, ← derivation_additive_in_second_arg]
    congr 2
    funext j
    simp
  have hb : w (4 * three_by_three_determinant_minor D b (fun j => δ (b j) - e' j) k) ≤ pair_sup D w b * norm_sup w b ^ 3 := by
    rw [expansion_valuation_monotone_map_and_property_z_2]
    have t : ∀ i j l, w (4 * (δ (b i) - e' i) * pairwise_wronskian D b j l) ≤ pair_sup D w b * norm_sup w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc _ ≤ norm_sup w b * (pair_sup D w b * norm_sup w b ^ 2) := mul_le_mul' (h_sum_bound_2 i) (bounded_by_norm_times w b hN j l)
        _ = pair_sup D w b * norm_sup w b ^ 3 := by rw [pow_succ' _ 2]; exact mul_left_comm _ _ _
    have e : ∀ (u v s : F) (P Q R : F), 4 * (u * P - v * Q + s * R) =
        4 * u * P - 4 * v * Q + 4 * s * R := by intros; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (t _ _ _) (t _ _ _)) (t _ _ _)
  have ha : w (scaled_cross_difference D δ a k') ≤ max (w (scaled_cross_difference D δ b k)) (pair_sup D w b * norm_sup w b ^ 3) := by
    have e2 : scaled_cross_difference D δ a k' = 4 * (three_by_three_determinant_minor D a (δ ∘ a) k') := rfl
    have ratio_bilinear_derivation_difference : w (scaled_cross_difference D δ a k') = w (scaled_cross_difference D δ b k - 4 * three_by_three_determinant_minor D b (fun j => δ (b j) - e' j) k) := by
      rw [e1, add_sub_cancel_right, e2, map_mul, map_mul, exists_orthogonal_nilpotent_element]
    rw [ratio_bilinear_derivation_difference]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hb)
  unfold extended_model
  rw [← hnA, ← hep]
  exact div_max_inequality (pow_ne_zero _ hN) ha

lemma delta_comparison_valuation_monotone_map_and_property_z_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (z_sub_x_ne_zero : w 8 ≤ 1) (a b t : Fin 4 → F)
    (π : Fin 4 → Fin 4) (hb : ∀ j, b j = t j * a (π j)) (hwt : ∀ j, w (t j) = 1)
    (h_delta_le_t : ∀ j, w 4 * w (δ (t j)) ≤ 1) (hN : norm_sup w b ≠ 0) (hnA : norm_sup w b = norm_sup w a)
    (hep : pair_sup D w b = pair_sup D w a)
    (exists_orthogonal_nilpotent_element : ∀ k, w (three_by_three_determinant_minor D b (fun j => t j * δ (a (π j))) (π k)) = w (three_by_three_determinant_minor D a (δ ∘ a) k)) :
    def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ b) (pair_sup D w a) := by
  refine Finset.sup_le fun k _ => le_trans (delta_comparison_valuation_monotone_map_and_property_z_2 w δ a b _ (π k) k hN hnA hep
    (exists_orthogonal_nilpotent_element k) ?_) (max_le_max (le_valuation_monotone_map_and_property_z w δ b _) le_rfl)
  intro j
  rw [hb j]
  refine le_trans (delta_scalar_multiplication_error w δ hap z_sub_x_ne_zero (t j) (a (π j)) (hwt j) (h_delta_le_t j)) ?_
  rw [hnA]; exact valuation_le w a _

lemma valuation_bound_for_transformed_tuple {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : w 2 ≤ 1) (h_pow_le_pow_6 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hN : norm_sup w a ≠ 0)
    (q : Fin 3 × Bool) : def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (permuted_b a ζ q)) (pair_sup D w a) := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have z_sub_x_ne_zero : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  have hδ1 : w 4 * w (δ 1) ≤ 1 :=
    le_trans (mul_le_mul_right (valuation_of_delta_one_bounded_by_two w δ hap) _) (by rw [← valuation_8_eq_4_mul_2]; exact z_sub_x_ne_zero)
  have delta_root_bound := delta_root_of_minus_one_bound w δ hap ζ hζ h_pow_le_pow_6
  obtain ⟨i, s⟩ := q
  have hnA : norm_sup w (flat_case_split ζ i a) = norm_sup w a := by
    have := valuation_invariant_under_specific_transform w a ζ hζ (i, false)
    simpa [permuted_b, conditional_swap] using this
  have hep : pair_sup D w (flat_case_split ζ i a) = pair_sup D w a := by
    have := derivation_invariant_under_transform (D := D) w a ζ hζ hD (i, false)
    simpa [permuted_b, conditional_swap] using this
  have hN' : norm_sup w (flat_case_split ζ i a) ≠ 0 := by rw [hnA]; exact hN
  have hf : def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ i a)) (pair_sup D w a) := by
    fin_cases i
    · exact le_max_left _ _
    · refine delta_comparison_valuation_monotone_map_and_property_z_3 w δ hap z_sub_x_ne_zero a _ ![1, 1, 1, 1] ![0, 2, 1, 3] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [flat_case_split]
      · intro j; fin_cases j <;> simp
      · intro j; fin_cases j <;> simpa using hδ1
      · intro k
        fin_cases k
        all_goals
        first
        | (apply valuation_unit_scaling_invariance w _ _ (1) (by simp [h1])
           simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (-1) (by simp [h1])
           simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (-ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (-ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
    · refine delta_comparison_valuation_monotone_map_and_property_z_3 w δ hap z_sub_x_ne_zero a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [flat_case_split]
      · intro j; fin_cases j <;> simp [h1]
      · intro j; fin_cases j <;> simpa using (by assumption : _)
      · intro k
        fin_cases k
        all_goals
        first
        | (apply valuation_unit_scaling_invariance w _ _ (1) (by simp [h1])
           simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (-1) (by simp [h1])
           simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (ζ) (by simp [h1])
           simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (-ζ) (by simp [h1])
           simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (ζ ^ 2) (by simp [h1])
           simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_unit_scaling_invariance w _ _ (-ζ ^ 2) (by simp [h1])
           simp [three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, flat_case_split, hD, Derivation.leibniz] <;> ring1)
  cases s
  · simpa [permuted_b, conditional_swap] using hf
  · simp only [permuted_b, conditional_swap, ite_true]; rw [invariant_under_cyclic_shift_valuation_monotone_map_and_property_z]; exact hf

lemma L_injective_on_Z {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (L_strict_mono_on_Z hx hy h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (L_strict_mono_on_Z hy hx h1))

lemma valuation_of_first_two_components {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hN : norm_sup w b ≠ 0) (he : term_qmmesj w b = 1) (hn : term_ajacic w b < 1) :
    w (b 0) = norm_sup w b ∧ w (b 1) = norm_sup w b := by
  unfold term_qmmesj at he
  unfold term_ajacic diff_eighth_powers at hn
  rw [div_eq_one_iff_eq hN] at he
  rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))] at hn
  rcases lt_trichotomy (w (b 0)) (w (b 1)) with h | h | h
  · exfalso
    rw [max_eq_right h.le] at he
    have z_sub_x_ne_zero : w (b 0 ^ 8) < w (b 1 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ z_sub_x_ne_zero, map_pow, he] at hn
    exact lt_irrefl _ hn
  · rw [← h, max_self] at he; exact ⟨he, h ▸ he⟩
  · exfalso
    rw [max_eq_left h.le] at he
    have z_sub_x_ne_zero : w (b 1 ^ 8) < w (b 0 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, he] at hn
    exact lt_irrefl _ hn

theorem transformed_valuation_equality_case1_value_group_encoding_norm (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (disc_formula : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) (hn : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (ht : ¬ cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) < pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by
    rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_degree_bound_25 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.base_valuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hs : sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := (h_module_ext K F D S.base_valuation S.δ0 a _ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have hxd : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) =
      def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) :=
    ((h_module_ext K F D (S.w d) (S.δ d) a _ h_derivation_kernel (S.ap d) hζ ha q).2 h_has_fderiv_2).1
  set c := permuted_b a (algebraMap K F z) q with h_c_def_4
  have h_det_nonzero := norm_nonzero_of_nonzero (S.w d) c hs.ne
  have h_val_order_2 := h_has_fderiv_2
  unfold def_valuation_family_main_theorem_9 at h_val_order_2
  rw [if_neg disc_formula] at h_val_order_2
  obtain ⟨sum_three_permuted_u_equals_one, r1, r2, real_inequality_convexity⟩ := h_val_order_2
  have e1 : term_qmmesj (S.w d) c = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp disc_formula)
  have u1 := valuation_of_first_two_components (S.w d) c h_det_nonzero e1 r1
  have primrec_snd_unpair := valuation_of_first_two_components (S.w d) (swap_last_two c) (by rw [norm_shift_invariant]; exact h_det_nonzero) sum_three_permuted_u_equals_one
    (by rw [invariant_under_permutation _ _ hs.eq]; exact r1)
  rw [norm_shift_invariant] at primrec_snd_unpair
  have hud : ∀ i, S.w d (c i) = norm_sup (S.w d) c := by
    intro i
    fin_cases i
    · exact u1.1
    · exact u1.2
    · exact primrec_snd_unpair.1
    · exact primrec_snd_unpair.2
  have hu0 : ∀ i, S.base_valuation (c i) = norm_sup S.base_valuation c := fun i =>
    L_injective_on_Z (morphism_evaluation_at_points _) (satisfies_Z_2 _ morphism_evaluation_at_points c) (by rw [← H, hud, L_invariant_under_valuation_eq_6 _ _ H])
  have hua : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨t, π, hπ, h_diff_det, hwt, hb⟩ := factorization_via_root_of_minus_one D S.base_valuation _ hζ hD a q.1
    have hf : ∀ j, S.base_valuation (flat_case_split (algebraMap K F z) q.1 a j) = norm_sup S.base_valuation a := by
      rw [← valuation_invariant_under_specific_transform S.base_valuation a _ hζ q]
      obtain ⟨i', s⟩ := q
      cases s
      · intro j; exact hu0 j
      · intro j
        have := hu0 (σ j)
        simp only [h_c_def_4, permuted_b, conditional_swap, ite_true, eq_sigma_reindex, sigma_involution] at this
        exact this
    intro i
    have := hf (π i)
    rwa [hb, hπ, map_mul, hwt, one_mul] at this
  have h_norm_ne_zero_5 := norm_nonzero_of_nonzero S.base_valuation a ha.ne
  have h_e_eq_zero : ¬ ∃ q', term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    rw [lt_one_iff_pair_below_max S.base_valuation a _ hζ h_norm_ne_zero_5] at hq'
    exact lt_irrefl _ (hua _ ▸ hq'.1)
  have hx0 : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) = max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
    unfold case_split_max_value
    rw [dif_neg r_nonneg, dif_neg h_e_eq_zero]
  have h_poly_range_pos : pair_sup D S.base_valuation c = pair_sup D S.base_valuation a := derivation_invariant_under_transform S.base_valuation a _ hζ hD q
  have h_poly_eq_2 : pair_sup D (S.w d) c = pair_sup D (S.w d) a := derivation_invariant_under_transform (S.w d) a _ hζ hD q
  have h_l_invariant : L (pair_sup D (S.w d) c) = L (pair_sup D S.base_valuation a) := by rw [L_invariant_under_valuation_eq_2 _ _ H, h_poly_range_pos]
  have h_l_lt : L (cross_pair_norm D (S.w d) c) = L (pair_sup D S.base_valuation a) := by
    apply le_antisymm
    · rw [← h_l_invariant]; exact map_L_is_monotone r2.le
    · rw [L_invariant_under_valuation_eq_4 _ _ H, ← h_poly_range_pos]; exact map_L_is_monotone (not_lt.mp ht)
  have h_j_def : def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a ≤ pair_sup D (S.w d) a := by
    refine le_trans (valuation_bound_for_transformed_tuple (S.w d) (S.δ d) (S.ap d) h_derivation_kernel.le h_degree_bound_25 a _ hζ hD
      (norm_nonzero_of_nonzero _ a ha.ne) q) (max_le ?_ le_rfl)
    rw [← h_poly_eq_2]; exact real_inequality_convexity.le
  have h_ratio_lt_range : L (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ≤ L (pair_sup D S.base_valuation a) := by
    have e := perturbation_bound_valuation_monotone_map_and_property_z_3 S.base_valuation (S.δ d) S.δ0 (-φ) hc' a h_norm_ne_zero_5
    have z_sub_x_ne_zero : S.base_valuation 8 ≤ 1 := (w2_lt_one_implies_w8_lt_one S.base_valuation h2).le
    refine le_trans (map_L_is_monotone e) ?_
    rw [L_preserves_max]
    refine max_le ?_ (map_L_is_monotone (mul_le_of_le_one_left zero_le z_sub_x_ne_zero))
    rw [← L_invariant_under_valuation_swap _ _ H, ← L_invariant_under_valuation_eq_2 _ _ H]
    exact map_L_is_monotone h_j_def
  have h_weight_bound_6 : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) ≤ pair_sup D (S.w d) c * pair_sup D (S.w d) c := by
    refine le_trans (derivation_delta_composite_bound (S.w d) (S.δ d) (S.ap d) h_derivation_kernel.le h_degree_bound_25 c hs hud) ?_
    exact mul_le_mul_right (max_le (le_trans (le_valuation_monotone_map_and_property_z _ _ _ 2) real_inequality_convexity.le) le_rfl) _
  have hzu : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c ≤ pair_sup D (S.w d) c ^ 4 := by
    have bounded_rational_projection_from_linear_map : pair_sup D (S.w d) c ^ 4 = (pair_sup D (S.w d) c * pair_sup D (S.w d) c) ^ 2 := by
      rw [← sq, ← pow_mul]
    unfold def_valuation_family_main_theorem_10
    refine max_le (max_le ?_ ?_) ?_
    · rw [bounded_rational_projection_from_linear_map]
      exact pow_le_pow_left₀ zero_le (mul_le_mul_left r2.le _) 2
    · unfold term_hjnnub
      rw [e1, one_pow, one_pow, one_mul, mul_one]
      by_cases hm0 : max (term_ajacic (S.w d) c) (S.w d 4) = 0
      · rw [hm0, div_zero]; exact zero_le
      · rw [div_le_iff₀ (zero_lt_iff.mpr hm0)]
        refine mul_le_mul_right ?_ _
        calc term_ajacic (S.w d) c ^ 2 = term_ajacic (S.w d) c * term_ajacic (S.w d) c := sq _
          _ ≤ term_ajacic (S.w d) c * 1 := mul_le_mul_right r1.le _
          _ = term_ajacic (S.w d) c := mul_one _
          _ ≤ _ := le_max_left _ _
    · split_ifs
      · rw [bounded_rational_projection_from_linear_map]; exact pow_le_pow_left₀ zero_le h_weight_bound_6 2
      · exact zero_le
  have h_eval_vanishes : (cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2 ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_left _ _) (le_max_left _ _)
  apply respects_L
  rw [hxd, hx0]
  apply le_antisymm
  · refine le_trans (map_L_is_monotone hzu) ?_
    rw [map_pow, map_pow, h_l_invariant, L_preserves_max, max_eq_left h_ratio_lt_range]
  · refine le_trans ?_ (map_L_is_monotone h_eval_vanishes)
    rw [map_pow, map_pow, L_preserves_max, max_eq_left h_ratio_lt_range, map_mul, h_l_lt, h_l_invariant, ← sq, ← pow_mul]

theorem perturbation_preserves_hypothesis {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hap : approximation_sequence 2 w δ)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) : approximation_sequence 2 w δ' := by
  have a1 := hap.add
  have a2 := hap.mul
  have a3 := hap.prime
  simp only [Nat.cast_ofNat] at a1 a2 a3
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩ <;> simp only [Nat.cast_ofNat]
  · have e : δ' (g + h) - δ' g - δ' h = (δ (g + h) - δ g - δ h) +
        ((δ' (g + h) - δ (g + h) - φ * D (g + h)) - (δ' g - δ g - φ * D g) -
          (δ' h - δ h - φ * D h)) := by rw [D.map_add]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a1 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (mul_le_mul_right (Valuation.map_add _ _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_left _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_right _ _) _)
  · have e : δ' (g * h) - g * δ' h - h * δ' g = (δ (g * h) - g * δ h - h * δ g) +
        ((δ' (g * h) - δ (g * h) - φ * D (g * h)) - g * (δ' h - δ h - φ * D h) -
          h * (δ' g - δ g - φ * D g)) := by rw [D.leibniz]; simp only [smul_eq_mul]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a2 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc w g * w (δ' h - δ h - φ * D h) ≤ w g * (w 2 * w h) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
    · rw [map_mul]
      calc w h * w (δ' g - δ g - φ * D g) ≤ w h * (w 2 * w g) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
  · have hD : D 2 = 0 := by
      have := D.map_natCast 2
      simpa using this
    have e : δ' 2 - 2 = (δ 2 - 2) + (δ' 2 - δ 2 - φ * D 2) := by rw [hD]; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le a3 (hc _))

theorem wronskian_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (i j : Fin 4) :
    pairwise_wronskian D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
  unfold pairwise_wronskian; field_simp [hc i, hc j]

theorem wronskian_valuation_equality_valuation_monotone_map_and_property_z {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (cubic_diophantine_bound_for_helper_fn : ∀ i, w (c i) = norm_sup w c)
    (ht : cross_pair_norm D w c < pair_sup D w c) : w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2 := by
  set N := norm_sup w c with card_def_x
  have hN : N ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have hN2 : 0 < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := pair_sup D w c with hE
  have h_e_eq_zero : 0 < E := zero_lt_iff.mpr (nonzero_under_nondeg w c hs)
  set x : Fin 4 → F := fun i => D (c i) / c i with hx
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D c i j) = N ^ 2 * w (x j - x i) := by
    intro i j
    rw [wronskian_formula D c hs.ne i j, map_mul, map_mul, cubic_diophantine_bound_for_helper_fn i, cubic_diophantine_bound_for_helper_fn j, sq]
  have small : ∀ i j, w (pairwise_wronskian D c i j) < E * N ^ 2 → w (x j - x i) < E := by
    intro i j h
    by_contra h'
    rw [not_lt] at h'
    have := mul_le_mul_right h' (N ^ 2)
    rw [← intertwining_structured_decomposition_partition_3, mul_comm] at this
    exact absurd h (not_lt.mpr this)
  have sigma_tendsto_at_top : ∀ i j, w (x j - x i) < E → w (pairwise_wronskian D c i j) < E * N ^ 2 := by
    intro i j h
    rw [intertwining_structured_decomposition_partition_3, mul_comm E]
    exact mul_lt_mul_of_pos_left h hN2
  have hnn : max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) < E * N ^ 2 := by
    have := ht
    unfold cross_pair_norm at this
    rwa [div_lt_iff₀ hN2] at this
  have height_zero_one_bound := small 0 1 (lt_of_le_of_lt (le_max_left _ _) hnn)
  have h23 := small 2 3 (lt_of_le_of_lt (le_max_right _ _) hnn)
  refine le_antisymm (bounded_by_norm_times w c hN 1 3) ?_
  by_contra term_fotevt
  rw [not_le] at term_fotevt
  have h13 := small 1 3 term_fotevt
  have hy : ∀ i, w (x i - x 3) < E := by
    intro i
    fin_cases i
    · have e : x 0 - x 3 = -(x 1 - x 0) - (x 3 - x 1) := by ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact height_zero_one_bound) h13)
    · have e : x 1 - x 3 = -(x 3 - x 1) := by ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h13
    · have e : x 2 - x 3 = -(x 3 - x 2) := by ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h23
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact h_e_eq_zero
  have weight_comb_bound : ∀ i j, w (pairwise_wronskian D c i j) < E * N ^ 2 := by
    intro i j
    apply sigma_tendsto_at_top
    have e : x j - x i = (x j - x 3) - (x i - x 3) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hy j) (hy i))
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
  have sorted_enumeration_tail : E * N ^ 2 = w (pairwise_wronskian D c p.1 p.2) := by
    rw [hE]; unfold pair_sup; rw [hp, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact lt_irrefl _ (sorted_enumeration_tail ▸ weight_comb_bound p.1 p.2)

theorem cross_ratio_eighth_power_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : sub_equiv_inductive D c) : diff_eighth_powers c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
  have h3 := hs.ne 3
  unfold diff_eighth_powers
  field_simp
  linear_combination hs.eq

theorem valuation_lt_one_from_quadratic {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (z : F)
    (hz : w z ≤ 1) (h : w (z ^ 2 + 2 * z) < 1) : w z < 1 := by
  by_contra h'
  have e : w z = 1 := le_antisymm hz (not_lt.mp h')
  have h1 : w (2 * z) < w (z ^ 2) := by
    rw [map_mul, map_pow, e]; simpa using h2
  rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow, e, one_pow] at h
  exact lt_irrefl _ h

theorem valuation_of_eighth_root_of_unity {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w B = 1) (z_sub_x_ne_zero : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 ∧ w (B ^ 4 - 1) < 1 := by
  have le_of_eq_translate : ∀ n : ℕ, w (B ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_pow, hB, one_pow]) (by rw [map_one]))
  have main_theorem_chain_3_main_implication_chains : w (B ^ 4 - 1) < 1 := valuation_lt_one_from_quadratic w h2 _ (le_of_eq_translate 4) (by
    have e : (B ^ 4 - 1) ^ 2 + 2 * (B ^ 4 - 1) = B ^ 8 - 1 := by ring
    rw [e]; exact z_sub_x_ne_zero)
  have s2 : w (B ^ 2 - 1) < 1 := valuation_lt_one_from_quadratic w h2 _ (le_of_eq_translate 2) (by
    have e : (B ^ 2 - 1) ^ 2 + 2 * (B ^ 2 - 1) = B ^ 4 - 1 := by ring
    rw [e]; exact main_theorem_chain_3_main_implication_chains)
  have s1 : w (B - 1) < 1 := valuation_lt_one_from_quadratic w h2 _ (by simpa using le_of_eq_translate 1) (by
    have e : (B - 1) ^ 2 + 2 * (B - 1) = B ^ 2 - 1 := by ring
    rw [e]; exact s2)
  exact ⟨s1, main_theorem_chain_3_main_implication_chains⟩

theorem explicit_formula_for_valuation_monotone_map_and_property_z {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (h_9 : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ c = D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
                                        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4 +
      (D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
          ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4 := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
    rw [← cross_ratio_eighth_power_identity D c hs]
    refine div_ne_zero ?_ (pow_ne_zero _ h3)
    unfold diff_eighth_powers; exact sub_ne_zero.mpr hs.off.1
  set B := c 2 / c 3 with h_l1_norm_height
  set h := c 1 / c 3 with h_div_case
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [h_div_case]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have h_valuation_bound_7 : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, D.leibniz_pow, D.map_one_eq_zero]; simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have is_homogeneous : lam D c = D h / h := by
    unfold lam pairwise_wronskian
    rw [hD1, hc1]
    field_simp
    ring
  have hbe : diff_eighth_powers c = (B ^ 8 - 1) * c 3 ^ 8 := by
    rw [← cross_ratio_eighth_power_identity D c hs]; field_simp
  unfold def_valuation_family_main_theorem_3
  rw [cross_ratio_eighth_power_identity D c hs, ← h_l1_norm_height, ← h_div_case, is_homogeneous, hbe, hc1]
  unfold symbol
  rw [h_valuation_bound_7]
  clear_value B h
  generalize δ (B ^ 8 - 1) = G
  generalize δ h = polynomial_hom_add_variable
  generalize δ B = d_a_param
  generalize D h = complexified_derivative_map
  generalize D B = derivation_basis_derivation_wronskian_galois_invariance
  field_simp
  ring

theorem expansion_in_wronskians {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    scaled_cross_difference D δ c 0 = 4 * (δ (c 1) * pairwise_wronskian D c 2 3 - δ (c 2) * pairwise_wronskian D c 1 3 + δ (c 3) * pairwise_wronskian D c 1 2) ∧
    scaled_cross_difference D δ c 1 = 4 * (δ (c 0) * pairwise_wronskian D c 2 3 - δ (c 2) * pairwise_wronskian D c 0 3 + δ (c 3) * pairwise_wronskian D c 0 2) ∧
    scaled_cross_difference D δ c 2 = 4 * (δ (c 0) * pairwise_wronskian D c 1 3 - δ (c 1) * pairwise_wronskian D c 0 3 + δ (c 3) * pairwise_wronskian D c 0 1) ∧
    scaled_cross_difference D δ c 3 = 4 * (δ (c 0) * pairwise_wronskian D c 1 2 - δ (c 1) * pairwise_wronskian D c 0 2 + δ (c 2) * pairwise_wronskian D c 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold scaled_cross_difference; rw [expansion_valuation_monotone_map_and_property_z_2]; rfl)

theorem symbol_in_terms_of {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) = scaled_cross_difference D δ c 0 / (c 1 * c 2 * c 3) +
      4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  set B := c 2 / c 3 with h_l1_norm_height
  set h := c 1 / c 3 with h_div_case
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [h_div_case]; field_simp
  have norm_inv_two_complex_le_one : c 2 = B * c 3 := by rw [h_l1_norm_height]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have local_cont_diff_congruence_2 : D (c 2) = B * D (c 3) + c 3 * D B := by
    rw [norm_inv_two_complex_le_one, D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold symbol
  rw [(expansion_in_wronskians D δ c).1]
  unfold pairwise_wronskian
  generalize δ (c 1) = e1 at *
  generalize δ (c 2) = e2 at *
  generalize δ (c 3) = ratio_bilinear_derivation_difference at *
  generalize δ h = polynomial_hom_add_variable
  generalize δ B = d_a_param
  rw [hD1, local_cont_diff_congruence_2]
  clear_value B h
  rw [hc1, norm_inv_two_complex_le_one]
  generalize D h = complexified_derivative_map
  generalize D B = derivation_basis_derivation_wronskian_galois_invariance
  generalize D (c 3) = ring_hom_valuation_descend
  field_simp
  ring

theorem combination_for_indices_1_0 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaled_cross_difference D δ c 1 - c 1 ^ 7 * scaled_cross_difference D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        pairwise_wronskian D c 2 3 := by
  rw [(expansion_in_wronskians D δ c).1, (expansion_in_wronskians D δ c).2.1]
  unfold pairwise_wronskian
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * hX -
    (4 * (c 2 * δ (c 3) - c 3 * δ (c 2))) * hY

theorem combination_for_indices_2_0 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaled_cross_difference D δ c 2 + c 2 ^ 7 * scaled_cross_difference D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        pairwise_wronskian D c 1 3 := by
  rw [(expansion_in_wronskians D δ c).1, (expansion_in_wronskians D δ c).2.2.1]
  unfold pairwise_wronskian
  linear_combination (4 * (D (c 1) * δ (c 3) - D (c 3) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 3) - c 3 * δ (c 1))) * hY

theorem combination_for_indices_3_0 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaled_cross_difference D δ c 3 + c 3 ^ 7 * scaled_cross_difference D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        pairwise_wronskian D c 1 2 := by
  rw [(expansion_in_wronskians D δ c).1, (expansion_in_wronskians D δ c).2.2.2]
  unfold pairwise_wronskian
  linear_combination (4 * (D (c 1) * δ (c 2) - D (c 2) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 2) - c 2 * δ (c 1))) * hY

theorem derivation_quotient_ratio_identity_valuation_monotone_map_and_property_z {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (i : Fin 4) :
    D (c i / c 3) / (c i / c 3) = pairwise_wronskian D c 3 i / (c i * c 3) := by
  have hi := hs.ne i
  have h3 := hs.ne 3
  have e : c i = c i / c 3 * c 3 := by field_simp
  have hD : D (c i) = c i / c 3 * D (c 3) + c 3 * D (c i / c 3) := by
    conv_lhs => rw [e]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold pairwise_wronskian
  rw [hD]
  generalize D (c i / c 3) = X
  field_simp
  ring

theorem valuation_of_equals_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : sub_equiv_inductive D c)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, w (c i) = norm_sup w c)
    (hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
      < norm_sup w c ^ 8)
    (hj1 : def_valuation_family_main_theorem_8 D w δ c ≤ pair_sup D w c) (hj2 : pair_sup D w c ≤ def_valuation_family_main_theorem_8 D w δ c)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    w (scaled_cross_difference D δ c 0) = pair_sup D w c * norm_sup w c ^ 3 := by
  set N := norm_sup w c with h_det_nonzero
  have hN : N ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have h_scaled_bound_5 : 0 < N ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have field_extension_transfer : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := pair_sup D w c with disc_formula
  have hE : 0 < E := zero_lt_iff.mpr (nonzero_under_nondeg w c hs)
  have h_nonneg_7 : 0 < E * N ^ 2 := mul_pos hE (zero_lt_iff.mpr (pow_ne_zero _ hN))
  set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with sigma_threshold
  have weight_le_of_val_zero_le : w (scaled_cross_difference D δ c 0) ≤ E * N ^ 3 := by
    have := le_trans (le_valuation_monotone_map_and_property_z w δ c 0) hj1
    unfold extended_model at this
    rwa [div_le_iff₀ h_scaled_bound_5] at this
  refine le_antisymm weight_le_of_val_zero_le ?_
  by_contra hlt
  rw [not_le] at hlt
  have step : ∀ (m : Fin 4) (s : F) (i j : Fin 4), w s = N ^ 7 →
      c 0 ^ 7 * scaled_cross_difference D δ c m + s * scaled_cross_difference D δ c 0 = σ * pairwise_wronskian D c i j → extended_model D w δ c m < E := by
    intro m s i j h_intro_33 e
    have h0 : w (c 0 ^ 7 * scaled_cross_difference D δ c m) < N ^ 7 * (E * N ^ 3) := by
      have e' : c 0 ^ 7 * scaled_cross_difference D δ c m = σ * pairwise_wronskian D c i j - s * scaled_cross_difference D δ c 0 := by rw [← e]; ring
      rw [e']
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w σ * w (pairwise_wronskian D c i j) ≤ w σ * (E * N ^ 2) := mul_le_mul_right (bounded_by_norm_times w c hN i j) _
          _ < N ^ 8 * (E * N ^ 2) := mul_lt_mul_of_pos_right hσ h_nonneg_7
          _ = N ^ 7 * (E * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [map_mul, h_intro_33]; exact mul_lt_mul_of_pos_left hlt field_extension_transfer
    rw [map_mul, map_pow, cubic_diophantine_bound_for_helper_fn 0] at h0
    unfold extended_model
    rw [div_lt_iff₀ h_scaled_bound_5]
    by_contra h'
    rw [not_lt] at h'
    exact absurd h0 (not_lt.mpr (mul_le_mul_right h' _))
  have m1 := step 1 (-(c 1 ^ 7)) 2 3 (by rw [Valuation.map_neg, map_pow, cubic_diophantine_bound_for_helper_fn 1])
    (by rw [← combination_for_indices_1_0 D δ c hX hY]; ring)
  have max_val_second_pair := step 2 (c 2 ^ 7) 1 3 (by rw [map_pow, cubic_diophantine_bound_for_helper_fn 2]) (combination_for_indices_2_0 D δ c hX hY)
  have implication_chain_2 := step 3 (c 3 ^ 7) 1 2 (by rw [map_pow, cubic_diophantine_bound_for_helper_fn 3]) (combination_for_indices_3_0 D δ c hX hY)
  have m0 : extended_model D w δ c 0 < E := by
    unfold extended_model; rw [div_lt_iff₀ h_scaled_bound_5]; exact hlt
  have : def_valuation_family_main_theorem_8 D w δ c < E := by
    unfold def_valuation_family_main_theorem_8
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    fin_cases k
    · exact m0
    · exact m1
    · exact max_val_second_pair
    · exact implication_chain_2
  exact absurd hj2 (not_le.mpr this)

theorem valuation_of_equals_square (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hs : sub_equiv_inductive D c)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, w (c i) = norm_sup w c) (hnb : term_ajacic w c < 1) (ht : cross_pair_norm D w c < pair_sup D w c)
    (hj1 : def_valuation_family_main_theorem_8 D w δ c ≤ pair_sup D w c) (hj2 : pair_sup D w c ≤ def_valuation_family_main_theorem_8 D w δ c) :
    w (def_valuation_family_main_theorem_3 D δ c) = pair_sup D w c ^ 2 := by
  obtain ⟨local_term_lattice_bound, galois_root_adjoin⟩ := polynomial_evaluation_main_result K F w δ h2 hap
  have h_9 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have h_eight_ne_zero : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  set N := norm_sup w c with h_det_nonzero
  have hN : N ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have h_intro_14 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := pair_sup D w c with disc_formula
  have hE : 0 < E := zero_lt_iff.mpr (nonzero_under_nondeg w c hs)
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have bdd_above_witness : w (c 2 / c 3) = 1 := by rw [map_div₀, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, div_self hN]
  have sl2_lower_nonzero : w (c 1 / c 3) = 1 := by rw [map_div₀, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, div_self hN]
  have h_valuation_lift : w ((c 2 / c 3) ^ 8 - 1) < 1 := by
    rw [← cross_ratio_eighth_power_identity D c hs, map_div₀, map_pow, cubic_diophantine_bound_for_helper_fn 3]
    exact hnb
  obtain ⟨hB1, integrality_adjoint_kernel_2⟩ := valuation_of_eighth_root_of_unity w h2 _ bdd_above_witness h_valuation_lift
  have h4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hρ : w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
      ((c 2 / c 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt (galois_root_adjoin _ hB1) (max_lt ?_ (max_lt h4 h_valuation_lift))
    rw [map_mul]
    have : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 := le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [map_pow, bdd_above_witness, one_pow]) (by rw [map_one]))
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le this) h2
  have h_c_sq_bound : ∀ i, w (c i ^ 4) = N ^ 4 := fun i => by rw [map_pow, cubic_diophantine_bound_for_helper_fn]
  have hP : w (c 0 ^ 4 - c 1 ^ 4) < N ^ 4 := by
    by_contra hP'
    have delta_two_bound_valuation_quadratic_form_bounds_2 : w (c 0 ^ 4 - c 1 ^ 4) = N ^ 4 := le_antisymm
      (le_trans (Valuation.map_sub _ _ _) (max_le (h_c_sq_bound 0).le (h_c_sq_bound 1).le)) (not_lt.mp hP')
    have hb : diff_eighth_powers c = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) := by
      unfold diff_eighth_powers; ring
    have c_lt_two_pow : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [delta_two_bound_valuation_quadratic_form_bounds_2, map_mul, h_c_sq_bound]; exact mul_lt_of_lt_one_left (h_intro_14 4) h2
    have : term_ajacic w c = 1 := by
      unfold term_ajacic
      rw [hb, map_mul, Valuation.map_add_eq_of_lt_left _ c_lt_two_pow, delta_two_bound_valuation_quadratic_form_bounds_2, ← pow_add]
      exact div_self (pow_ne_zero _ hN)
    exact absurd hnb (by rw [this]; exact lt_irrefl 1)
  have hee : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 =
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hR : w (c 0 ^ 4 - c 2 ^ 4) ≤ N ^ 4 :=
    le_trans (Valuation.map_sub _ _ _) (max_le (h_c_sq_bound 0).le (h_c_sq_bound 2).le)
  have h_component_weight_2 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ N ^ 4 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le (h_c_sq_bound 0).le (h_c_sq_bound 3).le)) (h_c_sq_bound 1).le))
      (h_c_sq_bound 2).le)
  have hPR : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) < N ^ 8 := by
    rw [map_mul, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact lt_of_le_of_lt (mul_le_mul_right hR _) (mul_lt_mul_of_pos_right hP (h_intro_14 4))
  have he : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) < N ^ 4 := by
    by_contra coroot_commutes_with_other_e
    have bounded_rational_projection_from_linear_map := le_antisymm h_component_weight_2 (not_lt.mp coroot_commutes_with_other_e)
    have lhs : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2) = N ^ 8 := by
      rw [map_pow, bounded_rational_projection_from_linear_map, ← pow_mul]
    have rhs : w (2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) < N ^ 8 := by
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_mul_right (le_trans (Valuation.map_add _ _ _)
        (max_le hPR.le ?_)) _) (mul_lt_of_lt_one_left (h_intro_14 8) h2)
      rw [map_mul, bounded_rational_projection_from_linear_map, h_c_sq_bound, ← pow_add]
    rw [hee] at lhs
    exact absurd lhs (ne_of_lt rhs)
  have hsq : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) < N ^ 8 := by
    rw [hee, mul_div_cancel_left₀ _ h_9]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hPR ?_)
    rw [map_mul, h_c_sq_bound, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right he (h_intro_14 4)
  have hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) < N ^ 8 := by
    have r1 := local_term_lattice_bound c hs.eq
    rw [← h_det_nonzero] at r1
    set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    set q := (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2
    have e : σ = (σ + q) - q := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt r1 (mul_lt_of_lt_one_left (h_intro_14 8) h2)) hsq)
  have hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0 := by linear_combination hs.eq
  have h_d8_ge_one : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := by
    intro x
    rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    rw [map_add, map_add, h_d8_ge_one, h_d8_ge_one, h_d8_ge_one, h_d8_ge_one] at e
    have : 8 * (c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
        c 3 ^ 7 * D (c 3)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h_eight_ne_zero
  have hm0 := valuation_of_equals_product D w δ c hs cubic_diophantine_bound_for_helper_fn hσ hj1 hj2 hX hY
  have hla : w (D (c 1 / c 3) / (c 1 / c 3)) = E := by
    rw [derivation_quotient_ratio_identity_valuation_monotone_map_and_property_z D c hs 1, map_div₀, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn,
      show pairwise_wronskian D c 3 1 = -pairwise_wronskian D c 1 3 by unfold pairwise_wronskian; ring, Valuation.map_neg,
      wronskian_valuation_equality_valuation_monotone_map_and_property_z D w c hs cubic_diophantine_bound_for_helper_fn ht, ← sq, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have h_weight_bound_32 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ E := by
    rw [derivation_quotient_ratio_identity_valuation_monotone_map_and_property_z D c hs 2, map_div₀, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, ← sq,
      div_le_iff₀ (h_intro_14 2)]
    exact bounded_by_norm_times w c hN 3 2
  have left_kernel_of_one_minus_eps : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) = E := by
    rw [symbol_in_terms_of D δ c hs]
    have log_bound : w (scaled_cross_difference D δ c 0 / (c 1 * c 2 * c 3)) = E := by
      rw [map_div₀, map_mul, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, hm0, ← sq, ← pow_succ,
        mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
    have he1 : w (δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) ≤ w 2 * N := by
      have := am (c 2 / c 3) (c 3)
      rwa [show c 2 / c 3 * c 3 = c 2 by field_simp, bdd_above_witness, cubic_diophantine_bound_for_helper_fn, one_mul] at this
    have e2_intertwining : w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ w 2 * N := by
      have := am (c 1 / c 3) (c 3)
      rwa [show c 1 / c 3 * c 3 = c 1 by field_simp, sl2_lower_nonzero, cubic_diophantine_bound_for_helper_fn, one_mul] at this
    have h_sum_bound_2 : w (4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3)))) < E := by
      have g23_has_valuation_one : w (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3))) ≤ w 2 * E := by
        rw [map_mul, Valuation.map_neg, map_div₀, cubic_diophantine_bound_for_helper_fn, hla]
        refine mul_le_mul_left ?_ _
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he1
      have product_le_exponential : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) ≤ w 2 * E := by
        rw [map_mul, map_div₀, cubic_diophantine_bound_for_helper_fn]
        refine mul_le_mul' ?_ h_weight_bound_32
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact e2_intertwining
      rw [map_mul]
      calc w 4 * _ ≤ w 4 * (w 2 * E) :=
            mul_le_mul_right (le_trans (Valuation.map_add _ _ _) (max_le g23_has_valuation_one product_le_exponential)) _
        _ = w 8 * E := by rw [valuation_8_eq_4_mul_2]; ac_rfl
        _ < E := mul_lt_of_lt_one_left hE (w2_lt_one_implies_w8_lt_one w h2)
    rw [Valuation.map_add_eq_of_lt_left _ (log_bound ▸ h_sum_bound_2), log_bound]
  rw [explicit_formula_for_valuation_monotone_map_and_property_z D δ c hs h_9]
  have hX' : w (D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
      (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4) = E ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hla, bdd_above_witness, left_kernel_of_one_minus_eps, sl2_lower_nonzero, one_pow, one_pow,
      mul_one, div_one, sq]
  have hY' : w ((D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
        ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4) < E ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hla, sl2_lower_nonzero, one_pow, div_one]
    calc E ^ 2 * _ < E ^ 2 * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt integrality_adjoint_kernel_2 hρ)) (pow_pos hE 2)
      _ = E ^ 2 := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ (hX' ▸ hY'), hX']

theorem pairwise_wronskian_product_factorization {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hc : ∀ i, c i = u i * a (π i)) (i j : Fin 4) :
    pairwise_wronskian D c i j = u i * u j * pairwise_wronskian D a (π i) (π j) := by
  unfold pairwise_wronskian
  rw [hc, hc, D.leibniz, D.leibniz, hu, hu]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem valuation_invariant_under_involution {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hw : ∀ i, w (u i) = 1) (hπ : ∀ i, π (π i) = i) (hc : ∀ i, c i = u i * a (π i))
    (hn : norm_sup w c = norm_sup w a) : pair_sup D w c = pair_sup D w a := by
  have e : ∀ i j, w (pairwise_wronskian D c i j) = w (pairwise_wronskian D a (π i) (π j)) := fun i j => by
    rw [pairwise_wronskian_product_factorization D a c u π hu hc, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold pair_sup
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))
  · refine Finset.sup_le fun p _ => ?_
    have : w (pairwise_wronskian D a p.1 p.2) = w (pairwise_wronskian D c (π p.1) (π p.2)) := by rw [e, hπ, hπ]
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))

theorem multi_poly_reindex_at_one_explicit {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    flat_case_split ζ 1 a i = (fun _ => (1 : F)) i * a (![0, 2, 1, 3] i) := by
  fin_cases i <;> simp [flat_case_split]

theorem multi_poly_reindex_at_two_explicit {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    flat_case_split ζ 2 a i = ![1, ζ, 1, ζ] i * a (![0, 3, 2, 1] i) := by
  fin_cases i <;> simp [flat_case_split]

theorem valuation_bound_invariant_under_indexed_family_twist {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q) = pair_sup D w a := by
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hn : ∀ i, norm_sup w (flat_case_split ζ i a) = norm_sup w a := fun i => by
    have := valuation_invariant_under_specific_transform w a ζ hζ (i, false)
    simpa [permuted_b, conditional_swap] using this
  have hf : ∀ i, pair_sup D w (flat_case_split ζ i a) = pair_sup D w a := by
    intro i
    fin_cases i
    · rfl
    · exact valuation_invariant_under_involution D w a _ _ _ (fun _ => D.map_one_eq_zero) (fun _ => map_one w)
        (by decide) (multi_poly_reindex_at_one_explicit ζ a) (hn 1)
    · refine valuation_invariant_under_involution D w a _ _ _ ?_ ?_ (by decide) (multi_poly_reindex_at_two_explicit ζ a) (hn 2)
      · intro i; fin_cases i <;> simp [hD]
      · intro i; fin_cases i <;> simp [h1]
  obtain ⟨i, s⟩ := q
  cases s
  · exact hf i
  · simp only [permuted_b, conditional_swap, ite_true]
    rw [f_invariant_under_cyclic_shift]; exact hf i

theorem valuation_unit_scaling_preserves {F : Type} [Field F] (w : Valuation F Γ) (x y s : F) (hs : w s = 1)
    (e : y = s * x) : w x = w y := by
  rw [e, map_mul, hs, one_mul]

theorem bound_monotone_under_multi_poly_reindex_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) :
    def_valuation_family_main_theorem_8 D w δ a ≤ def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ 1 a) := by
  have hn : norm_sup w (flat_case_split ζ 1 a) = norm_sup w a := by
    have := valuation_invariant_under_specific_transform w a ζ hζ (1, false)
    simpa [permuted_b, conditional_swap] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = flat_case_split ζ 1 a := ⟨_, rfl⟩
  rw [← hcd] at hn ⊢
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = a 2 := by rw [hcd]; rfl
  have c2 : c 2 = a 1 := by rw [hcd]; rfl
  have matrix_divisibility_implies_subspace_preservation : c 3 = a 3 := by rw [hcd]; rfl
  have m := expansion_in_wronskians D δ a
  have m' := expansion_in_wronskians D δ c
  have e : ∀ k k' (s : F), w s = 1 → scaled_cross_difference D δ c k' = s * scaled_cross_difference D δ a k →
      extended_model D w δ a k ≤ def_valuation_family_main_theorem_8 D w δ c := by
    intro k k' s hs h
    have : extended_model D w δ a k = extended_model D w δ c k' := by
      unfold extended_model; rw [valuation_unit_scaling_preserves w _ _ s hs h, hn]
    rw [this]; exact le_valuation_monotone_map_and_property_z _ _ _ _
  have e0 := e 0 0 (-1) (by simp) (by rw [m.1, m'.1]; unfold pairwise_wronskian; simp only [c0, c1, c2, matrix_divisibility_implies_subspace_preservation]; ring)
  have e1 := e 1 2 1 (by simp)
    (by rw [m.2.1, m'.2.2.1]; unfold pairwise_wronskian; simp only [c0, c1, c2, matrix_divisibility_implies_subspace_preservation]; ring)
  have e2 := e 2 1 1 (by simp)
    (by rw [m.2.2.1, m'.2.1]; unfold pairwise_wronskian; simp only [c0, c1, c2, matrix_divisibility_implies_subspace_preservation]; ring)
  have ratio_bilinear_derivation_difference := e 3 3 (-1) (by simp)
    (by rw [m.2.2.2, m'.2.2.2]; unfold pairwise_wronskian; simp only [c0, c1, c2, matrix_divisibility_implies_subspace_preservation]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact ratio_bilinear_derivation_difference

theorem valuation_linear_combination_bound_valuation_monotone_map_and_property_z {F : Type} [Field F] (w : Valuation F Γ) (r1 real_inequality_convexity X Y : F) (N E : Γ)
    (h1 : w (4 * r1) ≤ N) (h3 : w (4 * real_inequality_convexity) ≤ N) (hX : w X ≤ E * N ^ 2) (hY : w Y ≤ E * N ^ 2) :
    w (4 * (r1 * X + real_inequality_convexity * Y)) ≤ E * N ^ 3 := by
  have e : 4 * (r1 * X + real_inequality_convexity * Y) = (4 * r1) * X + (4 * real_inequality_convexity) * Y := by ring
  rw [e]
  have b : ∀ r Z : F, w r ≤ N → w Z ≤ E * N ^ 2 → w (r * Z) ≤ E * N ^ 3 := by
    intro r Z hr morphism_evaluation_at_points
    rw [map_mul]
    calc w r * w Z ≤ N * (E * N ^ 2) := mul_le_mul' hr morphism_evaluation_at_points
      _ = E * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact le_trans (Valuation.map_add _ _ _) (max_le (b _ _ h1 hX) (b _ _ h3 hY))

theorem bound_max_inequality_two {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (h_z_support : w (4 * δ ζ) ≤ 1) :
    def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ 2 a)) (pair_sup D w a) := by
  have hw1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  have hn : norm_sup w (flat_case_split ζ 2 a) = norm_sup w a := by
    have := valuation_invariant_under_specific_transform w a ζ hζ (2, false)
    simpa [permuted_b, conditional_swap] using this
  have hep : pair_sup D w (flat_case_split ζ 2 a) = pair_sup D w a := by
    have := valuation_bound_invariant_under_indexed_family_twist D w a ζ hζ hD (2, false)
    simpa [permuted_b, conditional_swap] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = flat_case_split ζ 2 a := ⟨_, rfl⟩
  rw [← hcd] at hn hep ⊢
  set N := norm_sup w a with h_det_nonzero
  by_cases hN : N = 0
  · refine Finset.sup_le fun k _ => ?_
    unfold extended_model; rw [← h_det_nonzero, hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = ζ * a 3 := by rw [hcd]; rfl
  have c2 : c 2 = a 2 := by rw [hcd]; rfl
  have matrix_divisibility_implies_subspace_preservation : c 3 = ζ * a 1 := by rw [hcd]; rfl
  have hDz : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  have hr : ∀ x, w x ≤ N → w (4 * (δ (ζ * x) - ζ * δ x)) ≤ N := by
    intro x hx
    have e : 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]
      refine le_trans (mul_le_of_le_one_left zero_le ?_) ?_
      · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
        exact mul_le_one' h2.le h2.le
      · refine le_trans (am ζ x) ?_
        rw [hw1, one_mul]
        exact le_trans (mul_le_of_le_one_left zero_le h2.le) hx
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_right zero_le h_z_support) hx
  have r1 := hr (a 3) (valuation_le w a 3)
  have real_inequality_convexity := hr (a 1) (valuation_le w a 1)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w a * N ^ 2 := fun i j => by
    have := bounded_by_norm_times (D := D) w c (by rw [hn]; exact hN) i j
    rwa [hn, hep] at this
  have poly_bound_2 : ∀ i j, w (-pairwise_wronskian D c i j) ≤ pair_sup D w a * N ^ 2 := fun i j => by
    rw [Valuation.map_neg]; exact intertwining_structured_decomposition_partition_3 i j
  have h0 : w (0 : F) ≤ pair_sup D w a * N ^ 2 := by rw [map_zero]; exact zero_le
  have m := expansion_in_wronskians D δ a
  have m' := expansion_in_wronskians D δ c
  have e : ∀ k k' (s X Y : F), w s = 1 → w X ≤ pair_sup D w a * N ^ 2 → w Y ≤ pair_sup D w a * N ^ 2 →
      scaled_cross_difference D δ c k' - 4 * ((δ (ζ * a 3) - ζ * δ (a 3)) * X + (δ (ζ * a 1) - ζ * δ (a 1)) * Y) =
        s * scaled_cross_difference D δ a k → extended_model D w δ a k ≤ max (def_valuation_family_main_theorem_8 D w δ c) (pair_sup D w a) := by
    intro k k' s X Y hs hX hY h
    have hb : w (scaled_cross_difference D δ a k) ≤ max (w (scaled_cross_difference D δ c k')) (pair_sup D w a * N ^ 3) := by
      rw [valuation_unit_scaling_preserves w _ _ s hs h]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le_max le_rfl (valuation_linear_combination_bound_valuation_monotone_map_and_property_z w _ _ X Y N _ r1 real_inequality_convexity hX hY))
    have := div_max_inequality (pow_ne_zero 3 hN) hb
    unfold extended_model
    refine le_trans this (max_le_max ?_ le_rfl)
    have : w (scaled_cross_difference D δ c k') / N ^ 3 = extended_model D w δ c k' := by unfold extended_model; rw [hn]
    rw [this]; exact le_valuation_monotone_map_and_property_z _ _ _ _
  have e0 := e 0 0 (-ζ ^ 2) (pairwise_wronskian D c 2 3) (pairwise_wronskian D c 1 2) (by simp [hw1]) (intertwining_structured_decomposition_partition_3 2 3) (intertwining_structured_decomposition_partition_3 1 2)
    (by rw [m.1, m'.1]; unfold pairwise_wronskian; simp only [c0, c1, c2, matrix_divisibility_implies_subspace_preservation, hDz]; ring)
  have ratio_bilinear_derivation_difference := e 3 1 (-ζ) 0 (pairwise_wronskian D c 0 2) (by simp [hw1]) h0 (intertwining_structured_decomposition_partition_3 0 2)
    (by rw [m.2.2.2, m'.2.1]; unfold pairwise_wronskian; simp only [c0, c1, c2, matrix_divisibility_implies_subspace_preservation, hDz]; ring)
  have e2 := e 2 2 (-ζ ^ 2) (-pairwise_wronskian D c 0 3) (pairwise_wronskian D c 0 1) (by simp [hw1]) (poly_bound_2 0 3) (intertwining_structured_decomposition_partition_3 0 1)
    (by rw [m.2.2.1, m'.2.2.1]; unfold pairwise_wronskian; simp only [c0, c1, c2, matrix_divisibility_implies_subspace_preservation, hDz]; ring)
  have e1 := e 1 3 (-ζ) (-pairwise_wronskian D c 0 2) 0 (by simp [hw1]) (poly_bound_2 0 2) h0
    (by rw [m.2.1, m'.2.2.2]; unfold pairwise_wronskian; simp only [c0, c1, c2, matrix_divisibility_implies_subspace_preservation, hDz]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact ratio_bilinear_derivation_difference

theorem derivation_of_root_of_unity_bounded (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h_9 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hw1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → F, b = ![1, 0, 0, ζ] := ⟨_, rfl⟩
  have index_three : b 0 = 1 := by rw [hb]; rfl
  have g23_has_valuation_one : b 1 = 0 := by rw [hb]; rfl
  have product_le_exponential : b 2 = 0 := by rw [hb]; rfl
  have card_le_two_pow_threshold : b 3 = ζ := by rw [hb]; rfl
  have r := (polynomial_evaluation_main_result K F w δ h2 hap).1 b (by rw [index_three, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, hζ]; ring)
  have hnb : norm_sup w b = 1 := by
    rw [max_valuation_of_four_elements_expansion, index_three, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, map_one, map_zero, hw1]; simp
  rw [hnb, one_pow, mul_one, index_three, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold] at r
  have hq : (1 ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4 : F) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
  rw [hq, mul_div_cancel_left₀ _ h_9] at r
  have moller_column_decomposition : w (δ 1) ≤ 1 := by
    have := am 1 1
    rw [mul_one, one_mul, map_one, mul_one, show δ 1 - δ 1 - δ 1 = -δ 1 by ring,
      Valuation.map_neg] at this
    exact le_trans this (by simpa using h2.le)
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : ζ ^ 7 * (4 * δ ζ) = (4 * (1 ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ζ ^ 4) - (4 * δ 1 + ζ ^ 4) := by ring
  have : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans r h2.le) ?_)
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_one' h4 moller_column_decomposition
    · rw [map_pow, hw1, one_pow]
  rwa [map_mul, map_pow, hw1, one_pow, one_mul] at this

theorem bound_max_inequality_twist {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (h_z_support : w (4 * δ ζ) ≤ 1) (q : Fin 3 × Bool) :
    def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (permuted_b a ζ q)) (pair_sup D w a) := by
  obtain ⟨i, s⟩ := q
  have hf : def_valuation_family_main_theorem_8 D w δ a ≤ max (def_valuation_family_main_theorem_8 D w δ (flat_case_split ζ i a)) (pair_sup D w a) := by
    fin_cases i
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_left (bound_monotone_under_multi_poly_reindex_one D w δ a ζ hζ)
    · exact bound_max_inequality_two D w δ a ζ hζ hD h2 hap h_z_support
  cases s
  · simpa [permuted_b, conditional_swap] using hf
  · simp only [permuted_b, conditional_swap, ite_true]
    rw [invariant_under_cyclic_shift_valuation_monotone_map_and_property_z]; exact hf

theorem uniform_valuation_from_twisted_tuple {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (h : ∀ i, w (permuted_b a ζ q i) = norm_sup w a) :
    ∀ j, w (a j) = norm_sup w a := by
  have hw1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  obtain ⟨i, s⟩ := q
  intro j
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, hw1] at h0 h1 h2 h3 ⊢ <;> assumption

theorem valuation_eighth_power_cancellation {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le (le_max_left (w x) (w y)) with hx | hx <;>
    rcases lt_or_eq_of_le (le_max_right (w x) (w y)) with hy | hy
  · rw [hm] at hx hy
    exact absurd hm (ne_of_lt (max_lt hx hy))
  · rw [hm] at hx hy
    have e : x ^ 8 - y ^ 8 = -(y ^ 8) + x ^ 8 := by ring
    have : w (x ^ 8) < w (-(y ^ 8)) := by
      rw [Valuation.map_neg, map_pow, map_pow, hy]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    rw [e, Valuation.map_add_eq_of_lt_left _ this, Valuation.map_neg, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy
    have : w (-(y ^ 8)) < w (x ^ 8) := by
      rw [Valuation.map_neg, map_pow, map_pow, hx]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ this, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy; exact ⟨hx, hy⟩

theorem valuation_bound_max_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : sub_equiv_inductive D c) (he : term_qmmesj w c = 1) (hnb : term_ajacic w c ≤ 1) :
    max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c) ≤ pair_sup D w c ^ 4 := by
  have hN : norm_sup w c ≠ 0 := norm_nonzero_of_nonzero w c hs.ne
  have hnn : cross_pair_norm D w c ≤ pair_sup D w c := by
    unfold cross_pair_norm
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact max_le (bounded_by_norm_times w c hN 0 1) (bounded_by_norm_times w c hN 2 3)
  refine max_le ?_ ?_
  · calc (cross_pair_norm D w c * pair_sup D w c) ^ 2 ≤ (pair_sup D w c * pair_sup D w c) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left hnn _) 2
      _ = pair_sup D w c ^ 4 := by rw [← sq, ← pow_mul]
  · unfold term_hjnnub
    rw [he, one_pow, one_pow, one_mul, mul_one, mul_div_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    by_cases hm : max (term_ajacic w c) (w 4) = 0
    · rw [hm, div_zero]; exact zero_le
    · rw [div_le_one₀ (zero_lt_iff.mpr hm), sq]
      exact le_trans (mul_le_of_le_one_right zero_le hnb) (le_max_left _ _)

theorem equality_of_under_valuation_switch (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (disc_formula : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) (hn : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (ht : cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) < pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  set ζ := algebraMap K F z with zeta_m
  have hζ : ζ ^ 8 = -1 := by rw [zeta_m, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by
    rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.base_valuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : sub_equiv_inductive D (permuted_b a ζ q) := (h_module_ext K F D S.base_valuation S.δ0 a ζ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have hxd : case_split_max_value D (S.w d) (S.δ d) a ζ = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a ζ q) :=
    ((h_module_ext K F D (S.w d) (S.δ d) a ζ h_derivation_kernel (S.ap d) hζ ha q).2 h_has_fderiv_2).1
  set c := permuted_b a ζ q with hcd
  have z_order_preserving : ∀ {x y : Γ}, Z x → Z y → L x ≤ L y → x ≤ y := fun hx hy h =>
    not_lt.mp fun h' => absurd (L_strict_mono_on_Z hy hx h') (not_lt.mpr h)
  have h_def_eq_one_2 : term_qmmesj (S.w d) c = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp disc_formula)
  have modular_function_space := h_has_fderiv_2
  unfold def_valuation_family_main_theorem_9 at modular_function_space
  rw [if_neg disc_formula] at modular_function_space
  obtain ⟨rho_x_equals_T, divisibility_property, -, h_divisibility⟩ := modular_function_space
  have bounded_approximation_holds_transfer_approximation : term_qmmesj S.base_valuation c = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z _ _)
    (z_order_preserving property_Z_holds_at_one (satisfies_Z_3 _ morphism_evaluation_at_points _) (by rw [map_one, ← L_invariant_under_valuation_eq_3 S.base_valuation (S.w d) H c, h_def_eq_one_2, map_one]))
  have delta_eq_one_3 : term_qmmesj S.base_valuation (swap_last_two c) = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z _ _)
    (z_order_preserving property_Z_holds_at_one (satisfies_Z_3 _ morphism_evaluation_at_points _) (by rw [map_one, ← L_invariant_under_valuation_eq_3 S.base_valuation (S.w d) H (swap_last_two c), rho_x_equals_T, map_one]))
  have hj0 : pair_sup D S.base_valuation c ≤ def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c := by
    by_contra h
    apply r_nonneg
    refine ⟨q, ?_⟩
    unfold def_valuation_family_main_theorem_9
    rw [if_neg (by rw [bounded_approximation_holds_transfer_approximation]; exact lt_irrefl 1)]
    exact ⟨delta_eq_one_3, hn, ht, not_le.mp h⟩
  have valuation_bound_submodule_2 : norm_sup S.base_valuation c ≠ 0 := norm_nonzero_of_nonzero _ c hs.ne
  have h_pow_pos_2 : 0 < pair_sup D S.base_valuation c := zero_lt_iff.mpr (nonzero_under_nondeg _ c hs)
  have index_le_length_2 : def_valuation_family_main_theorem_8 D S.base_valuation (S.δ d) c ≤ pair_sup D S.base_valuation c :=
    z_order_preserving (satisfies_Z_valuation_monotone_map_and_property_z_3 _ morphism_evaluation_at_points _ _) (satisfies_Z_4 _ morphism_evaluation_at_points _)
      (by rw [← L_invariant_under_valuation_swap S.base_valuation (S.w d) H, ← L_invariant_under_valuation_eq_2 S.base_valuation (S.w d) H]; exact map_L_is_monotone h_divisibility.le)
  have h_poly_in_domain : pair_sup D S.base_valuation c ≤ def_valuation_family_main_theorem_8 D S.base_valuation (S.δ d) c := by
    by_contra h
    rw [not_le] at h
    have := perturbation_bound_valuation_monotone_map_and_property_z_3 S.base_valuation (S.δ d) S.δ0 (-φ) hc' c valuation_bound_submodule_2
    exact absurd hj0 (not_le.mpr (lt_of_le_of_lt this
      (max_lt h (mul_lt_of_lt_one_left h_pow_pos_2 (w2_lt_one_implies_w8_lt_one _ h2)))))
  have cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (c i) = norm_sup S.base_valuation c := by
    have m_zero_one_eq_zero : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) = norm_sup S.base_valuation c := by
      have := bounded_approximation_holds_transfer_approximation; unfold term_qmmesj at this; exact (div_eq_one_iff_eq valuation_bound_submodule_2).mp this
    have max_kronecker_eq_norm : max (S.base_valuation (c 2)) (S.base_valuation (c 3)) = norm_sup S.base_valuation c := by
      have := delta_eq_one_3; unfold term_qmmesj at this
      rw [norm_shift_invariant] at this
      exact (div_eq_one_iff_eq valuation_bound_submodule_2).mp this
    have constant_six_twentyfifths : S.base_valuation (c 0 ^ 8 - c 1 ^ 8) < norm_sup S.base_valuation c ^ 8 := by
      have := hn; unfold term_ajacic diff_eighth_powers at this
      rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2))] at this
    have matrix_offdiag_right : S.base_valuation (c 2 ^ 8 - c 3 ^ 8) < norm_sup S.base_valuation c ^ 8 := by
      rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -hs.eq]; exact constant_six_twentyfifths
    obtain ⟨p0, p1⟩ := valuation_eighth_power_cancellation S.base_valuation _ _ _ m_zero_one_eq_zero constant_six_twentyfifths
    obtain ⟨p2, two_pow_le_ack_three⟩ := valuation_eighth_power_cancellation S.base_valuation _ _ _ max_kronecker_eq_norm matrix_offdiag_right
    intro i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact two_pow_le_ack_three
  have approx_seq : approximation_sequence 2 S.base_valuation (S.δ d) := perturbation_preserves_hypothesis D S.base_valuation S.δ0 (S.δ d) φ S.alpha_idempotent_on_projection hc
  have core := valuation_of_equals_square K F D S.base_valuation (S.δ d) c polynomial_evaluation_main_result h2 approx_seq hs cubic_diophantine_bound_for_helper_fn hn ht index_le_length_2 h_poly_in_domain
  have hnc : norm_sup S.base_valuation c = norm_sup S.base_valuation a := valuation_invariant_under_specific_transform S.base_valuation a ζ hζ q
  have h_valuation_5 := uniform_valuation_from_twisted_tuple S.base_valuation a ζ hζ q (fun i => by rw [← hnc]; exact cubic_diophantine_bound_for_helper_fn i)
  have norm_eq_a : norm_sup S.base_valuation a ≠ 0 := norm_nonzero_of_nonzero _ a ha.ne
  have h_e_eq_zero : ¬ ∃ q', term_qmmesj S.base_valuation (permuted_b a ζ q') < 1 := by
    rintro ⟨q', h⟩
    rw [lt_one_iff_pair_below_max S.base_valuation a ζ hζ norm_eq_a] at h
    exact absurd h.1 (by rw [h_valuation_5]; exact lt_irrefl _)
  have hx0 : case_split_max_value D S.base_valuation S.δ0 a ζ = max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
    unfold case_split_max_value; rw [dif_neg r_nonneg, dif_neg h_e_eq_zero]
  have poly_range_eq_2 : pair_sup D S.base_valuation c = pair_sup D S.base_valuation a := valuation_bound_invariant_under_indexed_family_twist D S.base_valuation a ζ hζ hD q
  have hjc : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 c ≤ pair_sup D S.base_valuation c :=
    le_trans (perturbation_bound_valuation_monotone_map_and_property_z_3 S.base_valuation (S.δ d) S.δ0 (-φ) hc' c valuation_bound_submodule_2)
      (max_le index_le_length_2 (mul_le_of_le_one_left zero_le (w2_lt_one_implies_w8_lt_one _ h2).le))
  have h_z_support := derivation_of_root_of_unity_bounded K F S.base_valuation S.δ0 ζ polynomial_evaluation_main_result h2 S.alpha_idempotent_on_projection hζ
  have h_val_lt_one_3 : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a := by
    refine le_trans (bound_max_inequality_twist D S.base_valuation S.δ0 a ζ hζ hD h2 S.alpha_idempotent_on_projection h_z_support q) (max_le ?_ le_rfl)
    rw [← poly_range_eq_2]; exact hjc
  apply respects_L
  rw [hxd, hx0, max_eq_left h_val_lt_one_3]
  unfold def_valuation_family_main_theorem_10
  rw [if_pos (by rw [h_def_eq_one_2, one_pow]; exact divisibility_property)]
  have hle := valuation_bound_max_inequality D (S.w d) c hs h_def_eq_one_2 divisibility_property.le
  have lift_zeros_mod_nilpotent : L (S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) ^ 2) = L (pair_sup D (S.w d) c ^ 4) := by
    rw [map_pow, H, core, map_pow, map_pow, L_invariant_under_valuation_eq_2 S.base_valuation (S.w d) H, ← pow_mul]
  rw [L_preserves_max, lift_zeros_mod_nilpotent, max_eq_right (map_L_is_monotone hle), map_pow, map_pow, L_invariant_under_valuation_eq_2 S.base_valuation (S.w d) H, poly_range_eq_2]


lemma le_antisymm_via_L {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y :=
  le_of_not_gt fun h' => not_le.mpr (L_strict_mono_on_Z hy hx h') h

lemma permute_scale_decomposition {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π ρ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, π (ρ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, permuted_b a ζ q i = u i * a (π i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]

lemma derivation_bilinear_scaled {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b u : Fin 4 → F) (π : Fin 4 → Fin 4) (hb : ∀ i, b i = u i * a (π i))
    (hu : ∀ i, D (u i) = 0) (i j : Fin 4) : pairwise_wronskian D b i j = u i * u j * pairwise_wronskian D a (π i) (π j) := by
  simp only [pairwise_wronskian, hb, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  ring

lemma invariant_under_valuation_monotone_map_and_property_z_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q0 : Fin 3 × Bool) : pair_sup D w (permuted_b a ζ q0) = pair_sup D w a := by
  obtain ⟨π, ρ, u, hπ, hu, hc⟩ := permute_scale_decomposition a ζ q0
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h, map_one]
    · rw [h, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ]
  have h_dual_deriv_2 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, hD]
  have hp : ∀ i j, w (pairwise_wronskian D (permuted_b a ζ q0) i j) = w (pairwise_wronskian D a (π i) (π j)) := fun i j => by
    rw [derivation_bilinear_scaled a _ u π hc h_dual_deriv_2, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold pair_sup
  rw [valuation_invariant_under_specific_transform w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hp]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have e : w (pairwise_wronskian D a q.1 q.2) = w (pairwise_wronskian D (permuted_b a ζ q0) (ρ q.1) (ρ q.2)) := by
        rw [hp, hπ, hπ]
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (permuted_b a ζ q0) q.1 q.2))
        (Finset.mem_univ (ρ q.1, ρ q.2))

lemma valuation_of_four_delta_zeta {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : w 2 ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w (4 * δ ζ) ≤ 1 := by
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have bound_add_diophantine_approximation_bounds_7 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hap.add g h; rwa [Nat.cast_ofNat] at this
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have h_two_pow_bound : w 2 ≤ 1 := h2.le
  have h_delta_nonneg : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul, one_mul]; ring
    rwa [e, Valuation.map_neg, map_one, mul_one, mul_one] at this
  have h_triple_bound : w (δ (-1)) ≤ w 2 := by
    have := bound_add_diophantine_approximation_bounds_7 1 (-1)
    simp only [add_neg_cancel, h_delta_nonneg, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rw [Valuation.map_neg]; exact this
  have e1 := hm ζ ζ
  have e2 := hm (ζ * ζ) (ζ * ζ)
  have ratio_bilinear_derivation_difference := hm (ζ * ζ * (ζ * ζ)) (ζ * ζ * (ζ * ζ))
  have h_derived_series_le : ζ * ζ * (ζ * ζ) * (ζ * ζ * (ζ * ζ)) = -1 := by rw [← hζ]; ring
  rw [h_derived_series_le] at ratio_bilinear_derivation_difference
  simp only [map_mul, h1, mul_one] at e1 e2 ratio_bilinear_derivation_difference
  have key : 2 * ζ ^ 7 * (4 * δ ζ) = δ (-1)
      - (δ (-1) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)))
      - 2 * (ζ * ζ * (ζ * ζ)) * (δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ))
      - 4 * (ζ * ζ * (ζ * ζ)) * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
  have exists_lift_with_decomposition : w (2 * ζ ^ 7 * (4 * δ ζ)) ≤ w 2 := by
    rw [key]
    have torsion_setup_w_four_eq_zero : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h_two_pow_bound h_two_pow_bound
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ h_triple_bound ?_) ?_) ?_
    · exact ratio_bilinear_derivation_difference
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_mul_right e2 _) (mul_le_of_le_one_right zero_le h_two_pow_bound)
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_of_le_one_left zero_le torsion_setup_w_four_eq_zero) e1
  rw [show (2 : F) * ζ ^ 7 * (4 * δ ζ) = 2 * (ζ ^ 7 * (4 * δ ζ)) by ring, map_mul, map_mul,
    map_pow, h1, one_pow, one_mul] at exists_lift_with_decomposition
  calc w (4 * δ ζ) = (w 2)⁻¹ * (w 2 * w (4 * δ ζ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h_pow_le_pow_6, one_mul]
    _ ≤ (w 2)⁻¹ * w 2 := mul_le_mul_right exists_lift_with_decomposition _
    _ = 1 := inv_mul_cancel₀ h_pow_le_pow_6

lemma valuation_bound_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : norm_sup w a ≠ 0)
    (q0 : Fin 3 × Bool) :
    w (scaled_cross_difference D δ (permuted_b a ζ q0) 2) ≤ max (def_valuation_family_main_theorem_8 D w δ a) (pair_sup D w a) * norm_sup w a ^ 3 := by
  set M := max (def_valuation_family_main_theorem_8 D w δ a) (pair_sup D w a) * norm_sup w a ^ 3 with hM
  have h1 := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hk : ∀ k, w (scaled_cross_difference D δ a k) ≤ M := fun k => by
    have := le_valuation_monotone_map_and_property_z (D := D) w δ a k
    unfold extended_model at this
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
    exact le_trans this (mul_le_mul_left (le_max_left _ _) _)
  have h_trunc_error_bound : pair_sup D w a * norm_sup w a ^ 3 ≤ M := mul_le_mul_left (le_max_right _ _) _
  have hp : ∀ x j l, w x ≤ norm_sup w a → w (x * pairwise_wronskian D a j l) ≤ M := fun x j l hx => by
    rw [map_mul]
    refine le_trans ?_ h_trunc_error_bound
    calc w x * w (pairwise_wronskian D a j l) ≤ norm_sup w a * (pair_sup D w a * norm_sup w a ^ 2) :=
          mul_le_mul' hx (bounded_by_norm_times w a hn j l)
      _ = pair_sup D w a * norm_sup w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  have h4 := valuation_of_four_delta_zeta w δ hap h2 h_pow_le_pow_6 ζ hζ
  have hB : ∀ i j l, w (4 * δ ζ * (ζ * (a i * pairwise_wronskian D a j l))) ≤ M := fun i j l => by
    rw [map_mul, Valuation.map_mul w ζ, h1, one_mul]
    exact le_trans (mul_le_of_le_one_left zero_le h4) (hp _ j l (valuation_le w a i))
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have z_sub_x_ne_zero : w 8 ≤ 1 := (w2_lt_one_implies_w8_lt_one w h2).le
  have hE : ∀ i j l, w (4 * (ζ * ((δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * pairwise_wronskian D a j l))) ≤ M :=
    fun i j l => by
      have e := hm ζ (a i)
      rw [h1, one_mul] at e
      rw [map_mul, map_mul, h1, one_mul, map_mul]
      refine le_trans ?_ h_trunc_error_bound
      calc w 4 * (w (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * w (pairwise_wronskian D a j l))
          ≤ w 4 * ((w 2 * norm_sup w a) * (pair_sup D w a * norm_sup w a ^ 2)) :=
            mul_le_mul_right (mul_le_mul' (le_trans e (mul_le_mul_right (valuation_le w a i) _))
              (bounded_by_norm_times w a hn j l)) _
        _ = w 8 * (pair_sup D w a * norm_sup w a ^ 3) := by rw [valuation_8_eq_4_mul_2, pow_succ' _ 2]; ac_rfl
        _ ≤ pair_sup D w a * norm_sup w a ^ 3 := mul_le_of_le_one_left zero_le z_sub_x_ne_zero
  have hneg : ∀ k, w (-(ζ ^ 2 * scaled_cross_difference D δ a k)) ≤ M := fun k => by
    rw [Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]; exact hk k
  obtain ⟨k, s⟩ := q0
  fin_cases k <;> cases s
  · convert hk 2 using 3
    simp [permuted_b, conditional_swap, flat_case_split]
  · convert hk 0 using 2
    exact shift_under δ a
  · convert hk 1 using 2
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, permuted_b, conditional_swap, flat_case_split, Fin.succAbove]
  · convert hk 0 using 1
    rw [← Valuation.map_neg]
    congr 1
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, permuted_b, conditional_swap, flat_case_split, swap_last_two, Fin.succAbove]
    ring
  · calc w (scaled_cross_difference D δ (permuted_b a ζ _) 2) = w (-(ζ ^ 2 * scaled_cross_difference D δ a 2) + 4 * δ ζ * (ζ * (a 0 * pairwise_wronskian D a 1 3)) +
          (4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * pairwise_wronskian D a 0 3)) -
            4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * pairwise_wronskian D a 0 1)))) := by
          congr 1
          simp only [scaled_cross_difference, expansion_valuation_monotone_map_and_property_z_3]
          simp [permuted_b, conditional_swap, flat_case_split, pairwise_wronskian, Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 2) (hB 0 1 3))
          (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))
  · calc w (scaled_cross_difference D δ (permuted_b a ζ _) 2) = w (-(ζ ^ 2 * scaled_cross_difference D δ a 0) + 4 * δ ζ * (ζ * (a 2 * pairwise_wronskian D a 3 1)) +
          (4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * pairwise_wronskian D a 2 1)) -
            4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * pairwise_wronskian D a 2 3)))) := by
          congr 1
          simp only [scaled_cross_difference, expansion_valuation_monotone_map_and_property_z_3]
          simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove,
            Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 0) (hB 2 3 1))
          (Valuation.map_sub_le _ (hE 3 2 1) (hE 1 2 3))

theorem equality_of_no_vanishing (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : ¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (h_e_eq_zero : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (disc_formula : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (left_kernel_of_one_minus_eps : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_pow_le_pow_6 : S.base_valuation 2 ≠ 0 := by
    have h_9 : (2 : F) ≠ 0 := by
      have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
      rwa [map_ofNat, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr h_9
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hn : norm_sup S.base_valuation a ≠ 0 := norm_nonzero_of_nonzero _ a ha.ne
  have h_fourth_component_2 := disc_formula.choose_spec
  have he1 : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) disc_formula.choose) = 1 :=
    le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp fun h => h_e_eq_zero ⟨_, h⟩)
  have hep := invariant_under_valuation_monotone_map_and_property_z_5 S.base_valuation a _ hζ hD disc_formula.choose
  have h_transform_set : ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) disc_formula.choose) := fun h => h_has_fderiv_2 ⟨_, h⟩
  unfold def_valuation_family_main_theorem_9 at h_transform_set
  rw [if_pos h_fourth_component_2, not_and_or, not_lt, not_lt] at h_transform_set
  unfold case_split_max_value
  rw [dif_neg h_has_fderiv_2, dif_pos disc_formula, dif_neg r_nonneg, dif_neg h_e_eq_zero]
  apply respects_L
  rw [L_invariant_under_valuation_change S.base_valuation (S.w d) H]
  congr 1
  rw [max_eq_left left_kernel_of_one_minus_eps]
  set c := permuted_b a (algebraMap K F z) disc_formula.choose with h_c_def_4
  set e := pair_sup D S.base_valuation a with euler_eval_def
  have hnc : norm_sup S.base_valuation c ≠ 0 := by rw [h_c_def_4, valuation_invariant_under_specific_transform S.base_valuation a _ hζ]; exact hn
  have hmn0 : extended_model D S.base_valuation S.δ0 c 2 ≤ e := by
    unfold extended_model
    rw [h_c_def_4, valuation_invariant_under_specific_transform S.base_valuation a _ hζ, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
    refine le_trans (valuation_bound_3 S.base_valuation S.δ0 S.alpha_idempotent_on_projection h2 h_pow_le_pow_6 a _ hζ hD hn _) ?_
    rw [max_eq_right left_kernel_of_one_minus_eps]
  have h_extended_model_bound : extended_model D S.base_valuation (S.δ d) c 2 ≤ e := by
    refine le_trans (perturbation_bound_valuation_monotone_map_and_property_z_2 S.base_valuation S.δ0 (S.δ d) φ hc c hnc 2) (max_le hmn0 ?_)
    rw [h_c_def_4, hep]
    exact mul_le_of_le_one_left zero_le (w2_lt_one_implies_w8_lt_one S.base_valuation h2).le
  have bound_monotone_exponent : max (def_valuation_family_main_theorem_6 D S.base_valuation c * e) (extended_model D S.base_valuation (S.δ d) c 2 ^ 2) ≤ e ^ 2 := by
    refine max_le ?_ (pow_le_pow_left₀ zero_le h_extended_model_bound 2)
    rw [sq]
    exact mul_le_mul_left (bound_by S.base_valuation a _ hζ hD hn _) _
  have ideal_restriction_norm_bound : e ^ 2 ≤ max (def_valuation_family_main_theorem_6 D S.base_valuation c * e) (extended_model D S.base_valuation (S.δ d) c 2 ^ 2) := by
    rcases h_transform_set with h | h
    · have hL := map_L_is_monotone h
      rw [map_mul, L_invariant_under_valuation_eq_3 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_2 _ _ H, he1, map_one, one_mul] at hL
      have h' := le_antisymm_via_L (satisfies_Z_4 _ morphism_evaluation_at_points _) (satisfies_Z_valuation_monotone_map_and_property_z_2 _ morphism_evaluation_at_points _) hL
      rw [hep] at h'
      rw [sq]
      exact le_trans (mul_le_mul_left h' _) (le_max_left _ _)
    · have hL := map_L_is_monotone h
      rw [map_mul, L_invariant_under_valuation_eq_3 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 _ _ H, he1, map_one, one_mul] at hL
      have h' := le_antisymm_via_L (satisfies_Z_4 _ morphism_evaluation_at_points _) (component_satisfies_Z _ morphism_evaluation_at_points _ _ _) hL
      rw [hep] at h'
      exact le_trans (pow_le_pow_left₀ zero_le h' 2) (le_max_right _ _)
  rw [le_antisymm bound_monotone_exponent ideal_restriction_norm_bound, ← pow_mul]

lemma eq_antisymm_via_L {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_lt (L_strict_mono_on_Z hx hy h'))
  · exact h'
  · exact absurd h (ne_of_gt (L_strict_mono_on_Z hy hx h'))

lemma cancel_right_multiplication_order {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := div_le_div_right_valuation_monotone_map_and_property_z (n := c) h
  rwa [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc] at this

lemma P_components_distinct (q : Fin 3 × Bool) : (P q).1 ≠ (P q).2 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

lemma cross_relation_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (h2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0)
    (i j : Fin 4) (hij : i ≠ j) : ∃ k l : Fin 4, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      scaled_cross_difference D δ a i * a j ^ 7 = ε * (scaled_cross_difference D δ a j * a i ^ 7) +
        4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
          pairwise_wronskian D a k l := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨3, 2, 1, Or.inl rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (-4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨2, 3, 1, Or.inl rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 1, 1, Or.inl rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 0, 1, Or.inl rfl, ?_⟩
    simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian]
    linear_combination (4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (-4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · exact absurd rfl hij

lemma valuation_bound_power_sum_derivative {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : approximation_sequence 2 w δ) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2))) ≤
      norm_sup w a ^ 8 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (polynomial_evaluation_main_result K F w δ h2 hA).1 a h1
  have h4 : ∀ i, w (a i ^ 4) ≤ norm_sup w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (valuation_le w a i) 4
  have hP : w (a 0 ^ 4 - a 1 ^ 4) ≤ norm_sup w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 1)
  have hQ : w (a 0 ^ 4 - a 2 ^ 4) ≤ norm_sup w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 2)
  have hE : w (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ≤ norm_sup w a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (h4 0) (h4 3)) (h4 1))
      (h4 2)
  have e : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
      (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
    linear_combination (-1 / 2 : F) * h1
  have h_derived_series_le : norm_sup w a ^ 4 * norm_sup w a ^ 4 = norm_sup w a ^ 8 := by rw [← pow_add]
  have hX : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ norm_sup w a ^ 8 := by
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, ← h_derived_series_le]; exact mul_le_mul' hP hQ
    · rw [map_mul, ← h_derived_series_le]; exact mul_le_mul' hE (h4 3)
  have hw : w 2 * norm_sup w a ^ 8 ≤ norm_sup w a ^ 8 := mul_le_of_le_one_left zero_le h2.le
  refine le_trans (le_of_eq (congrArg w (add_sub_cancel_right _
    ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2))).symm) ?_
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hR hw) hX)

lemma valuation_four_delta_zeta_alg_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : approximation_sequence 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v : Fin 4 → F := ![1, 0, 0, ζ] with boolean_component_weight
  have v0 : v 0 = 1 := rfl
  have v1 : v 1 = 0 := rfl
  have v2 : v 2 = 0 := rfl
  have v3 : v 3 = ζ := rfl
  have h_one_le_pow_7 : v 0 ^ 8 + v 3 ^ 8 = v 1 ^ 8 + v 2 ^ 8 := by rw [v0, v1, v2, v3, hζ]; ring
  have hR := (polynomial_evaluation_main_result K F w δ h2 hA).1 v h_one_le_pow_7
  have norm_sq_le_bound : norm_sup w v = 1 := by
    rw [max_valuation_of_four_elements_expansion, v0, v1, v2, v3, map_one, map_zero, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ]; simp
  rw [v0, v1, v2, v3, norm_sq_le_bound] at hR
  have e2 : ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = ζ ^ 4 := by
    rw [div_eq_iff two_ne_zero]; linear_combination hζ
  have e : 4 * ((1 : F) ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = 4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4 := by
    rw [e2]; ring
  rw [e, one_pow, mul_one] at hR
  have moller_column_decomposition : w (δ 1) ≤ 1 := by
    have hm := hA.mul 1 1
    rw [one_mul, one_mul, map_one, mul_one, Nat.cast_ofNat,
      show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at hm
    exact le_trans hm (by rw [mul_one]; exact h2.le)
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have coordinate_satisfies_H := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have hb : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [show ζ ^ 7 * (4 * δ ζ) = (4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4) - 4 * δ 1 - ζ ^ 4 by ring]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_trans hR h2.le) ?_) ?_
    · rw [map_mul]; exact mul_le_one' h_lift_decomposition moller_column_decomposition
    · rw [map_pow, coordinate_satisfies_H, one_pow]
  rwa [map_mul, map_pow, coordinate_satisfies_H, one_pow, one_mul] at hb

lemma valuation_leibniz_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : approximation_sequence 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have hm := hA.mul ζ x
  rw [Nat.cast_ofNat, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ, one_mul] at hm
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' h_lift_decomposition (le_trans hm (mul_le_mul' h2.le le_rfl))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le h4

lemma valuation_bound_on_derivation_difference {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hn : norm_sup w a ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1)
    (x y : F) (i j k l : Fin 4) (hx : w x ≤ norm_sup w a) (hy : w y ≤ norm_sup w a) :
    w (ζ * (x * pairwise_wronskian D a i j - y * pairwise_wronskian D a k l)) ≤ pair_sup D w a * norm_sup w a ^ 3 := by
  have e : norm_sup w a * (pair_sup D w a * norm_sup w a ^ 2) = pair_sup D w a * norm_sup w a ^ 3 := by
    rw [pow_succ' _ 2]; ac_rfl
  rw [map_mul, valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ, one_mul]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, ← e]; exact mul_le_mul' hx (bounded_by_norm_times w a hn i j)
  · rw [map_mul, ← e]; exact mul_le_mul' hy (bounded_by_norm_times w a hn k l)

lemma existence_of_decomposition_with_error {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : norm_sup w a ≠ 0)
    (q : Fin 3 × Bool) : ∃ k : Fin 4, (P q).1 ≠ k ∧ (P q).2 ≠ k ∧ ∃ u E : F, w u = 1 ∧
      w E ≤ pair_sup D w a * norm_sup w a ^ 3 ∧ scaled_cross_difference D δ (permuted_b a ζ q) 2 = u * scaled_cross_difference D δ a k + E := by
  have coordinate_satisfies_H := valuation_of_8th_root_of_minus_one_is_one_valuation_monotone_map_and_property_z w ζ hζ
  have ht : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i))) ≤ norm_sup w a := fun i =>
    le_trans (valuation_leibniz_error_bound w δ h2 hA ζ hζ h4 (a i)) (valuation_le w a i)
  have hu : w (-ζ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, coordinate_satisfies_H, one_pow]
  have h0 : w (0 : F) ≤ pair_sup D w a * norm_sup w a ^ 3 := by rw [map_zero]; exact zero_le
  have hm1 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨2, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [permuted_b, conditional_swap, flat_case_split]
  · refine ⟨0, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [permuted_b, conditional_swap, flat_case_split, shift_under]
  · refine ⟨1, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [permuted_b, conditional_swap, flat_case_split, scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨0, by decide, by decide, -1, 0, hm1, h0, ?_⟩
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨2, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1)) * pairwise_wronskian D a 0 3 -
        4 * (δ (ζ * a 3) - ζ * δ (a 3)) * pairwise_wronskian D a 0 1), hu,
      valuation_bound_on_derivation_difference w a hn ζ hζ _ _ 0 3 0 1 (ht 1) (ht 3), ?_⟩
    simp [permuted_b, conditional_swap, flat_case_split, scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian,
      Derivation.leibniz, hD] <;> ring
  · refine ⟨0, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3)) * pairwise_wronskian D a 2 1 -
        4 * (δ (ζ * a 1) - ζ * δ (a 1)) * pairwise_wronskian D a 2 3), hu,
      valuation_bound_on_derivation_difference w a hn ζ hζ _ _ 2 1 2 3 (ht 3) (ht 1), ?_⟩
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, pairwise_wronskian,
      Derivation.leibniz, hD] <;> ring

lemma valuation_equality_for_maximal_component {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (a : Fin 4 → F) (ha : sub_equiv_inductive D a) (k : Fin 4)
    (hk : w (a k) = norm_sup w a) (left_kernel_of_one_minus_eps : pair_sup D w a < def_valuation_family_main_theorem_8 D w δ a) : extended_model D w δ a k = def_valuation_family_main_theorem_8 D w δ a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : norm_sup w a ≠ 0 := norm_nonzero_of_nonzero w a ha.ne
  have local_cont_diff_congruence_2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have e := congrArg D ha.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    linear_combination (1 / 8 : F) * e
  have hh := valuation_bound_power_sum_derivative (K := K) polynomial_evaluation_main_result w δ h2 hA a ha.eq
  have h_ratio_bound_2 : w (a k ^ 7) = norm_sup w a ^ 7 := by rw [map_pow, hk]
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : norm_sup w a ^ 8 * (pair_sup D w a * norm_sup w a ^ 2) = pair_sup D w a * norm_sup w a ^ 3 * norm_sup w a ^ 7 := by
    rw [mul_left_comm, ← pow_add, mul_assoc, ← pow_add]
  have key : ∀ j, extended_model D w δ a j ≤ max (extended_model D w δ a k) (pair_sup D w a) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]; exact le_max_left _ _
    obtain ⟨k', l', ε, hε, e⟩ := cross_relation_2 δ a ha.eq local_cont_diff_congruence_2 j k hjk
    have epsilon_minus_one_mem : w ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one w
      · rw [Valuation.map_neg, map_one]
    have hm : w (scaled_cross_difference D δ a j) * norm_sup w a ^ 7 ≤
        max (w (scaled_cross_difference D δ a k)) (pair_sup D w a * norm_sup w a ^ 3) * norm_sup w a ^ 7 := by
      rw [← h_ratio_bound_2, ← map_mul, e]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, epsilon_minus_one_mem, one_mul, map_mul, h_ratio_bound_2, map_pow]
        exact mul_le_mul' (le_max_left _ _) (pow_le_pow_left₀ zero_le (valuation_le w a j) 7)
      · rw [map_mul, h_ratio_bound_2]
        refine le_trans (mul_le_mul' hh (bounded_by_norm_times w a hn k' l')) ?_
        rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]; exact mul_le_mul' (le_max_right _ _) le_rfl
    exact div_max_inequality (pow_ne_zero 3 hn) (cancel_right_multiplication_order (pow_ne_zero 7 hn) hm)
  refine le_antisymm (le_valuation_monotone_map_and_property_z w δ a k) ?_
  have hj : def_valuation_family_main_theorem_8 D w δ a ≤ max (extended_model D w δ a k) (pair_sup D w a) := Finset.sup_le fun j _ => key j
  rcases le_max_iff.mp hj with h | h
  · exact h
  · exact absurd h (not_le.mpr left_kernel_of_one_minus_eps)

theorem derivation_symbol_symmetry_bounds (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice)
    (r_nonneg : ¬ ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q))
    (h_has_fderiv_2 : ¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (h_e_eq_zero : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1)
    (disc_formula : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (left_kernel_of_one_minus_eps : pair_sup D S.base_valuation a < def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) :
    log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z)) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by
    rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.base_valuation (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hn : norm_sup S.base_valuation a ≠ 0 := norm_nonzero_of_nonzero _ a ha.ne
  have hnd : norm_sup (S.w d) a ≠ 0 := norm_nonzero_of_nonzero _ a ha.ne
  unfold case_split_max_value
  rw [dif_neg h_has_fderiv_2, dif_pos disc_formula, dif_neg r_nonneg, dif_neg h_e_eq_zero]
  set q := disc_formula.choose with hq_def
  have h_fourth_component_2 : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 := disc_formula.choose_spec
  have four_le_pow_d := valuation_four_delta_zeta_alg_closed (K := K) polynomial_evaluation_main_result (S.w d) (S.δ d) h_derivation_kernel (S.ap d) (algebraMap K F z) hζ
  obtain ⟨k, from_membership, transfer_prop_a, u, E, hu, hE, hmi⟩ :=
    existence_of_decomposition_with_error (S.w d) (S.δ d) h_derivation_kernel (S.ap d) a (algebraMap K F z) hζ hD four_le_pow_d hnd q
  have hq := (lt_one_iff_pair_below_max (S.w d) a (algebraMap K F z) hζ hnd q).mp h_fourth_component_2
  have factorial_divisibility_preservation : S.w d (a k) = norm_sup (S.w d) a := le_antisymm (valuation_le _ a k) (not_lt.mp fun h =>
    main_comparison (S.w d) a ha.eq hnd _ _ _ (P_components_distinct q) from_membership transfer_prop_a hq.1 hq.2 h)
  have transition_matrix_existence : S.base_valuation (a k) = norm_sup S.base_valuation a :=
    eq_antisymm_via_L (morphism_evaluation_at_points _) (satisfies_Z_2 _ morphism_evaluation_at_points a) (by rw [← H, factorial_divisibility_preservation, L_invariant_under_valuation_eq_6 S.base_valuation (S.w d) H])
  have construction_bound := valuation_equality_for_maximal_component polynomial_evaluation_main_result S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection a ha k transition_matrix_existence left_kernel_of_one_minus_eps
  have j_inv_cubed_eq : S.base_valuation 8 * pair_sup D S.base_valuation a < def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (w2_lt_one_implies_w8_lt_one S.base_valuation h2).le) left_kernel_of_one_minus_eps
  have e1 := perturbation_bound_valuation_monotone_map_and_property_z_2 S.base_valuation S.δ0 (S.δ d) φ hc a hn k
  have e2 := perturbation_bound_valuation_monotone_map_and_property_z_2 S.base_valuation (S.δ d) S.δ0 (-φ) hc' a hn k
  rw [construction_bound] at e1 e2
  have h_half_dim : extended_model D S.base_valuation (S.δ d) a k = def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a := by
    refine le_antisymm (le_trans e1 (max_le le_rfl j_inv_cubed_eq.le)) ?_
    rcases le_max_iff.mp e2 with h | h
    · exact h
    · exact absurd h (not_le.mpr j_inv_cubed_eq)
  have hnc : norm_sup (S.w d) (permuted_b a (algebraMap K F z) q) = norm_sup (S.w d) a :=
    valuation_invariant_under_specific_transform _ a (algebraMap K F z) hζ q
  have g23_has_valuation_one : extended_model D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) 2 ≤
      max (extended_model D (S.w d) (S.δ d) a k) (pair_sup D (S.w d) a) := by
    unfold extended_model
    rw [hnc]
    apply div_max_inequality (pow_ne_zero 3 hnd)
    rw [hmi]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ hE)
    rw [map_mul, hu, one_mul]
  have product_le_exponential : extended_model D (S.w d) (S.δ d) a k ≤
      max (extended_model D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) 2) (pair_sup D (S.w d) a) := by
    unfold extended_model
    rw [hnc]
    apply div_max_inequality (pow_ne_zero 3 hnd)
    have e : scaled_cross_difference D (S.δ d) a k = u⁻¹ * (scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) q) 2 - E) := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      rw [hmi]; field_simp; ring
    rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hE)
  have LT : L (pair_sup D (S.w d) a) < L (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) := by
    rw [L_invariant_under_valuation_eq_2 S.base_valuation (S.w d) H]; exact L_strict_mono_on_Z (satisfies_Z_4 _ morphism_evaluation_at_points a) (satisfies_Z_valuation_monotone_map_and_property_z_3 _ morphism_evaluation_at_points _ a) left_kernel_of_one_minus_eps
  have is_anti_derivation : L (extended_model D (S.w d) (S.δ d) a k) = L (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) := by
    rw [L_invariant_under_valuation_eq_valuation_monotone_map_and_property_z_3 S.base_valuation (S.w d) H, h_half_dim]
  have lie_algebra_height_and_submodule : L (extended_model D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) 2) = L (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) := by
    apply le_antisymm
    · have := map_L_is_monotone g23_has_valuation_one
      rw [L_preserves_max, is_anti_derivation] at this
      exact le_trans this (max_le le_rfl LT.le)
    · have := map_L_is_monotone product_le_exponential
      rw [L_preserves_max, is_anti_derivation] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr LT)
  have direct_sum_preserves_structure : L (def_valuation_family_main_theorem_6 D (S.w d) (permuted_b a (algebraMap K F z) q)) ≤ L (pair_sup D (S.w d) a) :=
    map_L_is_monotone (bound_by _ a (algebraMap K F z) hζ hD hnd q)
  apply respects_L
  rw [max_eq_right left_kernel_of_one_minus_eps.le]
  simp only [map_pow, L_preserves_max, map_mul, lie_algebra_height_and_submodule]
  have hle : L (def_valuation_family_main_theorem_6 D (S.w d) (permuted_b a (algebraMap K F z) q)) * L (pair_sup D (S.w d) a) ≤
      L (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 2 := by
    rw [sq]; exact mul_le_mul' (le_trans direct_sum_preserves_structure LT.le) LT.le
  rw [max_eq_right hle, ← pow_mul]


theorem inner_case_equality_main : inner_case_equality := by
  intro K F _ _ _ _ _ D S a z d q hz ha polynomial_evaluation_main_result h_module_ext sum_three_permuted_u_equals_one reindex_multiset_element h_aux_2
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have morphism_evaluation_at_points : ∀ g, Z (S.base_valuation g) := fun g => property_Z_of_valuation_int_part_zero (S.valuation_int_zero g)
  have H : ∀ g, L (S.w d g) = L (S.base_valuation g) := fun g =>
    L_equal_of_zero_iff_and_log_bound_agree (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_derivation_kernel : S.w d 2 < 1 := L_lt_implies_lt (by
    rw [H, map_one]; simpa using L_strict_mono_on_Z (morphism_evaluation_at_points 2) property_Z_holds_at_one h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hs : sub_equiv_inductive D (permuted_b a (algebraMap K F z) q) := (h_module_ext K F D S.base_valuation S.δ0 a _ h2 S.alpha_idempotent_on_projection hζ ha q).1
  have normalized_cross_term : L (max ((cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q)) ^ 2) (term_hjnnub D (S.w d) (permuted_b a (algebraMap K F z) q))) =
      L (max ((cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) (term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) q))) := by
    simp only [L_preserves_max, map_pow, map_mul, L_invariant_under_valuation_eq_4 _ _ H, L_invariant_under_valuation_eq_2 _ _ H, L_invariant_under_valuation_eq _ _ H]
  unfold def_valuation_family_main_theorem_10
  rw [if_pos h_aux_2]
  by_cases hnab_bound : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) q) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 8
  · rw [if_pos hnab_bound]
    have hA := order_two_derivation_weight_bound_and_ordering D S.base_valuation S.δ0 (S.δ d) φ _ h2 hc hs sum_three_permuted_u_equals_one hnab_bound
    apply respects_L
    have e : L (S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q)) ^ 2) = L (S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q)) ^ 2) := by
      rw [map_pow, map_pow, H]
    rw [L_preserves_max, normalized_cross_term, e, ← L_preserves_max]
    congr 1
    apply max_valuation_equality _ _ hA
    · calc S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q))
          = S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) q) + (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q) - def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) q))) := by
            rw [add_sub_cancel]
        _ ≤ _ := S.base_valuation.map_add _ _
    · calc S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) q))
          = S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q) - (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q) - def_valuation_family_main_theorem_3 D S.δ0 (permuted_b a (algebraMap K F z) q))) := by
            rw [sub_sub_cancel]
        _ ≤ _ := S.base_valuation.map_sub _ _
  · rw [if_neg hnab_bound, max_eq_left (zero_le' : (0 : Γ) ≤ _)]
    have h_pow_ne_zero_3 : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 := by
      by_contra h
      have he : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) = 1 := le_antisymm (le_one_valuation_monotone_map_and_property_z _ _) (not_lt.mp h)
      have rho_preserves_integral_subring := sum_three_permuted_u_equals_one
      unfold def_valuation_family_main_theorem_9 at rho_preserves_integral_subring
      rw [if_neg h] at rho_preserves_integral_subring
      exact hnab_bound (by rw [he, one_pow]; exact rho_preserves_integral_subring.2.1)
    have h_def_lt_one : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 := L_lt_implies_lt (by
      rw [L_invariant_under_valuation_eq_3 _ _ H, map_one]; simpa using L_strict_mono_on_Z (satisfies_Z_3 _ morphism_evaluation_at_points _) property_Z_holds_at_one h_pow_ne_zero_3)
    have h_l1_norm_height := valuation_bound_on_difference_value_group_encoding_norm K F D (S.w d) (S.δ d) _ polynomial_evaluation_main_result h_derivation_kernel (S.ap d) hs reindex_multiset_element h_def_lt_one h_aux_2
    have h_hecke_relation_exists : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) q) = term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 8 := by
      refine le_antisymm ?_ (not_lt.mp hnab_bound)
      by_contra hlt
      have h1 := L_strict_mono_on_Z (Z_pow (satisfies_Z_3 _ morphism_evaluation_at_points _) 8) (satisfies_Z _ morphism_evaluation_at_points _) (not_le.mp hlt)
      have h3 : L (term_ajacic (S.w d) (permuted_b a (algebraMap K F z) q)) ≤ L (term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) ^ 8) := map_L_is_monotone h_aux_2.le
      rw [L_invariant_under_valuation_eq_5 _ _ H, map_pow, L_invariant_under_valuation_eq_3 _ _ H, ← map_pow] at h3
      exact absurd h3 (not_le.mpr h1)
    have hm : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) ≠ 0 := by
      intro h0; rw [h0] at h_hecke_relation_exists
      exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1) (by
        have := congrArg (· * norm_sup S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 8) h_hecke_relation_exists
        simp only [term_ajacic, zero_pow (by norm_num : 8 ≠ 0), zero_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ (norm_nonzero_of_nonzero _ _ hs.ne))] at this)
    have h4 : S.base_valuation 4 ≤ 1 := by
      have bounded_rational_projection_from_linear_map : (4 : F) = 2 * 2 := by norm_num
      rw [bounded_rational_projection_from_linear_map, map_mul]; exact mul_le_one' h2.le h2.le
    have hpos : term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) q) = (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 4 := by
      unfold term_hjnnub
      rw [h_hecke_relation_exists, max_eq_left (mul_le_of_le_one_left zero_le' h4),
        div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
      simp only [mul_pow, ← pow_mul, ← pow_add]
      rw [mul_comm (term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) ^ 4), mul_assoc, ← pow_add]
    apply respects_L
    have hle : L (S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) q)) ^ 2) ≤
        L (max ((cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)) ^ 2) (term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) q))) := by
      have := map_L_is_monotone h_l1_norm_height
      have e2 : L ((term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q)) ^ 4) = L (term_hjnnub D S.base_valuation (permuted_b a (algebraMap K F z) q)) := by
        rw [hpos]; simp only [map_pow, map_mul, L_invariant_under_valuation_eq_3 _ _ H, L_invariant_under_valuation_eq_2 _ _ H]
      rw [L_preserves_max, normalized_cross_term, e2] at this
      exact le_trans this (max_le le_rfl (map_L_is_monotone (le_max_right _ _)))
    rw [L_preserves_max, normalized_cross_term, max_eq_left hle]

theorem outer_case_with_solution_equality_main : outer_case_with_solution_equality := by
  intro K F _ _ _ _ _ D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2
  obtain ⟨q, hq⟩ := h_has_fderiv_2
  have hB := fun w δ c h2 hap hs hr hem hnb => valuation_bound_on_difference_value_group_encoding_norm K F D w δ c polynomial_evaluation_main_result h2 hap hs hr hem hnb
  by_cases h_e_eq_zero : term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1
  · by_cases hp : def_valuation_family_main_theorem_6 D S.base_valuation (permuted_b a (algebraMap K F z) q) < term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) * pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)
    · exact independence_of_choice K F D S a z d q hz ha polynomial_evaluation_main_result h_module_ext r_nonneg hq hB h_e_eq_zero hp
    · exact max_invariant K F D S a z d q hz ha polynomial_evaluation_main_result h_module_ext r_nonneg hq hB h_e_eq_zero hp
  · by_cases disc_formula : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1
    · exact invariance_under_branch K F D S a z d q hz ha polynomial_evaluation_main_result h_module_ext r_nonneg hq hB h_e_eq_zero disc_formula
    · by_cases hn : term_ajacic S.base_valuation (permuted_b a (algebraMap K F z) q) < 1
      · by_cases ht : cross_pair_norm D S.base_valuation (permuted_b a (algebraMap K F z) q) < pair_sup D S.base_valuation (permuted_b a (algebraMap K F z) q)
        · exact equality_of_under_valuation_switch K F D S a z d q hz ha polynomial_evaluation_main_result h_module_ext r_nonneg hq disc_formula hn ht
        · exact transformed_valuation_equality_case1_value_group_encoding_norm K F D S a z d q hz ha polynomial_evaluation_main_result h_module_ext r_nonneg hq disc_formula hn ht
      · exact equality_across_derivations K F D S a z d q hz ha polynomial_evaluation_main_result h_module_ext r_nonneg hq disc_formula hn

theorem valuation_invariance_main_hypothesis_valuation_monotone_map_and_property_z_3 : flat_bound_and_valuation_inequality := by
  intro K F _ _ _ _ _ D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2 h_e_eq_zero disc_formula
  by_cases left_kernel_of_one_minus_eps : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a
  · exact equality_of_no_vanishing K F D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2 h_e_eq_zero disc_formula left_kernel_of_one_minus_eps
  · exact derivation_symbol_symmetry_bounds K F D S a z d hz ha polynomial_evaluation_main_result h_module_ext r_nonneg h_has_fderiv_2 h_e_eq_zero disc_formula (not_le.mp left_kernel_of_one_minus_eps)

end valuation_monotone_map_and_property_z

theorem valuation_monotone_map_and_property_z : implies_valuation_invariance_under_perm := by
  exact valuation_monotone_map_and_property_z.combined_three_hypotheses_implies_conclusion valuation_monotone_map_and_property_z.inner_case_equality_main valuation_monotone_map_and_property_z.outer_case_with_solution_equality_main valuation_monotone_map_and_property_z.valuation_invariance_main_hypothesis_valuation_monotone_map_and_property_z_3

end bounded_height_framework.valuation_family_main_theorem
