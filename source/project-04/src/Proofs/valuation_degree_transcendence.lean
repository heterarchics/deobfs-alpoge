import Mathlib

namespace E291425
open IntermediateField WithZero
noncomputable section

class transcendental_extension_class_derivation_conductor_valuation (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Prop where
  out : ∃ t : Φ, Transcendental k t ∧ FiniteDimensional k⟮t⟯ Φ

@[ext] structure surjective_valuation_structure (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] where
  val : Valuation Φ ℤᵐ⁰
  surj : Function.Surjective val
  const : ∀ c : k, c ≠ 0 → val (algebraMap k Φ c) = 1

def max_fiber_cardinality (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] (u : Φ) : ℕ := Module.finrank k⟮u⟯ Φ

def rank_in_subset {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] (φ : E →ₐ[k] L) : ℕ :=
  Module.finrank φ.fieldRange L

variable {k Φ : Type} [Field k] [Field Φ] [Algebra k Φ]

namespace surjective_valuation_structure
variable (v : surjective_valuation_structure k Φ)

def to_fin_conversion (u : Φ) : ℤ := -log (v.val u)

def valuation_bound_by_exp (u : Φ) (n : ℤ) : Prop := v.val u ≤ exp (-n)

def pair_AD_satisfies : Φ := (v.surj (exp (-1))).choose

theorem valuation_of_preimage_eq_exp_neg_one : v.val v.pair_AD_satisfies = exp (-1) := (v.surj (exp (-1))).choose_spec
theorem preimage_of_exp_neg_one_ne_zero : v.pair_AD_satisfies ≠ 0 := fun h => by
  have := v.valuation_of_preimage_eq_exp_neg_one
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm
@[simp] theorem log_valuation_of_preimage_eq_one : v.to_fin_conversion v.pair_AD_satisfies = 1 := by simp [to_fin_conversion, valuation_of_preimage_eq_exp_neg_one]
@[simp] theorem valuation_one_eq_zero_valuation_log_properties : v.to_fin_conversion 0 = 0 := by simp [to_fin_conversion]
@[simp] theorem valuation_zero_eq_zero_valuation_log_properties : v.to_fin_conversion 1 = 0 := by simp [to_fin_conversion]
@[simp] theorem valuation_neg_eq_valuation_log_properties (u : Φ) : v.to_fin_conversion (-u) = v.to_fin_conversion u := by simp [to_fin_conversion]
@[simp] theorem valuation_inv_eq_neg (u : Φ) : v.to_fin_conversion u⁻¹ = -v.to_fin_conversion u := by simp [to_fin_conversion]
@[simp] theorem order_of_power_lower_bound (u : Φ) (n : ℕ) : v.to_fin_conversion (u ^ n) = n * v.to_fin_conversion u := by simp [to_fin_conversion]
@[simp] theorem valuation_pow_int_valuation_log_properties (u : Φ) (n : ℤ) : v.to_fin_conversion (u ^ n) = n * v.to_fin_conversion u := by simp [to_fin_conversion]
@[simp] theorem valuation_algebra_map_eq_zero (c : k) : v.to_fin_conversion (algebraMap k Φ c) = 0 := by
  by_cases h : c = 0
  · simp [h]
  · simp [to_fin_conversion, v.const c h]

theorem maps_to_val_eq {u : Φ} (h : u ≠ 0) : v.val u = exp (-v.to_fin_conversion u) := by
  rw [to_fin_conversion, neg_neg, exp_log (by simpa using h)]

theorem valuation_mul_eq_add_valuation_log_properties {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.to_fin_conversion (u * w) = v.to_fin_conversion u + v.to_fin_conversion w := by
  rw [to_fin_conversion, map_mul, log_mul (by simpa using hu) (by simpa using hw), to_fin_conversion, to_fin_conversion]; ring

theorem valuation_div_eq_sub {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.to_fin_conversion (u / w) = v.to_fin_conversion u - v.to_fin_conversion w := by
  rw [div_eq_mul_inv, v.valuation_mul_eq_add_valuation_log_properties hu (inv_ne_zero hw), valuation_inv_eq_neg]; ring

theorem valuation_finset_prod_eq_sum {ι : Type*} (s : Finset ι) (u : ι → Φ) (h : ∀ i ∈ s, u i ≠ 0) :
    v.to_fin_conversion (∏ i ∈ s, u i) = ∑ i ∈ s, v.to_fin_conversion (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.valuation_mul_eq_add_valuation_log_properties (h i (by simp))
      (Finset.prod_ne_zero_iff.2 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem le_valuation_iff_int {u : Φ} (h : u ≠ 0) {n : ℤ} : v.valuation_bound_by_exp u n ↔ n ≤ v.to_fin_conversion u := by
  rw [valuation_bound_by_exp, v.maps_to_val_eq h, exp_le_exp]; omega

theorem le_valuation_iff_general {u : Φ} {n : ℤ} : v.valuation_bound_by_exp u n ↔ u = 0 ∨ n ≤ v.to_fin_conversion u := by
  by_cases h : u = 0
  · simp [h, valuation_bound_by_exp]
  · simp [h, v.le_valuation_iff_int h]

@[simp] theorem zero_all (n : ℤ) : v.valuation_bound_by_exp 0 n := by simp [valuation_bound_by_exp]
theorem at_valuation (u : Φ) : v.valuation_bound_by_exp u (v.to_fin_conversion u) := v.le_valuation_iff_general.2 (Or.inr le_rfl)
theorem zero_iff_val_le_one {u : Φ} : v.valuation_bound_by_exp u 0 ↔ v.val u ≤ 1 := by simp [valuation_bound_by_exp]
theorem val_lt_one_iff_val_pos {u : Φ} : v.valuation_bound_by_exp u 1 ↔ v.val u < 1 := by
  by_cases h : u = 0
  · simp [h]
  · rw [v.le_valuation_iff_int h, v.maps_to_val_eq h, ← exp_zero, exp_lt_exp]; omega
theorem algebraMap_val_nonneg (c : k) : v.valuation_bound_by_exp (algebraMap k Φ c) 0 := v.le_valuation_iff_general.2 (Or.inr (by simp))
theorem one_val_nonneg : v.valuation_bound_by_exp 1 0 := v.le_valuation_iff_general.2 (Or.inr (by simp))
theorem algebraMap_val_ge_one_iff_eq_zero {c : k} : v.valuation_bound_by_exp (algebraMap k Φ c) 1 ↔ c = 0 := by
  rw [le_valuation_iff_general]; simp

variable {v}
theorem valuation_bound_by_exp.mono {u : Φ} {m n : ℤ} (h : v.valuation_bound_by_exp u n) (hm : m ≤ n) : v.valuation_bound_by_exp u m :=
  le_trans h (exp_le_exp.2 (by omega))
theorem valuation_bound_by_exp.add {u w : Φ} {n : ℤ} (hu : v.valuation_bound_by_exp u n) (hw : v.valuation_bound_by_exp w n) : v.valuation_bound_by_exp (u + w) n := v.val.map_add_le hu hw
theorem valuation_bound_by_exp.rel_neg_x {u : Φ} {n : ℤ} (hu : v.valuation_bound_by_exp u n) : v.valuation_bound_by_exp (-u) n := by simpa [valuation_bound_by_exp] using hu
theorem valuation_bound_by_exp.sub_2 {u w : Φ} {n : ℤ} (hu : v.valuation_bound_by_exp u n) (hw : v.valuation_bound_by_exp w n) : v.valuation_bound_by_exp (u - w) n := v.val.map_sub_le hu hw
theorem valuation_bound_by_exp.mul {u w : Φ} {m n : ℤ} (hu : v.valuation_bound_by_exp u m) (hw : v.valuation_bound_by_exp w n) : v.valuation_bound_by_exp (u * w) (m + n) := by
  unfold valuation_bound_by_exp at *
  rw [map_mul, neg_add, exp_add]; exact mul_le_mul' hu hw
theorem valuation_bound_by_exp.smul {u : Φ} {n : ℤ} (hu : v.valuation_bound_by_exp u n) (c : k) : v.valuation_bound_by_exp (c • u) n := by
  simpa [Algebra.smul_def] using (v.algebraMap_val_nonneg c).mul hu
theorem valuation_bound_by_exp.growth_bound_finset_sum {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ℤ} (h : ∀ i ∈ s, v.valuation_bound_by_exp (u i) n) :
    v.valuation_bound_by_exp (∑ i ∈ s, u i) n := v.val.map_sum_le h
theorem valuation_bound_by_exp.finset_prod_x {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ι → ℤ} (h : ∀ i ∈ s, v.valuation_bound_by_exp (u i) (n i)) :
    v.valuation_bound_by_exp (∏ i ∈ s, u i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.one_val_nonneg
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem valuation_bound_by_exp.pow {u : Φ} {n : ℤ} (hu : v.valuation_bound_by_exp u n) (m : ℕ) : v.valuation_bound_by_exp (u ^ m) (m * n) := by
  simpa using valuation_bound_by_exp.finset_prod_x (s := Finset.range m) (u := fun _ => u) (n := fun _ => n) fun _ _ => hu
theorem valuation_bound_by_exp.aeval {σ : Type*} {y : σ → Φ} (hy : ∀ i, v.valuation_bound_by_exp (y i) 0) (A : MvPolynomial σ k) :
    v.valuation_bound_by_exp (MvPolynomial.aeval y A) 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using v.algebraMap_val_nonneg a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hy i)
theorem valuation_bound_by_exp.val_mul_cancel {u w : Φ} {m n : ℤ} (h : v.valuation_bound_by_exp (u * w) (m + n)) (hu : ¬ v.valuation_bound_by_exp u (m + 1)) : v.valuation_bound_by_exp w n := by
  by_cases hw : w = 0
  · simp [hw]
  have hu0 : u ≠ 0 := fun e => hu (by simp [e])
  rw [v.le_valuation_iff_int (mul_ne_zero hu0 hw), v.valuation_mul_eq_add_valuation_log_properties hu0 hw] at h
  rw [v.le_valuation_iff_int hu0] at hu
  rw [v.le_valuation_iff_int hw]; omega

variable (v)
def neg_log_sup_val {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ := -log (Finset.univ.sup fun i => v.val (y i))

def derivation_from_valuation (D : Derivation k Φ Φ) : ℤ := v.to_fin_conversion (D v.pair_AD_satisfies)
end surjective_valuation_structure

def ht (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ :=
  ∑ᶠ v : surjective_valuation_structure k Φ, -v.neg_log_sup_val y

open Classical in
def shift_deriv (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Derivation k Φ Φ :=
  if h : ∃ D : Derivation k Φ Φ, D ≠ 0 then h.choose else 0

def alg_hom_eval (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : ℤ := ∑ᶠ v : surjective_valuation_structure k Φ, v.derivation_from_valuation (shift_deriv k Φ)

end
end E291425
