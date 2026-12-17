module
public import Proofs.lattice_approximation_basis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

open Complex Finset
open scoped Real
open bounded_height_framework.height_bound_implications.Core

namespace bounded_height_framework.height_bound_implications.padic_integrality

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
noncomputable def bounded_lattice_fintype (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) U).filter (· ∈ Λ)

theorem mem_box_iff_x {v : ι → ℤ} :
    v ∈ bounded_lattice_fintype Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [bounded_lattice_fintype, Fintype.mem_piFinset]

def mod_add_x (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
theorem mod_add_eq_sub_smul (U : ℕ) (w v : ι → ℤ) :
    mod_add_x U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [mod_add_x, Int.emod_def]

theorem mod_add_mem_box (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ} (hw : w ∈ Λ)
    (boolean_component_weight : v ∈ bounded_lattice_fintype Λ U) : mod_add_x U w v ∈ bounded_lattice_fintype Λ U := by
  rw [mem_box_iff_x] at boolean_component_weight ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [mod_add_eq_sub_smul]
  exact Λ.sub_mem (Λ.add_mem boolean_component_weight.2 hw) (hΛ _)

theorem mod_add_neg_cancel {w v : ι → ℤ} (boolean_component_weight : v ∈ bounded_lattice_fintype Λ U) :
    mod_add_x U (-w) (mod_add_x U w v) = v := by
  rw [mem_box_iff_x] at boolean_component_weight
  funext i
  simp only [mod_add_x, Pi.neg_apply]
  rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt (boolean_component_weight.1 i).1 (boolean_component_weight.1 i).2]

theorem mod_add_cancel_neg {w v : ι → ℤ} (boolean_component_weight : v ∈ bounded_lattice_fintype Λ U) :
    mod_add_x U w (mod_add_x U (-w) v) = v := by
  rw [mem_box_iff_x] at boolean_component_weight
  funext i
  simp only [mod_add_x, Pi.neg_apply]
  rw [Int.emod_add_emod, neg_add_cancel_right, Int.emod_eq_of_lt (boolean_component_weight.1 i).1 (boolean_component_weight.1 i).2]

noncomputable def root_of_unity_lattice_modular_arithmetic (U : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * π * I * n / U)

theorem root_of_unity_add (U : ℕ) (a b : ℤ) : root_of_unity_lattice_modular_arithmetic U (a + b) = root_of_unity_lattice_modular_arithmetic U a * root_of_unity_lattice_modular_arithmetic U b := by
  simp only [root_of_unity_lattice_modular_arithmetic, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem root_of_unity_mod (hU : U ≠ 0) (a q : ℤ) : root_of_unity_lattice_modular_arithmetic U (a - U * q) = root_of_unity_lattice_modular_arithmetic U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [root_of_unity_lattice_modular_arithmetic, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, root_of_unity_lattice_modular_arithmetic]

theorem root_of_unity_eq_one_iff (hU : U ≠ 0) {m : ℤ} (h : root_of_unity_lattice_modular_arithmetic U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    have := (mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero
    linear_combination this
  have h4 : m = n * U := by exact_mod_cast h3
  exact ⟨n, by rw [h4, mul_comm]⟩

theorem sum_root_of_unity_vanishes (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (μ w : ι → ℤ)
    (hw : w ∈ Λ) (h_weight_lt_3 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ bounded_lattice_fintype Λ U, root_of_unity_lattice_modular_arithmetic U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ bounded_lattice_fintype Λ U, root_of_unity_lattice_modular_arithmetic U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ bounded_lattice_fintype Λ U, root_of_unity_lattice_modular_arithmetic U (∑ i, μ i * mod_add_x U w v i) = S :=
    Finset.sum_nbij' (mod_add_x U w) (mod_add_x U (-w)) (fun v boolean_component_weight => mod_add_mem_box hU hΛ hw boolean_component_weight)
      (fun v boolean_component_weight => mod_add_mem_box hU hΛ (neg_mem hw) boolean_component_weight) (fun v boolean_component_weight => mod_add_neg_cancel boolean_component_weight)
      (fun v boolean_component_weight => mod_add_cancel_neg boolean_component_weight) (fun v _ => rfl)
  have hshift : S = root_of_unity_lattice_modular_arithmetic U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * mod_add_x U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [mod_add_eq_sub_smul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, root_of_unity_mod hU.ne', root_of_unity_add, mul_comm]
  have kernel_nonzero_3 : root_of_unity_lattice_modular_arithmetic U (∑ i, μ i * w i) ≠ 1 := fun h => h_weight_lt_3 (root_of_unity_eq_one_iff hU.ne' h)
  have h0 : (1 - root_of_unity_lattice_modular_arithmetic U (∑ i, μ i * w i)) * S = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm kernel_nonzero_3))

noncomputable def twisted_root_of_unity (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  Complex.exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

theorem product_twisted_roots (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, twisted_root_of_unity U c v i ^ μ i
      = root_of_unity_lattice_modular_arithmetic U (∑ i, μ i * v i) * Complex.exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [twisted_root_of_unity, ← Complex.exp_int_mul, ← Complex.exp_sum, root_of_unity_lattice_modular_arithmetic, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_product_twisted_roots (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_matrix_identity_2 : bounded_independence_condition Λ U B) (c : ι → ℝ) (μ : ι → ℤ) (hμ : ∀ i, |μ i| ≤ B) :
    ∑ v ∈ bounded_lattice_fintype Λ U, ∏ i, twisted_root_of_unity U c v i ^ μ i
      = if μ = 0 then ((bounded_lattice_fintype Λ U).card : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, μ i * w i := by
      by_contra hcon
      push Not at hcon
      exact h (h_matrix_identity_2 μ hμ hcon)
    simp only [product_twisted_roots, ← Finset.sum_mul, sum_root_of_unity_vanishes hU hΛ μ w hw hnd, zero_mul]

theorem sum_product_linear_combinations {α : Type} (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_matrix_identity_2 : bounded_independence_condition Λ U B) (c : ι → ℝ) (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ)
    (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ bounded_lattice_fintype Λ U, ∏ i, ∑ p ∈ T i, a i p * twisted_root_of_unity U c v i ^ d p
      = (bounded_lattice_fintype Λ U).card * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  have h := sum_product_twisted_roots hU hΛ h_matrix_identity_2 c (fun i => d (x i)) hx'
  rw [h, Finset.prod_ite_zero]
  have hiff : ((fun i => d (x i)) = 0) ↔ ∀ i ∈ Finset.univ, d (x i) = 0 := by
    simp [funext_iff]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

omit [Fintype ι] in
theorem twisted_root_conj_eq_inv (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (twisted_root_of_unity U c v i) = (twisted_root_of_unity U c v i)⁻¹ := by
  rw [twisted_root_of_unity, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

omit [Fintype ι] in
theorem coefficient_nonzero_lattice_modular_arithmetic (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : twisted_root_of_unity U c v i ≠ 0 :=
  Complex.exp_ne_zero _

def pair_difference_lattice_modular_arithmetic (p : ℕ × ℕ) : ℤ := p.1 - p.2

theorem pair_difference_bounded_lattice_modular_arithmetic {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B) : |pair_difference_lattice_modular_arithmetic p| ≤ B := by
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [pair_difference_lattice_modular_arithmetic]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem norm_sq_geometric_sum_expansion_lattice_modular_arithmetic {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ pair_difference_lattice_modular_arithmetic p := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, pair_difference_lattice_modular_arithmetic, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

theorem diagonal_count (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if pair_difference_lattice_modular_arithmetic p = 0 then (1 : ℂ) else 0) = B := by
  rw [Finset.sum_product, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
  · simp
  · intro k hk
    simp [pair_difference_lattice_modular_arithmetic, sub_eq_zero, Finset.sum_ite_eq, hk]

def boundary_triple (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

def boundary_weight_lattice_modular_arithmetic (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

theorem boundary_pair_difference_bounded {p : ℕ × ℕ} (hp : p ∈ boundary_triple B) :
    |pair_difference_lattice_modular_arithmetic p| ≤ B := by
  simp only [boundary_triple, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [pair_difference_lattice_modular_arithmetic]

theorem boundary_identity (hB : 0 < B) (w : ℂ) :
    ∑ p ∈ boundary_triple B, boundary_weight_lattice_modular_arithmetic p * w ^ pair_difference_lattice_modular_arithmetic p = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [boundary_triple, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [boundary_weight_lattice_modular_arithmetic, pair_difference_lattice_modular_arithmetic, hB.ne', zpow_neg, zpow_natCast, inv_pow]
  ring

theorem boundary_diagonal_weight_sum (hB : 0 < B) :
    (∑ p ∈ boundary_triple B, if pair_difference_lattice_modular_arithmetic p = 0 then boundary_weight_lattice_modular_arithmetic p else 0) = 2 := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [boundary_triple, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [boundary_weight_lattice_modular_arithmetic, pair_difference_lattice_modular_arithmetic, hB.ne']

theorem norm_sq_times_one_minus_w {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ) = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    have := geom_sum_mul w B
    linear_combination -this
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← Complex.normSq_mul, h1, ← Complex.mul_conj, map_sub, map_one, map_pow, hw]
  linear_combination h2

theorem lattice_sum_product_norm_sq (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (h_matrix_identity_2 : bounded_independence_condition Λ U B)
    (c : ι → ℝ) :
    ∑ v ∈ bounded_lattice_fintype Λ U, ∏ i, normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k)
      = (bounded_lattice_fintype Λ U).card * (B : ℝ) ^ Fintype.card ι := by
  have h := sum_product_linear_combinations hU hΛ h_matrix_identity_2 c (fun _ => range B ×ˢ range B) (fun _ _ => (1 : ℂ))
    pair_difference_lattice_modular_arithmetic (fun _ _ hp => pair_difference_bounded_lattice_modular_arithmetic hp)
  simp only [one_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod,
    norm_sq_geometric_sum_expansion_lattice_modular_arithmetic (twisted_root_conj_eq_inv U c _ _) (coefficient_nonzero_lattice_modular_arithmetic U c _ _)]
  rw [h, diagonal_count, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

theorem lattice_sum_product_with_extra_factor (hU : 0 < U) (hB : 0 < B) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_matrix_identity_2 : bounded_independence_condition Λ U B) (c : ι → ℝ) (j : ι) [DecidableEq ι] :
    ∑ v ∈ bounded_lattice_fintype Λ U,
        (∏ i, normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k)) * normSq (1 - twisted_root_of_unity U c v j)
      = (bounded_lattice_fintype Λ U).card * ∏ i, (if i = j then (2 : ℝ) else B) := by
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then boundary_triple B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then boundary_weight_lattice_modular_arithmetic p else 1
  have hd : ∀ i, ∀ p ∈ T i, |pair_difference_lattice_modular_arithmetic p| ≤ B := by
    intro i p hp
    by_cases hij : i = j
    · simp only [T, hij, ↓reduceIte] at hp
      exact boundary_pair_difference_bounded hp
    · simp only [T, hij, ↓reduceIte] at hp
      exact pair_difference_bounded_lattice_modular_arithmetic hp
  have h := sum_product_linear_combinations hU hΛ h_matrix_identity_2 c T a pair_difference_lattice_modular_arithmetic hd
  have split : ∀ v, (∏ i, normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k)) * normSq (1 - twisted_root_of_unity U c v j)
      = ∏ i, (if i = j then normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k) * normSq (1 - twisted_root_of_unity U c v i)
          else normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k)) := by
    intro v
    have e : ∏ i, (if i = j then normSq (1 - twisted_root_of_unity U c v i) else 1) = normSq (1 - twisted_root_of_unity U c v j) := by
      simp
    rw [← e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have factor : ∀ v i, (((if i = j then normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k) * normSq (1 - twisted_root_of_unity U c v i)
          else normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k)) : ℝ) : ℂ)
        = ∑ p ∈ T i, a i p * twisted_root_of_unity U c v i ^ pair_difference_lattice_modular_arithmetic p := by
    intro v i
    by_cases hij : i = j
    · simp only [T, a, hij, ↓reduceIte]
      rw [norm_sq_times_one_minus_w (twisted_root_conj_eq_inv U c _ _) (coefficient_nonzero_lattice_modular_arithmetic U c _ _),
        boundary_identity hB]
    · simp only [T, a, hij, ↓reduceIte, one_mul]
      exact norm_sq_geometric_sum_expansion_lattice_modular_arithmetic (twisted_root_conj_eq_inv U c _ _) (coefficient_nonzero_lattice_modular_arithmetic U c _ _) B
  apply Complex.ofReal_injective
  simp_rw [split]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, factor]
  rw [h, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · simp only [T, a, hij, ↓reduceIte]
    rw [boundary_diagonal_weight_sum hB]
    norm_num
  · simp only [T, a, hij, ↓reduceIte]
    rw [diagonal_count]
    norm_num

theorem exp_minus_one_lower_bound (t : ℝ) :
    16 * (t - round t) ^ 2 ≤ normSq (1 - Complex.exp (↑(2 * π * t) * I)) := by
  have hs : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hnorm : normSq (1 - Complex.exp (↑(2 * π * t) * I)) = 2 - 2 * Real.cos (2 * π * t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * t)
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * π * (t - round t)) := by
    have e : 2 * π * t = 2 * π * (t - round t) + ((round t : ℤ) : ℝ) * (2 * π) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  have cos_double_angle : Real.cos (2 * π * (t - round t)) = 1 - 2 * Real.sin (π * (t - round t)) ^ 2 := by
    rw [show 2 * π * (t - round t) = 2 * (π * (t - round t)) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (t - round t))
  have hsq : Real.sin (π * (t - round t)) ^ 2 = Real.sin (π * |t - round t|) ^ 2 := by
    rcases abs_choice (t - round t) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have sin_round_bound : 2 * |t - round t| ≤ Real.sin (π * |t - round t|) := by
    have h1 := Real.mul_le_sin (x := π * |t - round t|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_nonneg (t - round t)])
    have h2 : 2 / π * (π * |t - round t|) = 2 * |t - round t| := by
      field_simp
    linarith
  have h0 : 0 ≤ 2 * |t - round t| := by positivity
  rw [hnorm, hcos, cos_double_angle, hsq]
  nlinarith [mul_le_mul sin_round_bound sin_round_bound h0 (h0.trans sin_round_bound), sq_abs (t - round t)]

theorem weighted_average_bound_lattice_modular_arithmetic {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v) (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) :
    ∃ v ∈ s, f v ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v₀, hv₀, h_pos_value⟩ : ∃ v ∈ s, 0 < P v := by
    by_contra h'
    push Not at h'
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos h'))
  have hlt : 0 < ∑ v ∈ s, P v * (f v - t) :=
    Finset.sum_pos' (fun v boolean_component_weight => mul_nonneg (hP v boolean_component_weight) (sub_pos.mpr (hcon v boolean_component_weight)).le)
      ⟨v₀, hv₀, mul_pos h_pos_value (sub_pos.mpr (hcon v₀ hv₀))⟩
  have e : ∑ v ∈ s, P v * (f v - t) = ∑ v ∈ s, P v * f v - t * ∑ v ∈ s, P v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  linarith

theorem product_split_at_j [DecidableEq ι] (B : ℝ) (j : ι) :
    B * ∏ i, (if i = j then (2 : ℝ) else B) = 2 * B ^ Fintype.card ι := by
  have e1 : ∏ i, (if i = j then (2 : ℝ) else B) = 2 * ∏ i ∈ Finset.univ.erase j, B := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then (2 : ℝ) else B) (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have e2 : B ^ Fintype.card ι = B * ∏ i ∈ Finset.univ.erase j, B := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ => B) (Finset.mem_univ j), Finset.prod_const,
      Finset.card_univ]
  rw [e1, e2]
  ring

end bounded_height_framework.height_bound_implications.padic_integrality

theorem bounded_height_framework.height_bound_implications.padic_integrality.core_holds : bounded_height_framework.height_bound_implications.Core.approximation_property_core_diophantine_approximation := by
  intro ι _ Λ U B hU hB hΛ h_matrix_identity_2 c
  classical
  have h_r_nonneg : 0 < (bounded_lattice_fintype Λ U).card :=
    Finset.card_pos.mpr ⟨0, mem_box_iff_x.mpr ⟨fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hU⟩, Λ.zero_mem⟩⟩
  have b_pos_x : (0 : ℝ) < B := by exact_mod_cast hB
  have u_pos_at_places : (0 : ℝ) < U := by exact_mod_cast hU
  have hA := lattice_sum_product_norm_sq (ι := ι) (B := B) hU hΛ h_matrix_identity_2 c
  have h_product_bound_3 : ∑ v ∈ bounded_lattice_fintype Λ U, (∏ i, normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k)) *
        ∑ j, normSq (1 - twisted_root_of_unity U c v j)
      = ∑ j : ι, ((bounded_lattice_fintype Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => lattice_sum_product_with_extra_factor hU hB hΛ h_matrix_identity_2 c j
  have hsum : ∑ v ∈ bounded_lattice_fintype Λ U, (∏ i, normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k)) *
        ∑ j, normSq (1 - twisted_root_of_unity U c v j)
      ≤ (2 * Fintype.card ι / B) *
        ∑ v ∈ bounded_lattice_fintype Λ U, ∏ i, normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k) := by
    rw [h_product_bound_3, hA]
    have hmul : (B : ℝ) * ∑ j : ι, ((bounded_lattice_fintype Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B)
        = 2 * Fintype.card ι * ((bounded_lattice_fintype Λ U).card * (B : ℝ) ^ Fintype.card ι) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl
        (g := fun _ => 2 * ((bounded_lattice_fintype Λ U).card : ℝ) * (B : ℝ) ^ Fintype.card ι)
        (fun j _ => by linear_combination ((bounded_lattice_fintype Λ U).card : ℝ) * product_split_at_j (B : ℝ) j)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff b_pos_x.ne']
    linarith [hmul]
  obtain ⟨v, eval_eq_value, boolean_component_weight⟩ := weighted_average_bound_lattice_modular_arithmetic (bounded_lattice_fintype Λ U)
    (fun v => ∏ i, normSq (∑ k ∈ range B, twisted_root_of_unity U c v i ^ k))
    (fun v => ∑ j, normSq (1 - twisted_root_of_unity U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => Finset.prod_nonneg fun i _ => normSq_nonneg _)
    (by rw [hA]; exact mul_pos (by exact_mod_cast h_r_nonneg) (pow_pos b_pos_x _)) hsum
  rw [mem_box_iff_x] at eval_eq_value
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem eval_eq_value.2 (hΛ _), fun i => ?_⟩
  have hle : normSq (1 - twisted_root_of_unity U c v i) ≤ ∑ j, normSq (1 - twisted_root_of_unity U c v j) :=
    Finset.single_le_sum (f := fun j => normSq (1 - twisted_root_of_unity U c v j)) (fun j _ => normSq_nonneg _)
      (Finset.mem_univ i)
  have pow_k_eq_16 : 16 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)) ^ 2 ≤ 2 * Fintype.card ι / B :=
    le_trans (exp_minus_one_lower_bound ((v i : ℝ) / U - c i)) (hle.trans boolean_component_weight)
  have ps_val_galois : (0 : ℝ) ≤ Fintype.card ι / B := by positivity
  have habs : |2 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    have e : 2 * (Fintype.card ι : ℝ) / B = 2 * (Fintype.card ι / B) := by ring
    nlinarith
  rw [abs_mul, abs_two] at habs
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = |(U : ℝ) * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| := by
        congr 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ = U * |(v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)| := by
        rw [abs_mul, abs_of_pos u_pos_at_places]
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        gcongr
        linarith

