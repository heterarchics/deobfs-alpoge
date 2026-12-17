module

public import Proofs.wronskian_degree_bound

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_constant_polynomial_power (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem wronskian_frobenius_power_identity (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    linear_combination_at_point v (f ^ p ^ i) (g ^ p ^ i) = linear_combination_at_point v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [one_point_transform_at_finite, one_point_transform_at_finite, sub_pow_char_pow, mul_pow, frobenius_constant_polynomial_power]

theorem zero_derivative_implies_pth_power {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem coprime_decomposition_with_nonvanishing_wronskian {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : max_nat_degree f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := zero_derivative_implies_pth_power hf
    obtain ⟨g₁, rfl⟩ := zero_derivative_implies_pth_power hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [resultant_power_scaling] at hD hn
    have obtain_extra : max_nat_degree f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : max_nat_degree f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero obtain_extra) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_min_model⟩ := ih _ hlt h₁ obtain_extra rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h_min_model⟩

theorem wronskian_frobenius_scaling {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : local_deficiency v (max_nat_degree (f ^ p ^ i) (g ^ p ^ i)) (linear_combination_at_point v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * local_deficiency v (max_nat_degree f g) (linear_combination_at_point v f g) := by
  rw [resultant_power_scaling, wronskian_frobenius_power_identity, valuation_power_scaling_frobenius_polynomial_weights fun e => hD (coprime_resultant_vanishes h e)]

theorem height_bound_for_frobenius_powers (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * max_nat_degree f g + 1) * global_weighted_sum (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have total_coeff_degree := wronskian_degree_bound_frobenius_polynomial_weights_2 hW
  have hD : max_nat_degree f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := wronskian_sum_local_degree_bound hW N
  rw [global_sum_nonzero_resultant_formula a N h.pow (by rw [resultant_power_scaling]; exact mul_ne_zero hq hD)]
  simp only [wronskian_frobenius_scaling h hD]
  rw [resultant_power_scaling]
  set D := max_nat_degree f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => local_deficiency v D (linear_combination_at_point v f g)
  have log_height_bound : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum log_height_bound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

theorem height_nonpositive_under_vanishing_condition {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) {v : OnePoint k} (boolean_component_weight : v ∈ N)
    (ho : local_deficiency v (max_nat_degree f g) (linear_combination_at_point v f g) = 0) : global_weighted_sum (fun _ => a) N f g ≤ 0 := by
  classical
  rw [global_sum_nonzero_resultant_formula a N h hD, ← Finset.add_sum_erase N _ boolean_component_weight, ho]
  have log_height_bound : ∀ w ∈ N.erase v, min (a : ℤ) (2 * local_deficiency w (max_nat_degree f g) (linear_combination_at_point w f g) - a) ≤ max_nat_degree f g := by
    intro w _
    have := valuation_resultant_bound_frobenius_polynomial_weights_2 h hD w
    omega
  have hs := Finset.sum_le_sum log_height_bound
  rw [Finset.sum_const, Finset.card_erase_of_mem boolean_component_weight, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem wronskian_of_coprime_pair_with_power {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    max_nat_degree f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [max_nat_degree, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem height_bound_for_coprime_pair_with_power {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    global_weighted_sum (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := global_sum_nonzero_resultant_bound a N h (by rwa [wronskian_of_coprime_pair_with_power h])
  rw [wronskian_of_coprime_pair_with_power h, h3] at this
  omega

theorem height_dichotomy_coprime_polynomials (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * global_weighted_sum (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : max_nat_degree f g = 0
  · have := global_sum_zero_resultant_bound a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : global_weighted_sum (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := coprime_decomposition_with_nonvanishing_wronskian h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_eventually_2 : max_nat_degree f₀ g₀ ≠ 0 := fun e => hD (by rw [resultant_power_scaling, e, mul_zero])
  by_cases h₁ : max_nat_degree f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, local_deficiency v 1 (linear_combination_at_point v f₀ g₀) ≠ 0 := fun v boolean_component_weight e =>
      hneg (height_nonpositive_under_vanishing_condition a h3 h hD boolean_component_weight (by rw [wronskian_frobenius_scaling h₀ h_eventually_2, h₁, e, mul_zero]))
    obtain rfl := wronskian_degree_one_implies_g_eq_fX h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := height_bound_for_coprime_pair_with_power a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := height_bound_for_frobenius_powers a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ max_nat_degree f₀ g₀ := by omega
    left
    nlinarith

theorem height_of_one_and_power_of_X (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    global_weighted_sum (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : max_nat_degree (1 : (ZMod p)[X]) X = 1 := by simp [max_nat_degree]
  have hD : max_nat_degree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [max_nat_degree]
  have ho : ∀ v : OnePoint (ZMod p), local_deficiency v (p ^ e) (linear_combination_at_point v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [degree_at_finite_is_root_multiplicity, one_point_transform_at_finite, mul_one, ← frobenius_constant_polynomial_power v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [global_sum_nonzero_resultant_formula a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem frobenius_pow_is_identity (e : ℕ) : reduce_modulo_place (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : max_nat_degree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [max_nat_degree]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [reduce_modulo_place, hD, slope_to_one_point, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [reduce_modulo_place, slope_to_one_point, ZMod.pow_card_pow]

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
