module
public import Proofs.wronskian_multiplicity_bound

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_constant_polynomial_power (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem wronskian_frobenius_twist (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    linear_combination_at_point v (f ^ p ^ i) (g ^ p ^ i) = linear_combination_at_point v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe v => simp [sub_pow_char_pow, mul_pow, frobenius_constant_polynomial_power]

theorem zero_derivative_implies_pth_power {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem coprime_factorization_wronskian {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, max_nat_degree f g = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  by_cases hW : wronskian f g = 0
  · obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := zero_derivative_implies_pth_power hf
    obtain ⟨g₁, rfl⟩ := zero_derivative_implies_pth_power hg
    rw [resultant_pow_mul] at hD hn
    have obtain_extra_2 := right_ne_zero_of_mul hD
    have hlt : max_nat_degree f₁ g₁ < n := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero obtain_extra_2
      rw [← hn]
      nlinarith
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_min_model⟩ :=
      ih _ hlt ((IsCoprime.pow_iff hp.pos hp.pos).1 h) obtain_extra_2 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h_min_model⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩

theorem wronskian_discriminant_scaling {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : boundary_weight_probabilistic_independence_bounds v (max_nat_degree (f ^ p ^ i) (g ^ p ^ i)) (linear_combination_at_point v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) := by
  rw [resultant_pow_mul, wronskian_frobenius_twist, pow_scaling fun h0 => hD (coprime_resultant_zero_at_vanishing h h0)]

theorem wronskian_sum_bound (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * max_nat_degree f g + 1) * global_weighted_sum (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hp := (Fact.out : p.Prime)
  have hD : max_nat_degree f g ≠ 0 := by
    intro h0
    apply hW
    have hf := natDegree_le_fst f g
    have hg := natDegree_le_snd f g
    rw [h0, Nat.le_zero] at hf hg
    simp [wronskian, derivative_of_natDegree_zero hf, derivative_of_natDegree_zero hg]
  have h_poly_identity := sum_local_multiplicity_bound hW N
  rw [sum_local_nonzero_resultant_formula a N h.pow (by rw [resultant_pow_mul]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)]
  simp_rw [wronskian_discriminant_scaling h hD i, resultant_pow_mul]
  rw [h3] at h_poly_identity
  set D := max_nat_degree f g
  have key : ∀ x ∈ N, (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * ↑(p ^ i * boundary_weight_probabilistic_independence_bounds x D (linear_combination_at_point x f g)) - a)
      ≤ a + 2 * D * ↑(p ^ i * boundary_weight_probabilistic_independence_bounds x D (linear_combination_at_point x f g)) := by
    intro x _
    generalize ((p ^ i * boundary_weight_probabilistic_independence_bounds x D (linear_combination_at_point x f g) : ℕ) : ℤ) = y
    have : (0 : ℤ) ≤ D := Nat.cast_nonneg _
    rcases min_cases (a : ℤ) (2 * y - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hsum
  have hS : (∑ x ∈ N, ((p ^ i * boundary_weight_probabilistic_independence_bounds x D (linear_combination_at_point x f g) : ℕ) : ℤ)) ≤ p ^ i * (2 * D + 1) := by
    have : ∑ x ∈ N, p ^ i * boundary_weight_probabilistic_independence_bounds x D (linear_combination_at_point x f g) ≤ p ^ i * (2 * D + 1) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have local_cont_diff_congruence_2 := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum local_cont_diff_congruence_2 ⊢
  linarith

theorem coprime_triple_bound_at_vanishing_point {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) {v : OnePoint k} (boolean_component_weight : v ∈ N)
    (ho : boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) = 0) : global_weighted_sum (fun _ => a) N f g ≤ 0 := by
  classical
  rw [sum_local_nonzero_resultant_formula a N h hD, ← Finset.add_sum_erase N _ boolean_component_weight, ho]
  have hle : ∀ w ∈ N.erase v, min (a : ℤ) (2 * boundary_weight_probabilistic_independence_bounds w (max_nat_degree f g) (linear_combination_at_point w f g) - a) ≤ max_nat_degree f g := by
    intro w _
    have := valuation_resultant_bound_frobenius_polynomial_weights_3 h hD w
    omega
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Finset.card_erase_of_mem boolean_component_weight, h3] at this
  simp at this
  omega

theorem resultant_f_times_x_pow_n {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    max_nat_degree f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  rw [max_nat_degree, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu,
    natDegree_X_pow]
  simp

theorem coprime_f_xpown_bound {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    global_weighted_sum (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have hD := resultant_f_times_x_pow_n h
  have := sum_local_nonzero_resultant_bound a N h (by rw [hD]; exact hn)
  rw [hD, h3] at this
  push_cast at this
  omega

theorem mod_p_trichotomy_or_bound (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * global_weighted_sum (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  have hp := (Fact.out : p.Prime)
  by_cases hD : max_nat_degree f g = 0
  · have := sum_local_zero_resultant_bound a N h hD
    rw [h3] at this
    left
    push_cast at this
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h_min_model⟩ := coprime_factorization_wronskian h hD
  have h_eventually : max_nat_degree f₀ g₀ ≠ 0 := by
    rw [resultant_pow_mul] at hD
    exact right_ne_zero_of_mul hD
  have hb := wronskian_sum_bound a h3 h₀ h_min_model i
  by_cases h1 : max_nat_degree f₀ g₀ = 1
  · by_cases hz : ∃ v ∈ N, boundary_weight_probabilistic_independence_bounds v (max_nat_degree f₀ g₀) (linear_combination_at_point v f₀ g₀) = 0
    · obtain ⟨v, boolean_component_weight, ho⟩ := hz
      have := coprime_triple_bound_at_vanishing_point a h3 h hD boolean_component_weight (by rw [wronskian_discriminant_scaling h₀ h_eventually, ho, mul_zero])
      left
      omega
    · push Not at hz
      obtain rfl := degree_one_implies_g_eq_fX h1 h3 fun v boolean_component_weight => h1 ▸ hz v boolean_component_weight
      rw [mul_pow] at h ⊢
      have := coprime_f_xpown_bound a h3 (pow_ne_zero i hp.ne_zero) h
      by_cases hw : 2 * p ^ i < 3 * a ∧ 3 * a < 4 * p ^ i
      · exact Or.inr ⟨i, rfl, hw⟩
      · left
        generalize p ^ i = q at *
        omega
  · left
    have h2 : (2 : ℤ) ≤ max_nat_degree f₀ g₀ := by omega
    rcases le_or_gt 0 (global_weighted_sum (fun _ => a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i)) with hg | hg <;> nlinarith

theorem invariant_one_xpow_frobenius (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    global_weighted_sum (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD : max_nat_degree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [max_nat_degree]
  have ho : ∀ v : OnePoint (ZMod p), boundary_weight_probabilistic_independence_bounds v (p ^ e) (linear_combination_at_point v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [one_point_transform_at_finite, eq_root_multiplicity, mul_one, ← frobenius_constant_polynomial_power v e, ← sub_pow_char_pow,
        rootMultiplicity_X_sub_C_pow]
  rw [sum_local_nonzero_resultant_formula a N isCoprime_one_left (by rw [hD]; exact hq), hD]
  simp [ho]

theorem frobenius_map_is_identity (e : ℕ) : reduce_modulo_place (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [reduce_modulo_place, max_nat_degree, slope_to_one_point, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [reduce_modulo_place, slope_to_one_point, ZMod.pow_card_pow]

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
