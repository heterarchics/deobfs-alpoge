import Mathlib
import Proofs.multi_derivation_power_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation

open MvPowerSeries elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

noncomputable section

def product_powers (a b : Fin 4 → ℕ) : hermitian_complex_structure := ∏ i, a2_2 i ^ a i * x_var_high i ^ b i

def weight_support_condition_weight_ideal_weierstrass_approximation (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def product_finite_type (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ hermitian_complex_structure :=
  Submodule.span ℂ {q | ∃ a b, weight_support_condition_weight_ideal_weierstrass_approximation J K a b ∧ q = product_powers a b}

theorem monomial_prod_mul (a b a' b' : Fin 4 → ℕ) : product_powers (a + a') (b + b') = product_powers a b * product_powers a' b' := by
  rw [product_powers, product_powers, product_powers, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  ring

theorem monomial_prod_zero : product_powers 0 0 = 1 := by
  simp [product_powers]

theorem monomial_prod_single (i : Fin 4) (a b : ℕ) :
    product_powers (Pi.single i a) (Pi.single i b) = a2_2 i ^ a * x_var_high i ^ b := by
  rw [product_powers, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem monomial_power_membership {J : Finset (Fin 4)} {K : ℕ} {a b : Fin 4 → ℕ} (h : weight_support_condition_weight_ideal_weierstrass_approximation J K a b) :
    product_powers a b ∈ product_finite_type J K :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem filtered_submodule_monotone_weight_ideal_weierstrass_approximation (J : Finset (Fin 4)) : Monotone (product_finite_type J) := by
  intro K K' hK
  refine Submodule.span_mono ?_
  rintro q ⟨a, b, ⟨h1, h2⟩, rfl⟩
  exact ⟨a, b, ⟨h1, fun i => (h2 i).trans hK⟩, rfl⟩

theorem filtered_submodule_mul_weight_ideal_weierstrass_approximation (J : Finset (Fin 4)) (K K' : ℕ) (x y : hermitian_complex_structure) (hx : x ∈ product_finite_type J K) (hy : y ∈ product_finite_type J K') :
    x * y ∈ product_finite_type J (K + K') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [product_finite_type, product_finite_type, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro z ⟨x', ⟨a, b, ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩, rfl⟩, y', ⟨a', b', ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  refine ⟨a + a', b + b', ⟨fun i hi => ?_, fun i => ?_⟩, (monomial_prod_mul a b a' b').symm⟩
  · simp [(imaginary_part_inequality i hi).1, (imaginary_part_inequality i hi).2, (hb1 i hi).1, (hb1 i hi).2]
  · have := main_implication_one_holds_number_theoretic_transfer i
    have := hb2 i
    simp only [Pi.add_apply]
    omega

theorem one_in_filtered_submodule_zero (J : Finset (Fin 4)) : (1 : hermitian_complex_structure) ∈ product_finite_type J 0 := by
  rw [← monomial_prod_zero]
  exact monomial_power_membership ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem constant_in_filtered_submodule (J : Finset (Fin 4)) (K : ℕ) (c : ℂ) : MvPolynomial.C c ∈ product_finite_type J K := by
  have : MvPolynomial.C c = c • (1 : hermitian_complex_structure) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (filtered_submodule_monotone_weight_ideal_weierstrass_approximation J (Nat.zero_le K) (one_in_filtered_submodule_zero J))

theorem elem_in_filtration_level_two (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : a2_2 i ∈ product_finite_type J 2 := by
  have := monomial_prod_single i 1 0
  rw [pow_one, pow_zero, mul_one] at this
  rw [← this]
  refine monomial_power_membership ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem elem_in_filtration_level_three (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : x_var_high i ∈ product_finite_type J 3 := by
  have := monomial_prod_single i 0 1
  rw [pow_one, pow_zero, one_mul] at this
  rw [← this]
  refine monomial_power_membership ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem power_in_filtration_level_scaled (J : Finset (Fin 4)) (K : ℕ) (x : hermitian_complex_structure) (hx : x ∈ product_finite_type J K) :
    ∀ n : ℕ, x ^ n ∈ product_finite_type J (K * n)
  | 0 => by simpa using one_in_filtered_submodule_zero J
  | n + 1 => by
    rw [pow_succ, show K * (n + 1) = K * n + K by ring]
    exact filtered_submodule_mul_weight_ideal_weierstrass_approximation J _ _ _ _ (power_in_filtration_level_scaled J K x hx n) hx

theorem product_in_filtration_level_scaled {α : Type} [DecidableEq α] (J : Finset (Fin 4)) (K : ℕ) (s : Finset α)
    (f : α → hermitian_complex_structure) (hf : ∀ j ∈ s, f j ∈ product_finite_type J K) : ∏ j ∈ s, f j ∈ product_finite_type J (K * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_in_filtered_submodule_zero J
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      show K * (s.card + 1) = K + K * s.card by ring]
    exact filtered_submodule_mul_weight_ideal_weierstrass_approximation J _ _ _ _ (hf x (Finset.mem_insert_self x s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem cast_add_in_image (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.castAdd 4 i ∈ upper_to_real_block J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'
  · have := congrArg Fin.val h1
    simp at this
    omega

theorem nat_add_in_image (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.natAdd 4 i ∈ upper_to_real_block J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have := congrArg Fin.val h1
    simp at this
    omega
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'

theorem monomial_split_decomposition (v : Fin 8 →₀ ℕ) :
    MvPolynomial.monomial v (1 : ℂ) =
      product_powers (fun i => v (Fin.castAdd 4 i)) (fun i => v (Fin.natAdd 4 i)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  show ∏ i : Fin (4 + 4), MvPolynomial.X i ^ v i = _
  rw [Fin.prod_univ_add, product_powers, Finset.prod_mul_distrib]
  rfl

theorem bounded_degree_in_filtration (J : Finset (Fin 4)) (d : ℕ) (b : hermitian_complex_structure)
    (hb : b ∈ MvPolynomial.supported ℂ (upper_to_real_block J)) (hd : b.totalDegree ≤ d) : b ∈ product_finite_type J (3 * d) := by
  rw [MvPolynomial.as_sum b]
  refine Submodule.sum_mem _ fun v ratio_le_sum_cross => ?_
  rw [show MvPolynomial.monomial v (b.coeff v) =
      b.coeff v • MvPolynomial.monomial v (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [monomial_split_decomposition]
  have vars_subset_s : ∀ k, v k ≠ 0 → k ∈ upper_to_real_block J := by
    intro k hk
    have : k ∈ b.vars := MvPolynomial.mem_vars k |>.mpr ⟨v, ratio_le_sum_cross, by simpa using hk⟩
    exact MvPolynomial.mem_supported.mp hb (by simpa using this)
  have hsum : ∀ i, v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ d := by
    intro i
    have h1 := MvPolynomial.le_totalDegree ratio_le_sum_cross
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    have kernel_nonzero : Fin.castAdd 4 i ≠ Fin.natAdd 4 i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ ∑ k, v k := by
      rw [← Finset.sum_pair kernel_nonzero]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine monomial_power_membership ⟨fun i hi => ⟨?_, ?_⟩, fun i => ?_⟩
  · by_contra h
    exact hi (cast_add_in_image J i (vars_subset_s _ h))
  · by_contra h
    exact hi (nat_add_in_image J i (vars_subset_s _ h))
  · have := hsum i
    simp only
    omega

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation
