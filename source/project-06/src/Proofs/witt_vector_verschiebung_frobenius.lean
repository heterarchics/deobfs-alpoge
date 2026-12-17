module
public import Proofs.witt_valuation_filtration
public import Mathlib

@[expose] public section

namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem verschiebung_iterate_coeff_below (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem verschiebung_iterate_coeff_diagonal (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem verschiebung_mul_frobenius_identity_witt_vector_valuation_filtration_2 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius), Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem frobenius_iterate_coeff_zero_witt_vector_hensel_iteration [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def trunc_lt (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def evaluation_difference_bound_witt_vector_decomposition (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem trunc_lt_add_trunc_ge_eq_self (a : WittVector p S) (j : ℕ) : trunc_lt a j + evaluation_difference_bound_witt_vector_decomposition a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [trunc_lt, evaluation_difference_bound_witt_vector_decomposition, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [trunc_lt, evaluation_difference_bound_witt_vector_decomposition, WittVector.coeff_mk]; split_ifs <;> simp

theorem trunc_ge_verschiebung_shift (a : WittVector p S) (j : ℕ) :
    evaluation_difference_bound_witt_vector_decomposition a j = (⇑WittVector.verschiebung)^[j] ((evaluation_difference_bound_witt_vector_decomposition a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [evaluation_difference_bound_witt_vector_decomposition, WittVector.coeff_mk, hi]

theorem witt_verschiebung_coeff (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      trunc_lt y j + (⇑WittVector.verschiebung)^[j] ((evaluation_difference_bound_witt_vector_decomposition y j).shift j + e) := by
    rw [iterate_map_add, ← trunc_ge_verschiebung_shift, ← add_assoc, trunc_lt_add_trunc_ge_eq_self]
  rw [hsum, WittVector.coeff_add_of_disjoint, verschiebung_iterate_coeff_diagonal, WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [trunc_lt, evaluation_difference_bound_witt_vector_decomposition, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (verschiebung_iterate_coeff_below _ hi)
    · exact Or.inl (by simp [trunc_lt, WittVector.coeff_mk, hi])

theorem eval_coeff_zero_depends_on_coeff_zero_witt_vector_valuation_filtration_2 (f : (WittVector p S)[X]) {a b : WittVector p S} (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero, WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, hp]

theorem eval_coeff_j_formula [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (trunc_lt θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have h_delta_nonneg : (evaluation_difference_bound_witt_vector_decomposition θ j).coeff 0 = 0 := by simp [evaluation_difference_bound_witt_vector_decomposition, WittVector.coeff_mk, hj]
  have hd : ((evaluation_difference_bound_witt_vector_decomposition θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, evaluation_difference_bound_witt_vector_decomposition, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (trunc_lt θ j) (evaluation_difference_bound_witt_vector_decomposition θ j)
  have key : g.eval θ = g.eval (trunc_lt θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (trunc_lt θ j) + k * evaluation_difference_bound_witt_vector_decomposition θ j) *
        (evaluation_difference_bound_witt_vector_decomposition θ j).shift j) := by
    rw [← verschiebung_mul_frobenius_identity_witt_vector_valuation_filtration_2, ← trunc_ge_verschiebung_shift]
    conv_lhs => rw [← trunc_lt_add_trunc_ge_eq_self θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (trunc_lt θ j) + k * evaluation_difference_bound_witt_vector_decomposition θ j).coeff 0 = ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h_delta_nonneg, mul_zero, add_zero]
    exact eval_coeff_zero_depends_on_coeff_zero_witt_vector_valuation_filtration_2 _ (by simp [trunc_lt, WittVector.coeff_mk, hj])
  rw [key, witt_verschiebung_coeff, WittVector.mul_coeff_zero, frobenius_iterate_coeff_zero_witt_vector_hensel_iteration, hd, hw]

end Witt

def absolute_value_bound_for_integral_element (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * absolute_value_bound_for_integral_element G c j

theorem recursive_bound_sequence_monotone (G c : ℕ) : Monotone (absolute_value_bound_for_integral_element G c) :=
  monotone_nat_of_le_succ fun j => by
    show absolute_value_bound_for_integral_element G c j ≤ 2 * c + (G + 1) * absolute_value_bound_for_integral_element G c j
    nlinarith [Nat.zero_le (absolute_value_bound_for_integral_element G c j), Nat.zero_le G]

theorem teichmuller_lift_bound_conditional (hs : witt_filtration_axioms_witt_vector_valuation_filtration_2) : teichmuller_lift_bound_witt_vector_valuation_filtration_2 := by
  intro G c n
  refine ⟨absolute_value_bound_for_integral_element G c n, ?_⟩
  intro p _ K _ _ η S _ _ x g θ u hG hg bounded_integral_power_and_root hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_fourth_2, -, int, obtain_mul_i, mulI, -⟩ := hs p K n η S x
  have h_poly_combination_mono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a z → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_poly_comb_prop_2 : ∀ a : ℕ, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have poly_comb_height_val : ∀ {a : ℕ} {z : WittVector p S}, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a z → ∀ m : ℕ,
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have jacobian_compat : ∀ {a : ℝ} {y : S}, y ∈ witt_filter_submodule p K n x a → ∀ m : ℕ, y ^ m ∈ witt_filter_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_fourth_2 _ _ _ _ ih hy
  have h_poly_comb_heights_5 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C (f k)) →
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C) (fun a b ha hb => (obtain_mul_i C a b ha hb).1) (h_poly_comb_prop_2 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ witt_filter_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := jacobian_compat h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ witt_filter_submodule p K n x (absolute_value_bound_for_integral_element G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show absolute_value_bound_for_integral_element G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_theta_2 : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (absolute_value_bound_for_integral_element G c i) (trunc_lt θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [trunc_lt, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast recursive_bound_sequence_monotone G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [trunc_lt, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have homogeneous_form_eval_diophantine_approximation_main_2 : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (c + G * absolute_value_bound_for_integral_element G c i : ℕ) (g.eval (trunc_lt θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_poly_comb_heights_5 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_poly_combination_mono (by gcongr) (mulI _ _ _ _ (hg k) (poly_comb_height_val h_theta_2 k))
      have fiber_product_construction := eval_coeff_j_formula (j := i + 1) g θ (by omega)
      rw [bounded_integral_power_and_root] at fiber_product_construction
      simp only [WittVector.zero_coeff] at fiber_product_construction
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_coeff_eq_neg : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (trunc_lt θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * fiber_product_construction.symm - θ.coeff (i + 1) * hD
      rw [h_coeff_eq_neg]
      refine Submodule.neg_mem _ ?_
      have hm := h_fourth_2 _ _ _ _ (hu0 (i + 1) hj) (homogeneous_form_eval_diophantine_approximation_main_2 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * absolute_value_bound_for_integral_element G c i) ≤ absolute_value_bound_for_integral_element G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * absolute_value_bound_for_integral_element G c i
        nlinarith [Nat.zero_le (absolute_value_bound_for_integral_element G c i)]
      calc _ = ((c + (c + G * absolute_value_bound_for_integral_element G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast recursive_bound_sequence_monotone G c hj.le) (main j hj)

theorem teichmuller_lift_bound_unconditional : teichmuller_lift_bound_witt_vector_valuation_filtration_2 := teichmuller_lift_bound_conditional witt_vector_ideal_instance

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
