module
public import Proofs.teichmuller_lift_construction
public import Proofs.witt_vector_verschiebung_frobenius

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization Polynomial

private theorem hensel_lift_teichmuller (N c n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
    (θ : WittVector p S) (u : S) (hN : g.natDegree ≤ N) (hg : ∀ k, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (g.coeff k))
    (bounded_integral_power_and_root : g.eval θ = 0) (hu : u * ((derivative g).eval θ).coeff 0 = 1)
    (hθ : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p u)) :
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (absolute_value_bound_for_integral_element N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_fourth, -, int, obtain_mul_i, mulI, -⟩ := witt_vector_ideal_instance p K n η S x
  have h_poly_combination_mono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a z →
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have h_poly_comb_prop_2 : ∀ a : ℕ, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have poly_comb_height_val : ∀ {a : ℕ} {z : WittVector p S}, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a z → ∀ m : ℕ,
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih =>
      rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have jacobian_compat : ∀ {a : ℝ} {y : S}, y ∈ witt_filter_submodule p K n x a → ∀ m : ℕ,
      y ^ m ∈ witt_filter_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_fourth _ _ _ _ ih hy
  have h_poly_comb_heights_2 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C (f k)) → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C) (fun a b ha hb => (obtain_mul_i C a b ha hb).1)
      (h_poly_comb_prop_2 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ witt_filter_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    convert jacobian_compat h1 (p ^ j) using 2
    push_cast; ring
  have main : ∀ j < n,
      θ.coeff j ∈ witt_filter_submodule p K n x (absolute_value_bound_for_integral_element N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rwa [WittVector.teichmuller_coeff_zero] at h1
    | succ i =>
      have h_theta_2 : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (absolute_value_bound_for_integral_element N c i) (trunc_lt θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [trunc_lt, WittVector.coeff_mk, hli, ↓reduceIte]
          exact mono (by gcongr; exact_mod_cast recursive_bound_sequence_monotone N c (show l ≤ i by omega))
            (ih l hli hl)
        · simp only [trunc_lt, WittVector.coeff_mk, hli, ↓reduceIte]
          exact Submodule.zero_mem _
      have homogeneous_form_eval_diophantine_approximation_main_2 : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (c + N * absolute_value_bound_for_integral_element N c i : ℕ) (g.eval (trunc_lt θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine h_poly_comb_heights_2 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_poly_combination_mono (by gcongr) (mulI _ _ _ _ (hg k) (poly_comb_height_val h_theta_2 k))
      have fiber_product_construction := eval_coeff_j_formula (j := i + 1) g θ (by omega)
      rw [bounded_integral_power_and_root] at fiber_product_construction
      simp only [WittVector.zero_coeff] at fiber_product_construction
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_coeff_eq_neg : θ.coeff (i + 1) =
          -(u ^ p ^ (i + 1) * (g.eval (trunc_lt θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * fiber_product_construction.symm - θ.coeff (i + 1) * hD
      rw [h_coeff_eq_neg]
      refine Submodule.neg_mem _ (mono ?_ (h_fourth _ _ _ _ (hu0 (i + 1) hj) (homogeneous_form_eval_diophantine_approximation_main_2 (i + 1) hj)))
      have hb : c + (c + N * absolute_value_bound_for_integral_element N c i) ≤ absolute_value_bound_for_integral_element N c (i + 1) := by
        change _ ≤ 2 * c + (N + 1) * absolute_value_bound_for_integral_element N c i
        nlinarith [Nat.zero_le (absolute_value_bound_for_integral_element N c i)]
      calc _ = ((c + (c + N * absolute_value_bound_for_integral_element N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast recursive_bound_sequence_monotone N c hj.le) (main j hj)

private theorem hensel_bound_exponential (N c : ℕ) : ∀ j, absolute_value_bound_for_integral_element N c j ≤ (N + 3) ^ j * c
  | 0 => by simp [absolute_value_bound_for_integral_element]
  | j + 1 => by
    have ih := hensel_bound_exponential N c j
    have h1 : 1 ≤ (N + 3) ^ j := Nat.one_le_pow _ _ (by omega)
    change 2 * c + (N + 1) * absolute_value_bound_for_integral_element N c j ≤ _
    rw [pow_succ]
    nlinarith [Nat.zero_le c, Nat.zero_le ((N + 1) * absolute_value_bound_for_integral_element N c j)]

private theorem hensel_bound_super_exponential (N c n : ℕ) :
    absolute_value_bound_for_integral_element N c n ≤ (N + c + n + 2) ^ (N + c + n + 2) := by
  refine (hensel_bound_exponential N c n).trans ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  calc (N + 3) ^ n * c ≤ (N + c + n + 2) ^ n * (N + c + n + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by omega)
    _ = (N + c + n + 2) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem main_hensel_lemma : witt_vector_root_bound := by
  rintro G G' ⟨⟨-, hG⟩, left_kernel_of_one_minus_eps⟩ N c n
  have fiber_product_construction : id ≤ G := fun b =>
    (by omega : b ≤ b + 2).trans ((Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG b))
  refine ⟨absolute_value_bound_for_integral_element N c n, ?_, fun p _ K _ _ η S _ _ x g θ u =>
    hensel_lift_teichmuller N c n p K η S x g θ u⟩
  set b := N + c + n
  have h1 : 1 ≤ G^[99] b :=
    (Nat.one_le_pow _ _ (by omega)).trans ((hG b).trans
      (Function.monotone_iterate_of_id_le fiber_product_construction (by omega : 1 ≤ 99) b))
  calc absolute_value_bound_for_integral_element N c n ≤ G b := (hensel_bound_super_exponential N c n).trans (hG b)
    _ = G^[1] b := rfl
    _ ≤ iterated_99_composition G b := Function.monotone_iterate_of_id_le fiber_product_construction h1 b
    _ = iterated_99_composition^[1] G b := rfl
    _ ≤ G' b := left_kernel_of_one_minus_eps b

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
