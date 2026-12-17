module

public import Proofs.tensor_table_approximation
public import Proofs.dyadic_decomposition_conjecture
public import Proofs.valuation_integral_inequality
public import Proofs.dyadic_approximation_bounds
import Proofs.pair_equality_indicator
import Proofs.four_tuple_multilinearity

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

private theorem exp_negative_half_power {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / 2 ^ k := by
  have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
  rw [one_div, ← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

open approximation_lower_bounds.tensor_sign_decomposition in
theorem exponential_density_approximation_existence {O : growth_class_entropy_decomposition_determinant_3} (h : ¬ is_ptolemaic_quadruple O) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
      (J : ℝ) ≤ Real.exp (η * n) ∧ approximable_by_tables n J θ (Real.exp (-C * n)) := by
  obtain ⟨L, complexification_tensor_lift, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ Real.log 2 ≤ η / 3 * L := by
    obtain ⟨L, hL⟩ := exists_nat_ge (3 * Real.log 2 / η)
    rw [div_le_iff₀ hη] at hL
    exact ⟨L + 1, by omega, by push_cast; linarith⟩
  haveI : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
  have h_fourth_component_4 : 0 < η / 3 := by positivity
  have H := (growth_class_entropy_decomposition_determinant_3.lift_chain_structure.scaling (nonprincipal_character_orthogonality (Q := Fin (2 ^ L)) h (η / 3) h_fourth_component_4) (K := 2 * L)
    (by norm_cast; omega)).and_complexity (growth_class_entropy_decomposition_determinant_3.filter_contains_threshold O (4 ^ L / (η / 3)))
  show O.lift_chain_structure fun C n => ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ approximable_by_tables n J θ (Real.exp (-C * n))
  refine H.mono fun C hC n hp θ => ?_
  obtain ⟨⟨hc_le_n, hl⟩, hn⟩ := hp
  have scaled_bound_lower : L ≤ n := by
    have : (L : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    exact_mod_cast this
  have hr := Nat.mod_lt n (by omega : 0 < L)
  have hdm := Nat.div_add_mod n L
  have l_ne_one : 1 ≤ n / L := (Nat.one_le_div_iff (by omega)).2 scaled_bound_lower
  generalize n / L = l at hdm l_ne_one
  generalize n % L = r at hdm hr
  have h_lower_endpoint_bound : L * l ≤ n := by rw [← hdm]; exact Nat.le_add_right _ _
  have hnl : n ≤ 2 * L * l := by nlinarith
  obtain ⟨J, left_kernel_of_one_minus_eps, hA⟩ := hl l (by exact_mod_cast hnl) θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, hdm])
  obtain ⟨J', hJ', hI⟩ := ((approximation_bound_from_indicator (Fintype.card_fin _) hA).box_expand e).bound_reduction h_lower_endpoint_bound
  have h_l_le_n : (L : ℝ) * l ≤ n := by exact_mod_cast h_lower_endpoint_bound
  have hln : (l : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l),
    (by exact_mod_cast complexification_tensor_lift : (1 : ℝ) ≤ L)]
  rw [div_le_iff₀ h_fourth_component_4, mul_comm] at hn
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 ?_)⟩
  · have hE : Real.exp (η * n) =
        Real.exp (η / 3 * n) * Real.exp (η / 3 * n) * Real.exp (η / 3 * n) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hE, Fintype.card_fin]
    push_cast
    gcongr
    · exact left_kernel_of_one_minus_eps.trans (Real.exp_le_exp.2 (by gcongr))
    · rw [← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · calc ((2 : ℝ) ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, pow_mul']; norm_num
        _ ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) hr.le
        _ ≤ _ := by linarith [Real.add_one_le_exp (η / 3 * n)]
  · have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnl : (n : ℝ) ≤ 2 * L * l)
      (by linarith : (0 : ℝ) ≤ C)
    linarith

theorem no_small_accuracy_approximation_entropy_decomposition_determinant.specific_instance_satisfies_property (h : no_small_accuracy_approximation_entropy_decomposition_determinant) : is_ptolemaic_quadruple growth_class_entropy_decomposition_determinant_3.growth_class_universal_entropy_decomposition_determinant_3 := by
  by_contra hT
  obtain ⟨δ, C, hδ, hf⟩ := h
  obtain ⟨n₀, -, H⟩ := exponential_density_approximation_existence hT (η := δ * Real.log 2) (mul_pos hδ (Real.log_pos one_lt_two))
  obtain ⟨N, hN, hN'⟩ :=
    (hf.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, left_kernel_of_one_minus_eps, hI⟩ := H (2 * C + 1) (by linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]) N
    ((Nat.le_ceil _).trans (by exact_mod_cast hN')) (1 / 2 ^ (C * N))
  refine hN J (left_kernel_of_one_minus_eps.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; ring_nf
  · rw [neg_mul]
    exact exp_negative_half_power (by push_cast; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])

namespace approximation_lower_bounds
open circuit_complexity_encoding

abbrev specific_growth_class_instance : growth_class_entropy_decomposition_determinant_3 := growth_class_entropy_decomposition_determinant_3.growth_class_polynomial_entropy_decomposition_determinant_3 3 (by norm_num)

open tensor_sign_decomposition in
private theorem monotone_extension_with_bounds {n J J' lo hi acc z : ℕ} (hhi : 0 < hi) (left_kernel_of_one_minus_eps : J ≤ J')
    (hJ' : J' ≤ 2 ^ n) (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z)
    (h : approximable_by_tables n J (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) :
    dyadic_decomposition_property (quadruple_equality_indicator n)
      (fun t => ∃ p ≤ n, tensor_sign_decomposition_2 (augmented_label := fun _ => Fin (2 ^ n)) implies_next ![p, p, n - p, n - p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := h
  refine pointwise_to_predicate_approximation (b := 3 * n)
    ⟨0, n.zero_le, by
      convert sign_type_multilinearity (X := Fin (2 ^ n)) (p := 0) (q := n - 0) fun _ _ _ _ => 0
      funext x; simp [dual_base_change]⟩
    hhi (fun j => dual_base_change (t j).table) (fun j => ⟨_, (t j).hp, sign_type_multilinearity _⟩)
    (fun j => (t j).h) Z (fun x => ⟨?_, ?_⟩) hlo hz left_kernel_of_one_minus_eps
    (fun x => by simpa only [multilinear_expansion_formula] using one_point_weighted_sum_probabilistic_independence_bounds x)
  · unfold quadruple_equality_indicator; split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |dual_base_change (t j).table x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (2 * n) := by
          refine sum_le_sum fun j _ => (sign_type_sum_bounded _ _).trans_eq ?_
          simp only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp]
          push_cast; rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ n * 2 ^ (2 * n) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast left_kernel_of_one_minus_eps.trans hJ'
      _ = 2 ^ (3 * n) := by rw [← pow_add]; ring_nf

theorem negation_implies_main_result_approximation_lower_bounds_3 (h : ¬ is_ptolemaic_quadruple specific_growth_class_instance) : dyadic_decomposition_complexity_conjecture := by
  intro ρ hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := exponential_density_approximation_existence h (η := Real.log 2 / (2 * ρ))
    (div_pos (Real.log_pos one_lt_two) (by positivity))
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have rho_pow_pos : ρ ≤ n := le_trans (by nlinarith [Nat.one_le_pow 3 (C + C') (by omega)]) hn
  have hq := Nat.div_pos rho_pow_pos hρ
  have hnq : n ≤ 2 * ρ * (n / ρ) := by nlinarith [Nat.lt_mul_div_succ n hρ]
  have spectrum_map_comp : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h_one_le_c_3 : (1 : ℝ) ≤ C' := by exact_mod_cast hC'
  have hn' : ((8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have hf : f (C + C' + 1) ≤ n := by
    calc f _ ≤ a * (C + C' + 1) ^ 3 := ha _ (by linarith)
      _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by gcongr; exacts [Nat.le_ceil a, by linarith]
      _ ≤ (8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 := by
          nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ), pow_pos (by linarith : (0 : ℝ) < C + C') 3]
      _ ≤ n := hn'
  obtain ⟨J, left_kernel_of_one_minus_eps, hI⟩ := H _ (by linarith) n hf (1 / 2 ^ (C' * n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine monotone_extension_with_bounds (Nat.mul_pos (by omega) (by omega)) ?_
    (Nat.pow_le_pow_right two_pos (Nat.div_le_self n ρ)) (by nlinarith) (by omega) (hI.mono ?_)
  · have : Real.exp (Real.log 2 / (2 * ρ) * n) ≤ (2 : ℝ) ^ (n / ρ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.exp_le_exp,
        div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq : (n : ℝ) ≤ 2 * ρ * ↑(n / ρ))
        (Real.log_pos one_lt_two).le
      nlinarith
    exact_mod_cast left_kernel_of_one_minus_eps.trans this
  · rw [neg_mul]; exact exp_negative_half_power (by push_cast; nlinarith)

end approximation_lower_bounds

end entropy_decomposition_determinant
