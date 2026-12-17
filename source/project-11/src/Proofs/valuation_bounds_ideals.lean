import Proofs.place_structure_bounds
import Proofs.scaling_factor_bounds
import Proofs.minkowski_bounded_element
import Proofs.norm_height_bound
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework

section valuation_transfer_main
variable {F : Type} [Field F] [NumberField F]

theorem valuation_bound_implies_ideal_div (v : FinitePlace F) (x : 𝓞 F) (n : ℕ)
    (h : v (x : F) ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹) :
    v.maximalIdeal.asIdeal ^ n ∣ Ideal.span {x} := by
  by_cases hx : x = 0
  · subst hx
    rw [Ideal.span_singleton_eq_bot.mpr rfl, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  · have he := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    have hN : (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) with hm
    push_cast at he
    have hpos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m := by positivity
    have boolean_component_weight : v (x : F) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ := by
      field_simp
      linarith
    have hnm : n ≤ m := by
      by_contra hlt
      push_neg at hlt
      have hlt' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹ <
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ :=
        inv_strictAnti₀ hpos (pow_lt_pow_right₀ hN hlt)
      linarith
    exact (pow_dvd_pow _ hnm).trans (pow_multiplicity_dvd _ _)

theorem place_in_finset_from_ideal_product (v : FinitePlace F) (s : Finset (FinitePlace F)) (k : FinitePlace F → ℕ)
    (h : ∏ v' ∈ s, v'.maximalIdeal.asIdeal ^ k v' ≤ v.maximalIdeal.asIdeal) : v ∈ s := by
  obtain ⟨v', hv', hle⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp h
  have hle' := Ideal.IsPrime.le_of_pow_le hle
  have heq : v'.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal :=
    v'.maximalIdeal.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top hle'
  have h_mul_self_sqrt : v' = v := (FinitePlace.maximalIdeal_inj v'
      v).mp (IsDedekindDomain.HeightOneSpectrum.ext heq)
  exact h_mul_self_sqrt ▸ hv'

theorem valuation_bound_from_span_height_and_lattice_definitions (v : FinitePlace F) (z x W : 𝓞 F) (hz : z ∉ v.maximalIdeal.asIdeal)
    (h : z * x ∈ Ideal.span {W}) : v (x : F) ≤ v (W : F) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have coordinate_satisfies_H : v (z : F) = 1 := by
    have h1 := (FinitePlace.norm_eq_one_iff_notMem F v.maximalIdeal z).mpr hz
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hc1 : v (c : F) ≤ 1 := by
    have h1 := FinitePlace.norm_le_one F v.maximalIdeal c
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hcx : ((z : F) * (x : F)) = (c : F) * (W : F) := by exact_mod_cast hc.symm
  have boolean_component_weight := congrArg v hcx
  rw [map_mul, map_mul, coordinate_satisfies_H, one_mul] at boolean_component_weight
  rw [boolean_component_weight]
  exact mul_le_of_le_one_left (apply_nonneg v _) hc1

theorem finite_place_nonempty : Nonempty (FinitePlace F) := by
  have hd : Module.finrank ℤ (𝓞 F) ≠ 0 := by
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos.ne'
  have h2 : ¬ IsUnit (2 : 𝓞 F) := by
    intro hu
    have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
    have e : Algebra.norm ℤ (2 : 𝓞 F) = 2 ^ Module.finrank ℤ (𝓞 F) := by
      simpa using Algebra.norm_algebraMap (S := 𝓞 F) (2 : ℤ)
    rw [e, isUnit_pow_iff hd, Int.isUnit_iff] at h
    omega
  have kernel_nonzero : Ideal.span {(2 : 𝓞 F)} ≠ ⊤ := fun h => h2 (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
  have hbot : P ≠ ⊥ := by
    intro hb
    have module_hom : (2 : 𝓞 F) ∈ P := hle (Ideal.mem_span_singleton_self _)
    rw [hb, Ideal.mem_bot] at module_hom
    exact two_ne_zero module_hom
  exact ⟨FinitePlace.mk ⟨P, hP.isPrime, hbot⟩⟩

theorem valuation_power_submultiplicative_height_and_lattice_definitions (x : 𝓞 F) (n : ℕ) : height_bound_monomial_system.log_house (x ^ n) ≤ n * height_bound_monomial_system.log_house x := by
  unfold height_bound_monomial_system.log_house
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hle : max 1 (house (x : F) ^ n) ≤ (max 1 (house (x : F))) ^ n :=
    max_le (one_le_pow₀ (le_max_left _ _)) (pow_le_pow_left₀ h0 (le_max_right _ _) n)
  calc Real.log (max 1 (house ((x ^ n : 𝓞 F) : F))) = Real.log (max 1 (house (x : F) ^ n)) := by
        push_cast; rw [house_pow]
    _ ≤ Real.log ((max 1 (house (x : F))) ^ n) := Real.log_le_log (by positivity) hle
    _ = n * Real.log (max 1 (house (x : F))) := Real.log_pow _ _

theorem valuation_nonneg_height_and_lattice_definitions (x : 𝓞 F) : 0 ≤ height_bound_monomial_system.log_house x := Real.log_nonneg (le_max_left _ _)

theorem valuation_bounded_by_log_bound (x : 𝓞 F) (R : ℝ) (h1 : 1 ≤ R) (h : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤ R) :
    height_bound_monomial_system.log_house x ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 ((canonicalEmbedding.norm_le_iff (x : F) R).mpr h))

end valuation_transfer_main

theorem nat_sub_cast_max_zero (l n s : ℕ) :
    ((l * (n - 1) - s : ℕ) : ℝ) = max 0 ((l : ℝ) * ((n : ℝ) - 1) - s) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e1 : l * (0 - 1) - s = 0 := by simp
    rw [e1]
    simp only [Nat.cast_zero]
    rw [max_eq_left (by nlinarith)]
  · have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rcases le_or_gt s (l * (n - 1)) with group_action_jet_smoothness | group_action_jet_smoothness
    · have hsl' : (s : ℝ) ≤ (l : ℝ) * ((n : ℝ) - 1) := by rw [← h1]; exact_mod_cast group_action_jet_smoothness
      rw [Nat.cast_sub group_action_jet_smoothness, Nat.cast_mul, h1, max_eq_right (by linarith)]
    · have hsl' : (l : ℝ) * ((n : ℝ) - 1) < s := by rw [← h1]; exact_mod_cast group_action_jet_smoothness
      rw [Nat.sub_eq_zero_of_le group_action_jet_smoothness.le, Nat.cast_zero, max_eq_left (by linarith)]

theorem bounded_by_upper_estimate (N q t : ℕ) (g : index_type_q_r N q (squared_growth_rate_bound N t)) : sum_adjusted_bound N q t g ≤ triple_product_height_and_lattice_definitions N q t := by
  have h1 : ∑ i, (g.2 i : ℕ) ≤ N * squared_growth_rate_bound N t := by
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, squared_growth_rate_bound N t := Finset.sum_le_sum fun i _ => Fin.is_le (g.2 i)
      _ = N * squared_growth_rate_bound N t := by simp
  unfold sum_adjusted_bound triple_product_height_and_lattice_definitions
  calc scaled_offset N q t * (∑ i, (g.2 i : ℕ) - 1) - offset_bound_height_and_lattice_definitions N q ≤ scaled_offset N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ scaled_offset N q t * (N * squared_growth_rate_bound N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h1)
    _ = scaled_offset N q t * N * squared_growth_rate_bound N t := by ring

theorem cardinality_of_index_type (N q t : ℕ) : Fintype.card (index_type_q_r N q (squared_growth_rate_bound N t)) = scaled_power_bound_height_and_lattice_definitions N q t := by
  simp [index_type_q_r, scaled_power_bound_height_and_lattice_definitions, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]



theorem growth_rate_bound_at_least_two {N t : ℕ} (hN : 1 ≤ N) : 2 ≤ growth_rate_bound_height_and_lattice_definitions N t := by
  have h1 : 1 ≤ N * (N + 1) * (t + 1) := Nat.mul_pos (Nat.mul_pos hN (by omega)) (by omega)
  unfold growth_rate_bound_height_and_lattice_definitions
  calc 2 ≤ 24 * 1 := by norm_num
    _ ≤ 24 * (N * (N + 1) * (t + 1)) := Nat.mul_le_mul_left _ h1
    _ = 24 * N * (N + 1) * (t + 1) := by ring

section Types
variable {F : Type} [Field F] [NumberField F]

def construct_indexed_element (N q t : ℕ) (hN : 1 ≤ N) (main_upper_bound_expression : FinitePlace F → Fin q) (a : FinitePlace F → Fin N →
    ℕ)
    (v : FinitePlace F) : index_type_q_r N q (squared_growth_rate_bound N t) :=
  (main_upper_bound_expression v, fun i => ⟨scaled_component_height_and_lattice_definitions (growth_rate_bound_height_and_lattice_definitions N t) (a v) i,
    Nat.lt_succ_of_le ((opaque_theorem N (growth_rate_bound_height_and_lattice_definitions N t) (a v) (growth_rate_bound_at_least_two hN)).1 i)⟩)

def ideal_from_matching_elements (N q t : ℕ) (hN : 1 ≤ N) (T : Finset (FinitePlace F)) (main_upper_bound_expression : FinitePlace F → Fin q)
    (a : FinitePlace F → Fin N → ℕ) (g : index_type_q_r N q (squared_growth_rate_bound N t)) : Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => construct_indexed_element N q t hN main_upper_bound_expression a v = g), v.maximalIdeal.asIdeal ^ scaling_factor_height_and_lattice_definitions
      (growth_rate_bound_height_and_lattice_definitions N t) (a v)

end Types

theorem lower_bounds_on_opaque_quantity (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * triple_product_height_and_lattice_definitions N q t + 1 ≤ bound_expression_d N q d t ∧ 3 + 6 * N * squared_growth_rate_bound N t * d ≤ bound_expression_d N q d t := by
  have hr : 1 ≤ squared_growth_rate_bound N t := by
    unfold squared_growth_rate_bound
    have := growth_rate_bound_at_least_two (N := N) (t := t) (by omega)
    nlinarith
  have hl : 1 ≤ scaled_offset N q t := by
    show 0 < _
    unfold scaled_offset
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold offset_bound_height_and_lattice_definitions; omega))
        (by omega)
  have h4 : 4 ≤ scaled_power_bound_height_and_lattice_definitions N q t := by
    unfold scaled_power_bound_height_and_lattice_definitions
    have : 4 ≤ (squared_growth_rate_bound N t + 1) ^ N := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
        _ ≤ (squared_growth_rate_bound N t + 1) ^ N := Nat.pow_le_pow_left (by omega) N
    nlinarith
  have hgs : triple_product_height_and_lattice_definitions N q t = scaled_offset N q t * N * squared_growth_rate_bound N t := rfl
  have hw : triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8) + 4 * N + 4 ≤ bound_expression_d N q d t := by
    unfold bound_expression_d; omega
  constructor
  · have : 6 * N * (d + 2) * triple_product_height_and_lattice_definitions N q t ≤ triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8) := by
      have h1 : 6 * N * (d + 2) ≤ 4 * (8 * d * N + 8) := by nlinarith
      calc 6 * N * (d + 2) * triple_product_height_and_lattice_definitions N q t ≤ 4 * (8 * d * N +
             8) * triple_product_height_and_lattice_definitions N q t := Nat.mul_le_mul_right _ h1
        _ ≤ scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8) * triple_product_height_and_lattice_definitions N q t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
        _ = triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8) := by ring
    omega
  · have hA : 6 * N * squared_growth_rate_bound N t * d ≤ N * squared_growth_rate_bound N t * (8 * d * N) := by
      have h0 : 6 * (N * squared_growth_rate_bound N t * d) ≤ (8 * N) * (N * squared_growth_rate_bound N t *
          d) := Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * squared_growth_rate_bound N t * d = 6 * (N * squared_growth_rate_bound N t * d) := by ring
        _ ≤ (8 * N) * (N * squared_growth_rate_bound N t * d) := h0
        _ = N * squared_growth_rate_bound N t * (8 * d * N) := by ring
    have hB : 1 ≤ N * squared_growth_rate_bound N t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ scaled_offset N q t * scaled_power_bound_height_and_lattice_definitions N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * squared_growth_rate_bound N t * d ≤ triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * squared_growth_rate_bound N t * d ≤ N * squared_growth_rate_bound N t * (8 * d * N) + N * squared_growth_rate_bound N t * 8 := by omega
        _ = N * squared_growth_rate_bound N t * (8 * d * N + 8) := by ring
        _ ≤ (scaled_offset N q t * scaled_power_bound_height_and_lattice_definitions N q t) * (N * squared_growth_rate_bound N t * (8 * d * N +
            8)) := Nat.le_mul_of_pos_left _ hln
        _ = triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
