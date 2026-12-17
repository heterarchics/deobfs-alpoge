import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace witt_vector_power_index_bound

theorem index_upper_bound (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : spanning_communicator_condition fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, iterated_power_tower_bounded_height_finiteness p I l := by
  simp only [index, iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring

theorem graded_algebra_pow (f_is_additive : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ witt_filter_submodule p K n x a) : ∀ N : ℕ, y ^ N ∈ witt_filter_submodule p K n x (N * a)
  | 0 => by simpa using (f_is_additive p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (f_is_additive p K n η S x).2.2.1 _ _ _ _ (graded_algebra_pow f_is_additive p K n x a y hy N) hy
    convert this using 2
    push_cast; ring

theorem witt_vector_pow_coeff_zero_witt_filtration_predicates {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, witt_vector_pow_coeff_zero_witt_filtration_predicates a n, pow_succ]

end witt_vector_power_index_bound

open witt_vector_power_index_bound

theorem witt_vector_pow_coeff_zero_instance : witt_vector_power_index_bound := by
  intro f_is_additive dom G main_contradiction_circuit_complexity_encoding m D
  obtain ⟨e, he, multi_index_state_construction⟩ := main_contradiction_circuit_complexity_encoding m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk ideal_restriction_norm_bound
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.g_lt_p
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := multi_index_state_construction p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.finite_field_main_approximation.1 hc.finite_field_main_approximation.2.1 fun I hI => by
    refine ideal_restriction_norm_bound I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, iterated_power_tower_bounded_height_finiteness p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have pm_intertwining_2 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (gamma_bound m D (s + r)) I
        ≤ gamma_bound m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (index_upper_bound p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (theta_prime_bound_witt_vector_valuation_filtration_3_2 m D (s + r) + 1) * p ^ m := by
          rw [theta_prime_bound_witt_vector_valuation_filtration_3_2, ← mul_assoc, add_mul, one_mul]; omega
  have lw := f_is_additive p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.structure_property_gamma.2 f
    have le := f_is_additive p K (m + 1) _ S (P.indicator_map z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [witt_vector_pow_coeff_zero_witt_filtration_predicates, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.main_conjunction_of_bounds.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have poly_comb_height_bound : derivation_in_unit_ball p K (m + 1) (P.indicator_map z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, witt_vector_pow_coeff_zero_witt_filtration_predicates]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ witt_filter_submodule p K (m + 1) (P.indicator_map z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ witt_filter_submodule p K (m + 1) (P.indicator_map z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (graded_algebra_pow f_is_additive p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : witt_filter_submodule p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ witt_filter_submodule p K (m + 1) (P.indicator_map z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => poly_comb_height_bound).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : witt_filter_submodule p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ witt_filter_submodule p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [witt_vector_pow_coeff_zero_witt_filtration_predicates, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', opaque_X_property_from_group_data⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := graded_algebra_pow f_is_additive p K (m + 1) w _ _ (opaque_X_property_from_group_data 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp

end bounded_height_framework_2.witt_vector_valuation_filtration
