import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace witt_filtration_norm_bounds

private lemma submodule_product_monotone_witt_filtration_norm_bounds_2 {K S : Type} [Field K] [CommRing S] [Algebra K S] {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma witt_filtration_norm_subadditive (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    witt_filter_submodule p K n w a * witt_filter_submodule p K n w b ≤ witt_filter_submodule p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma norm_bound_submodule_product (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * witt_filter_submodule p K n w a * witt_filter_submodule p K n w b ≤ A * witt_filter_submodule p K n w c := by
  rw [mul_assoc]
  exact submodule_product_monotone_witt_filtration_norm_bounds_2 le_rfl ((witt_filtration_norm_subadditive hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma norm_bound_distributes_over_sup (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * witt_filter_submodule p K n w a ⊔ R ≤ (A ⊔ R) * witt_filter_submodule p K n w a := by
  refine sup_le (submodule_product_monotone_witt_filtration_norm_bounds_2 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx) ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma predicate_monotone_real_bound (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : derivation_in_unit_ball p K n w c a) (hc : c ≤ c') : derivation_in_unit_ball p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma nat_power_inequality_10_11 {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤ a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma nat_power_inequality_mixed {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a) (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := nat_power_inequality_10_11 ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end witt_filtration_norm_bounds

open witt_filtration_norm_bounds in
theorem main_theorem_namespace_result : witt_filtration_norm_bounds := by
  intro hS hU hW hTop hCS h_finite_dim_4 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc hΓ hk h_last_component_16
    hj₁ h_covering_5
  set R := span_from_polynomials p m k ρ z
  set J := witt_filter_submodule p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have h_coset_prop : ∀ I' : spanning_communicator_condition fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, iterated_power_tower_bounded_height_finiteness p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (edge_point p m z.x (P.std_index_map z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := h_finite_dim_4 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (h_covering_5 (j + 1) (by omega) (by omega)) I' hI' hn
      exact submodule_product_monotone_witt_filtration_norm_bounds_2 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have h_j_eq_s : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [h_j_eq_s, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk h_last_component_16 hI' hn
      have hcs : P.std_index_map z (j : ℕ) = P.std_index_map z s := by rw [h_j_eq_s]
      rw [hcs]
      have h' := submodule_product_monotone_witt_filtration_norm_bounds_2 (norm_bound_distributes_over_sup hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine norm_bound_submodule_product hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) := hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, iterated_power_tower_bounded_height_finiteness p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.finite_field_main_approximation.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, derivation_in_unit_ball p K (m + 1) w (g : ℝ) (P.extend_derivations_to_adjoin z j l a) := by
      intro l a
      unfold elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact predicate_monotone_real_bound hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact predicate_monotone_real_bound hS h (by positivity)
    have hcols : ∀ l a, derivation_in_unit_ball p K (m + 1) w ((g + g : ℕ) : ℝ) (P.std_index_map z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have h_intro_var_43 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.exists_floor_interval
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x
      (P.std_index_map z j) w _ I i (by omega) (by have := hc.size; have := hc.g_lt_p; omega) h_intro_var_43 hQ hc.directional_derivative_form_partial_derivative_coefficient_bound
      hcols h_last_component_16 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := submodule_product_monotone_witt_filtration_norm_bounds_2 (submodule_product_monotone_witt_filtration_norm_bounds_2 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine norm_bound_submodule_product hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have h_d_in_adjoin := hc.degree_lt
    exact_mod_cast nat_power_inequality_mixed ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := nat_power_inequality_10_11 ha4 hba
      refine Submodule.mem_sup_right (submodule_product_monotone_witt_filtration_norm_bounds_2 le_rfl (hmono ?_) (h_coset_prop I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have main_arith_result_3 : main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        submodule_product_monotone_witt_filtration_norm_bounds_2 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (h_last_component_16 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk main_arith_result_3 h_coset_prop hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.indicator_map z (some j) f)).1
      have hb := nat_power_inequality_10_11 ha4 hba
      refine sup_le_sup (submodule_product_monotone_witt_filtration_norm_bounds_2 le_rfl (hE ?_)) (norm_bound_submodule_product hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end bounded_height_framework_2.witt_vector_valuation_filtration
