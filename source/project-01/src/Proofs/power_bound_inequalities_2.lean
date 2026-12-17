import Proofs.witt_vector_filtration_3
import Proofs.witt_vector_norm_level_sets

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball witt_filtration_axioms_witt_vector_valuation_filtration_2)
open bounded_height_framework_2.witt_vector_valuation_filtration.witt_vector_norm_level_sets

namespace power_bound_inequalities_2

theorem pow_bound_le_G {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) : x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)

theorem poly_bound_g_plus_two_pow_six {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + gamma_bound m D n + theta_prime_bound_witt_vector_valuation_filtration_3_2 m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold theta_prime_bound_witt_vector_valuation_filtration_3_2 gamma_bound
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega

theorem iterate_bound_linear_number_field_approximation_and_witt_vectors {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith

theorem valuation_bound_by_height {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (theta_prime_bound_witt_vector_valuation_filtration_3_2 m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold theta_prime_bound_witt_vector_valuation_filtration_3_2 gamma_bound
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith


theorem lower_bound_power_bound_inequalities_3 (m D n : ℕ) : 2 * m + 2 ≤ gamma_bound m D n := by
  unfold gamma_bound
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega

theorem product_bound_pow_four {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith

theorem product_bound_pow_two {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith

theorem power_sum_bound_pow_thirtysix {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤ (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 := Nat.pow_le_pow_left (by have := iterate_bound_linear_number_field_approximation_and_witt_vectors hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have h_radical_pos : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith

theorem power_bound_pow_seventyseven {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (iterate_bound_linear_number_field_approximation_and_witt_vectors hw) 11
  rwa [← pow_mul] at h

def ideal_generator_map (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none

def conditional_set_family {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : subadditive_bound_class s r φ (WittVector p S)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then sandwich_submodule p m Γ T (a / L) (s - a % L) P z Q else {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}

theorem subset_of_span_union {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type} [Field K]
    [CommRing S] [Algebra K S] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {z : subadditive_bound_class s r φ (WittVector p S)} {Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (h_s_lt_j_plus_l : s < j + L) (ha : θ' * L + (s - j) < a) :
    sandwich_submodule p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, conditional_set_family p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have log_height_division_bound : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have infimum_related_value : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold conditional_set_family
  simp only [hc, ↓reduceIte, log_height_division_bound, infimum_related_value, Nat.sub_sub_self hjs]
  exact hy

section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]

omit [CharP K p] in
theorem monotone_in_k_power_bound_inequalities_3 (h_intro_42 : finsupp_domain_reindex) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : subadditive_bound_class s r φ (WittVector p S)) (h : k ≤ k') :
    span_from_polynomials p m k ρ z ≤ span_from_polynomials p m k' ρ z := by
  unfold span_from_polynomials
  exact h_intro_42 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (kernel_eval_hom (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h

theorem chain_antitone (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (h_intro_42 : finsupp_domain_reindex) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : subadditive_bound_class s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k) (hk : k' ≤ k) :
    Submodule.span K {b} * witt_filter_submodule p K (m + 1) y c ⊔ (𝔄 ⊔ span_from_polynomials p m k' ρ z) * witt_filter_submodule p K (m + 1) w c ≤
      Submodule.span K {b} * witt_filter_submodule p K (m + 1) y k ⊔ (𝔄 ⊔ span_from_polynomials p m k ρ z) * witt_filter_submodule p K (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (set_monotone_in_radius_gauss_norm_submodule hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (monotone_in_k_power_bound_inequalities_3 h_intro_42 ρ z hk) _) (set_monotone_in_radius_gauss_norm_submodule hL w (by exact_mod_cast hc)))

theorem span_product_inequality_extended (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {n h_witness_38 c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S) (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : h_witness_38 + c₄ ≤ k) :
    Submodule.span K {b} * witt_filter_submodule p K n y c₄ ⊔ 𝔄 * witt_filter_submodule p K n w h_witness_38 * witt_filter_submodule p K n w c₄ ≤
      Submodule.span K {b} * witt_filter_submodule p K n y k ⊔ (𝔄 ⊔ 𝓡) * witt_filter_submodule p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (set_monotone_in_radius_gauss_norm_submodule hL _ (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact set_monotone_in_radius_gauss_norm_submodule hL w (show (h_witness_38 : ℝ) + c₄ ≤ k by exact_mod_cast hc) (level_set_mul hL w hy hy')

end Spaces

end power_bound_inequalities_2


theorem main_result_witt_vector_valuation_filtration_3_2 : power_bound_inequalities_2 := by
  intro h_intro_112 hL h_intro_49 analytic_bound h_intro_42 _ matrix_reduction_2 h_intro_var_9 G h_param_26 m D
  obtain ⟨e, he, hE⟩ := h_param_26 m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN h_d_in_adjoin hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := gamma_bound m D (s + r)
  set Θ := theta_prime_bound_witt_vector_valuation_filtration_3_2 m D (s + r)
  set L := s + 1 - P.j₁
  have l_pos : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, power_bound_inequalities_2.valuation_bound_by_height (by omega) (by omega), power_bound_inequalities_2.ideal_generator_map s L Θ, ?_, ?_⟩
  · intro a j h
    unfold power_bound_inequalities_2.ideal_generator_map at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a l_pos
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ h_intro_88 h_assumption h_witt_matrix h_main_hypothesis_4 h_intro_73 h_extra_57 h_bound_119 k hk
  have hC : P.problem_setup p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, h_d_in_adjoin, hB, by omega, hp, hρ, h_intro_88, h_assumption, h_witt_matrix, h_main_hypothesis_4, h_intro_73, h_extra_57, h_bound_119⟩
  have h_poly_comb_prop : ∀ l, derivation_in_unit_ball p K (m + 1) w g (z.x l) ∧ ∀ ceil_t_pow, derivation_in_unit_ball p K (m + 1) w g (z.ν l ceil_t_pow) := h_bound_119.1
  obtain ⟨-, total_coeff_degree, -⟩ := h_intro_88
  set kw := m + Γ + Θ + (g + 1) ^ 3 with h_nk_plus_k_bound
  have kw_power_bound : kw ≤ (g + 2) ^ 6 := power_bound_inequalities_2.poly_bound_g_plus_two_pow_six (by omega) (by omega) (by omega)
  have power_lower_bound : 2 * m + 2 ≤ Γ := power_bound_inequalities_2.lower_bound_power_bound_inequalities_3 m D (s + r)
  set gen := power_bound_inequalities_2.conditional_set_family p m Γ T Θ L e P z Q with hgen
  set j_extended_combined_conditions := witt_filter_submodule p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have h_last_component_16 : ∀ a lattice_height_bound, lattice_height_bound ≤ Θ → lattice_height_bound * L + (s - P.j₁) < a →
      main_arithmetic_geometry_results p m Γ (lattice_height_bound + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * j_extended_combined_conditions) := fun a lattice_height_bound hθ hlt =>
    h_intro_var_9 p m D W T θ B e t g Γ lattice_height_bound kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (power_bound_inequalities_2.subset_of_span_union hθ hjs (by omega) hlt)
  have house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ witt_filter_submodule p K (m + 1) w k :=
    set_monotone_in_radius_gauss_norm_submodule hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := h_intro_49 p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, iterated_power_tower_bounded_height_finiteness p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => total_coeff_degree b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l ceil_t_pow, derivation_in_unit_ball p K (m + 1) w (2 * g : ℕ) (P.std_index_map z j l ceil_t_pow) := by
    intro j l ceil_t_pow
    have hf : derivation_in_unit_ball p K (m + 1) w g (P.extend_derivations_to_adjoin z j l ceil_t_pow) := by
      unfold elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin
      split_ifs
      · exact (h_poly_comb_prop l).2 _
      · exact norm_one_witt_vector_norm_level_sets hL w g
      · exact predicate_holds_at_zero_witt_vector_predicate_closure hL w g
    rw [two_mul]
    exact predicate_multiplicative_bound hL w (h_poly_comb_prop l).1 hf
  have h_submodule_incl : ∀ θ' j, sandwich_submodule p m Γ T θ' j P z Q ⊆ (witt_filter_submodule p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, derivation_in_unit_ball p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      predicate_monotone_real_bound hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (h_poly_comb_prop l).1
    refine set_monotone_in_radius_gauss_norm_submodule hL w ?_ (analytic_bound p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x (P.std_index_map z j) w Q I hQ hx
      fun l ceil_t_pow => hcols j l ceil_t_pow)
    exact_mod_cast power_bound_inequalities_2.pow_bound_le_G (power_bound_inequalities_2.product_bound_pow_four (by omega) (by omega)) (by norm_num) hk
  have house_pow_le_pow_house : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ witt_filter_submodule p K (m + 1) w k := by
    have h0 := level_set_pow hL w ((h_poly_comb_prop P.l₁).1 0 (by omega)) (e * p ^ m)
    refine set_monotone_in_radius_gauss_norm_submodule hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast power_bound_inequalities_2.pow_bound_le_G (power_bound_inequalities_2.product_bound_pow_two (by omega)) (by norm_num) hk
  have conjecture_main_2 : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    power_bound_inequalities_2.pow_bound_le_G (power_bound_inequalities_2.power_sum_bound_pow_thirtysix kw_power_bound) (by norm_num) hk
  refine h_intro_112 K S φ (witt_filter_submodule p K (m + 1) w k) (span_from_polynomials p m k ρ z) _ _ gen house_one_le_one_house_function_and_theta_polynomials ?_ ?_
  · intro a ha y hy
    by_cases h_a_le_l : a < (Θ + 1) * L
    · have hy' : y ∈ sandwich_submodule p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, power_bound_inequalities_2.conditional_set_family, h_a_le_l, ↓reduceIte] using hy
      refine ⟨h_submodule_incl _ _ hy', fun f => ?_⟩
      have infimum_related_value := Nat.mod_lt a l_pos
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h_a_le_l))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have weighted_monomial_function : power_bound_inequalities_2.ideal_generator_map s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [power_bound_inequalities_2.ideal_generator_map, h_a_le_l]
      have main_arith_result_3 : main_arithmetic_geometry_results p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * j_extended_combined_conditions) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact h_last_component_16 a q (by omega) (by omega)
      have hst := matrix_reduction_2 p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC power_lower_bound
        (by rw [h_nk_plus_k_bound]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) main_arith_result_3
        (by simp only; omega)
        (fun j' hj' h_j_prime_cond => by
          simp only at hj'
          exact power_bound_inequalities_2.subset_of_span_union hθ h_j_prime_cond (by omega) (by omega)) hy'
      have h_pow_bound_12 : (2 * g + kw + 2) ^ 11 ≤ k :=
        power_bound_inequalities_2.pow_bound_le_G (power_bound_inequalities_2.power_bound_pow_seventyseven kw_power_bound) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (power_bound_inequalities_2.ideal_generator_map s L Θ a) f).coeff 0 ^ p ^ m} *
          witt_filter_submodule p K (m + 1) (P.indicator_map z (power_bound_inequalities_2.ideal_generator_map s L Θ a) f) k ⊔ _
      rw [weighted_monomial_function]
      exact power_bound_inequalities_2.chain_antitone hL h_intro_42 ρ z w _ _ _ h_pow_bound_12
        (power_bound_inequalities_2.pow_bound_le_G kw_power_bound (by norm_num) hk) hst
    · have h_a_eq_theta_plus_one : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, power_bound_inequalities_2.conditional_set_family,  h_a_le_l, ↓reduceIte, Set.mem_singleton_iff] using hy
      subst hy'
      refine ⟨house_pow_le_pow_house, fun f => ?_⟩
      have weighted_monomial_function : power_bound_inequalities_2.ideal_generator_map s      L Θ a = none := by simp [power_bound_inequalities_2.ideal_generator_map, h_a_le_l]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * j_extended_combined_conditions) hC (by omega) le_rfl
        (h_last_component_16 a Θ le_rfl (by rw [h_a_eq_theta_plus_one, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (power_bound_inequalities_2.ideal_generator_map s L Θ a) f).coeff 0 ^ p ^ m} *
          witt_filter_submodule p K (m + 1) (P.indicator_map z  (power_bound_inequalities_2.ideal_generator_map s L Θ a) f) k ⊔ _
      rw [weighted_monomial_function]
      exact power_bound_inequalities_2.span_product_inequality_extended hL w _          _ _ _ conjecture_main_2 (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * j_extended_combined_conditions) hC (by omega) le_rfl
      (h_last_component_16 _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_)) (set_monotone_in_radius_gauss_norm_submodule hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, power_bound_inequalities_2.conditional_set_family, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast power_bound_inequalities_2.pow_bound_le_G le_rfl (by norm_num) hk

end bounded_height_framework_2.witt_vector_valuation_filtration
