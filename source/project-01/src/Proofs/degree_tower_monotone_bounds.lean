import Proofs.lattice_height_reduction

noncomputable section
namespace bounded_height_framework_2.additive_point_functor
open bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open MvPolynomial diophantine_approximation_height_bounds Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open Fintype (card)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data tangent_direction_condition conductor_sum)
variable {F : Type} [Field F]

namespace main_proposition_conjunction

theorem bounded_algebraic_dependence_degree_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : has_small_degree_annihilator e t)
    (he : e ≤ e') : has_small_degree_annihilator e' t := by
  obtain ⟨P, hP, ⟨total_coeff_degree, hsum⟩, aeval_homogeneous_scaling_independence_valuation⟩ := h
  exact ⟨P, hP, ⟨total_coeff_degree.trans he, hsum.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, aeval_homogeneous_scaling_independence_valuation⟩

theorem one_le_height_bound [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 1 ≤ conductor_sum c₀ := by
  have : 0 ≤ ∑ k, ht (c₀ k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  simp only [conductor_sum]
  linarith

theorem growing_function_lower_bound_monotone_degree_tower_properties {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by positivity) _) (hG.2 b)

theorem iterate_grows_monotone {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] g) fun n => ?_) h
  have := growing_function_lower_bound_monotone_degree_tower_properties hG (G^[n] g)
  simp only [Function.iterate_succ_apply']
  omega

end main_proposition_conjunction

open main_proposition_conjunction in
theorem main_result_171 : main_proposition_conjunction := by
  intro lift_scale_factor init delta_implies_algebraic_independence a G h_growth_axioms step hiso F _ _ σ _ _ r K k δ l y g ρ x v hr hk hK hρ hy hl ha hx
    ratio_le_sum_cross hH cl_plus_aj_bound
  set H := ∑ i, ht (x i)
  set M := G^[3 * K + 3] g
  set η := height_bound_threshold M F
  have h_eta_ne_one : 1 ≤ η := ((lift_scale_factor F).2 M).1
  have k_log_pos : K + 1 ≤ l := by
    have h1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 100 * k := by omega
    have h3 : 1 ≤ y + K + 1 := by omega
    calc K + 1 ≤ (K + 1) ^ 2 := h1
      _ = 1 * (K + 1) ^ 2 * 1 := by ring
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := by gcongr
      _ ≤ l := hl
  have hla : l + 1 < a := lt_of_lt_of_le (Nat.lt_two_pow_self) ha
  have haK : card σ + r ≤ a := by omega
  have hcard : card σ < K := by omega
  have m_ge_ten_2 : 10 ≤ M := by
    have h1 := growing_function_lower_bound_monotone_degree_tower_properties h_growth_axioms g
    have h2 : G^[1] g ≤ M := iterate_grows_monotone h_growth_axioms g (by omega)
    simp only [Function.iterate_one] at h2
    have z_sub_x_ne_zero : 2 ^ 3 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨B, Q, hB0, b_mul_m_eq_one, log_height_rational_bound⟩ := delta_implies_algebraic_independence M K m_ge_ten_2
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have b_pos_2 : ∀ j ≤ K, 0 < B j := fun j hj => omega1_relation.trans (b_mul_m_eq_one j hj)
  have h_bound_112 : B 0 * (1 + η) ≤ H := (mul_le_mul_of_nonneg_right hB0 (by linarith)).trans (by exact_mod_cast hH)
  have h_alg_indep_apply : 0 ≤ H := (mul_pos (b_pos_2 0 (Nat.zero_le _)) (by linarith)).le.trans h_bound_112
  have hnone : ∀ j ≤ K, ∀ (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) A, 𝓛.size_bound_class (G^[3 * j] g) →
      tale_point_data 𝓛 c₀ x (Matrix.of v) A → 𝓛.s = 0 →
      conductor_sum c₀ ≤ H / B j → False := by
    intro j hj 𝓛 c₀ A hS hA hs h_approx_bound_13
    have h1 := hiso F σ r _ 𝓛 c₀ x _ A haK hS hA hs
    have h_dim_bound_11 : (G (G^[3 * j] g) : ℝ) ≤ M := by
      have : G (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_succ_apply' G]
        exact iterate_grows_monotone h_growth_axioms g (by omega)
      exact_mod_cast this
    have h_diag_eq_pow := b_pos_2 j hj
    have h2 : conductor_sum c₀ * B j ≤ H := (le_div_iff₀ h_diag_eq_pow).1 h_approx_bound_13
    have h3 := one_le_height_bound c₀
    have h4 : (M : ℝ) * conductor_sum c₀ < B j * conductor_sum c₀ := mul_lt_mul_of_pos_right (b_mul_m_eq_one j hj) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h_dim_bound_11 (by linarith : (0 : ℝ) ≤ conductor_sum c₀)]
  have log_bound : ∀ j ≤ card σ, has_small_degree_annihilator (2 ^ M) (x ∘ .inl) ∨ ∃ (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F)
      (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.size_bound_class (G^[3 * j] g) ∧ tale_point_data 𝓛 c₀ x (Matrix.of v) A ∧
      𝓛.s + j ≤ card σ ∧ (∀ i, 𝓛.ρ i = rename .inr (ρ i)) ∧ conductor_sum c₀ + η ≤ H / B j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨𝓛, c₀, A, hS, hA, hs, hh, h_one_le_rho⟩ := init F σ r g ρ x v (fun i => (hρ i).2) hx ratio_le_sum_cross
      refine Or.inr ⟨𝓛, c₀, A, by simpa using hS, hA, by omega, h_one_le_rho, ?_⟩
      rw [hh, le_div_iff₀ (b_pos_2 0 (Nat.zero_le _)), mul_comm]
      exact h_bound_112
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hE | ⟨𝓛, c₀, A, hS, hA, hs, h_one_le_rho, h_approx_bound_13⟩
      · exact Or.inl hE
      have j_not_in_k : j < K := by omega
      rcases Nat.eq_zero_or_pos 𝓛.s with hs0 | hs0
      · exact (hnone j j_not_in_k.le 𝓛 c₀ A hS hA hs0 (by linarith)).elim
      have h_iso : G (G (G^[3 * j] g)) ≤ M := by
        have e : G^[3 * j + 1 + 1] g = G (G (G^[3 * j] g)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [← e]
        exact iterate_grows_monotone h_growth_axioms g (by omega)
      have wronskian_valuation_bounds : G (G^[3 * j] g) ≤ M := le_trans (by have := growing_function_lower_bound_monotone_degree_tower_properties h_growth_axioms (G (G^[3 * j] g)); omega) h_iso
      have field_descent_to_valuation : G^[3] (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_add_apply]
        exact iterate_grows_monotone h_growth_axioms g (by omega)
      have norm_le_one_2 := one_le_height_bound c₀
      have h_diag_eq_pow := b_pos_2 j j_not_in_k.le
      have hQ : (0 : ℝ) < (Q j : ℝ) + 1 := by positivity
      have hbase : ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (conductor_sum c₀ + η) ≤ H := by
        calc ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (conductor_sum c₀ + η)
            ≤ ((Q j : ℝ) + 2) ^ M * (1 + 2 ^ M) * (conductor_sum c₀ + η) := by
              gcongr
              · linarith [(Nat.cast_nonneg (Q j) : (0 : ℝ) ≤ Q j)]
              · norm_num
          _ ≤ B j * (conductor_sum c₀ + η) := mul_le_mul_of_nonneg_right (log_height_rational_bound j j_not_in_k).1 (by linarith)
          _ ≤ H := by rw [mul_comm]; exact (le_div_iff₀ h_diag_eq_pow).1 h_approx_bound_13
      rcases step F σ r K k δ l y (G^[3 * j] g) (Q j) 𝓛 c₀ x (Matrix.of v) A H η hr hs0
          hk hK (fun i => ⟨ρ i, h_one_le_rho i, (hρ i).1⟩) hy hl ha hS hA rfl cl_plus_aj_bound (((lift_scale_factor F).2 _).2.2 _ h_iso) hbase with
        hE | ⟨witness_and_props, c', A', hS', hA', hs', h_extra_79, h_last_component_43⟩
      · exact Or.inl (bounded_algebraic_dependence_degree_monotone hE (Nat.pow_le_pow_right (by norm_num) wronskian_valuation_bounds))
      refine Or.inr ⟨witness_and_props, c', A', ?_, hA', by omega, fun i => h_extra_79 i _ (h_one_le_rho i), ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply]
        exact hS'
      have hN : ((G^[3] (G^[3 * j] g) : ℕ) : ℝ) ≤ M := by exact_mod_cast field_descent_to_valuation
      have first_map_eq : (2 : ℝ) ^ G (G^[3 * j] g) * (conductor_sum c₀ + η) ≤ 2 ^ M * (H / B j) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two wronskian_valuation_bounds) h_approx_bound_13 (by linarith) (by positivity)
      have hmax : max ((2 : ℝ) ^ G (G^[3 * j] g) * (conductor_sum c₀ + η)) (H / ((Q j : ℝ) + 1)) ≤
          2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1) :=
        max_le (le_add_of_le_of_nonneg first_map_eq (div_nonneg h_alg_indep_apply hQ.le))
          (le_add_of_nonneg_left (by positivity))
      have ideal_ne_bot : 0 ≤ max ((2 : ℝ) ^ G (G^[3 * j] g) * (conductor_sum c₀ + η)) (H / ((Q j : ℝ) + 1)) :=
        le_max_of_le_right (div_nonneg h_alg_indep_apply hQ.le)
      calc conductor_sum c' + η ≤ conductor_sum c₀ + η + (G^[3] (G^[3 * j] g) : ℕ) *
            max (2 ^ G (G^[3 * j] g) * (conductor_sum c₀ + η)) (H / ((Q j : ℝ) + 1)) := by linarith
        _ ≤ H / B j + (M : ℝ) * (2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1)) :=
          add_le_add h_approx_bound_13 (mul_le_mul hN hmax ideal_ne_bot omega1_relation.le)
        _ = H * ((1 + M * 2 ^ M) / B j + M / ((Q j : ℝ) + 1)) := by ring
        _ ≤ H * (1 / B (j + 1)) := mul_le_mul_of_nonneg_left (log_height_rational_bound j j_not_in_k).2 h_alg_indep_apply
        _ = H / B (j + 1) := by ring
  rcases log_bound (card σ) le_rfl with hE | ⟨𝓛, c₀, A, hS, hA, hs, -, h_approx_bound_13⟩
  · exact hE
  · exact (hnone (card σ) hcard.le 𝓛 c₀ A hS hA (by omega) (by linarith)).elim

end bounded_height_framework_2.additive_point_functor
