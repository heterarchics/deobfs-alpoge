import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function transcendence_basis_structure twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.scale_params (canonical_choice separates_points_by_algebra_maps)

namespace exponential_pi_parameter_bounds

variable {A : masking_structure} {n : ℕ}

theorem cone_rank_monotone {S : algebraic_cocycle_data A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → integer_valued_function}
    {p p' : ℝ} (h : S.good_tuple_structure_truncated_gauge_approximation Z p) (hp : p ≤ p') : S.good_tuple_structure_truncated_gauge_approximation Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem card_product_sigma_KC (K : valuation_system_axioms A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exp_bound_upper {K : valuation_system_axioms A n} (h : K.arithmetic_intersection_structure) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.linear_poly_t - K.growth_rate_param)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_q_pow_i_le_q_pow_j (i := 60) (j := 80) (by norm_num), h.q_pow_pos 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) * 4 = 8 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ K.π := h.normalized_squared_norm.2

theorem exp_bound_negative_exponent {K : valuation_system_axioms A n} (h : K.arithmetic_intersection_structure) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.growth_rate_param) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.linear_poly_t := mul_nonneg (Nat.cast_nonneg n) h.root_in_subfield.2.1
  have he : Real.exp (-K.growth_rate_param) ≤ Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.growth_rate_param)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_q_pow_i_le_q_pow_j (i := 35) (j := 80) (by norm_num), h.q_pow_pos 35]
  rw [le_div_iff₀ (h.q_pow_pos 20)]
  calc 2 * c * Real.exp (-K.growth_rate_param) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) * (K.Q : ℝ) ^ 20 := by
          have := h.q_pow_pos 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ K.π := h.normalized_squared_norm.2

theorem pi_over_Q20_le_pi_over_4 {K : valuation_system_axioms A n} (h : K.arithmetic_intersection_structure) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.normalized_squared_norm.1.le (by norm_num)
    (by linarith [h.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 20) (by norm_num)])

end exponential_pi_parameter_bounds

open exponential_pi_parameter_bounds in
theorem opaque_main_result : prop_h_sieve_bilinear_intersection_axioms := by
  intro hB A n K hK
  have weighted_monomial_function : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (i : ℕ),
      transcendence_basis_structure Z z 0 → (∀ α, K.growth_rate_param ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.good_tuple_structure_truncated_gauge_approximation Z (i * K.π) ∧ K.S.good_tuple_structure_truncated_gauge_approximation Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i morphism_evaluation_at_points hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := cone_rank_monotone ((hB Z z K.growth_rate_param morphism_evaluation_at_points).1 K.S hz) (exp_bound_upper hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨cone_rank_monotone h4 ?_, h4⟩
    nlinarith [hK.normalized_squared_norm.1]
  refine ⟨weighted_monomial_function, ?_⟩
  intro σ _ _ Z z morphism_evaluation_at_points hσ
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_product_sigma_KC]
    push_cast
    gcongr
    exact_mod_cast hσ
  suffices shear_map : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), separates_points_by_algebra_maps top bot → (∀ β, K.growth_rate_param ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.growth_rate_param) ≤ Real.exp (z (top β) - K.sqrt_2 I)) →
      ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice (reduced_valuation top bot c) Z) (K.π / (K.Q : ℝ) ^ 20) by
    refine ⟨fun _ i hi => (weighted_monomial_function Z (K.shifted_value z) i morphism_evaluation_at_points (fun _ => le_max_left _ _) ?_ hi).1, fun α γ u hαγ hγ hu => ?_,
      fun top bot c hs hz hc => (shear_map top bot c hs hz hc).imp fun _ hg => hg.trans (pi_over_Q20_le_pi_over_4 hK)⟩
    · rw [card_product_sigma_KC]
      exact Nat.mul_le_mul_right _ (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num)))
    · have he : reduced_valuation (fun _ : Unit => α) (fun _ => γ) (fun _ => (Pi.single ∅ u : K.C → ℤ)) = extend_value_with_phi (elementary_row_update α γ u) := by
        funext v ⟨a, I⟩
        by_cases hI : I = ∅ <;> by_cases hl : a = α <;> simp [reduced_valuation, extend_value_with_phi, elementary_row_update, hI, hl, eq_comm (a := α)]
      refine he ▸ shear_map _ _ _ ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩ (fun _ => hγ) fun _ I => ?_
      by_cases hI : I = ∅
      · simpa [hI, valuation_system_axioms.sqrt_2] using hu
      · simpa [hI] using (Real.exp_pos _).le
  · intro B _ top bot c hs hz hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have not_indep_x : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.shifted_value z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.shifted_value z l - K.growth_rate_param) := by
      intro v frame_derivative_formula l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := frame_derivative_formula (bot β₀, ∅)
        have hcb := hc β₀ l.2
        rw [show K.shifted_value z (bot β₀, ∅) = z (bot β₀) by simp [valuation_system_axioms.shifted_value, valuation_system_axioms.sqrt_2, hz β₀]] at hb
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀)) := by gcongr
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + K.growth_rate_param) * Real.exp (-K.growth_rate_param) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right]
          _ ≤ Real.exp (z (top β₀) - K.sqrt_2 l.2) * Real.exp (-K.growth_rate_param) := by gcongr
          _ ≤ Real.exp (K.shifted_value z l - K.growth_rate_param) := by
              rw [← Real.exp_add, h₀]
              exact Real.exp_le_exp.2 (sub_le_sub_right (le_max_right _ _) _)
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.shifted_value z) K.growth_rate_param morphism_evaluation_at_points).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) not_indep_x
      (fun v l hl => hnone v l hl) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    exact ⟨g, hg.trans (exp_bound_negative_exponent hK hcard)⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
