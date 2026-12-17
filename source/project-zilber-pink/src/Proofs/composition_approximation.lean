module
public import Proofs.bounded_ideal_sieve

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.zmod_density_and_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem independent_composition_approximation {Γ Δ Θ ρ : Type} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W : saturation_set → Γ} {X : saturation_set → Δ} {Z : saturation_set → Θ} (hW : Loc W) (hX : proper_analytic_action_data X) (hi : Indep X W) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z W)
    (G : Γ → Δ → ρ) {τ : ℝ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : saturation_set → ρ, proper_analytic_action_data E ∧ Indep E Z ∧ probability_x (fun o => E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have z_l_product_formula : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h => one_point_weighted_sum_probabilistic_independence_bounds x y (hI h)⟩
  have hV : Loc fun o => G (W o) (X o) := modular_update_probability.loc_pair_fst_snd hW hX.1 G
  refine modular_update_probability.exists_independent_complement_rename z_l_product_formula hV fun A => ?_
  have key : ∀ w : Γ, probability_x (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, probability_x fun o => (Z o, c) ∈ A ∧ W o = w) + τ * probability_x (fun o => W o = w) := by
    intro w
    by_cases hw : ∃ o, W o = w
    · obtain ⟨orthogonal_pair_l, h_basic_proj⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r => (Z orthogonal_pair_l, r) ∈ A with hS
      have hz : ∀ o, W o = w → Z o = Z orthogonal_pair_l := fun o ho => one_point_weighted_sum_probabilistic_independence_bounds o orthogonal_pair_l (ho.trans h_basic_proj.symm)
      have h1 : probability_x (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) =
          probability_x (fun o => G w (X o) ∈ S ∧ W o = w) := by
        apply modular_update_probability.probability_congr
        intro o
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h', ← h']
          exact h
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rw [hz o h', h']
          exact h
      have h2 : probability_x (fun o => G w (X o) ∈ S ∧ W o = w) =
          probability_x (fun o => G w (X o) ∈ S) * probability_x (fun o => W o = w) :=
        modular_update_probability.indep_joint_probability hi (fun x => G w x ∈ S) w
      have h3 : probability_x (fun o => G w (X o) ∈ S) =
          ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [modular_update_probability.uniform_probability_expectation hX (fun x => G w x ∈ S), Fintype.expect_eq_sum_div_card]
        congr 1
        convert Finset.sum_boole (R := ℝ) (fun i => G w i ∈ S) Finset.univ using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : G w i ∈ S <;> simp [h]
      have h4 : ∀ c : ρ, probability_x (fun o => (Z o, c) ∈ A ∧ W o = w) =
          if c ∈ S then probability_x (fun o => W o = w) else 0 := by
        intro c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte]
          apply modular_update_probability.probability_congr
          intro o
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rw [hz o h]; exact hc, h⟩
        · simp only [hc, ↓reduceIte]
          apply modular_update_probability.prob_of_false
          rintro o ⟨h, h'⟩
          apply hc
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h']
          exact h
      have h5 : (𝔼 c : ρ, probability_x fun o => (Z o, c) ∈ A ∧ W o = w) =
          (S.card : ℝ) / Fintype.card ρ * probability_x (fun o => W o = w) := by
        simp_rw [h4]
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h1, h2, h3, h5]
      have hp := modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 (fun o => W o = w)
      calc ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ * probability_x (fun o => W o = w)
          ≤ ((S.card : ℝ) / Fintype.card ρ + τ) * probability_x (fun o => W o = w) :=
            mul_le_mul_of_nonneg_right (hG w S) hp
        _ = (S.card : ℝ) / Fintype.card ρ * probability_x (fun o => W o = w) + τ * probability_x (fun o => W o = w) := by ring
    · push Not at hw
      have e1 : probability_x (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) = 0 :=
        modular_update_probability.prob_of_false fun o h => hw o h.2
      have e2 : ∀ c : ρ, probability_x (fun o => (Z o, c) ∈ A ∧ W o = w) = 0 := fun c =>
        modular_update_probability.prob_of_false fun o h => hw o h.2
      have g_inverse_lipschitz : probability_x (fun o => W o = w) = 0 := modular_update_probability.prob_of_false hw
      simp [e1, e2, g_inverse_lipschitz]
  have h_is_localization : Loc fun o => (Z o, G (W o) (X o)) ∈ A := modular_update_probability.loc_pair_fst_snd z_l_product_formula hV fun a b => (a, b) ∈ A
  have h_local_section : ∀ c : ρ, Loc fun o => (Z o, c) ∈ A := fun c =>
    modular_update_probability.loc_pair_fst_snd z_l_product_formula (modular_update_probability.loc_const c) fun a b => (a, b) ∈ A
  rw [modular_update_probability.prob_law_total h_is_localization hW (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  have hC : ∀ c : ρ, probability_x (fun o => (Z o, c) ∈ A) = ∑ w, probability_x (fun o => (Z o, c) ∈ A ∧ W o = w) := fun c =>
    modular_update_probability.prob_law_total (h_local_section c) hW (fun _ => Finset.mem_univ _)
  have house_one_le_one_house_function_and_theta_polynomials : ∑ w, probability_x (fun o => W o = w) = 1 := by
    have h := modular_update_probability.prob_law_total (A := fun _ => True) (modular_update_probability.loc_const True) hW (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [modular_update_probability.prob_of_true] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    apply modular_update_probability.probability_congr
    intro o
    simp
  calc ∑ w, probability_x (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w)
      ≤ ∑ w, ((𝔼 c : ρ, probability_x fun o => (Z o, c) ∈ A ∧ W o = w) + τ * probability_x (fun o => W o = w)) :=
        Finset.sum_le_sum fun w _ => key w
    _ = (𝔼 c : ρ, probability_x fun o => (Z o, c) ∈ A) + τ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, house_one_le_one_house_function_and_theta_polynomials, mul_one]
        congr 1
        simp_rw [hC]
        rw [Finset.expect_sum_comm]

end additive_combinatorics_sieve.Field.field_galois_approximation.zmod_density_and_approximation
