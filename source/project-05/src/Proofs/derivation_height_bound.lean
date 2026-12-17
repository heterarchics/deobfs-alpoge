module
public import Proofs.derivation_degree_bounds_2
public import Proofs.algebraic_independence_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transcendence_derivation_height
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_option_map (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] (θ : S.k)
    (ξ : Fin (S.r + 1) → K) (q : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval ξ (derivations_and_power_series_independence.main_theorem_41 θ q) =
      aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k K θ) ξ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [derivations_and_power_series_independence.main_theorem_41]
  | add p q hp hq => simp only [derivations_and_power_series_independence.main_theorem_41, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [derivations_and_power_series_independence.main_theorem_41, map_mul] at hp ⊢
    rw [hp]
    cases i <;> simp

theorem derivative_preserves_height_bound_transcendence_derivation_height {G : ℕ → ℕ} (hG : size_bound_class.entropy_admissibility G) (h_thousand_le : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {K : Type} [Field K] [CharZero K] [Algebra S.k K] {τ : Type} [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hgm : g ≤ m) (L : IntermediateField ℚ K)
    (hθ : algebraMap S.k K θ ∈ L) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ l, ξ l ∈ L ∧ bounded_dependence_with_constant m y (ξ l)) (D : K → K) (hD : ∀ l, D (ξ l) ∈ L ∧ bounded_dependence_with_constant m y (D (ξ l)))
    (a : Fin S.ω.g) : S.ω.gen_element_of_index_schanuel_main_existence a o ξ D ∈ L ∧ bounded_dependence_with_constant (G^[2] m) y (S.ω.gen_element_of_index_schanuel_main_existence a o ξ D) := by
  obtain ⟨_, matrix_step_data, -⟩ := id hS
  choose q hq h_approx_2 using fun l => matrix_step_data.2.2.2.2.2.2.2 a o l
  let w : Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1) → K :=
    Sum.elim (fun j => j.elim (algebraMap S.k K θ) ξ) fun l => D (ξ l)
  let Q : MvPolynomial (Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1)) ℤ :=
    ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
  have hQ : aeval w Q = S.ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
    simp only [Q, map_sum, map_mul, aeval_rename, aeval_X, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h_approx_2 l, aeval_option_map]
    rfl
  have h_witness_17 : ∀ j, w j ∈ L := by
    rintro ((_ | l) | l)
    · exact hθ
    · exact (hξ l).1
    · exact (hD l).1
  have hr : S.r + 1 ≤ g := matrix_step_data.2.2.2.1
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_thousand_le.2 m)
  have hQb : bounded_height_number_field_structure (G m) Q := by
    have h := bounded_height_number_field_structure.finsum_x Finset.univ (fun l => rename Sum.inl (q l) * X (Sum.inr l)) (g := g + 1)
      (fun l _ => ((hq l).rename _).mul (poly_variable_degree_bound _))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono (by nlinarith)
  have hm : m ≤ G m := (h_thousand_le.lower_tail_sup m).le
  refine ⟨hQ ▸ aeval_preserves_intermediate_field_transcendence_derivation_height L w h_witness_17 Q, ?_⟩
  refine ((hG.2.1 : size_bound_class.number_field_p_adic_transfer G) { K := K, τ := τ, y := y, indep := hy } (G m) _).1 w _ (fun j => ?_)
    ⟨Q, 1, hQb, one_is_approximable_at_every_degree _, by simp, by rw [map_one, one_mul, hQ]⟩
  rcases j with (_ | l) | l
  · exact (number_field_setup.algebraic_independence_transfer_transcendence_setup S hS y).mono (hgm.trans hm)
  · exact (hξ l).2.mono hm
  · exact (hD l).2.mono hm

end valuation_height_bounds_4.derivation_height_main.transcendence_derivation_height
