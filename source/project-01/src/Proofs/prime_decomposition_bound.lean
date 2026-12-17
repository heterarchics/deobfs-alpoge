import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace prime_decomposition_bound

lemma prime_not_divides_small_abs {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma existence_decomposition_with_bound (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : monomial_kind ι) (D W : ℕ) (P₀ : Prop)
    (hL : κ.monomial_kind_bounded W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.valuation_log_sup D W ∧ has_int_sieve_bilinear_intersection_axioms_2 p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩, Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [monomial_kind.valuation_log_sup, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [monomial_kind.valuation_log_sup, h]
    · exact prime_not_divides_small_abs (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [monomial_kind.valuation_log_sup, h]

end prime_decomposition_bound

open prime_decomposition_bound in
theorem main_theorem_part2_result : prime_decomposition_bound := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ hk h_last_component_16 hI
  obtain ⟨hxu, -, differentiability_of_specific_matrix_map⟩ := hC.structure_property_gamma.2 f
  obtain ⟨hy0, -, -, -⟩ := differentiability_of_specific_matrix_map j
  have hsize := hC.size
  have h_d_in_adjoin := hC.degree_lt
  have h_n_component := hC.main_conjunction_of_bounds.2.2.2.1 f
  obtain ⟨N, δ, h_power_bound_2, h_index_eq, hδ, hN⟩ := existence_decomposition_with_bound p (P.shape f) D W _ h_n_component (by have := hC.g_lt_p; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h_n_component.1 l
      _ = (s + r) * W := by simp
  have h_det_norm_eq : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_n_le_d : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_poly_ineq_2 : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [h_poly_ineq_2] at hk
  have hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, iterated_power_tower_bounded_height_finiteness p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.finite_field_main_approximation.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have h_mem_t_3 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.finite_field_main_approximation.2.2.2 _ _ N h_index_eq)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have eventually_near_zero : ∀ l a, z.u (P.shape f).real * P.fin2_decompose z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) := by
    intro l a
    simp only [elimination_data_witt_vector_valuation_filtration_3.fin2_decompose]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have h_ball_bound := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.fin2_decompose z j f) w 𝔅 I hΓ (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ h_mem_t_3 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) eventually_near_zero hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) h_last_component_16 hI
  rw [h_power_bound_2] at h_ball_bound
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) h_ball_bound
  have hsub := (hL p K (m + 1) _ S (P.indicator_map z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.indicator_map z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end bounded_height_framework_2.witt_vector_valuation_filtration
