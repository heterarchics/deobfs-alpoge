import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace witt_vector_norm_bound

theorem predicate_monotone_real_bound (f_is_additive : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : derivation_in_unit_ball p K n w c a) : derivation_in_unit_ball p K n w c' a := fun j hj =>
  (f_is_additive p K n η S w).1 (by gcongr) (ha j hj)

theorem witt_vector_bound_preserved_under_operation (f_is_additive : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (z : subadditive_bound_class s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, derivation_in_unit_ball p K n w g (z.ν l a)) (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : derivation_in_unit_ball p K n w g (P.extend_derivations_to_adjoin z j l a) := by
  have hint := (f_is_additive p K n η S w).2.2.2.2.1
  have h0 : derivation_in_unit_ball p K n w g (0 : WittVector p S) :=
    predicate_monotone_real_bound f_is_additive (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : derivation_in_unit_ball p K n w g (1 : WittVector p S) :=
    predicate_monotone_real_bound f_is_additive (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end witt_vector_norm_bound

theorem main_theorem_part1_result : witt_vector_norm_bound := by
  intro f_is_additive normal val_monotone_dual_step_coupling_integrals weight h_finsupp_reindex p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 I hC hΓ hk
    h_last_component_16 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x (P.std_index_map z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ h_last_component_16 hI ?_
  · have hrel : eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : Fin r × Option A => i.2.elim (witt_eval_hom_witt_vector_polynomial_idioms p K z.x (ρ i.1))
          fun a => ∑ l, witt_eval_hom_witt_vector_polynomial_idioms p K z.x (pderiv l (ρ i.1)) * P.std_index_map z s l a) ≤ span_from_polynomials p m k ρ z := by
      have h := h_finsupp_reindex p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (kernel_eval_hom (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold span_from_polynomials
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [kernel_eval_hom, witt_eval_hom_witt_vector_polynomial_idioms, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, kernel_eval_hom, elimination_data_witt_vector_valuation_filtration_3.std_index_map, elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, iterated_power_tower_bounded_height_finiteness p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.finite_field_main_approximation.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact val_monotone_dual_step_coupling_integrals p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.valuation_lt_one_iff_membership
  · intro l
    have hx : derivation_in_unit_ball p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨witt_vector_norm_bound.predicate_monotone_real_bound f_is_additive hle hx, fun a => ?_⟩
    have h := (f_is_additive p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (witt_vector_norm_bound.witt_vector_bound_preserved_under_operation f_is_additive P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show derivation_in_unit_ball p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.extend_derivations_to_adjoin z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.witt_unit_cond
    exact ⟨witt_vector_norm_bound.predicate_monotone_real_bound f_is_additive hle h1, a', ha', witt_vector_norm_bound.predicate_monotone_real_bound f_is_additive hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.main_conjunction_of_bounds.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end bounded_height_framework_2.witt_vector_valuation_filtration
