module
public import Proofs.valuation_linear_recurrence
public import Proofs.char_bound_avoidance
public import Proofs.adjoin_separation_top
public import Proofs.valuation_separation_ordering
public import Proofs.polynomial_degree_drop

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]

theorem existence_of_polynomial_factorization_linear_recurrence_and_polynomial_bounds {io : Type} [Fintype io] {A : derivation_structure_standard_etale_charts k L} {n n₀ c : ℕ} (hA : A.degree = n)
    (hg : 2 * genus_2 k L + 1 ≤ n) (hc : char_not_divides_up_to_c k c) (derivation_valuation_transfer_from_hypotheses : n₀ * n + n ≤ c) {e : io → L}
    (he : Submodule.span k (Set.range e) = bounded_element_submodule A) (T : Finset (place_type_measure_minkowski_constructions k L)) (hT : T.Nonempty)
    (hcard : T.card ≤ n₀) {s₀ : L} (hs₀ : s₀ ∈ bounded_element_submodule A) (hex : ∀ P ∈ T, valuation_exponential_condition A s₀ P) :
    ∃ (la₁ la₂ : io → Fin (c + 1)) (G : k[X][Y]),
      full_triple_polynomial_structure A ![s₀, weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la₁, weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la₂] G ∧
        ∀ P ∈ T, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la₁ / s₀) (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la₂ / s₀) G P := by
  classical
  have g_analytic_at : 2 * (genus_2 k L : ℤ) + 1 ≤ A.degree := by rw [hA]; exact_mod_cast hg
  obtain ⟨P₀, hP₀⟩ := hT
  have hs0 : s₀ ≠ 0 := (hex P₀ hP₀).ne_zero_of_equiv
  have hmem : ∀ la : io → Fin (c + 1), weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la ∈ bounded_element_submodule A := fun la => he ▸ weighted_sum_in_span_linear_recurrence_and_polynomial_bounds e la
  have hlt : ∀ {P : place_type_measure_minkowski_constructions k L} {f : L}, valuation_exponential_condition A s₀ P → P.1 f < 1 →
      P.1 (f * s₀) < WithZero.exp (A P) := fun h hf => by
    rw [map_mul, h]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 WithZero.exp_ne_zero) hf
  have hle : ∀ {P : place_type_measure_minkowski_constructions k L} {t : L}, valuation_exponential_condition A s₀ P → t ∈ bounded_element_submodule A → P.1 (t / s₀) ≤ 1 := by
    intro P t h ht
    have := mem_bounded_iff_valuation_bound.1 ht P
    rw [← h, ← div_mul_cancel₀ t hs0, map_mul] at this
    exact (mul_le_iff_le_one_left (zero_lt_iff.2 (by rw [h]; exact WithZero.exp_ne_zero))).1 this
  have hsub : ∀ {D : derivation_structure_standard_etale_charts k L} {P : place_type_measure_minkowski_constructions k L} {f : L}, f ∈ bounded_element_submodule D → P.1 f < WithZero.exp (D P) →
      f ∈ bounded_element_submodule (D - scaled_base_point P) := fun hf h => by
    by_contra h'
    exact h.ne ((relation_iff_not_in_spectrum hf).2 h')
  have log_height_division_bound : ∀ (t : L) (b : k), t - b • s₀ = (t / s₀ - algebraMap k L b) * s₀ := fun t b => by
    rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ t hs0]
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ b : k, b • s₀ ∈ (k ∙ s₀) := fun b =>
    Submodule.smul_mem _ b (Submodule.mem_span_singleton_self s₀)
  have hsup : ∀ P Q : place_type_measure_minkowski_constructions k L, ¬bounded_element_submodule A ≤ (k ∙ s₀) ⊔ bounded_element_submodule (A - scaled_base_point P - scaled_base_point Q) := fun P Q h => by
    have h1 := Submodule.finrank_mono h
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (k ∙ s₀) (bounded_element_submodule (A - scaled_base_point P - scaled_base_point Q))
    have h3 := degree_drop_by_two g_analytic_at P Q
    rw [finrank_span_singleton hs0] at h2
    unfold bounded_dimension at h3
    omega
  have existence_special_eigenvector : ∀ Q : place_type_measure_minkowski_constructions k L, ¬bounded_element_submodule A ≤ bounded_element_submodule (A - scaled_base_point Q) := fun Q h => by
    have h1 := Submodule.finrank_mono h
    have hQ : (scaled_base_point Q : derivation_structure_standard_etale_charts k L).degree = 1 := Finsupp.degree_single Q 1
    have h2 := degree_plus_one_identity (D := A) (by omega)
    have h3 := degree_plus_one_identity (D := A - scaled_base_point Q) (by rw [map_sub]; omega)
    rw [map_sub] at h3
    unfold bounded_dimension at h2 h3
    omega
  obtain ⟨Z₀, finite_complement, zero_set_exists⟩ := finite_complement_of_relation hs₀ hs0
  have hn₀ : n₀ ≤ n₀ * n := Nat.le_mul_of_pos_right n₀ (by omega)
  obtain ⟨la₁, avoid_submodules⟩ := avoid_finitely_many_submodules hc e (Z₀.disjSum T)
    (by rw [Finset.card_disjSum]; omega)
    (Sum.elim (fun Q => bounded_element_submodule (A - scaled_base_point Q)) fun P => (k ∙ s₀) ⊔ bounded_element_submodule (A - scaled_base_point P - scaled_base_point P))
    (by rintro (Q | P) - <;> rw [he]; exacts [existence_special_eigenvector Q, hsup P P])
  set s₁ := weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la₁
  have h_one_in_sup : ∀ P ∈ T, s₁ ∉ (k ∙ s₀) ⊔ bounded_element_submodule (A - scaled_base_point P - scaled_base_point P) := fun P hP =>
    avoid_submodules (.inr P) (Finset.inr_mem_disjSum.2 hP)
  have h_generic : ∀ P, valuation_exponential_condition A s₀ P ∨ valuation_exponential_condition A s₁ P := fun P => by
    by_cases h : valuation_exponential_condition A s₀ P
    · exact .inl h
    · exact .inr ((relation_iff_not_in_spectrum (hmem la₁)).2
        (avoid_submodules (.inl P) (Finset.inl_mem_disjSum.2 ((zero_set_exists P).2 h))))
  set a : place_type_measure_minkowski_constructions k L → k := fun P => P.ev (s₁ / s₀)
  have hd : ∀ P, s₁ - a P • s₀ ∈ bounded_element_submodule A := fun P => sub_mem (hmem la₁) (Submodule.smul_mem _ _ hs₀)
  have moller_character_formula : ∀ P ∈ T, s₁ - a P • s₀ ≠ 0 := fun P hP h => h_one_in_sup P hP <| by
    rw [sub_eq_zero.1 h]
    exact Submodule.mem_sup_left (aeval_scaling_homogeneous_norm_and_integral_dependence _)
  have hx1 : ∀ P ∈ T, P.valuation_log_val (s₁ / s₀ - algebraMap k L (a P)) = 1 := fun P hP => by
    have eval_lt_exp : P.1 (s₁ - a P • s₀) < WithZero.exp (A P) := by
      rw [log_height_division_bound]
      exact hlt (hex P hP) (P.ring_hom_to_spec_construction (hle (hex P hP) (hmem la₁)))
    have hnot : s₁ - a P • s₀ ∉ bounded_element_submodule (A - scaled_base_point P - scaled_base_point P) := fun h => h_one_in_sup P hP <|
      Submodule.mem_sup.2 ⟨_, aeval_scaling_homogeneous_norm_and_integral_dependence (a P), _, h, add_sub_cancel _ _⟩
    have h := (relation_iff_eval_eq_neg (moller_character_formula P hP)).1 (valuation_equals_exp_of_membership_split (hsub (hd P) eval_lt_exp) hnot)
    have kernel_nonzero : s₁ / s₀ - algebraMap k L (a P) ≠ 0 := fun h' => moller_character_formula P hP (by rw [log_height_division_bound, h', zero_mul])
    rw [log_height_division_bound, P.valuation_mul_brunn_minkowski_lattice kernel_nonzero hs0, (relation_iff_eval_eq_neg hs0).1 (hex P hP)] at h
    simp at h
    omega
  have : ∀ P, ∃ Z : Finset (place_type_measure_minkowski_constructions k L), P ∈ T →
      (Z.card : ℤ) ≤ A.degree ∧ ∀ Q, Q ∈ Z ↔ ¬valuation_exponential_condition A (s₁ - a P • s₀) Q := fun P =>
    if hP : P ∈ T then (finite_complement_of_relation (hd P) (moller_character_formula P hP)).imp fun _ morphism_evaluation_at_points _ => morphism_evaluation_at_points
    else ⟨∅, fun h => (hP h).elim⟩
  choose Z morphism_evaluation_at_points using this
  obtain ⟨la₂, h_avoid_submodule⟩ := avoid_finitely_many_submodules hc e (T.sigma Z)
    (by
      have h := Finset.sum_le_card_nsmul T (fun P => (Z P).card) n fun P hP => by
        have := (morphism_evaluation_at_points P hP).1; omega
      rw [Finset.card_sigma]
      have := Nat.mul_le_mul_right n hcard
      rw [smul_eq_mul] at h
      omega)
    (fun j => (k ∙ s₀) ⊔ bounded_element_submodule (A - scaled_base_point j.1 - scaled_base_point j.2)) fun j _ => by rw [he]; exact hsup _ _
  set s₂ := weighted_sum_eval_linear_recurrence_and_polynomial_bounds e la₂
  set b : place_type_measure_minkowski_constructions k L → k := fun P => P.ev (s₂ / s₀)
  have hy1 : ∀ P ∈ T, P.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 := fun P hP =>
    P.ring_hom_to_spec_construction (hle (hex P hP) (hmem la₂))
  have hsep : ∀ P ∈ T, ∀ Q : place_type_measure_minkowski_constructions k L, Q.1 (s₁ / s₀ - algebraMap k L (a P)) < 1 →
      Q.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 → Q = P := by
    intro P hP Q hx hy
    by_contra hQP
    have h_log_height_nonneg_2 : valuation_exponential_condition A s₀ Q := by
      rcases h_generic Q with h | h
      · exact h
      have hle₁ : Q.1 (s₁ / s₀) ≤ 1 := by
        rw [← sub_add_cancel (s₁ / s₀) (algebraMap k L (a P))]
        exact Q.1.map_add_le hx.le ((Q.valuation_le_one_implies_int_val_nonneg _).1 (Q.valuation_base_field_trivial _).ge)
      have : Q.1 s₁ ≤ Q.1 s₀ := by
        rw [← div_mul_cancel₀ s₁ hs0, map_mul]
        exact mul_le_of_le_one_left' hle₁
      exact le_antisymm (mem_bounded_iff_valuation_bound.1 hs₀ Q) (h.symm.trans_le this)
    have h_weighted_eq : Q ∈ Z P := ((morphism_evaluation_at_points P hP).2 Q).2 fun h => (hlt h_log_height_nonneg_2 hx).ne (by rw [← log_height_division_bound]; exact h)
    refine h_avoid_submodule ⟨P, Q⟩ (Finset.mem_sigma.2 ⟨hP, h_weighted_eq⟩) <|
      Submodule.mem_sup.2 ⟨_, aeval_scaling_homogeneous_norm_and_integral_dependence (b P), _, ?_, add_sub_cancel _ _⟩
    have hP' := hsub (sub_mem (hmem la₂) (Submodule.smul_mem _ (b P) hs₀))
      (by rw [log_height_division_bound]; exact hlt (hex P hP) (hy1 P hP))
    refine hsub hP' ?_
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero, log_height_division_bound]
    exact hlt h_log_height_nonneg_2 hy
  have hX : ratio_first_second ![s₀, s₁, s₂] = s₁ / s₀ := rfl
  have eventually_near_zero : triple_valuation_structure A ![s₀, s₁, s₂] :=
    { mem := fun i => by fin_cases i <;> simp [hs₀] <;> exact hmem _
      free := h_generic
      transcendental := transcendental_iff_not_in_range.2 fun ⟨c', hc'⟩ => by
        have h := hx1 P₀ hP₀
        rw [← hX, ← hc', ← map_sub, place_type_measure_minkowski_constructions.valuation_base_field_trivial] at h
        exact zero_ne_one h
      adjoin_conjugate_ranges_is_top := adjoin_eq_top_under_separation  P₀ (hx1 P₀ hP₀) (hy1 P₀ hP₀) (hsep P₀ hP₀) }
  obtain ⟨G, hG⟩ := eventually_near_zero.existence_of_good_polynomial_linear_recurrence_and_polynomial_bounds (by
    rw [hA, Int.cast_natCast]
    exact hc n (by omega) (by omega))
  exact ⟨la₁, la₂, G, hG, fun P hP =>
    hG.half_module.separated_points_implies_relation P (hx1 P hP) (hy1 P hP) (hsep P hP)⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
