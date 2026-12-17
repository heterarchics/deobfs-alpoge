import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_key_existence_property_via_lift

def cone_mk {n : ℕ} (X : transcendence_cone_data n) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds _ Unit g g' H H).1 h hb, he⟩

theorem cone_rank_monotone {n r : ℕ} (X : transcendence_cone_data n) {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.good_tuple_structure_truncated_gauge_approximation s e) :
    X.good_tuple_structure_truncated_gauge_approximation s' e :=
  ⟨he.1.trans h, fun i => evaluation_divisibility_monotone h (he.2 i)⟩

theorem genericity_monotone_in_degree_field {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K} {s s' : ℕ} (h : s ≤ s')
    (hs : has_rational_expansion s τ) : has_rational_expansion s' τ := by
  obtain ⟨hi, hn, r, hr, w, hw, hg⟩ := hs
  exact ⟨hi, hn.trans h, r, hr.trans h, w, fun l => evaluation_divisibility_monotone h (hw l), hg⟩

theorem system_cone_monotone {n : ℕ} (P : cone_cover_data n) {s s' : ℕ} (h : s ≤ s') (hP : P.size_bound_class s) : P.size_bound_class s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨genericity_monotone_in_degree_field h h1, cone_rank_monotone _ h h2, h3.trans h, fun C hC => ?_⟩
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := h4 C hC
  exact ⟨genericity_monotone_in_degree_field h c1, cone_rank_monotone _ h c2, evaluation_divisibility_monotone h matrix_divisibility_implies_subspace_preservation⟩

theorem automorphism_commutes_aeval {n : ℕ} {X Y : transcendence_cone_data n} (ι : X.K →+* Y.K) (hι : ι ∘ X.τ = Y.τ)
    (H : MvPolynomial (Fin n) ℤ) : ι (aeval X.τ H) = aeval Y.τ H := by
  rw [← hι]
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, Function.comp_apply]

theorem aeval_nonvanishing {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  intro h0
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) H ≠ 0 := by
    intro h
    apply hH
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap ℤ ℚ)) :=
      MvPolynomial.map_injective _ (RingHom.injective_int _)
    exact hinj (by rw [h, map_zero])
  apply hm
  apply hτ
  rw [map_zero, MvPolynomial.aeval_map_algebraMap]
  exact h0

theorem congruence_preserved_under_span {n N : ℕ} (X : transcendence_cone_data n) (O : ValuationSubring X.K)
    (hO : ∀ q : ℚ, (q : X.K) ∈ O) (k : ℕ) (z : Fin N → X.K) (hz : ∀ j, X.valuation_height_bounds_2 O k (z j)) :
    ∀ x ∈ Submodule.span ℚ (Set.range z), X.valuation_height_bounds_2 O k x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hz j
  | zero =>
    intro B _ _
    simp
  | add x y _ _ hx hy =>
    intro B hB hl
    exact (Valuation.map_add _ _ _).trans (max_le (hx B hB hl) (hy B hB hl))
  | smul q x _ hx =>
    intro B hB hl
    rw [Rat.smul_def, map_mul]
    have hq : O.valuation (q : X.K) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO q)
    calc O.valuation (q : X.K) * O.valuation x ≤ 1 * B ^ k :=
          mul_le_mul' hq (hx B hB hl)
      _ = B ^ k := one_mul _

end cone_key_existence_property_via_lift

theorem cone_key_existence_property_via_lift : cone_lift_transfer_10 := by
  intro h_covariance hPow G G' hGG' intro_hypothesis_2 option_ext_witt_vector main_implication_5 evaluate_at_infty s n P f hPs hf h_solution_exists
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  obtain ⟨h_extra_32, h_intro_var_46, -⟩ := intro_hypothesis_2
  have hf1 : P.valid_transition 1 f := by
    obtain ⟨i, hi⟩ := P.one
    simpa [hi] using h_solution_exists i
  obtain ⟨N, e, factorization_eq_2, h_deformation⟩ := main_implication_5 s n P hPs
  have h_obtained_2 : f ∈ matrix_image e := h_deformation f hf1
  have hns : n ≤ s := hPs.1.2.1
  have hms : P.m ≤ s := hPs.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = G (G s) := ⟨_, rfl⟩
  have h_s_le_s1 : s ≤ s1 := by
    have := hG.le_iterate_self 2 s
    simpa [hs1] using this
  have h_g_s_le_s1 : G s ≤ s1 := by rw [hs1]; exact (hG.lower_tail_sup (G s)).le
  obtain ⟨H, h_alg_indep_apply, h_second_component_18, -, hHp⟩ := option_ext_witt_vector s1 n (hns.trans h_s_le_s1)
  have negation_vector_bound_3 : ∀ C ∈ P.log, bounded_dependence_with_constant s1 C.Y.τ 1 ∧ ∀ j, bounded_dependence_with_constant s1 C.Y.τ (C.a * C.ι (e j)) := by
    intro C hC
    have ha : bounded_dependence_with_constant s C.Y.τ C.a := (hPs.2.2.2 C hC).2.2
    have height_invariance_under_field_embedding := ((h_covariance n C.Y).1 P.B C.ι C.map).2.2.1
    have h_remainder_6 : ∀ j, bounded_dependence_with_constant (G s) C.Y.τ (C.ι (e j)) := fun j => (height_invariance_under_field_embedding (G s) (e j)).mpr (factorization_eq_2.2 j)
    have ha' : bounded_dependence_with_constant (G s) C.Y.τ C.a := cone_key_existence_property_via_lift.evaluation_divisibility_monotone (hG.lower_tail_sup s).le ha
    refine ⟨?_, fun j => ?_⟩
    · have := (h_extra_32 (cone_key_existence_property_via_lift.cone_mk C.Y) s C.a C.a ha ha).2.2.2.2.2 1
        (by simpa using Nat.one_le_two_pow)
      have h1 := cone_key_existence_property_via_lift.evaluation_divisibility_monotone h_g_s_le_s1 this
      rw [Int.cast_one] at h1
      exact h1
    · have := (h_extra_32 (cone_key_existence_property_via_lift.cone_mk C.Y) (G s) C.a (C.ι (e j)) ha' (h_remainder_6 j)).2.1
      rw [hs1]
      exact this
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = aeval P.B.τ H := ⟨_, rfl⟩
  have h_ne_zero_right : Δ ≠ 0 := hΔ ▸ cone_key_existence_property_via_lift.aeval_nonvanishing P.B.basis.1 h_alg_indep_apply
  obtain ⟨L, hL⟩ : ∃ L, L = G s1 + 2 * n * P.m + 1 := ⟨_, rfl⟩
  have h_second_component_5 : ∀ b ∈ matrix_image e, ∀ C ∈ P.log, ∀ O, rationals_and_elements_in_valuation_subring O C.t →
      C.Y.valuation_height_bounds_2 O (G s1) (C.ι Δ) ∧ C.Y.valuation_height_bounds_2 O (G s1) (C.a * C.ι (Δ * b)) := by
    intro b hb C hC O hO
    have h_aeval_compat : C.ι Δ = aeval C.Y.τ H := hΔ ▸ cone_key_existence_property_via_lift.automorphism_commutes_aeval C.ι C.map H
    refine ⟨?_, ?_⟩
    · have := hHp C.Y O 1 (negation_vector_bound_3 C hC).1
      simpa [h_aeval_compat] using this
    · have hz : ∀ j, C.Y.valuation_height_bounds_2 O (G s1) (aeval C.Y.τ H * (C.a * C.ι (e j))) :=
        fun j => hHp C.Y O _ ((negation_vector_bound_3 C hC).2 j)
      have h_linear_map_3 : ∀ x ∈ matrix_image e, aeval C.Y.τ H * (C.a * C.ι x) ∈
          Submodule.span ℚ (Set.range fun j => aeval C.Y.τ H * (C.a * C.ι (e j))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, mul_add, mul_add]
          exact add_mem hx hy
        | smul q x _ hx =>
          have : aeval C.Y.τ H * (C.a * C.ι (q • x)) = q • (aeval C.Y.τ H * (C.a * C.ι x)) := by
            rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]
            ring
          rw [this]
          exact Submodule.smul_mem _ q hx
      have := cone_key_existence_property_via_lift.congruence_preserved_under_span C.Y O hO.1 (G s1) _ hz _ (h_linear_map_3 b hb)
      have e2 : C.a * C.ι (Δ * b) = aeval C.Y.τ H * (C.a * C.ι b) := by
        rw [map_mul, h_aeval_compat]
        ring
      rw [e2]
      exact this
  obtain ⟨s2, pfaffian_as_determinant_of_submatrix⟩ : ∃ s2, s2 = L + G s := ⟨_, rfl⟩
  obtain ⟨b, h_li, corollary_Q, w_corollary_bound, h_obtained_12⟩ :=
    evaluate_at_infty s2 n L N P e (cone_key_existence_property_via_lift.system_cone_monotone P (by have := (hG.lower_tail_sup s).le; omega) hPs)
      (cone_key_existence_property_via_lift.cone_rank_monotone _ (by omega) factorization_eq_2) (by omega) f h_obtained_2 hf h_solution_exists
  have hres : P.valid_transition L (b ^ L * Δ) := by
    have := hPow n (G s1) P b Δ (hL ▸ h_obtained_12) (h_second_component_5 b h_li)
    rw [hL]
    exact this
  obtain ⟨main_theorem_chain_2_main_implication_chains, h_unit_valuation_2⟩ : ∃ main_theorem_chain_2_main_implication_chains, main_theorem_chain_2_main_implication_chains = G s2 + L + G s1 := ⟨_, rfl⟩
  have hsize : bounded_dependence_with_constant (G main_theorem_chain_2_main_implication_chains) P.B.τ (b ^ L * Δ) := by
    obtain ⟨i0, -⟩ := P.one
    have hy0 : bounded_dependence_with_constant s P.B.τ (P.y i0) := hPs.2.1.2 i0
    have hτ : ∀ l, bounded_dependence_with_constant (G s) P.B.τ (P.B.τ l) :=
      (h_extra_32 (cone_key_existence_property_via_lift.cone_mk P.B) s (P.y i0) (P.y i0) hy0 hy0).2.2.2.2.1
    have g_le_s2 : G s ≤ s2 := by omega
    have g_bound : G s2 ≤ main_theorem_chain_2_main_implication_chains := by omega
    have h_s2_le_g_s2 : s2 ≤ G s2 := (hG.lower_tail_sup s2).le
    let w : Option (Fin n) → P.B.K := fun o => o.elim b P.B.τ
    have hw : ∀ l, bounded_dependence_with_constant main_theorem_chain_2_main_implication_chains (cone_key_existence_property_via_lift.cone_mk P.B).y (w l) := by
      intro l
      cases l with
      | none => exact cone_key_existence_property_via_lift.evaluation_divisibility_monotone g_bound w_corollary_bound
      | some i => exact cone_key_existence_property_via_lift.evaluation_divisibility_monotone (by omega) (hτ i)
    have hquot : bounded_rational_expression main_theorem_chain_2_main_implication_chains w (b ^ L * Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some H, 1, ?_, ?_, by simp, ?_⟩
      · have deriv_integrable_2 := bounded_poly_closure_properties_holds (Option (Fin n)) (Fin n) 1 0 (MvPolynomial.X none) 0
        have h1 := deriv_integrable_2.2.2.2.2.2.2.2.1 (deriv_integrable_2.2.2.1 none) L
        have h2 := (bounded_poly_closure_properties_holds (Fin n) (Option (Fin n)) (G s1) 0 H 0).2.2.2.2.2.2.2.2.2.1 h_second_component_18 some
        have h3 := (bounded_poly_closure_properties_holds (Option (Fin n)) (Fin n) (L * 1) (G s1)
          (MvPolynomial.X none ^ L) (rename some H)).2.2.2.2.2.2.1 h1 h2
        exact (bounded_poly_closure_properties_holds (Option (Fin n)) (Fin n) (L * 1 + G s1) main_theorem_chain_2_main_implication_chains _ 0).1 (by omega) h3
      · have := (bounded_poly_closure_properties_holds (Option (Fin n)) (Fin n) main_theorem_chain_2_main_implication_chains 0 0 0).2.2.2.1 1
          (by simpa using Nat.one_le_two_pow)
        simpa using this
      · simp [w, hΔ, aeval_rename, Function.comp_def]
    exact (h_intro_var_46 (cone_key_existence_property_via_lift.cone_mk P.B) main_theorem_chain_2_main_implication_chains (Option (Fin n))).1 w _ hw hquot
  have wronskian_valuation_bounds_2 : G s ≤ G^[1] s := by simp
  have h_s1_ne_zero : s1 ≤ G^[2] s := hs1 ▸ hG.iterate_bound_apply_g wronskian_valuation_bounds_2
  have iterate_bound_3 : G s1 ≤ G^[3] s := hG.iterate_bound_apply_g h_s1_ne_zero
  have hn3 : n ≤ G^[3] s := hns.trans (hG.le_iterate_self 3 s)
  have m_ge_three : P.m ≤ G^[3] s := hms.trans (hG.le_iterate_self 3 s)
  have h23 : 2 ≤ G^[3] s := le_trans (by norm_num) (hG.up (hG.thousand_le_double_iterate s) (by norm_num))
  have h4 : 2 * n ≤ G^[4] s := hG.entropy_subadditive h23 hn3
  have h5 : 2 * n * P.m ≤ G^[5] s := hG.entropy_subadditive h4 (hG.up m_ge_three (by norm_num))
  have reduction_coordinate_height_dichotomy : G s1 + 2 * n * P.m ≤ G^[6] s := hG.c_plus_8_le_C (hG.up iterate_bound_3 (by norm_num)) h5
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ G^[6] s := le_trans (by norm_num) (hG.up h23 (by norm_num))
  have intertwining_data : L ≤ G^[7] s := hL ▸ hG.c_plus_8_le_C reduction_coordinate_height_dichotomy house_one_le_one_house_function_and_theta_polynomials
  have h_respects_complexes : s2 ≤ G^[8] s := pfaffian_as_determinant_of_submatrix ▸ hG.c_plus_8_le_C intertwining_data (hG.up wronskian_valuation_bounds_2 (by norm_num))
  have iterate_bound : G s2 ≤ G^[9] s := hG.iterate_bound_apply_g h_respects_complexes
  have eval_sum_result : G s2 + L ≤ G^[10] s := hG.c_plus_8_le_C iterate_bound (hG.up intertwining_data (by norm_num))
  have h_chain_le_iterate : main_theorem_chain_2_main_implication_chains ≤ G^[11] s := h_unit_valuation_2 ▸ hG.c_plus_8_le_C eval_sum_result (hG.up iterate_bound_3 (by norm_num))
  have h_growth_bound_13 : G main_theorem_chain_2_main_implication_chains ≤ G' s := hGG'.le (hG.iterate_bound_apply_g h_chain_le_iterate) (by norm_num)
  have gamma_reduced_eq : L ≤ G' s := hGG'.le intertwining_data (by norm_num)
  exact ⟨L, b ^ L * Δ, by omega, gamma_reduced_eq, mul_ne_zero (pow_ne_zero _ corollary_Q) h_ne_zero_right,
    cone_key_existence_property_via_lift.evaluation_divisibility_monotone h_growth_bound_13 hsize, hres⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
