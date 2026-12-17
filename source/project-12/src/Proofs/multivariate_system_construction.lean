import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace recursive_step_monotonicity

abbrev base_index_type_multivariate_system_construction := Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 7)

abbrev fiber_type_sign_decomposition_obstruction (n : ℕ) := base_index_type_multivariate_system_construction ⊕ (base_index_type_multivariate_system_construction × Fin n) ⊕ Fin 3

abbrev equation_index_type := base_index_type_multivariate_system_construction ⊕ Fin 3 ⊕ (Fin 4 × Fin 7 × Fin 3)

def is_main_variable_multivariate_system_construction {n : ℕ} : fiber_type_sign_decomposition_obstruction n → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => True) (fun t => t = 2))

def eval_x0 {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![Polynomial.X, 0] P

def system_equation (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) k) (e : equation_index_type) : MvPolynomial (Fin 2) k :=
  let F : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
  let φ := F ^ (2 * n ^ 2)
  let π := P (.inl (.inl 0))
  let g := P (.inl (.inl 1))
  let h := P (.inl (.inl 2))
  let E := fun i a j => P (.inl (.inr (i, a, j)))
  let A := P (.inr (.inr 0))
  let U := P (.inr (.inr 1))
  let R := P (.inr (.inr 2))
  Sum.elim (fun w => P (.inl w) ^ n +
      ∑ j : Fin n, P (.inr (.inl (w, j))) * P (.inl w) ^ (j : ℕ) * φ ^ (n - (j : ℕ)))
    (Sum.elim (fun t => ![U * A - R, π ^ n - F * g * φ ^ (n - 1), ∑ i, ∑ a, E i a 0 - φ - F * h] t)
      (fun x => ![if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * linear_2 c 1 (X 0) (X 1) x.1 * φ - π * E x.1 x.2.1 1 - F * E x.1 x.2.1 2 * φ,
        if x.2.1 = 0 then 0 else
          E x.1 x.2.1 0 * π ^ (x.2.1 : ℕ) -
            (linear_2 c 1 (X 0) (X 1) x.1 * E x.1 x.2.1 3 + F ^ 7 * E x.1 x.2.1 4) * φ ^ (x.2.1 : ℕ),
        (E x.1 x.2.1 0 * A - F ^ quadratic_growth_bound_diophantine_approximation_framework_3 n * E x.1 x.2.1 6) * φ ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor x.2.1) -
          π ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor x.2.1) * E x.1 x.2.1 5] x.2.2)) e

abbrev good_tuple_structure_truncated_gauge_approximation (n r : ℕ) := (Fin r × (fiber_type_sign_decomposition_obstruction n ⊕ equation_index_type)) ⊕ Fin r

abbrev special_index {n r : ℕ} (j : Fin r) : good_tuple_structure_truncated_gauge_approximation n r := .inl (j, .inl (.inr (.inr 2)))

def solution_conditions_multivariate_system_construction (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [Field k]
    (D : MvPolynomial (Fin 2) k) (Q : k → Prop) (P : fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) k) : Prop :=
  (∀ s, valid_encoding_structure_conditional_midpoint_protocol n k Q (P s)) ∧ (∀ s, is_main_variable_multivariate_system_construction s → ∀ m ∈ (P s).support, m 1 = 0) ∧
    (eval_x0 (P (.inr (.inr 2)))).Monic ∧
    (P (.inr (.inr 0))).totalDegree + 2 * quadratic_growth_bound_diophantine_approximation_framework_3 n < quadratic_growth_bound_diophantine_approximation_framework_3 n * f.natDegree ∧
    ∀ e, D ∣ system_equation n c f k P e

abbrev tree_node_tree_pullback_submodule {τ K0 : Type} [CommRing K0] (degree_bound_instances : τ → MvPolynomial (Fin 2) K0) := Σ t : τ, (degree_bound_instances t).support

def lift_to_coefficient_ring {τ K0 : Type} [CommRing K0] (degree_bound_instances : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    MvPolynomial (Fin 2) (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ) :=
  ∑ m : (degree_bound_instances t).support, monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩)

def canonical_index_one_zero {τ : Type} (degree_bound_instances : τ → MvPolynomial (Fin 2) ℂ) : tree_node_tree_pullback_submodule degree_bound_instances → ℂ :=
  fun v => (degree_bound_instances v.1).coeff v.2

def ideal_generators (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (degree_bound_instances : good_tuple_structure_truncated_gauge_approximation n r → MvPolynomial (Fin 2) ℂ) : Set (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ) :=
  {p | ∃ (j : Fin r) (e : equation_index_type) (m : Fin 2 →₀ ℕ), p =
      (system_equation n c f _ (fun s => lift_to_coefficient_ring degree_bound_instances (.inl (j, .inl s))) e -
        lift_to_coefficient_ring degree_bound_instances (.inr j) * lift_to_coefficient_ring degree_bound_instances (.inl (j, .inr e))).coeff m} ∪
  {p | ∃ (j : Fin r) (m : (degree_bound_instances (special_index j)).support),
      (m : Fin 2 →₀ ℕ) = Finsupp.single 0 (eval_x0 (degree_bound_instances (special_index j))).natDegree ∧ p = X ⟨special_index j, m⟩ - 1} ∪
  {p | ∃ m : Fin 2 →₀ ℕ, p =
      (∏ j, lift_to_coefficient_ring degree_bound_instances (.inr j) - map (Int.castRingHom (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ)) Ψ).coeff m}

def norm_from_origin {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  ∑ m ∈ Q.support, ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs

def max_inner_degree {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) : ℕ :=
  Q.support.sup fun m => (Q.coeff m).totalDegree

def scaled_metric (n : ℕ) : ℕ := 3 * quadratic_growth_bound_diophantine_approximation_framework_3 n * polynomial_seventh_power_bound n

def field_bound_b_exponential (n M : ℕ) : ℕ := 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1)

theorem frame_implies_n_positive {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} {c : Fin 4 → Fin 3 → ℤ} {k : Type}
    [Field k] {s : Fin 4 → k} {b x y : k} (h : bounded_height_framework.valuation_dichotomy_main.Field.Frame n Ψ c s b x y) : 1 ≤ n := by
  by_contra hn
  have h0 : Ψ.totalDegree = 0 := by have := h.size.1.1; omega
  have hirr := h.irreducible_of_monic_mod_maximal
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, map_C] at hirr
  rcases eq_or_ne ((Int.castRingHom ℚ) (Ψ.coeff 0)) 0 with hq | hq
  · rw [hq, C_0] at hirr; exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem gheight_support_bound {k : Type} [CommSemiring k] (P : MvPolynomial (Fin 2) k) :
    P.support.card ≤ (P.totalDegree + 1) ^ 2 := by
  have hsub : P.support ⊆
      ((Finset.range (P.totalDegree + 1)) ×ˢ (Finset.range (P.totalDegree + 1))).image
      (fun x => Finsupp.single 0 x.1 + Finsupp.single 1 x.2) := by
    intro m hm
    have hd := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(m 0, m 1), ⟨by omega, by omega⟩, ?_⟩
    ext i; fin_cases i <;> simp
  calc P.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range]; ring

theorem conditional_vector_selector {k : Type} [Field k] (Ψ P : MvPolynomial (Fin 2) k) (h : Ψ ∣ P) :
    ∃ C, P = Ψ * C ∧ C.totalDegree ≤ P.totalDegree := by
  obtain ⟨C, rfl⟩ := h
  by_cases hΨ : Ψ = 0
  · exact ⟨0, by simp [hΨ], by simp⟩
  by_cases hC : C = 0
  · exact ⟨0, by simp [hC], by simp⟩
  exact ⟨C, rfl, by rw [totalDegree_mul_of_isDomain hΨ hC]; omega⟩

theorem predicate_monotone_in_Q {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {k : Type} [Field k] {D : MvPolynomial (Fin 2) k} {Q Q' : k → Prop}
    {P : fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) k}
    (h : solution_conditions_multivariate_system_construction n c f k D Q P) (hQ : ∀ q, Q q → Q' q) : solution_conditions_multivariate_system_construction n c f k D Q' P :=
  ⟨fun s => ⟨(h.1 s).1, fun m => hQ _ ((h.1 s).2 m)⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem construction_commutes_with_ring_map_multivariate_system_construction (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k k' : Type) [CommRing k]
    [CommRing k'] (φ : k →+* k') (P : fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) k) (e : equation_index_type) :
    map φ (system_equation n c f k P e) = system_equation n c f k' (fun s => map φ (P s)) e := by
  have hF : map φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k') f := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
    simp [zsmul_eq_mul]
  rcases e with w | t | ⟨i, a, t⟩
  · simp [system_equation, hF, map_sum]
  · fin_cases t <;> simp [system_equation, hF, map_sum]
  · fin_cases t <;> simp [system_equation, hF, linear_2] <;> split_ifs <;> simp [hF]


theorem aeval_X0_support_independent_of_second_var {k : Type} [CommRing k] (p : Polynomial k) :
    ∀ m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p).support, m 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m hm
    rw [map_add] at hm
    rcases Finset.mem_union.mp (support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  | monomial i a =>
    intro m hm
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial,
      mul_one] at hm
    have := support_monomial_subset hm
    rw [Finset.mem_singleton] at this
    simp [this]

theorem extract_recovers_univariate_polynomial {k : Type} [CommRing k] (p : Polynomial k) :
    eval_x0 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p) = p := by
  unfold eval_x0
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  simp

theorem existence_of_configuration_multivariate_system_construction (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (h : bounded_height_framework.valuation_dichotomy_main.Field.witt_approximation_core n c f D Q) : ∃ P, solution_conditions_multivariate_system_construction n c f k D Q P := by
  obtain ⟨π, g, h, A, U, r, E, hW, hE, hA, hU, total_coeff_degree, hr, h_extra_hypothesis_2, h1, h2, h3, h4⟩ := h
  let W : base_index_type_multivariate_system_construction → MvPolynomial (Fin 2) k := Sum.elim ![π, g, h] (fun x => E x.1 x.2.1 x.2.2)
  have h_w_prime_times_w : ∀ w, bounded_height_framework.valuation_dichotomy_main.Field.divisibility_with_remainder n f D Q (W w) := by
    rintro (t | ⟨i, a, j⟩)
    · fin_cases t
      · exact hW π (by simp)
      · exact hW g (by simp)
      · exact hW h (by simp)
    · exact hE i a j
  have hWW' : ∀ w, ∃ r : Fin n → Polynomial k,
      (∀ j, valid_encoding_structure_conditional_midpoint_protocol n k Q (Polynomial.aeval (X 0) (r j))) ∧ D ∣
        W w ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * W w ^ (j : ℕ) *
          (up f k ^ (2 * n ^ 2)) ^ (n - j) := fun w => (h_w_prime_times_w w).2
  choose rr h_choose_6 rr_property using hWW'
  let P : fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) k := Sum.elim W
    (Sum.elim (fun x => Polynomial.aeval (X 0) (rr x.1 x.2)) ![A, U, Polynomial.aeval (X 0) r])
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (w | x | t)
    · exact (h_w_prime_times_w w).1
    · exact h_choose_6 x.1 x.2
    · fin_cases t
      · exact hA
      · exact hU
      · exact h_extra_hypothesis_2
  · rintro (w | x | t) hs m hm
    · exact hs.elim
    · exact aeval_X0_support_independent_of_second_var _ m hm
    · have ht : t = 2 := hs
      subst ht
      exact aeval_X0_support_independent_of_second_var r m hm
  · show (eval_x0 (Polynomial.aeval (X 0) r)).Monic
    rw [extract_recovers_univariate_polynomial]
    exact hr
  · exact total_coeff_degree
  · rintro (w | t | ⟨i, a, t⟩)
    · exact rr_property w
    · fin_cases t
      · exact h1
      · exact h2
      · exact h3
    · fin_cases t
      · by_cases ha : a = 0
        · simp [system_equation, ha]
        · simpa [system_equation, ha, P, W, up] using ((h4 i a).1 ha).1
      · by_cases ha : a = 0
        · simp [system_equation, ha]
        · simpa [system_equation, ha, P, W, up] using ((h4 i a).1 ha).2
      · exact (h4 i a).2

theorem aeval_extract_roundtrip {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) : Polynomial.aeval (X 0) (eval_x0 P) = P := by
  have hc : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).comp
      (aeval ![Polynomial.X, 0] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) =
      aeval ![X 0, 0] := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext i
    fin_cases i <;> simp
  have h1 : Polynomial.aeval (X 0) (eval_x0 P) = aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P := by
    rw [eval_x0, ← hc]; rfl
  rw [h1]
  calc aeval ![(X 0 : MvPolynomial (Fin 2) k), 0] P
        = aeval ![X 0, 0] (∑ m ∈ P.support, monomial m (P.coeff m)) := by
        rw [← P.as_sum]
    _ = ∑ m ∈ P.support, monomial m (P.coeff m) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
          Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two, hP m hm]
        simp [algebraMap_eq]
    _ = P := P.as_sum.symm

theorem configuration_implies (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (k : Type) [Field k] (D : MvPolynomial (Fin 2) k) (Q : k → Prop)
    (P : fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) k)
    (h : solution_conditions_multivariate_system_construction n c f k D Q P) : bounded_height_framework.valuation_dichotomy_main.Field.witt_approximation_core n c f D Q := by
  obtain ⟨intro_hypothesis, h_fast_growing, lex_order_neg, algebraic_input, morphism_evaluation_at_points⟩ := h
  have prime_compl_witness : ∀ w j, Polynomial.aeval (X 0) (eval_x0 (P (.inr (.inl (w, j))))) =
      P (.inr (.inl (w, j))) := fun w j => aeval_extract_roundtrip _ (h_fast_growing _ (by simp [is_main_variable_multivariate_system_construction]))
  have h_aeval_eq : Polynomial.aeval (X 0) (eval_x0 (P (.inr (.inr 2)))) = P (.inr (.inr 2)) :=
    aeval_extract_roundtrip _ (h_fast_growing _ (by simp [is_main_variable_multivariate_system_construction]))
  have hW : ∀ w : base_index_type_multivariate_system_construction, bounded_height_framework.valuation_dichotomy_main.Field.divisibility_with_remainder n f D Q (P (.inl w)) := by
    intro w
    refine ⟨intro_hypothesis _, fun j => eval_x0 (P (.inr (.inl (w, j)))), fun j => ?_, ?_⟩
    · rw [prime_compl_witness]; exact intro_hypothesis _
    · have := morphism_evaluation_at_points (.inl w)
      simp only [system_equation, Sum.elim_inl] at this
      simp only [prime_compl_witness, up]
      exact this
  refine ⟨P (.inl (.inl 0)), P (.inl (.inl 1)), P (.inl (.inl 2)), P (.inr (.inr 0)),
    P (.inr (.inr 1)), eval_x0 (P (.inr (.inr 2))), fun i a j => P (.inl (.inr (i, a, j))), ?_⟩
  dsimp only
  refine ⟨?_, fun i a j => hW _, intro_hypothesis _, intro_hypothesis _, algebraic_input, lex_order_neg, ?_, ?_, ?_, ?_, ?_⟩
  · intro eigenvector_equation hPp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPp
    rcases hPp with rfl | rfl | rfl <;> exact hW _
  · rw [h_aeval_eq]; exact intro_hypothesis _
  · have := morphism_evaluation_at_points (.inr (.inl 0)); simpa [system_equation, h_aeval_eq, up] using this
  · have := morphism_evaluation_at_points (.inr (.inl 1)); simpa [system_equation, up] using this
  · have := morphism_evaluation_at_points (.inr (.inl 2)); simpa [system_equation, up] using this
  · intro i a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · have := morphism_evaluation_at_points (.inr (.inr (i, a, 0))); simpa [system_equation, ha, up] using this
    · have := morphism_evaluation_at_points (.inr (.inr (i, a, 1))); simpa [system_equation, ha, up] using this
    · have := morphism_evaluation_at_points (.inr (.inr (i, a, 2))); simpa [system_equation, up] using this

theorem total_degree_add_le_multivariate_system_construction {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p + q).totalDegree ≤ a :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem total_degree_sub_le_multivariate_system_construction {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) : (p - q).totalDegree ≤ a :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem total_degree_mul_le_multivariate_system_construction {k : Type} [CommRing k] {p q : MvPolynomial (Fin 2) k} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) : (p * q).totalDegree ≤ a + b :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)

theorem total_degree_pow_le_multivariate_system_construction {k : Type} [CommRing k] {p : MvPolynomial (Fin 2) k} {a : ℕ}
    (hp : p.totalDegree ≤ a) (m : ℕ) : (p ^ m).totalDegree ≤ m * a :=
  (totalDegree_pow p m).trans (Nat.mul_le_mul_left m hp)

theorem variable_total_degree_le_one_multivariate_system_construction {k : Type} [CommRing k] (s : Fin 2) :
    (X s : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  show (monomial (Finsupp.single s 1) (1 : k)).totalDegree ≤ 1
  exact (totalDegree_monomial_le _ _).trans (by simp)

theorem integer_constant_total_degree_zero {k : Type} [CommRing k] (z : ℤ) :
    ((z : MvPolynomial (Fin 2) k)).totalDegree = 0 := by
  rw [← map_intCast (C : k →+* MvPolynomial (Fin 2) k) z, totalDegree_C]

theorem aeval_X0_total_degree_bound {k : Type} [CommRing k] (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [zsmul_eq_mul]
  refine (total_degree_mul_le_multivariate_system_construction (integer_constant_total_degree_zero (k := k) (f.coeff i)).le
    (total_degree_pow_le_multivariate_system_construction (variable_total_degree_le_one_multivariate_system_construction (k := k) 0) i)).trans ?_
  have := Finset.mem_range.mp hi
  omega

theorem bilinear_form_total_degree_le_one {k : Type} [CommRing k] (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (linear_2 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  unfold linear_2
  refine total_degree_add_le_multivariate_system_construction (total_degree_add_le_multivariate_system_construction ?_ ?_) ?_
  · rw [mul_one, integer_constant_total_degree_zero]; omega
  · exact (total_degree_mul_le_multivariate_system_construction (integer_constant_total_degree_zero (k := k) _).le (variable_total_degree_le_one_multivariate_system_construction 0)).trans (by omega)
  · exact (total_degree_mul_le_multivariate_system_construction (integer_constant_total_degree_zero (k := k) _).le (variable_total_degree_le_one_multivariate_system_construction 1)).trans (by omega)

theorem constructed_polynomial_total_degree_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (k : Type) [CommRing k]
    (P : fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) k) (hP : ∀ s, (P s).totalDegree ≤ polynomial_seventh_power_bound n)
    (hf : f.natDegree ≤ 6 * n ^ 2) (hn : 1 ≤ n) (e : equation_index_type) :
    (system_equation n c f k P e).totalDegree ≤ scaled_metric n := by
  have h4 : 12 * n ^ 4 ≤ polynomial_seventh_power_bound n := by
    have iterate_succ_eq : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
    have h_pow_le_pow_8 : (9 : ℕ) ^ 2 ≤ 9 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    unfold polynomial_seventh_power_bound
    rw [mul_pow]
    nlinarith
  have hN : n + 14 ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith
  have hn2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  unfold scaled_metric
  set d := polynomial_seventh_power_bound n
  have moller_column_decomposition : 1 ≤ d := by nlinarith [Nat.one_le_pow 4 n hn]
  have hF : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f).totalDegree ≤ d :=
    (aeval_X0_total_degree_bound f).trans (by nlinarith)
  have hφ : ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) f) ^ (2 * n ^ 2)).totalDegree ≤ d :=
    (totalDegree_pow _ _).trans (by
      have := aeval_X0_total_degree_bound (k := k) f
      calc 2 * n ^ 2 * _ ≤ 2 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ (this.trans hf)
        _ = 12 * n ^ 4 := by ring
        _ ≤ d := h4)
  have hl : ∀ i, (linear_2 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) k).totalDegree ≤ d :=
    fun i => (bilinear_form_total_degree_le_one c i).trans moller_column_decomposition
  have h_det_nonzero : quadratic_growth_bound_diophantine_approximation_framework_3 n * d ≤ 3 * quadratic_growth_bound_diophantine_approximation_framework_3 n * d := by nlinarith
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [system_equation, Sum.elim_inl]
    refine total_degree_add_le_multivariate_system_construction ((total_degree_pow_le_multivariate_system_construction (hP _) n).trans (by nlinarith)) ?_
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (total_degree_mul_le_multivariate_system_construction (total_degree_mul_le_multivariate_system_construction (hP _) (total_degree_pow_le_multivariate_system_construction (hP _) _))
      (total_degree_pow_le_multivariate_system_construction hφ _)).trans ?_
    have hj : (j : ℕ) + (n - (j : ℕ)) = n := by have := j.2; omega
    calc d + (j : ℕ) * d + (n - (j : ℕ)) * d = d + ((j : ℕ) + (n - (j : ℕ))) * d := by ring
      _ = d + n * d := by rw [hj]
      _ ≤ 3 * quadratic_growth_bound_diophantine_approximation_framework_3 n * d := by nlinarith
  · fin_cases t <;> simp only [system_equation, Sum.elim_inr, Sum.elim_inl] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · exact (total_degree_sub_le_multivariate_system_construction (total_degree_mul_le_multivariate_system_construction (hP _) (hP _)) ((hP _).trans (by omega))).trans
        (by nlinarith)
    · have h1 := total_degree_mul_le_multivariate_system_construction (total_degree_mul_le_multivariate_system_construction hF (hP (.inl (.inl 1))))
        (total_degree_pow_le_multivariate_system_construction hφ (n - 1))
      have h2 : (n - 1) * d + d = n * d := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      refine (total_degree_sub_le_multivariate_system_construction ((total_degree_pow_le_multivariate_system_construction (hP _) n).trans (Nat.le_add_right _ d))
        (h1.trans (by omega))).trans (by nlinarith)
    · refine total_degree_sub_le_multivariate_system_construction (total_degree_sub_le_multivariate_system_construction ?_ (hφ.trans (by nlinarith)))
        ((total_degree_mul_le_multivariate_system_construction hF (hP _)).trans (by nlinarith))
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
        (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (hP _).trans (by nlinarith)))
  · have hm : quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := Nat.div_le_self _ _
    have hm' : quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a * d ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n * d := Nat.mul_le_mul_right _ hm
    have ha : (a : ℕ) ≤ 6 := by have := a.2; omega
    have ha' : (a : ℕ) * d ≤ 6 * d := Nat.mul_le_mul_right _ ha
    fin_cases t <;> simp only [system_equation, Sum.elim_inr] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      try split_ifs
    · rw [totalDegree_zero]; omega
    · refine total_degree_sub_le_multivariate_system_construction (total_degree_sub_le_multivariate_system_construction ?_ ?_) ?_
      · exact (total_degree_mul_le_multivariate_system_construction (total_degree_mul_le_multivariate_system_construction (hP _) (hl _)) hφ).trans (by nlinarith)
      · exact (total_degree_mul_le_multivariate_system_construction (hP _) (hP _)).trans (by nlinarith)
      · exact (total_degree_mul_le_multivariate_system_construction (total_degree_mul_le_multivariate_system_construction hF (hP _)) hφ).trans (by nlinarith)
    · rw [totalDegree_zero]; omega
    · refine total_degree_sub_le_multivariate_system_construction ?_ ?_
      · exact (total_degree_mul_le_multivariate_system_construction (hP _) (total_degree_pow_le_multivariate_system_construction (hP _) _)).trans (by nlinarith)
      · refine (total_degree_mul_le_multivariate_system_construction (total_degree_add_le_multivariate_system_construction (a := 8 * d) ?_ ?_) (total_degree_pow_le_multivariate_system_construction hφ _)).trans
          (by nlinarith)
        · exact (total_degree_mul_le_multivariate_system_construction (hl _) (hP _)).trans (by omega)
        · exact (total_degree_mul_le_multivariate_system_construction (total_degree_pow_le_multivariate_system_construction hF 7) (hP _)).trans (by omega)
    · refine total_degree_sub_le_multivariate_system_construction ?_ ?_
      · refine (total_degree_mul_le_multivariate_system_construction (total_degree_sub_le_multivariate_system_construction (a := quadratic_growth_bound_diophantine_approximation_framework_3 n * d + d) ?_ ?_)
          (total_degree_pow_le_multivariate_system_construction hφ _)).trans (by nlinarith)
        · exact (total_degree_mul_le_multivariate_system_construction (hP _) (hP _)).trans (by nlinarith)
        · exact total_degree_mul_le_multivariate_system_construction (total_degree_pow_le_multivariate_system_construction hF _) (hP _)
      · exact (total_degree_mul_le_multivariate_system_construction (total_degree_pow_le_multivariate_system_construction (hP _) _) (hP _)).trans (by nlinarith)

theorem norm_sum_extend_support {τ R : Type} [CommRing R] (N : R → ℕ) (valuation_bound_submodule_2 : N 0 = 0)
    (p : MvPolynomial τ R) (s : Finset (τ →₀ ℕ)) (hs : p.support ⊆ s) :
    ∑ m ∈ p.support, N (p.coeff m) = ∑ m ∈ s, N (p.coeff m) := by
  apply Finset.sum_subset hs
  intro m _ hm
  rw [notMem_support_iff.mp hm, valuation_bound_submodule_2]

theorem norm_sum_add_subadditive {τ R : Type} [CommRing R] (N : R → ℕ) (valuation_bound_submodule_2 : N 0 = 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a b, N (a + b) ≤ N a + N b) (p q : MvPolynomial τ R) :
    ∑ m ∈ (p + q).support, N ((p + q).coeff m) ≤
      ∑ m ∈ p.support, N (p.coeff m) + ∑ m ∈ q.support, N (q.coeff m) := by
  rw [norm_sum_extend_support N valuation_bound_submodule_2 (p + q) _ support_add,
    norm_sum_extend_support N valuation_bound_submodule_2 p (p.support ∪ q.support) Finset.subset_union_left,
    norm_sum_extend_support N valuation_bound_submodule_2 q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact bound_add_diophantine_approximation_bounds_7 _ _

theorem norm_sum_neg_invariant {τ R : Type} [CommRing R] (N : R → ℕ) (hneg : ∀ a, N (-a) = N a)
    (p : MvPolynomial τ R) :
    ∑ m ∈ (-p).support, N ((-p).coeff m) = ∑ m ∈ p.support, N (p.coeff m) := by
  rw [support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, hneg]

theorem norm_sum_monomial_mul_bound {τ R : Type} [CommRing R] (N : R → ℕ) (valuation_bound_submodule_2 : N 0 = 0)
    (hmul : ∀ a b, N (a * b) ≤ N a * N b) (i : τ →₀ ℕ) (c : R) (q : MvPolynomial τ R) :
    ∑ m ∈ (monomial i c * q).support, N ((monomial i c * q).coeff m) ≤
      N c * ∑ m ∈ q.support, N (q.coeff m) := by
  have hs : (monomial i c * q).support ⊆ q.support.image (fun j => i + j) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with h
    · rw [Finset.mem_image]
      refine ⟨m - i, ?_, add_tsub_cancel_of_le h⟩
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, mul_zero] at hm
      exact hm rfl
    · exact absurd rfl hm
  rw [norm_sum_extend_support N valuation_bound_submodule_2 _ _ hs,
    Finset.sum_image (fun a _ b _ h => add_left_cancel h), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_monomial_mul]; exact hmul _ _

theorem norm_sum_mul_submultiplicative {τ R : Type} [CommRing R] (N : R → ℕ) (valuation_bound_submodule_2 : N 0 = 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a b, N (a + b) ≤ N a + N b) (hmul : ∀ a b, N (a * b) ≤ N a * N b)
    (p q : MvPolynomial τ R) :
    ∑ m ∈ (p * q).support, N ((p * q).coeff m) ≤
      (∑ m ∈ p.support, N (p.coeff m)) * ∑ m ∈ q.support, N (q.coeff m) := by
  have hsum := Finset.le_sum_of_subadditive (fun r : MvPolynomial τ R =>
      ∑ m ∈ r.support, N (r.coeff m)) (by simp) (norm_sum_add_subadditive N valuation_bound_submodule_2 bound_add_diophantine_approximation_bounds_7) p.support
    (fun i => monomial i (p.coeff i) * q)
  have hp : p * q = ∑ i ∈ p.support, monomial i (p.coeff i) * q := by
    conv_lhs => rw [as_sum p]
    rw [Finset.sum_mul]
  rw [hp]
  refine hsum.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => norm_sum_monomial_mul_bound N valuation_bound_submodule_2 hmul i _ q

theorem coeff_total_degree_bound_multivariate_system_construction {σ : Type} (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) : (P.coeff m).totalDegree ≤ max_inner_degree P := by
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun m => (P.coeff m).totalDegree) hm
  · rw [notMem_support_iff.mp hm, totalDegree_zero]
    exact Nat.zero_le _

theorem norm_pair_algebraic_identities {σ : Type} (P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) :
    norm_from_origin (P + Q) ≤ norm_from_origin P + norm_from_origin Q ∧ norm_from_origin (P * Q) ≤ norm_from_origin P * norm_from_origin Q ∧ norm_from_origin (-P) = norm_from_origin P ∧
      max_inner_degree (P + Q) ≤ max (max_inner_degree P) (max_inner_degree Q) ∧ max_inner_degree (P * Q) ≤ max_inner_degree P + max_inner_degree Q ∧
        max_inner_degree (-P) = max_inner_degree P := by
  have ha : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r + s).support, ((r + s).coeff a).natAbs ≤
      ∑ a ∈ r.support, (r.coeff a).natAbs + ∑ a ∈ s.support, (s.coeff a).natAbs :=
    norm_sum_add_subadditive Int.natAbs Int.natAbs_zero Int.natAbs_add_le
  have hm : ∀ r s : MvPolynomial σ ℤ, ∑ a ∈ (r * s).support, ((r * s).coeff a).natAbs ≤
      (∑ a ∈ r.support, (r.coeff a).natAbs) * ∑ a ∈ s.support, (s.coeff a).natAbs :=
    norm_sum_mul_submultiplicative Int.natAbs Int.natAbs_zero Int.natAbs_add_le
      (fun a b => (Int.natAbs_mul a b).le)
  have h0 : ∑ a ∈ (0 : MvPolynomial σ ℤ).support,
      ((0 : MvPolynomial σ ℤ).coeff a).natAbs = 0 := by
    simp
  refine ⟨norm_sum_add_subadditive (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      h0 ha P Q,
    norm_sum_mul_submultiplicative (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs) h0 ha hm P Q,
    norm_sum_neg_invariant (fun r : MvPolynomial σ ℤ => ∑ a ∈ r.support, (r.coeff a).natAbs)
      (fun r => norm_sum_neg_invariant Int.natAbs Int.natAbs_neg r) P, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun m _ => ?_
    rw [MvPolynomial.coeff_add]
    exact (totalDegree_add _ _).trans
      (max_le_max (coeff_total_degree_bound_multivariate_system_construction P m) (coeff_total_degree_bound_multivariate_system_construction Q m))
  · refine Finset.sup_le fun m _ => ?_
    rw [coeff_mul]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => (totalDegree_mul _ _).trans
      (add_le_add (coeff_total_degree_bound_multivariate_system_construction P x.1) (coeff_total_degree_bound_multivariate_system_construction Q x.2)))
  · unfold max_inner_degree
    rw [support_neg]
    simp only [coeff_neg, totalDegree_neg]

theorem monomial_constant_norm_bound {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    norm_from_origin (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ z.natAbs ∧
      max_inner_degree (monomial m (C z) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [norm_from_origin, max_inner_degree]
  · have h_shifted_threshold : (C z : MvPolynomial σ ℤ) ≠ 0 := by simpa using hz
    refine ⟨le_of_eq ?_, ?_⟩
    · simp only [norm_from_origin, support_monomial, h_shifted_threshold, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
      simp only [C_apply, support_monomial, hz, Finset.sum_singleton, coeff_monomial, ↓reduceIte]
    · simp only [max_inner_degree, support_monomial, h_shifted_threshold, Finset.sup_singleton, coeff_monomial, ↓reduceIte,
        totalDegree_C]

theorem integer_times_monomial_one_eq {σ : Type} (m : Fin 2 →₀ ℕ) (z : ℤ) :
    ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = monomial m (C z) := by
  rw [← map_intCast (C : MvPolynomial σ ℤ →+* MvPolynomial (Fin 2) (MvPolynomial σ ℤ)),
    ← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id, C_mul_monomial, mul_one]

theorem sum_zero_degree_component_bound {σ ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (hg : ∀ i ∈ s, max_inner_degree (g i) = 0) :
    norm_from_origin (∑ i ∈ s, g i) ≤ ∑ i ∈ s, norm_from_origin (g i) ∧ max_inner_degree (∑ i ∈ s, g i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [norm_from_origin, max_inner_degree]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hD := norm_pair_algebraic_identities (g a) (∑ i ∈ s, g i)
    have hga := hg a (Finset.mem_insert_self a s)
    refine ⟨hD.1.trans (Nat.add_le_add_left ih'.1 _), Nat.le_zero.mp ?_⟩
    calc max_inner_degree (g a + ∑ i ∈ s, g i) ≤ max (max_inner_degree (g a)) (max_inner_degree (∑ i ∈ s, g i)) := hD.2.2.2.1
      _ = 0 := by rw [hga, ih'.2]; rfl

theorem main_norm_bounds (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (σ : Type)
    (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n) (hf1 : f.natDegree ≤ 6 * n ^ 2)
    (hf2 : ∀ i, |f.coeff i| ≤ (param_b_n_k_exp n : ℤ)) :
    norm_from_origin (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
                     (6 * n ^ 2 + 1) * param_b_n_k_exp n ∧
      max_inner_degree (Polynomial.aeval (X 0) f : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
      (∀ i, norm_from_origin (linear_2 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 3 * 2 ^ n ∧
        max_inner_degree (linear_2 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0) ∧
      ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
        norm_from_origin (P ^ k) ≤ norm_from_origin P ^ k ∧ max_inner_degree (P ^ k) ≤ k * max_inner_degree P := by
  have house_pow_le_pow_house : ∀ (P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (k : ℕ),
      norm_from_origin (P ^ k) ≤ norm_from_origin P ^ k ∧ max_inner_degree (P ^ k) ≤ k * max_inner_degree P := by
    intro P k
    induction k with
    | zero =>
      have h1 := monomial_constant_norm_bound (σ := σ) 0 1
      rw [← C_apply, map_one] at h1
      simp only [pow_zero, zero_mul]
      exact ⟨by simpa using h1.1, h1.2.le⟩
    | succ k ih =>
      have hD := norm_pair_algebraic_identities (P ^ k) P
      rw [pow_succ, pow_succ]
      refine ⟨hD.2.1.trans (Nat.mul_le_mul_right _ ih.1), hD.2.2.2.2.1.trans ?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right ih.2 _
  have log_height_bound : ∀ (z : ℤ) (m : Fin 2 →₀ ℕ),
      norm_from_origin ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) ≤ z.natAbs ∧
        max_inner_degree ((z : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial m 1) = 0 := by
    intro z m
    rw [integer_times_monomial_one_eq]
    exact monomial_constant_norm_bound m z
  refine ⟨?_, ?_, ?_, house_pow_le_pow_house⟩
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    have hs := sum_zero_degree_component_bound (Finset.range (f.natDegree + 1))
      (fun i => ((f.coeff i : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (Finsupp.single 0 i) 1) (fun i _ => (log_height_bound _ _).2)
    refine hs.1.trans ?_
    calc ∑ i ∈ Finset.range (f.natDegree + 1), norm_from_origin (((f.coeff i : ℤ) :
          MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) * monomial (Finsupp.single 0 i) 1)
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), param_b_n_k_exp n := by
          refine Finset.sum_le_sum fun i _ => (log_height_bound _ _).1.trans ?_
          have h3 : ((f.coeff i).natAbs : ℤ) ≤ (param_b_n_k_exp n : ℤ) := by
            rw [Int.natCast_natAbs]; exact hf2 i
          exact_mod_cast h3
      _ = (f.natDegree + 1) * param_b_n_k_exp n := by simp
      _ ≤ (6 * n ^ 2 + 1) * param_b_n_k_exp n := Nat.mul_le_mul_right _ (by omega)
  · rw [Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul, X_pow_eq_monomial]
    exact (sum_zero_degree_component_bound _ _ (fun i _ => (log_height_bound _ _).2)).2
  · intro i
    have e : (linear_2 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) =
        ∑ j : Fin 3, ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1 := by
      simp [linear_2, Fin.sum_univ_three, X, ← C_apply]
    rw [e]
    have hs := sum_zero_degree_component_bound (Finset.univ : Finset (Fin 3))
      (fun j => ((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
        monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1) (fun j _ => (log_height_bound _ _).2)
    refine ⟨hs.1.trans ?_, hs.2⟩
    calc ∑ j : Fin 3, norm_from_origin (((c i j : ℤ) : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) *
          monomial (![0, Finsupp.single 0 1, Finsupp.single 1 1] j) 1)
        ≤ ∑ _j : Fin 3, 2 ^ n := Finset.sum_le_sum fun j _ => (log_height_bound _ _).1.trans (hc i j)
      _ = 3 * 2 ^ n := by simp

theorem product_degree_bound_multivariate_system_construction {σ : Type} {Y j j' d d' : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm_from_origin P ≤ Y ^ j ∧ max_inner_degree P ≤ d) (hQ : norm_from_origin Q ≤ Y ^ j' ∧ max_inner_degree Q ≤ d') :
    norm_from_origin (P * Q) ≤ Y ^ (j + j') ∧ max_inner_degree (P * Q) ≤ d + d' := by
  obtain ⟨-, h2, -, -, h5, -⟩ := norm_pair_algebraic_identities P Q
  refine ⟨h2.trans ?_, h5.trans (Nat.add_le_add hP.2 hQ.2)⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.1 hQ.1

theorem power_degree_weight_bound {σ : Type} {Y j d : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} (k : ℕ)
    (house_pow_le_pow_house : norm_from_origin (P ^ k) ≤ norm_from_origin P ^ k ∧ max_inner_degree (P ^ k) ≤ k * max_inner_degree P)
    (hP : norm_from_origin P ≤ Y ^ j ∧ max_inner_degree P ≤ d) : norm_from_origin (P ^ k) ≤ Y ^ (k * j) ∧ max_inner_degree (P ^ k) ≤ k * d := by
  refine ⟨house_pow_le_pow_house.1.trans ?_, house_pow_le_pow_house.2.trans (Nat.mul_le_mul_left k hP.2)⟩
  rw [Nat.mul_comm k j, pow_mul]
  exact Nat.pow_le_pow_left hP.1 k

theorem degree_weight_monotone_bound {σ : Type} {Y j d D V : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hY : 1 ≤ Y) (hP : norm_from_origin P ≤ Y ^ j ∧ max_inner_degree P ≤ d) (hj : j ≤ D) (hd : d ≤ V) :
    norm_from_origin P ≤ 1 * Y ^ D ∧ max_inner_degree P ≤ V :=
  ⟨by rw [one_mul]; exact hP.1.trans (Nat.pow_le_pow_right hY hj), hP.2.trans hd⟩

theorem sum_degree_weight_bound {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm_from_origin P ≤ a * Z ∧ max_inner_degree P ≤ V) (hQ : norm_from_origin Q ≤ b * Z ∧ max_inner_degree Q ≤ V) :
    norm_from_origin (P + Q) ≤ (a + b) * Z ∧ max_inner_degree (P + Q) ≤ V := by
  obtain ⟨h1, -, -, h4, -, -⟩ := norm_pair_algebraic_identities P Q
  refine ⟨h1.trans ?_, h4.trans (max_le hP.2 hQ.2)⟩
  rw [add_mul]
  exact Nat.add_le_add hP.1 hQ.1

theorem sub_degree_weight_bound {σ : Type} {Z V a b : ℕ} {P Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm_from_origin P ≤ a * Z ∧ max_inner_degree P ≤ V) (hQ : norm_from_origin Q ≤ b * Z ∧ max_inner_degree Q ≤ V) :
    norm_from_origin (P - Q) ≤ (a + b) * Z ∧ max_inner_degree (P - Q) ≤ V := by
  obtain ⟨-, -, h3, -, -, reduction_coordinate_height_dichotomy⟩ := norm_pair_algebraic_identities Q Q
  rw [sub_eq_add_neg]
  exact sum_degree_weight_bound hP ⟨by rw [h3]; exact hQ.1, by rw [reduction_coordinate_height_dichotomy]; exact hQ.2⟩

theorem finset_sum_degree_weight_bound {σ ι : Type} {Z V a : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (h : ∀ i ∈ s, norm_from_origin (g i) ≤ a * Z ∧ max_inner_degree (g i) ≤ V) :
    norm_from_origin (∑ i ∈ s, g i) ≤ (s.card * a) * Z ∧ max_inner_degree (∑ i ∈ s, g i) ≤ V := by
  induction s using Finset.induction_on with
  | empty => simp [norm_from_origin, max_inner_degree]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.add_comm,
      Nat.one_mul]
    exact sum_degree_weight_bound (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem degree_weight_relax_bound {σ : Type} {Z V a b : ℕ} {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)}
    (hP : norm_from_origin P ≤ a * Z ∧ max_inner_degree P ≤ V) (hab : a ≤ b) : norm_from_origin P ≤ b * Z ∧ max_inner_degree P ≤ V :=
  ⟨hP.1.trans (Nat.mul_le_mul_right Z hab), hP.2⟩

theorem degree_weight_lower_bound (n : ℕ) (hn : 1 ≤ n) : quadratic_growth_bound_diophantine_approximation_framework_3 n + 2 + quadratic_growth_bound_diophantine_approximation_framework_3 n * (2 * n ^ 2) ≤ polynomial_seventh_power_bound n := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h5 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
  have reduction_coordinate_height_dichotomy : polynomial_seventh_power_bound n = 4782969 * n ^ 7 := by unfold polynomial_seventh_power_bound; ring
  have h7 : quadratic_growth_bound_diophantine_approximation_framework_3 n ≤ 252 * n ^ 2 := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith
  have z_sub_x_ne_zero : quadratic_growth_bound_diophantine_approximation_framework_3 n * (2 * n ^ 2 + 1) ≤ 252 * n ^ 2 * (3 * n ^ 2) :=
    Nat.mul_le_mul h7 (by omega)
  rw [reduction_coordinate_height_dichotomy]
  nlinarith

theorem main_construction_degree_weight_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {σ : Type}
    (T : fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) (M : ℕ) (hM : 1 ≤ M)
    (hT : ∀ s, norm_from_origin (T s) ≤ M ∧ max_inner_degree (T s) ≤ 1) (hn : 1 ≤ n) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (param_b_n_k_exp n : ℤ)) (e : equation_index_type) :
    norm_from_origin (system_equation n c f _ T e) ≤ (n + 90) * field_bound_b_exponential n M ^ polynomial_seventh_power_bound n ∧ max_inner_degree (system_equation n c f _ T e) ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 := by
  obtain ⟨hF, hF0, h_linear_map_2, house_pow_le_pow_house⟩ := main_norm_bounds n c f σ hc hf1 hf2
  have h_y_def_2 : field_bound_b_exponential n M = 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1) := rfl
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have m_sum_le_y : M ≤ field_bound_b_exponential n M := by
    rw [h_y_def_2, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1) =
      M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1)) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_r_bound_le_qy : 1 ≤ field_bound_b_exponential n M := hM.trans m_sum_le_y
  have shift_invariance_2 : (6 * n ^ 2 + 1) * param_b_n_k_exp n ≤ field_bound_b_exponential n M := by
    rw [h_y_def_2, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1) =
      (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1) * (4 * M * 2 ^ n) by ring]
    calc (6 * n ^ 2 + 1) * param_b_n_k_exp n ≤ (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have mem_inf_left : 3 * 2 ^ n ≤ field_bound_b_exponential n M := by
    rw [h_y_def_2, show 4 * M * 2 ^ n * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1) =
      4 * 2 ^ n * (M * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1)) by ring]
    calc 3 * 2 ^ n ≤ 4 * 2 ^ n := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have hN1 : n ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith
  have field_extension_transfer : 7 ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith
  have h_nonneg_product_5 := degree_weight_lower_bound n hn
  set F : MvPolynomial (Fin 2) (MvPolynomial σ ℤ) := Polynomial.aeval (X 0) f with h_theta_zero_linear
  have block_count_from_fintype : ∀ s, norm_from_origin (T s) ≤ field_bound_b_exponential n M ^ 1 ∧ max_inner_degree (T s) ≤ 1 :=
    fun s => ⟨by rw [pow_one]; exact (hT s).1.trans m_sum_le_y, (hT s).2⟩
  have scaled_basis_function : norm_from_origin F ≤ field_bound_b_exponential n M ^ 1 ∧ max_inner_degree F ≤ 0 := ⟨by rw [pow_one]; exact hF.trans shift_invariance_2, hF0.le⟩
  have bL : ∀ i, norm_from_origin (linear_2 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤
      field_bound_b_exponential n M ^ 1 ∧ max_inner_degree (linear_2 c 1 (X 0) (X 1) i : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) ≤ 0 :=
    fun i => ⟨by rw [pow_one]; exact (h_linear_map_2 i).1.trans mem_inf_left, (h_linear_map_2 i).2.le⟩
  have h_pair_component : ∀ k ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n, norm_from_origin ((F ^ (2 * n ^ 2)) ^ k) ≤ field_bound_b_exponential n M ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n * (2 * n ^ 2)) ∧
      max_inner_degree ((F ^ (2 * n ^ 2)) ^ k) ≤ 0 := by
    intro k hk
    have h := power_degree_weight_bound k (house_pow_le_pow_house _ _) (power_degree_weight_bound (2 * n ^ 2) (house_pow_le_pow_house _ _) scaled_basis_function)
    refine ⟨h.1.trans (Nat.pow_le_pow_right h_r_bound_le_qy ?_), by simpa using h.2⟩
    rw [Nat.mul_one]
    exact Nat.mul_le_mul_right _ hk
  have h_norm_bound : norm_from_origin (F ^ (2 * n ^ 2)) ≤ field_bound_b_exponential n M ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n * (2 * n ^ 2)) ∧
      max_inner_degree (F ^ (2 * n ^ 2)) ≤ 0 := by
    simpa using h_pair_component 1 (by omega)
  generalize quadratic_growth_bound_diophantine_approximation_framework_3 n * (2 * n ^ 2) = C at h_pair_component h_norm_bound h_nonneg_product_5
  rcases e with w | t | ⟨i, a, t⟩
  · simp only [system_equation, Sum.elim_inl]
    refine degree_weight_relax_bound (sum_degree_weight_bound
      (degree_weight_monotone_bound h_r_bound_le_qy (power_degree_weight_bound n (house_pow_le_pow_house _ _) (block_count_from_fintype _)) (by omega) (by omega))
      (finset_sum_degree_weight_bound _ _ fun j _ => degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (product_degree_bound_multivariate_system_construction (block_count_from_fintype _)
        (power_degree_weight_bound j (house_pow_le_pow_house _ _) (block_count_from_fintype _))) (h_pair_component (n - j) (by omega))) ?_ ?_)) ?_
    · have := j.isLt; omega
    · have := j.isLt; omega
    · simp; omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        norm_from_origin P ≤ b * field_bound_b_exponential n M ^ polynomial_seventh_power_bound n ∧ max_inner_degree P ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 → b ≤ n + 90 →
        norm_from_origin P ≤ (n + 90) * field_bound_b_exponential n M ^ polynomial_seventh_power_bound n ∧ max_inner_degree P ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 := fun h hb => degree_weight_relax_bound h hb
    fin_cases t <;>
      simp only [system_equation, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · exact hS (sub_degree_weight_bound (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (block_count_from_fintype _) (block_count_from_fintype _)) (by omega)
        (by omega)) (degree_weight_monotone_bound h_r_bound_le_qy (block_count_from_fintype _) (by omega) (by omega))) (by omega)
    · exact hS (sub_degree_weight_bound
        (degree_weight_monotone_bound h_r_bound_le_qy (power_degree_weight_bound n (house_pow_le_pow_house _ _) (block_count_from_fintype _)) (by omega) (by omega))
        (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (product_degree_bound_multivariate_system_construction scaled_basis_function (block_count_from_fintype _)) (h_pair_component (n - 1) (by omega)))
          (by omega) (by omega))) (by omega)
    · refine hS (sub_degree_weight_bound (sub_degree_weight_bound
        (finset_sum_degree_weight_bound _ _ fun i _ => finset_sum_degree_weight_bound _ _ fun a _ =>
          degree_weight_monotone_bound h_r_bound_le_qy (block_count_from_fintype _) (by omega) (by omega))
        (degree_weight_monotone_bound h_r_bound_le_qy h_norm_bound (by omega) (by omega)))
        (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction scaled_basis_function (block_count_from_fintype _)) (by omega) (by omega))) ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
  · have hS : ∀ {P : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)} {b : ℕ},
        norm_from_origin P ≤ b * field_bound_b_exponential n M ^ polynomial_seventh_power_bound n ∧ max_inner_degree P ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 → b ≤ n + 90 →
        norm_from_origin P ≤ (n + 90) * field_bound_b_exponential n M ^ polynomial_seventh_power_bound n ∧ max_inner_degree P ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 := fun h hb => degree_weight_relax_bound h hb
    have h0 : norm_from_origin (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 ∧
        max_inner_degree (0 : MvPolynomial (Fin 2) (MvPolynomial σ ℤ)) = 0 := by simp [norm_from_origin, max_inner_degree]
    have ha := a.isLt
    have hq := Nat.div_le_self (quadratic_growth_bound_diophantine_approximation_framework_3 n) (index_divisor a)
    fin_cases t <;>
      simp only [system_equation, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · exact hS (sub_degree_weight_bound (sub_degree_weight_bound
          (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (product_degree_bound_multivariate_system_construction (block_count_from_fintype _) (bL _)) h_norm_bound) (by omega)
            (by omega))
          (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (block_count_from_fintype _) (block_count_from_fintype _)) (by omega) (by omega)))
          (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (product_degree_bound_multivariate_system_construction scaled_basis_function (block_count_from_fintype _)) h_norm_bound) (by omega)
            (by omega))) (by omega)
    · split_ifs
      · rw [h0.1, h0.2]; omega
      · rw [add_mul]
        exact hS (sub_degree_weight_bound
          (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (block_count_from_fintype _) (power_degree_weight_bound _ (house_pow_le_pow_house _ _) (block_count_from_fintype _)))
            (by omega) (by omega))
          (sum_degree_weight_bound
            (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (product_degree_bound_multivariate_system_construction (bL _) (block_count_from_fintype _)) (h_pair_component _ (by omega)))
              (by omega) (by omega))
            (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (product_degree_bound_multivariate_system_construction (power_degree_weight_bound 7 (house_pow_le_pow_house _ _) scaled_basis_function)
              (block_count_from_fintype _)) (h_pair_component _ (by omega))) (by omega) (by omega)))) (by omega)
    · rw [sub_mul]
      generalize quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a = q at hq ⊢
      exact hS (sub_degree_weight_bound (sub_degree_weight_bound
        (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (product_degree_bound_multivariate_system_construction (block_count_from_fintype _) (block_count_from_fintype _)) (h_pair_component q hq)) (by omega)
          (by omega))
        (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (product_degree_bound_multivariate_system_construction (power_degree_weight_bound _ (house_pow_le_pow_house _ _) scaled_basis_function)
          (block_count_from_fintype _)) (h_pair_component q hq)) (by omega) (by omega)))
        (degree_weight_monotone_bound h_r_bound_le_qy (product_degree_bound_multivariate_system_construction (power_degree_weight_bound q (house_pow_le_pow_house _ _) (block_count_from_fintype _)) (block_count_from_fintype _)) (by omega)
          (by omega))) (by omega)

theorem nine_n_le_sixteen_pow_n (n : ℕ) : 9 * n ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

theorem plus_one_le_power (n : ℕ) (hn : 1 ≤ n) : scaled_metric n + 1 ≤ (9 * n) ^ 11 := by
  have h7 : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ (by omega)
  have h4 : 3 * quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 ≤ (9 * n) ^ 4 := by
    unfold quadratic_growth_bound_diophantine_approximation_framework_3
    have a : n ≤ n ^ 2 := by nlinarith
    have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    have c : 1 ≤ n ^ 2 := by nlinarith
    rw [mul_pow]
    norm_num
    omega
  calc scaled_metric n + 1 ≤ (3 * quadratic_growth_bound_diophantine_approximation_framework_3 n + 1) * (9 * n) ^ 7 := by
        unfold scaled_metric polynomial_seventh_power_bound
        rw [add_mul, one_mul]
        omega
    _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
    _ = (9 * n) ^ 11 := by rw [← pow_add]

theorem plus_one_squared_le_exp (n : ℕ) (hn : 1 ≤ n) : (scaled_metric n + 1) ^ 2 ≤ 2 ^ (88 * n) := by
  calc (scaled_metric n + 1) ^ 2 ≤ ((9 * n) ^ 11) ^ 2 :=
        Nat.pow_le_pow_left (plus_one_le_power n hn) 2
    _ ≤ ((16 ^ n) ^ 11) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (nine_n_le_sixteen_pow_n n) 11) 2
    _ = 2 ^ (88 * n) := by
        rw [← pow_mul, ← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        congr 1
        ring

theorem le_exp_bound_multivariate_system_construction (n : ℕ) (hn : 1 ≤ n) : field_bound_b_exponential n ((scaled_metric n + 1) ^ 2) ≤ 2 ^ (200 * n ^ 2) := by
  have reduction_coordinate_height_dichotomy : 6 * n ^ 2 + 1 ≤ 2 ^ (8 * n) := by
    calc 6 * n ^ 2 + 1 ≤ (9 * n) ^ 2 := by nlinarith
      _ ≤ (16 ^ n) ^ 2 := Nat.pow_le_pow_left (nine_n_le_sixteen_pow_n n) 2
      _ = 2 ^ (8 * n) := by
          rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
          congr 1
          ring
  have hH : param_b_n_k_exp n + 1 ≤ 2 ^ ((5 * n + 5) ^ 2 + 1) := by
    unfold param_b_n_k_exp
    have : 1 ≤ 2 ^ (5 * n + 5) ^ 2 := Nat.one_le_two_pow
    rw [pow_succ (2 : ℕ) ((5 * n + 5) ^ 2)]
    omega
  have hE : 2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1) ≤ 200 * n ^ 2 := by nlinarith
  calc field_bound_b_exponential n ((scaled_metric n + 1) ^ 2)
        ≤ 2 ^ 2 * 2 ^ (88 * n) * 2 ^ n * 2 ^ (8 * n) * 2 ^ ((5 * n + 5) ^ 2 + 1) := by
          unfold field_bound_b_exponential
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (by norm_num) (plus_one_squared_le_exp n hn)) le_rfl) reduction_coordinate_height_dichotomy) hH
    _ = 2 ^ (2 + 88 * n + n + 8 * n + ((5 * n + 5) ^ 2 + 1)) := by simp only [pow_add]
    _ ≤ 2 ^ (200 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) hE

theorem poly_le_pow4 (n : ℕ) (hn : 1 ≤ n) : n + 91 + 200 * n ^ 2 * polynomial_seventh_power_bound n ≤ polynomial_seventh_power_bound n ^ 4 := by
  have hq : 1 ≤ polynomial_seventh_power_bound n := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have a : n ≤ n ^ 2 := by nlinarith
  have b : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have exp8_lower_bound : 292 * n ^ 2 ≤ polynomial_seventh_power_bound n := by
    unfold polynomial_seventh_power_bound
    calc 292 * n ^ 2 ≤ 9 ^ 7 * n ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 9 ^ 7 * n ^ 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num))
      _ = (9 * n) ^ 7 := by rw [mul_pow]
  have hq3 : 1 ≤ polynomial_seventh_power_bound n ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc n + 91 + 200 * n ^ 2 * polynomial_seventh_power_bound n ≤ 292 * n ^ 2 * polynomial_seventh_power_bound n := by nlinarith
    _ ≤ polynomial_seventh_power_bound n * polynomial_seventh_power_bound n := Nat.mul_le_mul_right _ exp8_lower_bound
    _ ≤ polynomial_seventh_power_bound n * polynomial_seventh_power_bound n * polynomial_seventh_power_bound n ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    _ = polynomial_seventh_power_bound n ^ 4 := by ring

theorem product_exp_le_double_exp (n : ℕ) (hn : 1 ≤ n) :
    (n + 91) * field_bound_b_exponential n ((scaled_metric n + 1) ^ 2) ^ polynomial_seventh_power_bound n ≤ 2 ^ (polynomial_seventh_power_bound n ^ 4) := by
  calc (n + 91) * field_bound_b_exponential n ((scaled_metric n + 1) ^ 2) ^ polynomial_seventh_power_bound n ≤ 2 ^ (n + 91) * (2 ^ (200 * n ^ 2)) ^ polynomial_seventh_power_bound n :=
        Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (le_exp_bound_multivariate_system_construction n hn) _)
    _ = 2 ^ (n + 91 + 200 * n ^ 2 * polynomial_seventh_power_bound n) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (polynomial_seventh_power_bound n ^ 4) := Nat.pow_le_pow_right (by norm_num) (poly_le_pow4 n hn)

theorem nat_cast_le_real_exp (n : ℕ) (hn : 1 ≤ n) :
    (((n + 91) * field_bound_b_exponential n ((scaled_metric n + 1) ^ 2) ^ polynomial_seventh_power_bound n : ℕ) : ℝ) ≤ Real.exp ((polynomial_seventh_power_bound n ^ 4 : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (((n + 91) * field_bound_b_exponential n ((scaled_metric n + 1) ^ 2) ^ polynomial_seventh_power_bound n : ℕ) : ℝ)
        ≤ ((2 ^ (polynomial_seventh_power_bound n ^ 4) : ℕ) : ℝ) := Nat.cast_le.mpr (product_exp_le_double_exp n hn)
    _ = (2 : ℝ) ^ (polynomial_seventh_power_bound n ^ 4) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ Real.exp 1 ^ (polynomial_seventh_power_bound n ^ 4) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((polynomial_seventh_power_bound n ^ 4 : ℕ) : ℝ) := Real.exp_one_pow _

theorem monomial_X_degree_and_total_degree_bounds {σ : Type} (m : Fin 2 →₀ ℕ) (v : σ) :
    norm_from_origin (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 ∧
      max_inner_degree (monomial m (X v : MvPolynomial σ ℤ)) ≤ 1 := by
  have hX : (X v : MvPolynomial σ ℤ) ≠ 0 := X_ne_zero v
  refine ⟨?_, ?_⟩
  · simp [norm_from_origin, support_monomial, hX, support_X, coeff_X]
  · simp [max_inner_degree, support_monomial, hX, totalDegree_X]

theorem evaluated_poly_degree_bounds {τ K0 : Type} [CommRing K0] (degree_bound_instances : τ → MvPolynomial (Fin 2) K0) (t : τ) :
    norm_from_origin (lift_to_coefficient_ring degree_bound_instances t) ≤ (degree_bound_instances t).support.card ∧ max_inner_degree (lift_to_coefficient_ring degree_bound_instances t) ≤ 1 := by
  have h0 : norm_from_origin (0 : MvPolynomial (Fin 2) (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ)) ≤ 0 := by simp [norm_from_origin]
  unfold lift_to_coefficient_ring
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ m : (degree_bound_instances t).support,
            norm_from_origin (monomial (m : Fin 2 →₀ ℕ) (X ⟨t, m⟩ : MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ)) :=
          Finset.le_sum_of_subadditive norm_from_origin h0 (fun P Q => (norm_pair_algebraic_identities P Q).1) _ _
      _ ≤ ∑ _m : (degree_bound_instances t).support, 1 := Finset.sum_le_sum fun m _ => (monomial_X_degree_and_total_degree_bounds _ _).1
      _ = (degree_bound_instances t).support.card := by simp
  · exact Finset.sum_induction _ (fun Q => max_inner_degree Q ≤ 1)
      (fun P Q hP hQ => ((norm_pair_algebraic_identities P Q).2.2.2.1).trans (max_le hP hQ)) (by simp [max_inner_degree])
      (fun m _ => (monomial_X_degree_and_total_degree_bounds _ _).2)

theorem int_cast_map_degree_bounds {σ : Type} (Ψ : MvPolynomial (Fin 2) ℤ) :
    norm_from_origin (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) ≤ ∑ a ∈ Ψ.support, (Ψ.coeff a).natAbs ∧
      max_inner_degree (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ) = 0 := by
  have hc : ∀ m, (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).coeff m = C (Ψ.coeff m) := by
    intro m
    rw [coeff_map]
    exact DFunLike.congr_fun (RingHom.ext_int _ _) _
  have opaque_X_property_from_group_data : ∀ z : ℤ, ∑ a ∈ (C z : MvPolynomial σ ℤ).support,
      ((C z : MvPolynomial σ ℤ).coeff a).natAbs = z.natAbs := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · rw [support_C, if_neg hz, Finset.sum_singleton, coeff_C, if_pos rfl]
  refine ⟨?_, ?_⟩
  · unfold norm_from_origin
    calc _ = ∑ m ∈ (map (Int.castRingHom (MvPolynomial σ ℤ)) Ψ).support, (Ψ.coeff m).natAbs :=
          Finset.sum_congr rfl fun m _ => by rw [hc, opaque_X_property_from_group_data]
      _ ≤ _ := Finset.sum_le_sum_of_subset (support_map_subset _ _)
  · unfold max_inner_degree
    exact le_antisymm (Finset.sup_le fun m _ => by rw [hc, totalDegree_C]) (Nat.zero_le _)

theorem coeff_degree_bounds {σ : Type} (Q : MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (m : Fin 2 →₀ ℕ) :
    (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) ≤ norm_from_origin Q ∧
      (Q.coeff m).totalDegree ≤ max_inner_degree Q := by
  by_cases hm : m ∈ Q.support
  · refine ⟨?_, Finset.le_sup (f := fun m => (Q.coeff m).totalDegree) hm⟩
    have h1 : (∑ a ∈ (Q.coeff m).support, |((Q.coeff m).coeff a : ℝ)|) =
        ((∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast Finset.single_le_sum
      (f := fun m => ∑ a ∈ (Q.coeff m).support, ((Q.coeff m).coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff] at hm
    simp [hm]

theorem plus_one_le_fourth_power (n : ℕ) (hn : 1 ≤ n) : quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 ≤ polynomial_seventh_power_bound n ^ 4 := by
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 ≤ (9 * n) ^ 3 := by
    unfold quadratic_growth_bound_diophantine_approximation_framework_3
    nlinarith
  calc quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 ≤ (9 * n) ^ 3 := h1
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = polynomial_seventh_power_bound n ^ 4 := by unfold polynomial_seventh_power_bound; ring


theorem product_degree_bounds_multivariate_system_construction {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (MvPolynomial σ ℤ))
    (M : ℕ) (hP : ∀ i, norm_from_origin (P i) ≤ M ∧ max_inner_degree (P i) ≤ 1) :
    norm_from_origin (∏ i ∈ s, P i) ≤ M ^ s.card ∧ max_inner_degree (∏ i ∈ s, P i) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [norm_from_origin]
    · simp [max_inner_degree]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨((norm_pair_algebraic_identities _ _).2.1).trans ?_, ((norm_pair_algebraic_identities _ _).2.2.2.2.1).trans ?_⟩
    · rw [pow_succ]
      calc norm_from_origin (P a) * norm_from_origin (∏ i ∈ s, P i) ≤ M * M ^ s.card := Nat.mul_le_mul (hP a).1 ih.1
        _ = M ^ s.card * M := by ring
    · have := (hP a).2; have := ih.2; omega

theorem solution_height_bound_multivariate_system_construction (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (degree_bound_instances : good_tuple_structure_truncated_gauge_approximation n r → MvPolynomial (Fin 2) ℂ)
    (total_coeff_degree : ∀ t, (degree_bound_instances t).totalDegree ≤ scaled_metric n)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : main_estimates_and_descent n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (param_b_n_k_exp n : ℤ)) :
    ∀ p ∈ ideal_generators n r Ψ c f degree_bound_instances, basis_structure (polynomial_seventh_power_bound n ^ 4) ((polynomial_seventh_power_bound n ^ 4 : ℕ) : ℝ) p := by
  intro p hp
  have hM1 : 1 ≤ (scaled_metric n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hTm : ∀ t, norm_from_origin (lift_to_coefficient_ring degree_bound_instances t) ≤ (scaled_metric n + 1) ^ 2 ∧ max_inner_degree (lift_to_coefficient_ring degree_bound_instances t) ≤ 1 := fun t =>
    ⟨(evaluated_poly_degree_bounds degree_bound_instances t).1.trans ((gheight_support_bound _).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (total_coeff_degree t)) 2)), (evaluated_poly_degree_bounds degree_bound_instances t).2⟩
  have h_proximity_bound : 1 ≤ polynomial_seventh_power_bound n ^ 4 := by have := plus_one_le_fourth_power n hn; omega
  have h_two_le_bound : 2 ≤ polynomial_seventh_power_bound n := by
    unfold polynomial_seventh_power_bound
    calc 2 ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h_n_le_bound : n ≤ polynomial_seventh_power_bound n := by
    unfold polynomial_seventh_power_bound
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  set M := (scaled_metric n + 1) ^ 2 with matrix_def_proof
  set Y := field_bound_b_exponential n M with h_y_def_2
  have m_sum_le_y : M ≤ Y := by
    have tau_im_bound : Y = M * (4 * 2 ^ n * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1)) := by
      rw [h_y_def_2]; unfold field_bound_b_exponential; ring
    rw [tau_im_bound]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_r_bound_le_qy : 1 ≤ Y := hM1.trans m_sum_le_y
  have fin_succ_lt : 2 ^ n ≤ Y := by
    have tau_im_bound : Y = 2 ^ n * (4 * M * (6 * n ^ 2 + 1) * (param_b_n_k_exp n + 1)) := by
      rw [h_y_def_2]; unfold field_bound_b_exponential; ring
    rw [tau_im_bound]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h_le_y_prime : Y ≤ Y ^ polynomial_seventh_power_bound n := Nat.le_self_pow (by omega) _
  have m_le_m_sq : M * M ≤ Y ^ polynomial_seventh_power_bound n := by
    calc M * M ≤ Y * Y := Nat.mul_le_mul m_sum_le_y m_sum_le_y
      _ = Y ^ 2 := by ring
      _ ≤ Y ^ polynomial_seventh_power_bound n := Nat.pow_le_pow_right h_r_bound_le_qy h_two_le_bound
  have hfin : ∀ Q : MvPolynomial (Fin 2) (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ),
      norm_from_origin Q ≤ (n + 91) * Y ^ polynomial_seventh_power_bound n → max_inner_degree Q ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n + 1 → ∀ m,
        basis_structure (polynomial_seventh_power_bound n ^ 4) ((polynomial_seventh_power_bound n ^ 4 : ℕ) : ℝ) (Q.coeff m) := by
    intro Q h_q_plus_one_bound card_lower_bound m
    obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := coeff_degree_bounds Q m
    refine ⟨norm_inv_two_complex_le_one.trans (card_lower_bound.trans (plus_one_le_fourth_power n hn)), hc1.trans ?_⟩
    calc (norm_from_origin Q : ℝ) ≤ (((n + 91) * Y ^ polynomial_seventh_power_bound n : ℕ) : ℝ) := by exact_mod_cast h_q_plus_one_bound
      _ ≤ _ := nat_cast_le_real_exp n hn
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, -, rfl⟩) | ⟨m, rfl⟩
  · obtain ⟨hS1, hS2⟩ := main_construction_degree_weight_bound n c f (fun s => lift_to_coefficient_ring degree_bound_instances (.inl (j, .inl s))) _ hM1
      (fun s => hTm _) hn hc hf1 hf2 e
    have hR1 : norm_from_origin (lift_to_coefficient_ring degree_bound_instances (.inr j) * lift_to_coefficient_ring degree_bound_instances (.inl (j, .inr e))) ≤ M * M :=
      ((norm_pair_algebraic_identities _ _).2.1).trans (Nat.mul_le_mul (hTm _).1 (hTm _).1)
    have valuation_compat : max_inner_degree (lift_to_coefficient_ring degree_bound_instances (.inr j) * lift_to_coefficient_ring degree_bound_instances (.inl (j, .inr e))) ≤ 2 :=
      ((norm_pair_algebraic_identities _ _).2.2.2.2.1).trans
        (by have := (hTm (.inr j)).2; have := (hTm (.inl (j, .inr e))).2; omega)
    generalize lift_to_coefficient_ring degree_bound_instances (.inr j) * lift_to_coefficient_ring degree_bound_instances (.inl (j, .inr e)) = R at hR1 valuation_compat ⊢
    generalize system_equation n c f _ (fun s => lift_to_coefficient_ring degree_bound_instances (.inl (j, .inl s))) e = S at hS1 hS2 ⊢
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (norm_pair_algebraic_identities S (-R)).1
      rw [(norm_pair_algebraic_identities R R).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((norm_pair_algebraic_identities S (-R)).2.2.2.1).trans (max_le hS2 ?_)
      rw [(norm_pair_algebraic_identities R R).2.2.2.2.2]
      have : 1 ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; omega
      omega
  · refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
    · rw [totalDegree_X, totalDegree_one]; omega
    · have kernel_nonzero_3 : (Finsupp.single (⟨special_index j, m⟩ : tree_node_tree_pullback_submodule degree_bound_instances) 1) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have hsub : (X ⟨special_index j, m⟩ - 1 : MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ).support ⊆
          {Finsupp.single ⟨special_index j, m⟩ 1, 0} := by
        intro a ha
        rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X, coeff_one] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        push_neg at h
        rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
        simp at ha
      calc _ ≤ ∑ a ∈ ({Finsupp.single ⟨special_index j, m⟩ 1, 0} : Finset (tree_node_tree_pullback_submodule degree_bound_instances →₀ ℕ)),
            |((X ⟨special_index j, m⟩ - 1 : MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ).coeff a : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ = 2 := by
            rw [Finset.sum_pair kernel_nonzero_3]
            simp [coeff_X, coeff_one, kernel_nonzero_3, kernel_nonzero_3.symm]
            norm_num
        _ ≤ _ := by
            have := Real.add_one_le_exp ((polynomial_seventh_power_bound n ^ 4 : ℕ) : ℝ)
            have h1 : (1 : ℝ) ≤ ((polynomial_seventh_power_bound n ^ 4 : ℕ) : ℝ) := by exact_mod_cast h_proximity_bound
            linarith
  · obtain ⟨hP1, hP2⟩ := product_degree_bounds_multivariate_system_construction Finset.univ (fun j => lift_to_coefficient_ring degree_bound_instances (.inr j)) M (fun j => hTm _)
    obtain ⟨h_q_plus_one_bound, card_lower_bound⟩ := int_cast_map_degree_bounds (σ := tree_node_tree_pullback_submodule degree_bound_instances) Ψ
    rw [Finset.card_univ, Fintype.card_fin] at hP1 hP2
    generalize ∏ j, lift_to_coefficient_ring degree_bound_instances (.inr j) = R at hP1 hP2 ⊢
    generalize map (Int.castRingHom (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ)) Ψ = T at h_q_plus_one_bound card_lower_bound ⊢
    have hMr : M ^ r ≤ Y ^ polynomial_seventh_power_bound n :=
      (Nat.pow_le_pow_left m_sum_le_y r).trans (Nat.pow_le_pow_right h_r_bound_le_qy (hr.trans h_n_le_bound))
    have hT : norm_from_origin T ≤ Y ^ polynomial_seventh_power_bound n := (h_q_plus_one_bound.trans hΨ.2).trans (fin_succ_lt.trans h_le_y_prime)
    refine hfin _ ?_ ?_ m
    · rw [sub_eq_add_neg]
      have h1 := (norm_pair_algebraic_identities R (-T)).1
      rw [(norm_pair_algebraic_identities T T).2.2.1] at h1
      nlinarith
    · rw [sub_eq_add_neg]
      refine ((norm_pair_algebraic_identities R (-T)).2.2.2.1).trans (max_le ?_ ?_)
      · have : r ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith
        omega
      · rw [(norm_pair_algebraic_identities T T).2.2.2.2.2]
        omega

theorem fintype_card_le_fourth_power (n r : ℕ) (degree_bound_instances : good_tuple_structure_truncated_gauge_approximation n r → MvPolynomial (Fin 2) ℂ)
    (total_coeff_degree : ∀ t, (degree_bound_instances t).totalDegree ≤ scaled_metric n) (hn : 1 ≤ n) (hr : r ≤ n) :
    Fintype.card (tree_node_tree_pullback_submodule degree_bound_instances) ≤ polynomial_seventh_power_bound n ^ 4 := by
  have hcard : Fintype.card (tree_node_tree_pullback_submodule degree_bound_instances) = ∑ t, (degree_bound_instances t).support.card := by
    simp [tree_node_tree_pullback_submodule, Fintype.card_sigma, Fintype.card_coe]
  have hS : Fintype.card (good_tuple_structure_truncated_gauge_approximation n r) = r * (199 * n + 489) := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hm : 1 ≤ 9 * n := by omega
  have h4 : 252 * (n ^ 2 + n + 1) + 1 ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    omega
  have hD : scaled_metric n + 1 ≤ (9 * n) ^ 11 := by
    unfold scaled_metric quadratic_growth_bound_diophantine_approximation_framework_3 polynomial_seventh_power_bound
    calc 3 * (84 * (n ^ 2 + n + 1)) * (9 * n) ^ 7 + 1
        ≤ (252 * (n ^ 2 + n + 1) + 1) * (9 * n) ^ 7 := by
          have : 1 ≤ (9 * n) ^ 7 := Nat.one_le_pow _ _ hm
          nlinarith
      _ ≤ (9 * n) ^ 4 * (9 * n) ^ 7 := Nat.mul_le_mul_right _ h4
      _ = (9 * n) ^ 11 := by ring
  have h3 : r * (199 * n + 489) ≤ (9 * n) ^ 4 := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
    have h5 : r * (199 * n + 489) ≤ n * (199 * n + 489) := Nat.mul_le_mul_right _ hr
    have : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
    nlinarith
  rw [hcard]
  calc ∑ t, (degree_bound_instances t).support.card ≤ ∑ _t : good_tuple_structure_truncated_gauge_approximation n r, (scaled_metric n + 1) ^ 2 := by
        refine Finset.sum_le_sum fun t _ => (gheight_support_bound _).trans ?_
        exact Nat.pow_le_pow_left (by have := total_coeff_degree t; omega) 2
    _ = r * (199 * n + 489) * (scaled_metric n + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, hS, smul_eq_mul]
    _ ≤ (9 * n) ^ 4 * ((9 * n) ^ 11) ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left hD 2)
    _ = (9 * n) ^ 26 := by ring
    _ ≤ (9 * n) ^ 28 := Nat.pow_le_pow_right hm (by norm_num)
    _ = polynomial_seventh_power_bound n ^ 4 := by unfold polynomial_seventh_power_bound; ring

theorem coeff_single_zero_eq_univariate_coeff {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (h : ∀ m ∈ P.support, m 1 = 0) (d : ℕ) :
    P.coeff (Finsupp.single 0 d) = (eval_x0 P).coeff d := by
  rw [eval_x0, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two, Polynomial.coeff_C_mul]
  · intro m hm kernel_nonzero_3
    have h1 := h m hm
    simp only [Fin.prod_univ_two, h1, pow_zero, mul_one, Matrix.cons_val_zero]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hd
    · exact absurd (by ext i; fin_cases i <;> simp [hd, h1]) kernel_nonzero_3
    · simp
  · intro hnot
    rw [MvPolynomial.notMem_support_iff] at hnot
    simp [hnot]

theorem map_evaluated_poly_recovers_original {τ K0 : Type} [CommRing K0] (degree_bound_instances : τ → MvPolynomial (Fin 2) K0)
    (φ : MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ →+* K0) (hφ : ∀ v : tree_node_tree_pullback_submodule degree_bound_instances, φ (X v) = (degree_bound_instances v.1).coeff v.2)
    (t : τ) : map φ (lift_to_coefficient_ring degree_bound_instances t) = degree_bound_instances t := by
  rw [lift_to_coefficient_ring, map_sum]
  conv_rhs => rw [(degree_bound_instances t).as_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, hφ]

theorem solution_set_satisfies_system (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (degree_bound_instances : good_tuple_structure_truncated_gauge_approximation n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, solution_conditions_multivariate_system_construction n c f ℂ (degree_bound_instances (.inr j)) (fun _ => True) (fun s => degree_bound_instances (.inl (j, .inl s))))
    (hC : ∀ j e, system_equation n c f ℂ (fun s => degree_bound_instances (.inl (j, .inl s))) e =
      degree_bound_instances (.inr j) * degree_bound_instances (.inl (j, .inr e)))
    (H_product_rule : ∏ j, degree_bound_instances (.inr j) = map (Int.castRingHom ℂ) Ψ) :
    common_zero_of_set (ideal_generators n r Ψ c f degree_bound_instances) (canonical_index_one_zero degree_bound_instances) := by
  have hφ : ∀ v : tree_node_tree_pullback_submodule degree_bound_instances, (aeval (R := ℤ) (canonical_index_one_zero degree_bound_instances)).toRingHom (X v) = (degree_bound_instances v.1).coeff v.2 :=
    fun v => by simp [canonical_index_one_zero]
  have hT := map_evaluated_poly_recovers_original degree_bound_instances _ hφ
  have hint : ((aeval (R := ℤ) (canonical_index_one_zero degree_bound_instances)).toRingHom).comp
      (Int.castRingHom (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ)) = Int.castRingHom ℂ := RingHom.ext_int _ _
  intro p hp
  rcases hp with (⟨j, e, m, rfl⟩ | ⟨j, m, hm, rfl⟩) | ⟨m, rfl⟩
  · change (aeval (R := ℤ) (canonical_index_one_zero degree_bound_instances)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_mul, construction_commutes_with_ring_map_multivariate_system_construction]
    simp only [hT]
    rw [hC, sub_self]
    simp
  · have h_nat_degree_bound : (eval_x0 (degree_bound_instances (special_index j))).Monic := (hP j).2.2.1
    have hsupp : ∀ m ∈ (degree_bound_instances (special_index j)).support, m 1 = 0 :=
      (hP j).2.1 (.inr (.inr 2)) (by simp [is_main_variable_multivariate_system_construction])
    have key : (degree_bound_instances (special_index j)).coeff (Finsupp.single 0 (eval_x0 (degree_bound_instances (special_index j))).natDegree) = 1 := by
      rw [coeff_single_zero_eq_univariate_coeff _ hsupp]; exact h_nat_degree_bound.coeff_natDegree
    simp only [map_sub, aeval_X, map_one, canonical_index_one_zero]
    rw [hm, key, sub_self]
  · change (aeval (R := ℤ) (canonical_index_one_zero degree_bound_instances)).toRingHom _ = 0
    rw [← coeff_map, map_sub, map_prod]
    simp only [hT]
    rw [MvPolynomial.map_map, hint, H_product_rule, sub_self]
    simp

theorem evaluated_poly_coeff_formula {τ K0 : Type} [CommRing K0] (degree_bound_instances : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : tree_node_tree_pullback_submodule degree_bound_instances → F) (m : Fin 2 →₀ ℕ) :
    (map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances t)).coeff m =
      if h : m ∈ (degree_bound_instances t).support then u ⟨t, ⟨m, h⟩⟩ else 0 := by
  rw [coeff_map, lift_to_coefficient_ring, coeff_sum, map_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun main_result_assembled_ultrametric_germ_davenport => hb (Subtype.ext main_result_assembled_ultrametric_germ_davenport)), map_zero]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (show ¬ ((b : Fin 2 →₀ ℕ) = m) from fun main_result_assembled_ultrametric_germ_davenport => h (main_result_assembled_ultrametric_germ_davenport ▸ b.2)), map_zero]

theorem evaluated_poly_support_subset {τ K0 : Type} [CommRing K0] (degree_bound_instances : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : tree_node_tree_pullback_submodule degree_bound_instances → F) : (map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances t)).support ⊆ (degree_bound_instances t).support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, evaluated_poly_coeff_formula] at hm
  by_contra h
  rw [dif_neg h] at hm
  exact hm rfl

theorem univariate_coeff_eq_bivariate_single {k : Type} [CommRing k] (P : MvPolynomial (Fin 2) k)
    (hP : ∀ m ∈ P.support, m 1 = 0) (i : ℕ) :
    (eval_x0 P).coeff i = P.coeff (Finsupp.single 0 i) := by
  have hm : ∀ m ∈ P.support, m = Finsupp.single 0 (m 0) := by
    intro m hm'
    ext j
    fin_cases j <;> simp [hP m hm']
  have log_height_bound : ∀ m ∈ P.support, (aeval ![Polynomial.X, 0] (monomial m (P.coeff m))).coeff i =
      if m = Finsupp.single 0 i then P.coeff m else 0 := by
    intro m hm'
    rw [hm m hm', aeval_monomial, Finsupp.prod_single_index (by simp)]
    simp only [Matrix.cons_val_zero, Polynomial.algebraMap_eq]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i = m 0
    · subst hi; simp
    · rw [if_neg hi, if_neg]
      intro he
      exact hi (by simpa using (congrArg (fun x => x 0) he).symm)
  conv_lhs => rw [eval_x0, P.as_sum, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl log_height_bound, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem evaluated_poly_total_degree_bound {τ K0 : Type} [CommRing K0] (degree_bound_instances : τ → MvPolynomial (Fin 2) K0) (t : τ)
    {F : Type} [Field F]
    (u : tree_node_tree_pullback_submodule degree_bound_instances → F) : (map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances t)).totalDegree ≤ (degree_bound_instances t).totalDegree :=
  Finset.sup_mono (evaluated_poly_support_subset degree_bound_instances t u)


theorem evaluated_solution_preserves_system (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    (f : Polynomial ℤ) (degree_bound_instances : good_tuple_structure_truncated_gauge_approximation n r → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, solution_conditions_multivariate_system_construction n c f ℂ (degree_bound_instances (.inr j)) (fun _ => True) (fun s => degree_bound_instances (.inl (j, .inl s))))
    (F : Type) [Field F] (u : tree_node_tree_pullback_submodule degree_bound_instances → F) (hu : common_zero_of_set (ideal_generators n r Ψ c f degree_bound_instances) u) :
    ∏ j, map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances (.inr j)) = map (Int.castRingHom F) Ψ ∧
    ∀ j, solution_conditions_multivariate_system_construction n c f F (map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances (.inr j)))
      (fun q => q = 0 ∨ ∃ v, q = u v)
      (fun s => map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances (.inl (j, .inl s)))) := by
  have hint : ((aeval (R := ℤ) u).toRingHom).comp
      (Int.castRingHom (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ)) = Int.castRingHom F := RingHom.ext_int _ _
  refine ⟨?_, fun j => ?_⟩
  · have house_zero_eq_zero_house_function_and_theta_polynomials : map (aeval u).toRingHom
        (∏ j, lift_to_coefficient_ring degree_bound_instances (.inr j) - map (Int.castRingHom (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ)) Ψ) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inr ⟨m, rfl⟩)).trans ?_
      simp
    rw [map_sub, sub_eq_zero, map_prod, MvPolynomial.map_map, hint] at house_zero_eq_zero_house_function_and_theta_polynomials
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  refine ⟨fun s => ?_, fun s hs m hm => ?_, ?_, ?_, fun e => ?_⟩
  · refine ⟨(evaluated_poly_total_degree_bound degree_bound_instances _ u).trans ((hP j).1 s).1, fun m => ?_⟩
    rw [evaluated_poly_coeff_formula]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact (hP j).2.1 s hs m (evaluated_poly_support_subset degree_bound_instances _ u hm)
  · have huni : ∀ m ∈ (degree_bound_instances (special_index j)).support, m 1 = 0 := (hP j).2.1 (.inr (.inr 2)) rfl
    have h_nat_degree_bound : (eval_x0 (degree_bound_instances (special_index j))).Monic := (hP j).2.2.1
    have moller_column_decomposition : (degree_bound_instances (special_index j)).coeff (Finsupp.single 0 (eval_x0 (degree_bound_instances (special_index j))).natDegree) = 1 := by
      rw [← univariate_coeff_eq_bivariate_single _ huni]
      exact h_nat_degree_bound.coeff_natDegree
    have hmem : Finsupp.single 0 (eval_x0 (degree_bound_instances (special_index j))).natDegree ∈ (degree_bound_instances (special_index j)).support := by
      rw [MvPolynomial.mem_support_iff, moller_column_decomposition]
      exact one_ne_zero
    have hu1 : u ⟨special_index j, ⟨_, hmem⟩⟩ = 1 := by
      have := hu _ (Or.inl (Or.inr ⟨j, ⟨_, hmem⟩, rfl, rfl⟩))
      simpa [sub_eq_zero] using this
    have h_support_vanishes : ∀ m ∈ (map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances (special_index j))).support, m 1 = 0 :=
      fun m hm => huni m (evaluated_poly_support_subset degree_bound_instances _ u hm)
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (eval_x0 (degree_bound_instances (special_index j))).natDegree
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      change (eval_x0 (map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances (special_index j)))).coeff i = 0
      rw [univariate_coeff_eq_bivariate_single _ h_support_vanishes, evaluated_poly_coeff_formula, dif_neg]
      intro hmi
      have h0 : (eval_x0 (degree_bound_instances (special_index j))).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
      rw [univariate_coeff_eq_bivariate_single _ huni] at h0
      exact (MvPolynomial.mem_support_iff.mp hmi) h0
    · change (eval_x0 (map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances (special_index j)))).coeff _ = 1
      rw [univariate_coeff_eq_bivariate_single _ h_support_vanishes, evaluated_poly_coeff_formula, dif_pos hmem]
      exact hu1
  · have hle : (map (aeval u).toRingHom (lift_to_coefficient_ring degree_bound_instances (.inl (j, .inl (.inr (.inr 0)))))).totalDegree ≤
        (degree_bound_instances (.inl (j, .inl (.inr (.inr 0))))).totalDegree :=
      evaluated_poly_total_degree_bound degree_bound_instances _ u
    have hlt := (hP j).2.2.2.1
    simp only at hlt ⊢
    omega
  · have house_zero_eq_zero_house_function_and_theta_polynomials : map (aeval u).toRingHom
        (system_equation n c f (MvPolynomial (tree_node_tree_pullback_submodule degree_bound_instances) ℤ) (fun s => lift_to_coefficient_ring degree_bound_instances (.inl (j, .inl s))) e -
          lift_to_coefficient_ring degree_bound_instances (.inr j) * lift_to_coefficient_ring degree_bound_instances (.inl (j, .inr e))) = 0 := by
      ext m
      rw [coeff_map]
      refine (hu _ (Or.inl (Or.inl ⟨j, e, m, rfl⟩))).trans ?_
      simp
    rw [map_sub, sub_eq_zero, construction_commutes_with_ring_map_multivariate_system_construction, map_mul] at house_zero_eq_zero_house_function_and_theta_polynomials
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    exact dvd_mul_right _ _


theorem exists_algebraic_closure_solution {σ : Type} [Fintype σ] (I : Set (MvPolynomial σ ℤ)) (u : σ → ℂ)
    (hu : common_zero_of_set I u) : ∃ w : σ → AlgebraicClosure ℚ, common_zero_of_set I w := by
  let J : Ideal (MvPolynomial σ ℚ) := Ideal.span (map (algebraMap ℤ ℚ) '' I)
  have left_kernel_of_one_minus_eps : J ≠ ⊤ := by
    intro left_kernel_of_one_minus_eps
    have hle : J ≤ RingHom.ker (aeval (R := ℚ) u).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_map_algebraMap]
      exact hu p hp
    have h1 : (1 : MvPolynomial σ ℚ) ∈ RingHom.ker (aeval (R := ℚ) u).toRingHom :=
      hle (left_kernel_of_one_minus_eps ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hM, theta_transform_law⟩ := Ideal.exists_le_maximal J left_kernel_of_one_minus_eps
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
  refine ⟨x, fun p hp => ?_⟩
  have h_hp_exists : map (algebraMap ℤ ℚ) p ∈ M := theta_transform_law (Ideal.subset_span ⟨p, hp, rfl⟩)
  rw [hx] at h_hp_exists
  have h2 := h_hp_exists x rfl
  rwa [aeval_map_algebraMap] at h2

theorem divisor_total_degree_bound {k : Type} [Field k] {a b : MvPolynomial (Fin 2) k} (h : a ∣ b) (hb : b ≠ 0) :
    a.totalDegree ≤ b.totalDegree := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [totalDegree_mul_of_isDomain ha hc]; omega

theorem combined_construction (n r : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (hn : 1 ≤ n) (hr : r ≤ n) (hΨ : main_estimates_and_descent n Ψ) (hc : ∀ i j, (c i j).natAbs ≤ 2 ^ n)
    (has_fderiv_at : Ψ ≠ 0) (hf1 : f.natDegree ≤ 6 * n ^ 2) (hf2 : ∀ i, |f.coeff i| ≤ (param_b_n_k_exp n : ℤ))
    (Φ : Fin r → MvPolynomial (Fin 2) ℂ) (H_product_rule : ∏ j, Φ j = map (Int.castRingHom ℂ) Ψ)
    (P : Fin r → fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) ℂ)
    (hP : ∀ j, solution_conditions_multivariate_system_construction n c f ℂ (Φ j) (fun _ => True) (P j)) :
    ∃ (σ : Type) (_ : Fintype σ) (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ polynomial_seventh_power_bound n ^ 4 ∧
      (∀ p ∈ I, basis_structure (polynomial_seventh_power_bound n ^ 4) ((polynomial_seventh_power_bound n ^ 4 : ℕ) : ℝ) p) ∧
      (∃ u : σ → AlgebraicClosure ℚ, common_zero_of_set I u) ∧
      ∀ (F : Type) [Field F] (u : σ → F), common_zero_of_set I u →
        ∃ (Φ' : Fin r → MvPolynomial (Fin 2) F) (P' : Fin r → fiber_type_sign_decomposition_obstruction n → MvPolynomial (Fin 2) F),
          ∏ j, Φ' j = map (Int.castRingHom F) Ψ ∧
          ∀ j, solution_conditions_multivariate_system_construction n c f F (Φ' j) (fun q => q = 0 ∨ ∃ v, q = u v) (P' j) := by
  have hD : polynomial_seventh_power_bound n ≤ scaled_metric n := by
    have h1 : 1 ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; omega
    unfold scaled_metric; nlinarith
  have h_n_le_d : n ≤ polynomial_seventh_power_bound n := by
    unfold polynomial_seventh_power_bound
    calc n ≤ 9 * n := by omega
      _ ≤ (9 * n) ^ 7 := Nat.le_self_pow (by norm_num) _
  have h_filter_map : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h0
    apply has_fderiv_at
    apply map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [h0, map_zero]
  have coeff_total_degree_bound : ∀ j, (Φ j).totalDegree ≤ scaled_metric n := by
    intro j
    have h1 : Φ j ∣ map (Int.castRingHom ℂ) Ψ :=
      H_product_rule ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 := divisor_total_degree_bound h1 h_filter_map
    have h3 : (map (Int.castRingHom ℂ) Ψ).totalDegree ≤ Ψ.totalDegree :=
      Finset.sup_mono (support_map_subset _ _)
    have h4 := hΨ.1
    omega
  have h_product_bound : ∀ j e, ∃ C, system_equation n c f ℂ (P j) e = Φ j * C ∧ C.totalDegree ≤ scaled_metric n := by
    intro j e
    obtain ⟨C, h1, h2⟩ := conditional_vector_selector _ _ ((hP j).2.2.2.2 e)
    exact ⟨C, h1, h2.trans (constructed_polynomial_total_degree_bound n c f ℂ (P j) (fun s => ((hP j).1 s).1) hf1 hn e)⟩
  choose C spectrum_map_comp implication_chain using h_product_bound
  let degree_bound_instances : good_tuple_structure_truncated_gauge_approximation n r → MvPolynomial (Fin 2) ℂ :=
    Sum.elim (fun x => Sum.elim (P x.1) (C x.1) x.2) Φ
  have total_coeff_degree : ∀ t, (degree_bound_instances t).totalDegree ≤ scaled_metric n := by
    rintro (⟨j, s | e⟩ | j)
    · exact (((hP j).1 s).1).trans hD
    · exact implication_chain j e
    · exact coeff_total_degree_bound j
  refine ⟨tree_node_tree_pullback_submodule degree_bound_instances, inferInstance, ideal_generators n r Ψ c f degree_bound_instances, fintype_card_le_fourth_power n r degree_bound_instances total_coeff_degree hn hr,
    solution_height_bound_multivariate_system_construction n r Ψ c f degree_bound_instances total_coeff_degree hn hr hΨ hc hf1 hf2,
    exists_algebraic_closure_solution _ (canonical_index_one_zero degree_bound_instances) (solution_set_satisfies_system n r Ψ c f degree_bound_instances hP spectrum_map_comp H_product_rule), fun F _ u hu => ?_⟩
  obtain ⟨h1, h2⟩ := evaluated_solution_preserves_system n r Ψ c f degree_bound_instances hP F u hu
  exact ⟨_, _, h1, h2⟩


end recursive_step_monotonicity


theorem recursive_step_monotonicity : descent_to_number_field := by
  intro F _ _ n Ψ c s b x y hF G f hG hf h_compatible_2
  have hn := recursive_step_monotonicity.frame_implies_n_positive hF
  have has_fderiv_at : Ψ ≠ 0 := by
    intro h0
    have hirr := hF.irreducible_of_monic_mod_maximal
    rw [h0, map_zero] at hirr
    exact not_irreducible_zero hirr
  obtain ⟨r, hr, Φ, H_product_rule, h_analytic_at_5⟩ := h_compatible_2
  have hA : ∀ j, ∃ P, recursive_step_monotonicity.solution_conditions_multivariate_system_construction n c f ℂ (Φ j) (fun _ => True) P :=
    fun j => recursive_step_monotonicity.existence_of_configuration_multivariate_system_construction n c f ℂ (Φ j) _ (h_analytic_at_5 j)
  choose P hP using hA
  obtain ⟨σ, hσ, I, hcard, log_height_upper_bound_height_bounds_and_monotonicity, hz, h_rk_apply⟩ :=
    recursive_step_monotonicity.combined_construction n r Ψ c f hn hr hF.size.1 hF.size.2 has_fderiv_at hf.2.1 hf.2.2 Φ H_product_rule P hP
  obtain ⟨E, fourier_parity, implies_euclidean_plane, u, ⟨total_coeff_degree, hdisc⟩, hu, hh⟩ :=
    hG (polynomial_seventh_power_bound n ^ 4) ((polynomial_seventh_power_bound n ^ 4 : ℕ) : ℝ) σ I hcard (by positivity) log_height_upper_bound_height_bounds_and_monotonicity hz
  obtain ⟨Φ', P', h_dual_compatibility, hP'⟩ := h_rk_apply E u hu
  refine ⟨E, fourier_parity, implies_euclidean_plane, ⟨?_, ?_⟩, r, hr, Φ', h_dual_compatibility, fun j =>
    recursive_step_monotonicity.configuration_implies n c f E (Φ' j) _ (P' j) (recursive_step_monotonicity.predicate_monotone_in_Q (hP' j) ?_)⟩
  · unfold g_of_n_fourth_power_product; exact total_coeff_degree.trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine hdisc.trans (le_of_eq ?_); unfold g_of_n_fourth_power_product; push_cast; ring
  · rintro q (rfl | ⟨v, rfl⟩)
    · rw [logHeight₁_zero]; positivity
    · exact (hh v).trans (le_of_eq (by unfold g_of_n_fourth_power_product; push_cast; ring))


end bounded_height_framework.valuation_dichotomy_main.Field
