import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace main_theorem_5

section Basic
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem fin4_exhaustive_case {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem root_of_algebraic_element_is_algebraic {t : L} {N : ℕ} (hN : 0 < N) (c : k) (h : t ^ N = algebraMap k L c) :
    IsAlgebraic k t :=
  IsAlgebraic.of_pow hN (h ▸ isAlgebraic_algebraMap c)

theorem scalar_multiple_preserves_algebraicity (c : k) {x : L} (h : IsAlgebraic k x) :
    IsAlgebraic k (algebraMap k L c * x) :=
  isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap.mul (isAlgebraic_iff_isIntegral.mp h))

theorem nth_power_in_image_implies_not_special {a : Fin 4 → L} {N : ℕ} (hN : 0 < N) (w : L)
    (h : ∀ i, ∃ c : k, a i ^ N = algebraMap k L c * w) : ¬ squarefree_value_density k a := by
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  obtain ⟨ci, hi⟩ := h i
  obtain ⟨multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, hcj⟩ := h j
  have kernel_nonzero_3 : algebraMap k L multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * w ≠ 0 := hcj ▸ pow_ne_zero N hj
  have hw : w ≠ 0 := right_ne_zero_of_mul kernel_nonzero_3
  refine root_of_algebraic_element_is_algebraic hN (ci / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2) ?_
  rw [div_pow, hi, hcj, map_div₀, mul_div_mul_right _ _ hw]

theorem special_preserved_under_scalar_permutation {a b : Fin 4 → L}
    (h : ∀ i, ∃ (i' : Fin 4) (κ : k), a i = algebraMap k L κ * b i') (ha : squarefree_value_density k a) :
    squarefree_value_density k b := by
  obtain ⟨i, j, hij⟩ := ha
  obtain ⟨i', h_index_exists_2, hi⟩ := h i
  obtain ⟨j', h_exists_j, hj⟩ := h j
  refine ⟨i', j', fun hb => hij ?_⟩
  rw [hi, hj, mul_div_mul_comm, ← map_div₀]
  exact scalar_multiple_preserves_algebraicity _ hb

theorem special_invariant_under_permutation {a : Fin 4 → L} (σ : Equiv.Perm (Fin 4)) (ha : squarefree_value_density k a) :
    squarefree_value_density k (a ∘ σ) := by
  obtain ⟨i, j, hij⟩ := ha
  exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem solution_set_permutation_equiv (a : Fin 4 → L) (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → k) :
    x ∈ span_set k a ↔ x ∘ σ ∈ span_set k (a ∘ σ) := by
  unfold span_set
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx n G hG w_analytic_at
    have h1 := hx n (MvPolynomial.rename σ G) hG.rename_isHomogeneous
      (by rw [MvPolynomial.aeval_rename]; exact w_analytic_at)
    rwa [MvPolynomial.eval_rename] at h1
  · intro hx n G hG w_analytic_at
    have idempotent_commutes_with_a : (a ∘ σ) ∘ σ.symm = a := by funext i; simp
    have ex : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
    have h1 := hx n (MvPolynomial.rename σ.symm G) hG.rename_isHomogeneous (by
      rw [MvPolynomial.aeval_rename, idempotent_commutes_with_a]; exact w_analytic_at)
    rwa [MvPolynomial.eval_rename, ex] at h1

theorem ring_hom_preserves_quartic_invariant {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    quartic_invariant (f ∘ u) = f (quartic_invariant u) := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

end Basic

theorem no_special_zero_sum_with_zero_entry (hP : power_form_finiteness) (z_sub_x_ne_zero : power_sum_zero_classification) {k L : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L)
    (hc : transcendental_degree_one_with_rational_algebraic k L) (hg : kaehler_differential_rank k L ≤ 1) (hm : squarefree_value_density k a) (hs : ∑ i, a i ^ N = 0)
    (h0 : a 0 = 0) : False := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have valuation_bound_submodule_2 : 0 < N := by omega
  have hz : (0 : L) ^ N = 0 := zero_pow valuation_bound_submodule_2.ne'
  rw [Fin.sum_univ_four, h0, hz, zero_add] at hs
  have K : ∀ (w : L) (c1 c2 matrix_divisibility_implies_subspace_preservation : k), a 1 ^ N = algebraMap k L c1 * w →
      a 2 ^ N = algebraMap k L c2 * w → a 3 ^ N = algebraMap k L matrix_divisibility_implies_subspace_preservation * w → False :=
    fun w c1 c2 matrix_divisibility_implies_subspace_preservation e1 e2 ratio_bilinear_derivation_difference => nth_power_in_image_implies_not_special valuation_bound_submodule_2 w
      (fin4_exhaustive_case ⟨0, by simp [h0, hz]⟩ ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨matrix_divisibility_implies_subspace_preservation, ratio_bilinear_derivation_difference⟩) hm
  by_cases h1 : a 1 = 0
  · exact K (a 2 ^ N) 0 1 (-1) (by simp [h1, hz]) (by simp)
      (by simp only [map_neg, map_one]; rw [h1, hz] at hs; linear_combination hs)
  by_cases h2 : a 2 = 0
  · exact K (a 1 ^ N) 1 0 (-1) (by simp) (by simp [h2, hz])
      (by simp only [map_neg, map_one]; rw [h2, hz] at hs; linear_combination hs)
  by_cases h3 : a 3 = 0
  · exact K (a 1 ^ N) 1 (-1) 0 (by simp)
      (by simp only [map_neg, map_one]; rw [h3, hz] at hs; linear_combination hs)
      (by simp [h3, hz])
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) valuation_bound_submodule_2
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) valuation_bound_submodule_2
  have h_delta_bound_4 : ρ ≠ 0 := by rintro rfl; simp [zero_pow valuation_bound_submodule_2.ne'] at hρ
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → L,
      b = ![algebraMap k L ρ * a 1, algebraMap k L σ * a 1, a 2, a 3] := ⟨_, rfl⟩
  have index_three : b 0 = algebraMap k L ρ * a 1 := by simp [hb]
  have g23_has_valuation_one : b 1 = algebraMap k L σ * a 1 := by simp [hb]
  have product_le_exponential : b 2 = a 2 := by simp [hb]
  have card_le_two_pow_threshold : b 3 = a 3 := by simp [hb]
  have e0 : b 0 ^ N = 2 * a 1 ^ N := by rw [index_three, mul_pow, ← map_pow, hρ, map_ofNat]
  have e1 : b 1 ^ N = -a 1 ^ N := by rw [g23_has_valuation_one, mul_pow, ← map_pow, hσ, map_neg, map_one]; ring
  have p1 : a 1 ^ N ≠ 0 := pow_ne_zero _ h1
  have K' : ∀ c2 matrix_divisibility_implies_subspace_preservation : k, a 2 ^ N = algebraMap k L c2 * a 1 ^ N →
      a 3 ^ N = algebraMap k L matrix_divisibility_implies_subspace_preservation * a 1 ^ N → False :=
    fun c2 matrix_divisibility_implies_subspace_preservation e2 ratio_bilinear_derivation_difference => K (a 1 ^ N) 1 c2 matrix_divisibility_implies_subspace_preservation (by simp) e2 ratio_bilinear_derivation_difference
  have hmb : squarefree_value_density k b := by
    refine special_preserved_under_scalar_permutation (a := a) (fin4_exhaustive_case ⟨0, 0, by simp [h0]⟩ ⟨0, ρ⁻¹, ?_⟩
      ⟨2, 1, by simp [product_le_exponential]⟩ ⟨3, 1, by simp [card_le_two_pow_threshold]⟩) hm
    rw [index_three, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h_delta_bound_4, map_one, one_mul]
  have lt : ∀ i j : Fin 4, i < j → b i ^ N + b j ^ N ≠ 0 := by
    intro i j hij hc
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, e0, e1, product_le_exponential, card_le_two_pow_threshold] at hc
    · exact p1 (by linear_combination hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hc)
        (by simp only [map_one]; linear_combination hs - hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hs - hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
        (by simp only [map_one]; linear_combination hc)
    · exact p1 (by linear_combination hs - hc)
  have hpr : good_four_tuple fun i => b i ^ N := by
    refine ⟨?_, fun i => pow_ne_zero _ ?_, fun i j hij => ?_⟩
    · simp only [Fin.sum_univ_four, e0, e1, product_le_exponential, card_le_two_pow_threshold]; linear_combination hs
    · refine fin4_exhaustive_case (P := fun i => b i ≠ 0) ?_ ?_ ?_ ?_ i
      · rw [index_three]; exact mul_ne_zero ((algebraMap k L).injective.ne h_delta_bound_4 |>.trans_eq (map_zero _))
          h1
      · rw [g23_has_valuation_one]; refine mul_ne_zero ?_ h1
        rw [ne_eq, map_eq_zero]; rintro rfl; simp [zero_pow valuation_bound_submodule_2.ne'] at hσ
      · rwa [product_le_exponential]
      · rwa [card_le_two_pow_threshold]
    · rcases lt_or_gt_of_ne hij with h | h
      · exact lt i j h
      · rw [add_comm]; exact lt j i h
  have h_result_4 := hP k L N b hN hc hg hmb hpr
  have pred_trace := (z_sub_x_ne_zero k L N b hN hc hg hmb hpr.1 h_result_4).2 0 1 (by decide)
  apply pred_trace
  rw [index_three, g23_has_valuation_one, mul_div_mul_right _ _ h1, ← map_div₀]
  exact isAlgebraic_algebraMap _


theorem ratio_def {k L : Type} [Field k] [Field L] [Algebra k L] (hc : transcendental_degree_one_with_rational_algebraic k L) {N : ℕ}
    (hN : 0 < N) {u v : L} (boolean_component_weight : v ≠ 0) (h : u ^ N + v ^ N = 0) :
    ∃ ζ : k, ζ ^ N = -1 ∧ u = ζ • v := by
  have ht : (u / v) ^ N = algebraMap k L (-1) := by
    rw [div_pow, map_neg, map_one, div_eq_iff (pow_ne_zero _ boolean_component_weight)]; linear_combination h
  obtain ⟨ζ, hζ⟩ := hc.2 _ (root_of_algebraic_element_is_algebraic hN (-1) ht)
  refine ⟨ζ, (algebraMap k L).injective ?_, ?_⟩
  · rw [map_pow, hζ, ht]
  · rw [Algebra.smul_def, hζ, div_mul_cancel₀ _ boolean_component_weight]

theorem initial_values : (∀ j, swap_properties j 0 = 0) ∧ swap_properties 0 1 = 1 ∧ swap_properties 1 1 = 2 ∧
    swap_properties 2 1 = 3 := by
  decide

theorem sub_2 (hP : power_form_finiteness) (z_sub_x_ne_zero : power_sum_zero_classification) (h_homog : dependence_implies_sum_zero_conjecture) (h_valuation_norm : sub_equiv_mapped_inductive)
    (h_local_bound : set_equality_via_pair_condition_quartic_invariant_dependence_conjectures_2) (h_coeff_zero_eq : set_equality_via_triple_condition) {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L) (hc : transcendental_degree_one_with_rational_algebraic k L)
    (hg : kaehler_differential_rank k L ≤ 1) (hm : squarefree_value_density k a) (hs : ∑ i, a i ^ N = 0) :
    span_set k a ∈ (if N = 8 then proportional_locus_family k N ∪ quadratic_relation_locus k else proportional_locus_family k N) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have valuation_bound_submodule_2 : 0 < N := by omega
  have hnz : ∀ i, a i ≠ 0 := by
    intro m hm0
    exact no_special_zero_sum_with_zero_entry hP z_sub_x_ne_zero hN (a ∘ Equiv.swap 0 m) hc hg (special_invariant_under_permutation _ hm)
      ((Equiv.sum_comp (Equiv.swap 0 m) (fun i => a i ^ N)).trans hs) (by simp [hm0])
  have line : ∀ j : Fin 3, (a ∘ swap_properties j) 0 ^ N + (a ∘ swap_properties j) 1 ^ N = 0 →
      span_set k a ∈ proportional_locus_family k N := by
    intro j height_zero_one_bound
    have hsj : ∑ i, (a ∘ swap_properties j) i ^ N = 0 :=
      (Equiv.sum_comp (swap_properties j) (fun i => a i ^ N)).trans hs
    rw [Fin.sum_univ_four] at hsj
    obtain ⟨ζ, hζ, e0⟩ := ratio_def hc valuation_bound_submodule_2 (hnz _) height_zero_one_bound
    have h23 : (a ∘ swap_properties j) 2 ^ N + (a ∘ swap_properties j) 3 ^ N = 0 := by
      linear_combination hsj - height_zero_one_bound
    obtain ⟨η, hη, e2⟩ := ratio_def hc valuation_bound_submodule_2 (hnz _) h23
    have hcone := h_local_bound k L ζ η (a ∘ swap_properties j) (special_invariant_under_permutation _ hm) ⟨e0, e2⟩
    exact ⟨j, ζ, η, hζ, hη, Set.ext fun x =>
      (solution_set_permutation_equiv a (swap_properties j) x).trans (Set.ext_iff.mp hcone (x ∘ swap_properties j))⟩
  by_cases hpr : good_four_tuple fun i => a i ^ N
  · have h_result_4 := hP k L N a hN hc hg hm hpr
    obtain ⟨rfl, -⟩ := z_sub_x_ne_zero k L N a hN hc hg hm hs h_result_4
    have hY := h_homog (AlgebraicClosure L) (fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8))
      (by have := congrArg (algebraMap L (AlgebraicClosure L)) hs; rwa [map_sum, map_zero] at this)
      (by
        obtain ⟨j, hj⟩ := h_result_4
        exact ⟨j, (ring_hom_preserves_quartic_invariant (algebraMap L (AlgebraicClosure L))
          ((fun i => a i ^ 8) ∘ swap_properties j)).trans (by rw [hj, map_zero])⟩)
    obtain ⟨j, δ, β, γ, hδ, hβ, hγ, hq⟩ := h_valuation_norm k L a hY
    have hcone := h_coeff_zero_eq k L δ β γ (a ∘ swap_properties j) hδ hβ hγ (special_invariant_under_permutation _ hm) hq
    simp only [↓reduceIte]
    exact Or.inr ⟨j, δ, β, γ, hδ, hβ, hγ, Set.ext fun x =>
      (solution_set_permutation_equiv a (swap_properties j) x).trans (Set.ext_iff.mp hcone (x ∘ swap_properties j))⟩
  · have key : ∃ j : Fin 3, (a ∘ swap_properties j) 0 ^ N + (a ∘ swap_properties j) 1 ^ N = 0 := by
      by_contra kernel_nonzero_3
      rw [not_exists] at kernel_nonzero_3
      obtain ⟨q0, q_bracket_bound, pm_identity, ev_negation_identity⟩ := initial_values
      have pair_zero_eq_encode_decode_state : a 0 ^ N + a 1 ^ N ≠ 0 := by simpa [q0, q_bracket_bound] using kernel_nonzero_3 0
      have f1 : a 0 ^ N + a 2 ^ N ≠ 0 := by simpa [q0, pm_identity] using kernel_nonzero_3 1
      have f2 : a 0 ^ N + a 3 ^ N ≠ 0 := by simpa [q0, ev_negation_identity] using kernel_nonzero_3 2
      have h_matroid_closure := hs
      rw [Fin.sum_univ_four] at h_matroid_closure
      refine hpr ⟨hs, fun i => pow_ne_zero _ (hnz i), fun i j hij hc => ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc <;>
        first
        | exact pair_zero_eq_encode_decode_state (by linear_combination hc)
        | exact pair_zero_eq_encode_decode_state (by linear_combination h_matroid_closure - hc)
        | exact f1 (by linear_combination hc)
        | exact f1 (by linear_combination h_matroid_closure - hc)
        | exact f2 (by linear_combination hc)
        | exact f2 (by linear_combination h_matroid_closure - hc)
    obtain ⟨j, hj⟩ := key
    split_ifs
    · exact Or.inl (line j hj)
    · exact line j hj

theorem low_iff_vanishing_above_degree {k L : Type} [Field k] [Field L] [Algebra k L] {N : ℕ}
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → L) (hc : transcendental_degree_one_with_rational_algebraic k L) (hg : kaehler_differential_rank k L ≤ 1)
    (hm : squarefree_value_density k b) (hs : ∑ i, b i ^ N = 0) (S : Set (Fin 4 → k)) (hS : span_set k b = S) :
    {x | x ∘ σ ∈ S} ∈ transcendental_solution_locus_family k N := by
  have e : (b ∘ σ.symm) ∘ σ = b := by funext i; simp
  refine ⟨L, inferInstance, inferInstance, b ∘ σ.symm, hc, hg, special_invariant_under_permutation _ hm,
    (Equiv.sum_comp σ.symm (fun i => b i ^ N)).trans hs, ?_⟩
  ext x
  show x ∘ σ ∈ S ↔ x ∈ span_set k (b ∘ σ.symm)
  rw [solution_set_permutation_equiv (b ∘ σ.symm) σ x, e, hS]

theorem classified_sets_in (h_local_bound : set_equality_via_pair_condition_quartic_invariant_dependence_conjectures_2) (h_coeff_zero_eq : set_equality_via_triple_condition) (hQP : existence_of_special_extension_quartic_invariant_dependence_conjectures) {k : Type} [Field k]
    [CharZero k] [IsAlgClosed k] {N : ℕ} {C : Set (Fin 4 → k)}
    (hC : C ∈ (if N = 8 then proportional_locus_family k N ∪ quadratic_relation_locus k else proportional_locus_family k N)) : C ∈ transcendental_solution_locus_family k N := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : k) (by norm_num : 0 < 2)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (4 : k) (by norm_num : 0 < 8)
  obtain ⟨L, _, _, b, hc, hg, hm, -, -⟩ := hQP k δ β β hδ hβ hβ
  have has_deriv_at_smul_single : C ∈ proportional_locus_family k N → C ∈ transcendental_solution_locus_family k N := by
    rintro ⟨j, ζ, η, hζ, hη, rfl⟩
    obtain ⟨i, i', ht⟩ := hm
    obtain ⟨y, hy⟩ : ∃ y : Fin 4 → L,
        y = ![ζ • (b i / b i'), b i / b i', η • (1 : L), 1] := ⟨_, rfl⟩
    have monomial_degree_lt : squarefree_value_density k y := ⟨1, 3, by simpa [hy] using ht⟩
    have hsy : ∑ i, y i ^ N = 0 := by
      simp [hy, Fin.sum_univ_four, smul_pow, hζ, hη]
    have hcone := h_local_bound k L ζ η y monomial_degree_lt (by simp [proportional_pair_condition, hy])
    exact low_iff_vanishing_above_degree (swap_properties j) y hc hg.le monomial_degree_lt hsy _ hcone
  split_ifs at hC with z_sub_x_ne_zero
  · subst z_sub_x_ne_zero
    rcases hC with hC | ⟨j, δ', β', γ', h_delta_prime_bound, hβ', hγ', rfl⟩
    · exact has_deriv_at_smul_single hC
    · obtain ⟨L', _, _, b', hc', hg', hm', hq', hs'⟩ := hQP k δ' β' γ' h_delta_prime_bound hβ' hγ'
      exact low_iff_vanishing_above_degree (swap_properties j) b' hc' hg'.le hm' hs' _
        (h_coeff_zero_eq k L' δ' β' γ' b' h_delta_prime_bound hβ' hγ' hm' hq')
  · exact has_deriv_at_smul_single hC

end main_theorem_5

theorem main_theorem_5 : bounded_valuations_implies_structure_conjunction := by
  intro hP z_sub_x_ne_zero h_homog h_valuation_norm h_local_bound h_coeff_zero_eq hQP k _ _ _ N hN
  ext C
  constructor
  · rintro ⟨L, _, _, a, hc, hg, hm, hs, rfl⟩
    exact main_theorem_5.sub_2 hP z_sub_x_ne_zero h_homog h_valuation_norm h_local_bound h_coeff_zero_eq hN a hc hg hm hs
  · exact main_theorem_5.classified_sets_in h_local_bound h_coeff_zero_eq hQP

end bounded_height_framework.quartic_invariant_dependence_conjectures
