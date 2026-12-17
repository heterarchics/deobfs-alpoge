module
public import Proofs.valuation_ring_hom_properties_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.lift_preserves_property_5
open diophantine_approximation_height_bounds MvPolynomial NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem pair_n_le_g {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

private theorem valuation_ge_one_if_inverse_in_subring_valuation_approximation_bounds_3 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem monomial_one_satisfies_predicate {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ g) :
    main_estimates_and_descent g (monomial s (1 : ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_monomial s one_ne_zero]; exact hs, ?_⟩
  simp only [support_monomial, one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

private theorem val_zero_valuation_derivation_defect {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  unfold pointed_stalk_hom.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem bound_monotone_in_divisibility_height_bound_valuation_framework {F : Type} [Field F] [NumberField F] (hl : norm_axioms) (w : surjective_valuation_structure F) {N N' : ℕ+}
    (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

theorem norm_bound_iterated_growth {G : ℕ → ℕ} (hl : norm_axioms) (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (hT : ghost_map_span_estimate G)
    {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {q s m : ℕ} {t : Fin q → Fin s → P.K} {a : Fin q → P.K}
    {σ : Fin (P.n + 1) → P.K} (hP : pair_good_condition g P T) (hs : s ≤ g) (hm : m ≤ g)
    (ht : ∀ i j, bounded_dependence_with_constant g (P.x ∘ T) (t i j)) (ha : ∀ i, bounded_dependence_with_constant g (P.x ∘ T) (a i))
    (hσ : ∀ l, bounded_dependence_with_constant g (P.x ∘ T) (σ l))
    (cone_witt_cond : ∀ i (O : ValuationSubring P.K), rationals_and_elements_in_valuation_subring O (t i) → ∀ l, σ l * a i ^ m ∈ O)
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (hz : exponent_bound_membership (G (G (g + 1))) (P.x ∘ T) z)
    (w : surjective_valuation_structure F) (i : Fin q) (hw : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory g)) (l : Fin (P.n + 1)) :
    w.norm (z.val (σ l * a i ^ m)) ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory (G (G (g + 1)))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  set e := G (g + 1) with he
  have independent_on_Z : g + 1 < e := hG.lower_tail_sup (g + 1)
  have heG : e < G e := hG.lower_tail_sup e
  by_cases hb : σ l * a i ^ m = 0
  · rw [hb, val_zero_valuation_derivation_defect, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hτ : Fintype.card E.τ ≤ e := by
    change Fintype.card (Fin P.n) ≤ e
    rw [Fintype.card_fin]
    have := pair_n_le_g hP
    omega
  let v : Fin 2 → P.K := ![σ l, a i]
  have fatou_component : ∀ k, bounded_dependence_with_constant (g + 1) E.y (v k) := by
    intro k
    fin_cases k
    · exact evaluation_divisibility_monotone (hσ l) (Nat.le_succ g)
    · exact evaluation_divisibility_monotone (ha i) (Nat.le_succ g)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) ≤ g + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have hden : aeval v (monomial d (1 : ℤ)) = σ l * a i ^ m := by
    simp [d, v, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have house_one_le_one_house_function_and_theta_polynomials : main_estimates_and_descent (g + 1) (1 : MvPolynomial (Fin 2) ℤ) := by
    rw [← C_1, C_apply]
    exact monomial_one_satisfies_predicate 0 (by simp)
  have log_height_rational_bound := (hS.2.1 E (g + 1) (Fin 2)).1 v
  have w_corollary_bound : bounded_dependence_with_constant e E.y (σ l * a i ^ m) :=
    log_height_rational_bound _ fatou_component ⟨monomial d 1, 1, monomial_one_satisfies_predicate d hd, house_one_le_one_house_function_and_theta_polynomials, by rw [map_one]; exact one_ne_zero,
      by rw [map_one, one_mul, hden]⟩
  have h_valuation_subring_4 : bounded_dependence_with_constant e E.y (σ l * a i ^ m)⁻¹ :=
    log_height_rational_bound _ fatou_component ⟨1, monomial d 1, house_one_le_one_house_function_and_theta_polynomials, monomial_one_satisfies_predicate d hd, by rw [hden]; exact hb,
      by rw [hden, mul_inv_cancel₀ hb, map_one]⟩
  have hFa : E.good_tuple_structure_truncated_gauge_approximation e (t i) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun j => evaluation_divisibility_monotone (ht i j) (by omega)⟩
  have h_norm_bound_4 : E.good_tuple_structure_truncated_gauge_approximation e (fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun _ => h_valuation_subring_4⟩
  have complex_sign_to_zmod2 : ∀ O : ValuationSubring E.K, rationals_and_elements_in_valuation_subring O (t i) →
      ∃ j : Fin 1, 1 ≤ O.valuation ((fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) j) := fun O hO =>
    ⟨0, valuation_ge_one_if_inverse_in_subring_valuation_approximation_bounds_3 O (inv_ne_zero hb) (by rw [inv_inv]; exact cone_witt_cond i O hO l)⟩
  have continuous_on_ball : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory e) := fun j =>
    (hw j).trans (bound_monotone_in_divisibility_height_bound_valuation_framework hl w (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (by omega))))
  obtain ⟨-, hT'⟩ := hT E e (Fin s) (Fin 1) (t i) _ hFa h_norm_bound_4 complex_sign_to_zmod2 F z w hz continuous_on_ball
  have hmem : σ l * a i ^ m ∈ z.A := valuation_domain_membership z hz heG.le w_corollary_bound
  have tau_maps_into_o : (σ l * a i ^ m)⁻¹ ∈ z.A := valuation_domain_membership z hz heG.le h_valuation_subring_4
  obtain ⟨hinv, kernel_nonzero⟩ := val_inv_of_unit z hmem tau_maps_into_o hb
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (z.val (σ l * a i ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => kernel_nonzero (((hN w _ 0).2.2.2.1).1 h.symm)
  rwa [← div_eq_mul_inv, one_le_div hpos] at hT'

end bounded_height_framework.distance_completeness.lift_preserves_property_5
