module
public import Proofs.structural_transfer
public import Proofs.fast_growing_iterate_bounds
public import Proofs.log_height_bound
public import Proofs.degree_bound_preservation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace coefficient_sum_bounds

section nonarchimedean_valuation_structures
variable {σ : Type}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_abs_coeffs_over_superset_bounded_complexity_framework {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [sum_abs_coeffs_over_superset_bounded_complexity_framework (support_add (p := P) (q := Q)),
    sum_abs_coeffs_over_superset_bounded_complexity_framework (Finset.subset_union_left (s₂ := Q.support)),
    sum_abs_coeffs_over_superset_bounded_complexity_framework (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem weight_of_monomial_bounded_complexity_framework (m : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem weight_sum_le_sum_weight_bounded_complexity_framework {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

end nonarchimedean_valuation_structures

variable {k : Type} [Field k] [NumberField k]

abbrev trivial_independence_data (k : Type) [Field k] [CharZero k] : alg_indep_data_algebraic_independence_bounding where
  K := k
  τ := Empty
  y := Empty.elim
  indep := algebraicIndependent_empty_type

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, h0⟩

theorem approx_bound_unit_implies {g : ℕ} {x : k} (hx : bounded_algebraic_dependence g fun _ : Unit => x) :
    bounded_dependence_with_constant g (trivial_independence_data k).y x :=
  eval_property_compose_injective (f := fun _ : Unit => (none : Option Empty)) (fun _ _ _ => rfl) hx

theorem degree_bound_from_growth {g : ℕ} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hex : bounded_algebraic_dependence g fun _ : Unit => θ) : finrank ℚ k ≤ g := by
  obtain ⟨H, hH, hb, hz⟩ := hex
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.aeval θ p = 0 := by
    rw [Polynomial.aeval_def, hp, MvPolynomial.eval₂_const_pUnitAlgEquiv, ← MvPolynomial.aeval_def, hz]
  have hp0 : p ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.pUnitAlgEquiv ℤ).injective).2 hH
  have total_coeff_degree : p.natDegree ≤ g := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [hp, MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h
    have h1 := le_totalDegree (mem_support_iff.2 h)
    rw [Finsupp.sum_single_index rfl] at h1
    exact absurd (h1.trans hb.1) (by exact_mod_cast not_le.2 hN)
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have zero_character_bounded_denominator : p.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 hp0
  have hdvd : minpoly ℚ θ ∣ p.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ θ (by rw [Polynomial.aeval_map_algebraMap, homogeneous_form_eval_diophantine_approximation_main_2])
  have h1 := IntermediateField.adjoin.finrank hint
  rw [hθ, IntermediateField.finrank_top'] at h1
  rw [h1]
  exact (Polynomial.natDegree_le_of_dvd hdvd zero_character_bounded_denominator).trans (Polynomial.natDegree_map_le.trans total_coeff_degree)

theorem iterate_height_bound_coefficient_sum_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hA : size_bound_class.inverse_and_integer_relation_preservation G) {g : ℕ} {θ : k}
    (hex : bounded_algebraic_dependence g fun _ : Unit => θ) : ∀ i, bounded_dependence_with_constant (G^[i + 1] g) (trivial_independence_data k).y (θ ^ i) := by
  have hθ : bounded_dependence_with_constant g (trivial_independence_data k).y θ := approx_bound_unit_implies hex
  intro i
  induction i with
  | zero =>
    have h := (hA (trivial_independence_data k) g θ θ hθ hθ).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at h
    rw [pow_zero, zero_add, Function.iterate_one]
    exact h
  | succ i ih =>
    have h := (hA (trivial_independence_data k) (G^[i + 1] g) (θ ^ i) θ ih (evaluation_divisibility_monotone (hG.le_iterate_self _ _) hθ)).2.1
    rw [pow_succ, Function.iterate_succ_apply' G (i + 1) g]
    exact h

theorem primitive_element_polynomial_expansion {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (x : k) :
    ∃ a : Fin (finrank ℚ k) → ℚ, x = ∑ j, (a j : k) * θ ^ (j : ℕ) := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  have hn : (minpoly ℚ θ).natDegree = finrank ℚ k := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [hθ, IntermediateField.finrank_top'] at h1
    exact h1.symm
  have hx : x ∈ Algebra.adjoin ℚ {θ} := by
    have h : x ∈ (IntermediateField.adjoin ℚ {θ}).toSubalgebra := hθ ▸ IntermediateField.mem_top
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at h
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, rfl⟩ := hx
  have hf : Polynomial.aeval θ (f %ₘ minpoly ℚ θ) = Polynomial.aeval θ f :=
    Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℚ θ)
  have total_coeff_degree : (f %ₘ minpoly ℚ θ).natDegree < finrank ℚ k :=
    hn ▸ Polynomial.natDegree_modByMonic_lt f (minpoly.monic hint) (minpoly.ne_one ℚ θ)
  refine ⟨fun j => (f %ₘ minpoly ℚ θ).coeff j, ?_⟩
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hf, Polynomial.aeval_eq_sum_range' total_coeff_degree, Finset.sum_range]
  simp [Rat.smul_def]

def iterated_g_offset (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[g + 6] g

theorem integral_coefficient_bound_coefficient_sum_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) {g : ℕ} {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : bounded_algebraic_dependence g fun _ : Unit => θ) {x : k}
    (hx : logHeight₁ x ≤ g) : ∃ m : Fin (finrank ℚ k) → ℤ,
      ((2 ^ iterated_g_offset G g).factorial : k) * x = ∑ j, (m j : k) * θ ^ (j : ℕ) ∧
      ∀ j, (m j).natAbs ≤ (2 ^ iterated_g_offset G g).factorial * 2 ^ (iterated_g_offset G g + 1) := by
  classical
  set E := trivial_independence_data k
  set n := finrank ℚ k
  have hn : n ≤ g := degree_bound_from_growth hθ hex
  set g₂ := G^[g + 5] g
  have hS : iterated_g_offset G g = G g₂ := Function.iterate_succ_apply' G (g + 5) g
  rw [hS]
  have house_pow_le_pow_house : ∀ j : Fin n, bounded_dependence_with_constant g₂ E.y (θ ^ (j : ℕ)) := fun j =>
    evaluation_divisibility_monotone (hG.lift_iterate_monotone (by have := j.isLt; omega) le_rfl) (iterate_height_bound_coefficient_sum_bounds hG hT.1.1 hex j)
  have h7 : 7 * (g + 1) * (n + 1) ≤ g₂ := by
    have h2 : g + 1 ≤ G^[2] g := by have := hG.iterate_growth_bound_growing_function_iteration_bounds 2 g; omega
    have h3 : 7 * (g + 1) ≤ G^[2 + 1] g := hG.entropy_subadditive (by have := hG.thousand_le_double_iterate g; omega) h2
    have h4 : 7 * (g + 1) * (n + 1) ≤ G^[2 + 1 + 1] g := hG.entropy_subadditive h3 (hG.up (i := 2) (by omega) (by omega))
    exact hG.up h4 (by omega)
  have hxs : bounded_dependence_with_constant g₂ E.y x :=
    evaluation_divisibility_monotone h7 (approx_bound_unit_implies (bounded_height_implies_membership hx))
  have h_gauge_approx : E.good_tuple_structure_truncated_gauge_approximation g₂ (Empty.elim : Empty → k) :=
    ⟨by simp [E, trivial_independence_data], by simp, fun l => l.elim⟩
  have h_good_tuple_truncated : E.good_tuple_structure_truncated_gauge_approximation g₂ (fun j : Fin n => θ ^ (j : ℕ)) :=
    ⟨by simp [E, trivial_independence_data], by simpa using hn.trans (hG.le_iterate_self _ _), house_pow_le_pow_house⟩
  obtain ⟨a, ha⟩ := primitive_element_polynomial_expansion hθ x
  have h_deformation : x ∈ Submodule.span (gen (Empty.elim : Empty → k)) (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
    rw [ha]
    refine Submodule.sum_mem _ fun j _ => ?_
    have h : (a j : k) * θ ^ (j : ℕ) =
        (⟨(a j : k), SubfieldClass.ratCast_mem _ _⟩ : gen (Empty.elim : Empty → k)) • θ ^ (j : ℕ) := rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, hc, hsum⟩ := hT.1.2.2.2.2.2.1 E g₂ Empty (Fin n) Empty.elim (fun j => θ ^ (j : ℕ)) x h_gauge_approx h_good_tuple_truncated
    hxs h_deformation
  have hq : ∀ j, ∃ q : ℚ, c j = (q : k) := fun j => by
    have h := (hc j).1
    simp only [gen, Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot,
      Set.mem_range] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, by rw [← hq, eq_ratCast]⟩
  choose q hq using hq
  haveI : Unique (Option Empty) := ⟨⟨none⟩, fun o => by cases o with | none => rfl | some e => exact e.elim⟩
  have hm : ∀ j, ∃ m : ℤ, ((2 ^ G g₂).factorial : ℚ) * q j = m ∧
      m.natAbs ≤ (2 ^ G g₂).factorial * 2 ^ (G g₂ + 1) := fun j => by
    refine rational_denominator_bound_coefficient_sum_bounds (σ := Option Empty) (K := k) ?_
    have h : (fun o : Option Empty => o.elim (c j) E.y) = fun _ => ((q j : ℚ) : k) := by
      funext o
      cases o with
      | none => exact hq j
      | some e => exact e.elim
    rw [← h]
    exact (hc j).2
  choose m hm1 exponential_inverse_for_level_two using hm
  refine ⟨m, ?_, exponential_inverse_for_level_two⟩
  have hsum' : x = ∑ j : Fin n, (c j : k) * θ ^ (j : ℕ) := hsum
  rw [hsum', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hq j, ← mul_assoc]
  congr 1
  have h := congrArg (fun t : ℚ => (t : k)) (hm1 j)
  push_cast at h
  exact h

theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {r g : ℕ} (p : MvPolynomial (Fin (r + 1)) k) (hp : p.totalDegree ≤ g) :
    p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ i, α i ≤ g := fun α hα i => by
    refine le_trans ?_ ((le_totalDegree hα).trans hp)
    by_cases hi : α i = 0
    · omega
    · exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
  let f : (Fin (r + 1) →₀ ℕ) → (Fin (r + 1) → Fin (g + 1)) := fun α i => ⟨min (α i) g, by omega⟩
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun α hα β hβ h => by
          ext i
          have h1 := congrArg (fun t => (t i : ℕ)) h
          simp only [f] at h1
          have := hle α hα i
          have := hle β hβ i
          omega
    _ = (g + 1) ^ (r + 1) := by simp

theorem aeval_monomial_option_elim {r : ℕ} (θ : k) (j : ℕ) (α : Fin (r + 1) →₀ ℕ) (c : ℤ) :
    aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X)
        (monomial (Finsupp.single none j + α.mapDomain some) c : MvPolynomial (Option (Fin (r + 1))) ℤ) =
      monomial α ((c : k) * θ ^ j) := by
  have h : (monomial (Finsupp.single none j + α.mapDomain some) c : MvPolynomial (Option (Fin (r + 1))) ℤ) =
      C c * X none ^ j * rename some (monomial α 1) := by
    rw [rename_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  rw [h, map_mul, map_mul, aeval_rename, map_pow, aeval_C, aeval_X]
  have h2 : ((fun o : Option (Fin (r + 1)) => o.elim (C θ) X) ∘ some) = (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) := rfl
  rw [h2, aeval_monomial, map_one, one_mul, Option.elim, eq_intCast,
    ← map_intCast (C : k →+* MvPolynomial (Fin (r + 1)) k), ← C_pow, monomial_eq, C_mul]

end coefficient_sum_bounds

open coefficient_sum_bounds in
theorem main_result_68 : coefficient_sum_bounds := by
  intro G G' left_kernel_of_one_minus_eps hT g k _ _ θ r hθ hex hr
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  set s := iterated_g_offset G g
  set N := (2 ^ s).factorial
  set M := N * 2 ^ (s + 1)
  set n := finrank ℚ k
  have hn : n ≤ g := degree_bound_from_growth hθ hex
  have h1 : 2 ^ s ≤ G^[g + 7] g := hG.two_pow_leq_growth (i := g + 6) le_rfl
  have h_factorial_bound_2 : N ≤ G^[g + 8] g := hG.factorial_leq_growth h1
  have hlt : s < G^[g + 7] g := by
    rw [show g + 7 = (g + 6) + 1 from rfl, Function.iterate_succ_apply']
    exact hG.lower_tail_sup _
  have h2 : 2 ^ (s + 1) ≤ G^[g + 8] g := hG.two_pow_leq_growth (i := g + 7) (by omega)
  have place_log_norm_bound : M ≤ G^[g + 9] g := hG.entropy_subadditive h_factorial_bound_2 h2
  have h_g1_le_iterate : g + (g + 9) ≤ G^[g + 9] g := hG.iterate_growth_bound_growing_function_iteration_bounds (g + 9) g
  have h_vec_mul_zero_2 : g * M ≤ G^[g + 10] g := hG.entropy_subadditive (i := g + 9) (by omega) place_log_norm_bound
  have h_submodule_pow_le : (g + 1) ^ (r + 1) ≤ G^[g + 10] g := hG.two_pow_q_le_C (i := g + 9) (by omega) (by omega)
  have sigma_ne_zero : (g + 1) ^ (r + 1) * (g * M) ≤ G^[g + 11] g := hG.entropy_subadditive h_submodule_pow_le h_vec_mul_zero_2
  have h_iterate_bound_33 : g + 99 ≤ G^[99] g := hG.iterate_growth_bound_growing_function_iteration_bounds 99 g
  have h_level_relation : G^[g + 11] g ≤ G' g := by
    refine (hG.iterate_le_bounded_iterate (n := g + 11) (by omega)).trans ?_
    simpa using left_kernel_of_one_minus_eps.2 g
  have iterate_grow_bound_4 : g + (g + 11) ≤ G^[g + 11] g := hG.iterate_growth_bound_growing_function_iteration_bounds (g + 11) g
  have group_prop_last : g + g ≤ G' g := by omega
  refine ⟨N, Nat.factorial_ne_zero _, fun p hpd hph => ?_⟩
  have h_deg : ∀ α, logHeight₁ (p.coeff α) ≤ g := by
    intro α
    by_cases hα : α ∈ p.support
    · refine le_trans ?_ hph
      exact Finset.single_le_sum (f := fun β => logHeight₁ (p.coeff β)) (fun β _ => zero_le_logHeight₁ _) hα
    · rw [notMem_support_iff.1 hα, logHeight₁_zero]
      positivity
  choose m hm hmb using fun α => integral_coefficient_bound_coefficient_sum_bounds hG hT hθ hex (h_deg α)
  let q : MvPolynomial (Option (Fin (r + 1))) ℤ :=
    ∑ α ∈ p.support, ∑ j : Fin n, monomial (Finsupp.single none (j : ℕ) + α.mapDomain some) (m α j)
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun α hα => ?_)
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have h1 := le_totalDegree hα
    have h2 := j.isLt
    simp only [id] at h1 ⊢
    omega
  · show sum_abs_coeffs_bounded_complexity_framework q ≤ 2 ^ G' g
    calc sum_abs_coeffs_bounded_complexity_framework q ≤ ∑ α ∈ p.support, ∑ j : Fin n, (m α j).natAbs :=
          (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans (Finset.sum_le_sum fun α _ => (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans
            (Finset.sum_le_sum fun j _ => (weight_of_monomial_bounded_complexity_framework _ _).le))
      _ ≤ ∑ _α ∈ p.support, ∑ _j : Fin n, M := Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => hmb α j
      _ = p.support.card * (n * M) := by simp
      _ ≤ (g + 1) ^ (r + 1) * (g * M) := Nat.mul_le_mul (mv_poly_support_card_bound_height_and_support_cardinality_bounds p hpd) (Nat.mul_le_mul_right _ hn)
      _ ≤ G' g := sigma_ne_zero.trans h_level_relation
      _ ≤ 2 ^ G' g := Nat.lt_two_pow_self.le
  · show aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q = C (N : k) * p
    have hα : ∀ α, ∑ j : Fin n, monomial α ((m α j : k) * θ ^ (j : ℕ)) = monomial α ((N : k) * p.coeff α) :=
      fun α => by rw [hm α, map_sum]
    simp only [q, map_sum, aeval_monomial_option_elim, hα]
    conv_rhs => rw [p.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [C_mul_monomial]

end valuation_height_bounds_4.derivation_height_main
