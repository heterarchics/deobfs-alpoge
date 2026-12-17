module

public import Proofs.orbit_prime_divisors

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open MvPolynomial height_bound_framework

namespace rigid_pair

variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d) (β : F)

private def resultant_wronskian_form : MvPolynomial (Fin 2) F :=
  f.form 1 * pderiv 0 (f.form 0) - f.form 0 * pderiv 0 (f.form 1)

private theorem resultant_homogeneous_degree_resultant_iteration : f.resultant_wronskian_form.IsHomogeneous (d + (d - 1)) :=
  ((f.homogeneous 1).mul (f.homogeneous 0).pderiv).sub
    ((f.homogeneous 0).mul (f.homogeneous 1).pderiv)

private theorem aeval_shift_recurrence (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval x (f.difference_polynomial_resultant_iteration β (i + 1)) = aeval (f.aeval_at_point x) (f.difference_polynomial_resultant_iteration β i) := by
  rw [iterate_scaled_add_decomposition, iterate_one_eq_form, aeval_bind₁]
  rfl

private theorem derivative_shift_relation (i : ℕ) (x : Fin 2 → AlgebraicClosure F)
    (hT : aeval (f.aeval_at_point x) (f.difference_polynomial_resultant_iteration β i) = 0) :
    f.aeval_at_point x 1 * aeval x (pderiv 0 (f.difference_polynomial_resultant_iteration β (i + 1))) =
        aeval (f.aeval_at_point x) (pderiv 0 (f.difference_polynomial_resultant_iteration β i)) * aeval x f.resultant_wronskian_form ∧
      f.aeval_at_point x 0 * aeval x (pderiv 0 (f.difference_polynomial_resultant_iteration β (i + 1))) =
        -(aeval (f.aeval_at_point x) (pderiv 1 (f.difference_polynomial_resultant_iteration β i)) * aeval x f.resultant_wronskian_form) := by
  have h := jacobian_relation_composed_homogeneous (Ψ := f.form) (f.iterate_scaled_is_homogeneous β i)
    (x := x) (y := f.aeval_at_point x) (fun j => rfl) hT
  have hW : f.aeval_at_point x 1 * aeval x (pderiv 0 (f.form 0)) -
      f.aeval_at_point x 0 * aeval x (pderiv 0 (f.form 1)) = aeval x f.resultant_wronskian_form := by
    simp [resultant_wronskian_form, aeval_at_point]
  rw [iterate_scaled_add_decomposition, iterate_one_eq_form]
  rwa [hW] at h

private theorem nonvanishing_jacobian_at_root {i : ℕ} {a : AlgebraicClosure F}
    (h : f.simple_root_at_index β (i + 1) a) : aeval ![a, 1] f.resultant_wronskian_form ≠ 0 := by
  intro hV
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  have hy : f.aeval_at_point ![a, 1] ≠ 0 := by simpa using iterate_nonzero_valuation_height_bounds_5 f 1 hx
  have hT : aeval (f.aeval_at_point ![a, 1]) (f.difference_polynomial_resultant_iteration β i) = 0 := by
    rw [← aeval_shift_recurrence]; exact h.1.1
  obtain ⟨h1, h0⟩ := f.derivative_shift_relation β i _ hT
  rw [hV, mul_zero] at h1
  rw [hV, mul_zero, neg_zero] at h0
  apply hy
  funext e
  fin_cases e
  · exact (mul_eq_zero.mp h0).resolve_right h.2
  · exact (mul_eq_zero.mp h1).resolve_right h.2

private def resultant_linear_poly (a : AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  (specialized_aeval (f.form 0)).map (algebraMap F _) -
    Polynomial.C a * (specialized_aeval (f.form 1)).map (algebraMap F _)

private theorem aux_poly_eval_eq_bilinear (a δ : AlgebraicClosure F) :
    (f.resultant_linear_poly a).eval δ = aeval ![δ, 1] (f.form 0) - a * aeval ![δ, 1] (f.form 1) := by
  simp [resultant_linear_poly, Polynomial.eval_map_algebraMap, aeval_dehomogenize]

private theorem resultant_linear_poly_derivative_eval (a δ : AlgebraicClosure F) :
    (Polynomial.derivative (f.resultant_linear_poly a)).eval δ =
      aeval ![δ, 1] (pderiv 0 (f.form 0)) - a * aeval ![δ, 1] (pderiv 0 (f.form 1)) := by
  simp [resultant_linear_poly, Polynomial.derivative_map, dehomogenize_derivative, Polynomial.eval_map_algebraMap,
    aeval_dehomogenize]

private theorem root_implies_nonvanishing_and_scaling {a δ : AlgebraicClosure F}
    (hδ : (f.resultant_linear_poly a).IsRoot δ) :
    aeval ![δ, 1] (f.form 1) ≠ 0 ∧
      f.aeval_at_point ![δ, 1] = aeval ![δ, 1] (f.form 1) • ![a, 1] := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rw [aux_poly_eval_eq_bilinear, sub_eq_zero] at this
    exact this
  refine ⟨fun hc => ?_, ?_⟩
  · have := f.coeff_norm_nullstellensatz ![δ, 1] fun e => by fin_cases e <;> simp_all
    simpa using congrFun this 1
  · funext e
    fin_cases e <;> simp [aeval_at_point, h0, mul_comm]

private theorem root_determines_parameter {a a' δ : AlgebraicClosure F}
    (h : (f.resultant_linear_poly a).IsRoot δ) (h' : (f.resultant_linear_poly a').IsRoot δ) : a = a' := by
  obtain ⟨hc, hy⟩ := f.root_implies_nonvanishing_and_scaling h
  obtain ⟨-, hy'⟩ := f.root_implies_nonvanishing_and_scaling h'
  have := congrFun (hy.symm.trans hy') 0
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simpa [hc] using this

private theorem root_lift_step {i : ℕ} {a δ : AlgebraicClosure F}
    (ha : f.simple_root_at_index β i a)
    (hβ : (f.resultant_linear_poly a).eval (algebraMap F _ β) ≠ 0)
    (asymptotic_coefficient_limit : ∀ δ, f.first_nonvanishing_index β (i + 1) δ → aeval ![δ, 1] f.resultant_wronskian_form ≠ 0)
    (hδ : (f.resultant_linear_poly a).IsRoot δ) : f.simple_root_at_index β (i + 1) δ := by
  obtain ⟨hc, hy⟩ := f.root_implies_nonvanishing_and_scaling hδ
  have homogeneous_scaling_identity : ∀ s, aeval ![δ, 1] (f.difference_polynomial_resultant_iteration β (s + 1)) =
      aeval ![δ, 1] (f.form 1) ^ d ^ s * aeval ![a, 1] (f.difference_polynomial_resultant_iteration β s) := fun s => by
    rw [aeval_shift_recurrence, hy, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (f.iterate_scaled_is_homogeneous β s)]
  have first_map_eq : f.first_nonvanishing_index β (i + 1) δ := by
    refine ⟨by rw [homogeneous_scaling_identity, ha.1.1, mul_zero], fun s hs => ?_⟩
    rcases s with _ | s
    · intro h0
      apply hβ
      have : δ = algebraMap F _ β := by simpa [difference_polynomial_resultant_iteration, iterated_polynomial_substitution_resultant_iteration, sub_eq_zero] using h0
      rw [← this]
      exact hδ
    · rw [homogeneous_scaling_identity]
      exact mul_ne_zero (pow_ne_zero _ hc) (ha.1.2 s (by omega))
  refine ⟨first_map_eq, fun h0 => ?_⟩
  have hT : aeval (f.aeval_at_point ![δ, 1]) (f.difference_polynomial_resultant_iteration β i) = 0 := by
    rw [← aeval_shift_recurrence]
    exact first_map_eq.1
  have h1 := (f.derivative_shift_relation β i _ hT).1
  rw [h0, mul_zero, hy,
    aeval_homogeneous_scaling_valuation_subring_evaluation_bounds ((f.iterate_scaled_is_homogeneous β i).pderiv)] at h1
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) ha.2) (asymptotic_coefficient_limit δ first_map_eq) h1.symm

private theorem leading_coeff_formula (a : AlgebraicClosure F) :
    (f.resultant_linear_poly a).coeff d = aeval ![1, 0] (f.form 0) - a * aeval ![1, 0] (f.form 1) := by
  have h : ∀ G : MvPolynomial (Fin 2) F,
      aeval ![1, 0] G = algebraMap F (AlgebraicClosure F) (eval ![1, 0] G) := fun G => by
    rw [show (![1, 0] : Fin 2 → AlgebraicClosure F) = algebraMap F _ ∘ ![1, 0] by
      funext e; fin_cases e <;> simp, MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp [resultant_linear_poly, coeff_n_eq_eval_homogeneous (f.homogeneous _), h]

private theorem roots_nodup_and_count {a : AlgebraicClosure F}
    (htop : (f.resultant_linear_poly a).coeff d ≠ 0)
    (h_valuation_prop : ∀ δ, (f.resultant_linear_poly a).IsRoot δ →
      (Polynomial.derivative (f.resultant_linear_poly a)).eval δ ≠ 0) :
    (f.resultant_linear_poly a).roots.Nodup ∧ (f.resultant_linear_poly a).roots.card = d := by
  classical
  have hle : (f.resultant_linear_poly a).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map]
      exact natDegree_le_degree_of_homogeneous_homogeneous_polynomial_identities (f.homogeneous 0)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_map]
      exact natDegree_le_degree_of_homogeneous_homogeneous_polynomial_identities (f.homogeneous 1)
  have kernel_nonzero : f.resultant_linear_poly a ≠ 0 := fun h => htop (by simp [h])
  have hnd : (f.resultant_linear_poly a).roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun δ => ?_
    rw [Polynomial.count_roots]
    by_contra h
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (t := δ) kernel_nonzero).1 (by omega)
    exact h_valuation_prop δ this.1 this.2
  rw [IsAlgClosed.card_roots_eq_natDegree]
  exact ⟨hnd, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle htop⟩

private theorem jacobian_factorization_resultant_iteration {a δ : AlgebraicClosure F}
    (hδ : (f.resultant_linear_poly a).IsRoot δ) :
    aeval ![δ, 1] f.resultant_wronskian_form =
      aeval ![δ, 1] (f.form 1) * (Polynomial.derivative (f.resultant_linear_poly a)).eval δ := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rwa [aux_poly_eval_eq_bilinear, sub_eq_zero] at this
  rw [resultant_linear_poly_derivative_eval]
  simp only [resultant_wronskian_form, map_sub, map_mul, h0]
  ring

private theorem root_set_growth (hd : 2 ≤ d) {i : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.simple_root_at_index β i a)
    (hβ : ∀ a ∈ s, (f.resultant_linear_poly a).eval (algebraMap F _ β) ≠ 0)
    (htop : ∀ a ∈ s, (f.resultant_linear_poly a).coeff d ≠ 0)
    (asymptotic_coefficient_limit : ∀ δ, f.first_nonvanishing_index β (i + 1) δ → aeval ![δ, 1] f.resultant_wronskian_form ≠ 0) :
    ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
      ∀ δ ∈ s', f.simple_root_at_index β (i + 1) δ := by
  classical
  have bounded_integral_power_and_root : ∀ a ∈ s, ∀ δ, (f.resultant_linear_poly a).IsRoot δ → f.simple_root_at_index β (i + 1) δ :=
    fun a ha δ hδ => f.root_lift_step β (hs a ha) (hβ a ha) asymptotic_coefficient_limit hδ
  have hcard : ∀ a ∈ s, (f.resultant_linear_poly a).roots.toFinset.card = d := fun a ha => by
    obtain ⟨hnd, hc⟩ := f.roots_nodup_and_count (htop a ha) fun δ hδ h0 =>
      asymptotic_coefficient_limit δ (bounded_integral_power_and_root a ha δ hδ).1 (by rw [f.jacobian_factorization_resultant_iteration hδ, h0, mul_zero])
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  refine ⟨s.biUnion fun a => (f.resultant_linear_poly a).roots.toFinset, ?_, ?_⟩
  · rw [Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    · exact Nat.mul_le_mul_left _ hd
    · intro a _ a' _ kernel_nonzero
      refine Finset.disjoint_left.2 fun δ h h' => kernel_nonzero ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h h'
      exact f.root_determines_parameter h.2 h'.2
  · intro δ hδ
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hδ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h
    exact bounded_integral_power_and_root a ha δ h.2

private theorem ratio_is_root {i : ℕ} {x : Fin 2 → AlgebraicClosure F} (hx1 : x 1 ≠ 0)
    (h : f.simple_root_condition_resultant_iteration β i x) (first_map_eq : ∀ s < i, aeval x (f.difference_polynomial_resultant_iteration β s) ≠ 0) :
    f.simple_root_at_index β i (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.iterate_scaled_is_homogeneous β i
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG] at h0
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG.pderiv] at hk
  have k_nonneg := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine ⟨⟨k_nonneg, fun s hs hz => first_map_eq s hs ?_⟩, fun moller_character_formula => ?_⟩
  · rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (f.iterate_scaled_is_homogeneous β s), hz, mul_zero]
  · have he := euler_homogeneous_identity_homogeneous_polynomial_identities hG ![x 0 / x 1, 1]
    rw [k_nonneg, mul_zero, moller_character_formula, mul_zero, zero_add] at he
    have coroot_commutes_with_other_e : aeval ![x 0 / x 1, 1] (pderiv 1 (f.difference_polynomial_resultant_iteration β i)) = 0 := by simpa using he
    fin_cases k
    · exact hk (by simp [moller_character_formula])
    · exact hk (by simp [coroot_commutes_with_other_e])

private theorem minimal_index_unique {i j : ℕ} {x y : Fin 2 → AlgebraicClosure F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (hxi : aeval x (f.difference_polynomial_resultant_iteration β i) = 0) (hxs : ∀ s < i, aeval x (f.difference_polynomial_resultant_iteration β s) ≠ 0)
    (h_rxj_in_o : aeval y (f.difference_polynomial_resultant_iteration β j) = 0) (unique_derivation_implies_homogeneous_irreducibility : ∀ s < j, aeval y (f.difference_polynomial_resultant_iteration β s) ≠ 0) :
    i = j := by
  have hx0 : x 0 ≠ 0 := fun h0 => hx (by funext e; fin_cases e <;> simp [h0, hx1])
  have hy0 : y 0 ≠ 0 := fun h0 => hy (by funext e; fin_cases e <;> simp [h0, hy1])
  have hyx : y = (y 0 / x 0) • x := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp [hx1, hy1]
  have key : ∀ s, aeval y (f.difference_polynomial_resultant_iteration β s) = 0 ↔ aeval x (f.difference_polynomial_resultant_iteration β s) = 0 := fun s => by
    rw [hyx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (f.iterate_scaled_is_homogeneous β s), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (div_ne_zero hy0 hx0))]
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact unique_derivation_implies_homogeneous_irreducibility i h ((key i).2 hxi)
  · exact hxs j h ((key j).1 h_rxj_in_o)

private theorem solve_linear_eq {v : Fin 2 → AlgebraicClosure F} (boolean_component_weight : v ≠ 0)
    {a : AlgebraicClosure F} (h : v 0 - a * v 1 = 0) : a = v 0 / v 1 := by
  have hv1 : v 1 ≠ 0 := fun h1 => boolean_component_weight (by
    funext e
    fin_cases e
    · simpa [h1] using h
    · simpa using h1)
  field_simp
  linear_combination -h

end rigid_pair

namespace algebraic_height_bounds

open rigid_pair

theorem closure_nonvanishing_implies_large_fiber : closure_to_large_fiber_implication := by
  classical
  intro h_extra_6 F _ _ d f β hd g_lt_encard
  choose x hx0 hxs hxf using h_extra_6 F d f β hd g_lt_encard
  have hinf : ∀ i j, x i 1 = 0 → x j 1 = 0 → i = j := fun i j hi hj =>
    f.minimal_index_unique β (hx0 i) (hx0 j) hi hj (hxs i).1 (hxf i) (hxs j).1 (hxf j)
  have h_theta_surj_bounded : ∀ i, x i 1 ≠ 0 → f.simple_root_at_index β i (x i 0 / x i 1) := fun i hi =>
    f.ratio_is_root β hi (hxs i) (hxf i)
  have hV : specialized_aeval f.resultant_wronskian_form ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x (j + 1) 1 ≠ 0 := by
      by_contra! h
      exact absurd (hinf 1 2 (h 0) (h 1)) (by norm_num)
    intro h
    exact f.nonvanishing_jacobian_at_root β (h_theta_surj_bounded _ hj) (by rw [← aeval_dehomogenize, h, map_zero])
  have kernel_nonzero : ∀ v : Fin 2 → AlgebraicClosure F, v ≠ 0 → f.aeval_at_point v ≠ 0 := fun v boolean_component_weight => by
    simpa using iterate_nonzero_valuation_height_bounds_5 f 1 boolean_component_weight
  set E : Finset (AlgebraicClosure F) :=
    {f.aeval_at_point ![algebraMap F _ β, 1] 0 / f.aeval_at_point ![algebraMap F _ β, 1] 1,
      f.aeval_at_point ![1, 0] 0 / f.aeval_at_point ![1, 0] 1} ∪
      ((specialized_aeval f.resultant_wronskian_form).map (algebraMap F (AlgebraicClosure F))).roots.toFinset with h_e_def_2
  clear_value E
  have term_njraxz : E.card ≤ 2 * d + 1 := by
    rw [h_e_def_2]
    have total_coeff_degree := natDegree_le_degree_of_homogeneous_homogeneous_polynomial_identities f.resultant_homogeneous_degree_resultant_iteration
    refine (Finset.card_union_le _ _).trans ?_
    have := (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le (f := algebraMap F
        (AlgebraicClosure F)) (p := specialized_aeval f.resultant_wronskian_form)))
    have := Finset.card_le_two (a := f.aeval_at_point ![algebraMap F _ β, 1] 0 /
      f.aeval_at_point ![algebraMap F _ β, 1] 1) (b := f.aeval_at_point ![1, 0] 0 / f.aeval_at_point ![1, 0] 1)
    omega
  have cone_satisfaction : ∀ a, a ∉ E →
      (f.resultant_linear_poly a).eval (algebraMap F _ β) ≠ 0 ∧ (f.resultant_linear_poly a).coeff d ≠ 0 := by
    intro a h_root_set
    constructor
    · intro h0
      rw [aux_poly_eval_eq_bilinear] at h0
      have := solve_linear_eq (kernel_nonzero _ fun h => by simpa using congrFun h 1) h0
      exact h_root_set (h_e_def_2 ▸ Finset.mem_union_left _ (Finset.mem_insert.2 (Or.inl this)))
    · intro h0
      rw [leading_coeff_formula] at h0
      have := solve_linear_eq (kernel_nonzero _ fun h => by simpa using congrFun h 0) h0
      exact h_root_set (h_e_def_2 ▸ Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton.2 this)))
  have resultant_root_in_e : ∀ δ, aeval ![δ, 1] f.resultant_wronskian_form = 0 → δ ∈ E := fun δ h0 =>
    h_e_def_2 ▸ Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2
      ⟨Polynomial.map_ne_zero hV, by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, aeval_dehomogenize]; exact h0⟩))
  have reduce_polynomial_identity_to_S : ∀ j, (∀ e ∈ E, ¬ f.first_nonvanishing_index β j e) → (∀ e ∈ E, ¬ f.first_nonvanishing_index β (j + 1) e) →
      ∀ s : Finset (AlgebraicClosure F), (∀ a ∈ s, f.simple_root_at_index β j a) →
        ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
          ∀ δ ∈ s', f.simple_root_at_index β (j + 1) δ := fun j hj hj1 s hs =>
    f.root_set_growth β hd hs
      (fun a ha => (cone_satisfaction a fun h => hj a h (hs a ha).1).1)
      (fun a ha => (cone_satisfaction a fun h => hj a h (hs a ha).1).2)
      (fun δ hδ h0 => hj1 δ (resultant_root_in_e δ h0) hδ)
  set option_condition := (Finset.range (8 * d + 12)).filter
    fun j => x j 1 = 0 ∨ ∃ e ∈ E, f.first_nonvanishing_index β j e with ht_result
  clear_value option_condition
  have h_card_bound_25 : option_condition.card ≤ 2 * d + 2 := by
    have hsub : option_condition ⊆ (Finset.range (8 * d + 12)).filter (fun j => x j 1 = 0) ∪
        E.biUnion fun e => (Finset.range (8 * d + 12)).filter fun j => f.first_nonvanishing_index β j e := by
      intro j hj
      obtain ⟨iterated_ratio_eq_g, h | ⟨e, he, h⟩⟩ := Finset.mem_filter.1 (ht_result ▸ hj)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨iterated_ratio_eq_g, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨iterated_ratio_eq_g, h⟩⟩)
    have h1 : ((Finset.range (8 * d + 12)).filter fun j => x j 1 = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi j hj =>
        hinf i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have h2 : (E.biUnion fun e =>
        (Finset.range (8 * d + 12)).filter fun j => f.first_nonvanishing_index β j e).card ≤ E.card :=
      by
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ e ∈ E,
          ((Finset.range (8 * d + 12)).filter fun j => f.first_nonvanishing_index β j e).card ≤ 1 := by
        intro e _
        rw [Finset.card_le_one]
        intro i hi j hj
        exact f.first_vanishing_index_unique β (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      calc _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum hle
        _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨m, hm, h_claim⟩ : ∃ m < 2 * d + 3, ∀ j, 4 * m ≤ j → j < 4 * m + 4 → j ∉ option_condition := by
    by_contra! h
    choose j hj1 hj2 h_j_eq_comp using h
    have hsub : Finset.range (2 * d + 3) ⊆ option_condition.image (· / 4) := fun m hm' => by
      rw [Finset.mem_range] at hm'
      exact Finset.mem_image.2 ⟨j m hm', h_j_eq_comp m hm', by have := hj1 m hm'; have := hj2 m hm'; omega⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have h_theta_param : ∀ j, 4 * m ≤ j → j < 4 * m + 4 →
      x j 1 ≠ 0 ∧ ∀ e ∈ E, ¬ f.first_nonvanishing_index β j e := fun j hj1 hj2 => by
    have iterated_ratio_eq_g : j ∈ Finset.range (8 * d + 12) := Finset.mem_range.2 (by omega)
    exact ⟨fun h => h_claim j hj1 hj2 (ht_result ▸ Finset.mem_filter.2 ⟨iterated_ratio_eq_g, Or.inl h⟩),
      fun e he h => h_claim j hj1 hj2 (ht_result ▸ Finset.mem_filter.2 ⟨iterated_ratio_eq_g, Or.inr ⟨e, he, h⟩⟩)⟩
  set i := 4 * m with hi
  obtain ⟨hx1, g_at_base⟩ := h_theta_param i le_rfl (by omega)
  have g1 := (h_theta_param (i + 1) (by omega) (by omega)).2
  have g2 := (h_theta_param (i + 1 + 1) (by omega) (by omega)).2
  have eta2_over_eta3_cubed := (h_theta_param (i + 1 + 1 + 1) (by omega) (by omega)).2
  obtain ⟨s₁, c₁, h₁⟩ := reduce_polynomial_identity_to_S i g_at_base g1 {x i 0 / x i 1} (by simpa using h_theta_surj_bounded i hx1)
  obtain ⟨s₂, c₂, h₂⟩ := reduce_polynomial_identity_to_S (i + 1) g1 g2 s₁ h₁
  obtain ⟨s₃, c₃, h₃⟩ := reduce_polynomial_identity_to_S (i + 1 + 1) g2 eta2_over_eta3_cubed s₂ h₂
  rw [Finset.card_singleton] at c₁
  exact ⟨i + 1 + 1 + 1, by omega, s₃, by omega, h₃⟩

end algebraic_height_bounds

end valuation_height_bounds_4
