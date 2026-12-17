import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace discriminant_independence

theorem evaluation_divisibility_monotone {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds (Option ι) PUnit g g' H H).1 h hB, hz⟩

abbrev cone_mk {d : ℕ} (X : transcendence_basis_structure d) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem n_le_g {d s : ℕ} (X : transcendence_basis_structure d) (hy : X.good_tuple_structure_truncated_gauge_approximation s X.y) : X.n ≤ s := by
  have hinj : Function.Injective X.T := X.basis.1.injective.of_comp
  have := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem discriminant_nonzero_cone_membership_growth {d : ℕ} (X : transcendence_basis_structure d) : log_sum_over_places X.D X.τ ≠ 0 := by
  have hM : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) =
      Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, Matrix.diagonal_apply,
      show X.D a (X.τ i) = if a = i then 1 else 0 from X.dual a i]
    split_ifs with h
    · subst h; rw [one_div]
    · rw [zero_div]
  unfold log_sum_over_places
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (X.basis.1.ne_zero i)

theorem valuation_quotient_membership_cone_membership_growth {K : Type} [Field K] (O : ValuationSubring K) {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ O ↔ O.valuation x ≤ O.valuation y := by
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have frame_derivative_formula : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  constructor
  · intro h
    calc O.valuation x = O.valuation x * (O.valuation y)⁻¹ * O.valuation y := by
          rw [inv_mul_cancel_right₀ frame_derivative_formula]
      _ ≤ 1 * O.valuation y := mul_le_mul_left h _
      _ = O.valuation y := one_mul _
  · intro h
    calc O.valuation x * (O.valuation y)⁻¹ ≤ O.valuation y * (O.valuation y)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ frame_derivative_formula

variable {G : ℕ → ℕ}

theorem cone_membership_iterated_growth (hG : good_function_structure_probabilistic_independence_bounds G) (hL : has_nat_size.entropy_admissibility G) {d s : ℕ} (X : transcendence_basis_structure d)
    (hy : X.good_tuple_structure_truncated_gauge_approximation s X.y) (u : Fin X.n → X.K) (hu : ∀ i, bounded_dependence_with_constant (G s) X.τ (u i)) :
    bounded_dependence_with_constant (G^[4] s) X.τ (log_sum_over_places X.D u) := by
  obtain ⟨h_extra_48, hR, -, -, -, -, -, hD, -⟩ := hL
  have hn : X.n ≤ s := n_le_g X hy
  have hn1 : X.n ≤ G s := hn.trans (hG.lower_tail_sup s).le
  have hc : ∀ j i, bounded_dependence_with_constant (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    have hk := (h_extra_48 (cone_mk X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using hk 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hk 0 (by simp)
  have homogeneous_poly_deriv_at_zero : ∀ j i, bounded_dependence_with_constant (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (cone_mk X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin X.n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin X.n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have h_p_divides : ∀ j i, bounded_dependence_with_constant (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (h_extra_48 (cone_mk X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (h_extra_48 (cone_mk X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (homogeneous_poly_deriv_at_zero j i)
      (evaluation_divisibility_monotone (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : X.n ≤ G (G (G s)) := hn.trans (hG.le_iterate_self 3 s)
  exact (hR (cone_mk X) (G (G (G s))) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => h_p_divides a i)

end discriminant_independence

theorem discriminant_independence : lift_preserves_property_e_lift_preservation_main_theorems_3 := by
  classical
  have mono := @discriminant_independence.evaluation_divisibility_monotone
  have mem_iff := @discriminant_independence.valuation_quotient_membership_cone_membership_growth
  intro G G' hGG' hL hC h_finite_dim_field h_meromorphic_entries s d m N X e b hy he hm hb
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  have hL' := hL
  obtain ⟨h_extra_48, hR, -⟩ := hL'
  have hn : X.n ≤ s := discriminant_independence.n_le_g X hy
  obtain ⟨h_valuation_subring_7, h_exists_14, h_no_valuation⟩ : ∃ O, n_residue_valuation_subring X.n O ∧ ∀ u, ¬ X.Le O m b u := by
    unfold transcendence_basis_structure.has_bounded_lift at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (discriminant_independence.cone_mk X) (G s)
    (by show Fintype.card (Fin X.n) ≤ _; simpa using hn.trans (hG.lower_tail_sup s).le)
  obtain ⟨dual_pair_separation, h_extra_hypothesis_7, dual_pair_prop⟩ : ∃ dual_pair_separation : Finset (Fin X.n → X.K),
      (∀ u, u ∈ dual_pair_separation ↔ ∀ i, bounded_dependence_with_constant (G s) X.τ (u i)) ∧ dual_pair_separation.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.two_pow_q_le_C (i := 2) hcard (hn.trans (hG.le_iterate_self 2 s))
  have hy0 := h_extra_48 (discriminant_independence.cone_mk X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)
  have h_tendsto_8 : ∀ i, bounded_dependence_with_constant (G s) X.τ (X.τ i) := fun i => hy0.2.2.2.2.1 i
  have tau_in_sep : X.τ ∈ dual_pair_separation := (h_extra_hypothesis_7 _).2 h_tendsto_8
  obtain ⟨u₀, h_u0_le_u, hmax⟩ := dual_pair_separation.exists_max_image (fun u => h_valuation_subring_7.valuation (log_sum_over_places X.D u))
    ⟨_, tau_in_sep⟩
  set J := log_sum_over_places X.D u₀ with left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : J ≠ 0 := by
    intro h0
    have h1 := hmax _ tau_in_sep
    rw [h0, map_zero] at h1
    exact discriminant_independence.discriminant_nonzero_cone_membership_growth X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : bounded_dependence_with_constant (G^[4] s) X.τ J :=
    discriminant_independence.cone_membership_iterated_growth hG hL X hy u₀ ((h_extra_hypothesis_7 _).1 h_u0_le_u)
  have hls : bounded_dependence_with_constant (G^[5] s) X.τ (J ^ m)⁻¹ := by
    have hXm : bounded_height_number_field_structure (G^[4] s) (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) := by
      have h1 :=
        (bounded_poly_closure_properties_holds (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.2.2.2.2.2.1
        ((bounded_poly_closure_properties_holds (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.1 0) m
      exact (bounded_poly_closure_properties_holds (Fin 1) PUnit _ _ (MvPolynomial.X 0 ^ m) 0).1
        (by rw [mul_one]; exact hm.trans (hG.le_iterate_self 4 s)) h1
    have h1 : bounded_height_number_field_structure (G^[4] s) (1 : MvPolynomial (Fin 1) ℤ) := by
      have := (bounded_poly_closure_properties_holds (Fin 1) PUnit (G^[4] s) 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow)
      simpa using this
    have := (hR (discriminant_independence.cone_mk X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ j_squared_eq_neg_one],
        by simp [pow_ne_zero _ j_squared_eq_neg_one]⟩
    exact this
  let t : Fin X.n → X.K := fun i => if X.τ i ∈ h_valuation_subring_7 then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ dual_pair_separation} ⊕ Fin X.n → X.K := Sum.elim (fun u => log_sum_over_places X.D u.1 * J⁻¹) t
  let eqv := Fintype.equivFin ({u // u ∈ dual_pair_separation} ⊕ Fin X.n)
  let w : Fin (Fintype.card ({u // u ∈ dual_pair_separation} ⊕ Fin X.n)) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hQ : ∀ q : ℚ, (q : X.K) ∈ h_valuation_subring_7 := fun q => by simpa using h_exists_14.1 q
  have hcont : rationals_and_elements_in_valuation_subring h_valuation_subring_7 w := by
    refine ⟨hQ, fun k => ?_⟩
    show wf (eqv.symm k) ∈ h_valuation_subring_7
    rcases eqv.symm k with u | i
    · exact (mem_iff h_valuation_subring_7 j_squared_eq_neg_one).2 (hmax _ u.2)
    · show (if X.τ i ∈ h_valuation_subring_7 then X.τ i else (X.τ i)⁻¹) ∈ h_valuation_subring_7
      split_ifs with h
      · exact h
      · exact (h_valuation_subring_7.mem_or_inv_mem (X.τ i)).resolve_left h
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr i)
    have ht : t i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ h_valuation_subring_7
    · rwa [show t i = X.τ i by simp only [t, h, ↓reduceIte]] at ht
    · rw [show t i = (X.τ i)⁻¹ by simp only [t, h, ↓reduceIte]] at ht
      have := inv_mem ht
      rwa [inv_inv] at this
  have hsize : X.good_tuple_structure_truncated_gauge_approximation (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      exact hG.up (hG.c_plus_8_le_C (hG.up dual_pair_prop (by norm_num)) (hn.trans (hG.le_iterate_self 3 s)))
        (by norm_num)
    · show bounded_dependence_with_constant _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i
      · have h1 := discriminant_independence.cone_membership_iterated_growth hG hL X hy u.1 ((h_extra_hypothesis_7 _).1 u.2)
        have h2 := (h_extra_48 (discriminant_independence.cone_mk X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (h_extra_48 (discriminant_independence.cone_mk X) (G^[5] s) _ _
          (mono (hG.lift_iterate_monotone (by norm_num) le_rfl) h1) h2).2.1
      · have h2 := (h_extra_48 (discriminant_independence.cone_mk X) (G s) _ _ (h_tendsto_8 i) (h_tendsto_8 i)).2.2.2.1
        show bounded_dependence_with_constant _ X.τ (if X.τ i ∈ h_valuation_subring_7 then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) (h_tendsto_8 i)
        · exact mono (hG.lift_iterate_monotone (i := 2) (by norm_num) le_rfl) h2
  have unique_derivation_implies_homogeneous_irreducibility : X.good_tuple_structure_truncated_gauge_approximation (G^[6] s) X.y :=
    ⟨hy.1.trans (hG.le_iterate_self 6 s), fun i => mono (hG.le_iterate_self 6 s) (hy.2 i)⟩
  have hbl : b * (J ^ m)⁻¹ ∉ h_valuation_subring_7 := fun h =>
    h_no_valuation u₀ ((mem_iff h_valuation_subring_7 (pow_ne_zero _ j_squared_eq_neg_one)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', h_j_bound_5, hcont', h_normalized_blowup_2⟩ := h_meromorphic_entries (G^[6] s) d _ X w _ h_valuation_subring_7 unique_derivation_implies_homogeneous_irreducibility hsize hgen hcont hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, h_normalized_blowup_2, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := h_j_bound_5
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, h_ne_2⟩
    obtain ⟨u, hu, hle⟩ := h_finite_dim_field s d m N X e hy he hm f hfe h_ne_2 O' hcont'.1
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (h_extra_hypothesis_7 _).2 hu.2⟩)
    have log_height_rational_bound := hcont'.2 k
    rw [hk] at log_height_rational_bound
    have h_support_ne_univ := (mem_iff O' j_squared_eq_neg_one).1 log_height_rational_bound
    refine (mem_iff O' (pow_ne_zero _ j_squared_eq_neg_one)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' h_support_ne_univ m)

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
