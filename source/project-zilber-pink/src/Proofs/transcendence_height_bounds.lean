import Proofs.bounded_growth_height
import Proofs.bounded_degree_extension_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_growth_height_transcendence
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.countability_and_automorphisms
open approximation_growth_bounds hiding mv_poly_height_bound_mono
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure mvPolynomial_eval_ring_hom mvPolynomial_eval_ring_hom_eq_aeval mvPolynomial_eval_mem_subring
attribute [local irreducible] approximation_growth_bounds.E

theorem transcendence_existence : ∀ (m k : ℕ) (S : Fin m → ℂ) (P : ℕ), approximation_growth_bounds.growth_param_conditions P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (T : Fin r → L) (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ E ((k + m + 2) * m) P ∧
      presentation_data_descent_data_frobenius_lifting S X (E k X) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := prime_base_case_bound form_preservation_diophantine.poly_q_is holds_free_lattice_evaluation.apply_equiv_x algebraic_extension_properties.h_nonzero holds_free_lattice_evaluation.coordinate_height_comparison_coordinate_height_dichotomy
  intro m
  induction m with
  | zero =>
    intro k S P hP
    obtain ⟨L, _, _, _, T, ev, M⟩ := lifted_polynomial algebraic_extension_properties.h_nonzero S (Z := E k P) (show 2 ≤ P by have := implies_nine_le hP; omega) fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, E_geq_R_monotone_lower_bound _ _, M⟩
  | succ m ih =>
    intro k S P hP
    by_cases h : Indep S (E k P)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := lifted_polynomial algebraic_extension_properties.h_nonzero S (show 2 ≤ P by have := implies_nine_le hP; omega) h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, E_geq_R_monotone_lower_bound _ _, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, f_i_nonzero⟩ := h
    obtain ⟨S', st⟩ := st m ℂ S f _ f_i_nonzero hf e0
    obtain ⟨r, X, L, _, _, _, T, index_map_2, ev, N, multiplicative_theta_operator_algebra, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, M⟩ := ih (k + 1) S' (E 1 (E k P)) ((hP.E k).E 1)
    have hX := ((hP.E k).E 1).mono compose_polynomial_with_arg
    obtain ⟨st_decompose, ξ, N', M'⟩ := st _ L T index_map_2 ev N X _ (by have := implies_nine_le hX; omega) (le_trans (single_index (hP.E k)) compose_polynomial_with_arg) M
    have teichmuller_lift_zero_teichmuller_lift_aggregation : e ≤ X := b₀.trans (le_trans (by norm_num) hX)
    have l : X ^ e ≤ E 1 X := single_index hX
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, ((E_geq_R_monotone_lower_bound k P).trans (E_geq_R_monotone_lower_bound 1 _)).trans (compose_polynomial_with_arg.trans st_decompose),
      l.trans ((E_monotone 1 adjoint_kernel_and_exponential_coordinate_bounds).trans ?_), {M' with indep := indep_decrease_index M'.indep ((E_monotone k l).trans_eq (E_add_cancel _ _ _))}⟩
    simp only [E_add_cancel]
    exact E_mono_left (by nlinarith) P

variable {σ L : Type} [Field L] {T : σ → L} {X Y : ℕ} {z : L}
theorem denominator_monotone (h : vanishing_ideal_cone_geometry X z) (l : X ≤ Y) : vanishing_ideal_cone_geometry Y z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem integer_clearing_denominators_bounded_growth_height_transcendence (T : σ → L) (hX : approximation_growth_bounds.growth_param_conditions X) (h : vanishing_ideal_cone_geometry X z) : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ X ∧ theta_function_properties_trace_identities_and_valuation_bounds T (c * z) (E 1 X) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  replace h : ∀ k, (P.coeff k).natAbs ≤ X := fun k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k))
  have := lead (T := T) (a := z) hX (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => by
    rw [Polynomial.coeff_map]; exact low_degree_small_coeff (h k)) (by
    rw [Polynomial.eval₂_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  rw [Polynomial.leadingCoeff_map_of_injective (C_injective _ _), eq_intCast, map_intCast] at this
  exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 P0, h _, this⟩
theorem monomial_integral_element_bounds {μ : σ →₀ ℕ} (h : μ.sum (fun _ e => e) ≤ Y) : polynomial_height_bounds_2.analytic_path_structure (monomial μ (1 : ℤ)) Y := fun t ρ u v => by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (v i) _)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact (pow_le_pow_right₀ u h).trans (le_mul_of_one_le_left (by positivity) (one_le_pow_two _))
variable [CharZero L] [IsAlgClosed L]
theorem algebraic_lift_with_height (j : L →+* ℂ) {z : ℂ} (h : vanishing_ideal_cone_geometry X z) : ∃ y, j y = z ∧ vanishing_ideal_cone_geometry X y ∧ IsAlgebraic ℚ y := by
  obtain ⟨P, P0, d, h, e⟩ := h
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits (P.map (Int.castRingHom L))).mem_range_of_isRoot
    ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0) (show ((P.map (Int.castRingHom L)).map j).IsRoot z by
      rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  have : Polynomial.aeval y P = 0 := j.injective (by rw [map_zero, ← e]; exact (Polynomial.aeval_algHom_apply j.toIntAlgHom y P).symm)
  exact ⟨y, rfl, ⟨P, P0, d, h, this⟩, IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, P0, this⟩⟩
theorem bounded_conjugation_integral {n : ℕ} {T : Fin n → L} (hT : IsTranscendenceBasis ℚ T) (pt : integral_closure_with_rationals T →+* ℂ) :
    ∃ j : L →+* ℂ, ∀ a, IsAlgebraic ℚ a → j a = val pt a := by
  obtain ⟨t, ht⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := pair_shift hT (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have := U.finsupp_of_tuple hT
  let B := (algebraicClosure ℚ L).toSubfield
  have hB : ∀ a : B, B.subtype a ∈ integral_closure_with_rationals T := fun a => mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O _ q =>
    (den_one_iff_int_mul (algebraMap ℚ L)).1 (mem_algebraicClosure_iff.1 a.2).isIntegral O q
  let e := RingEquiv.ofBijective _ (j.comp B.subtype).rangeRestrictField_bijective
  obtain ⟨s, hs⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main (j.comp B.subtype).fieldRange (Set.countable_range (j.comp B.subtype)).to_subtype).1
    ((pt.comp (B.subtype.codRestrict _ hB)).comp e.symm.toRingHom)
  exact ⟨s.toRingHom.comp j, fun a h => (hs (e ⟨a, mem_algebraicClosure_iff.2 h⟩)).trans
    ((congrArg (pt.comp (B.subtype.codRestrict _ hB)) (e.symm_apply_apply _)).trans
      (for_all_F_S pt (hB ⟨a, mem_algebraicClosure_iff.2 h⟩)).symm)⟩

section
variable {n Z : ℕ} {T : Fin n → L} {ev : integral_closure_with_rationals T →+* ℂ}
theorem independent_transcendence_vanishing (one_point_weighted_sum_probabilistic_independence_bounds : approximation_growth_bounds.growth_param_conditions Z) (ind : Indep (fun j => val ev (T j)) (E 1 Z)) (a : L) (h : theta_function_properties_trace_identities_and_valuation_bounds T a Z) (z : val ev a = 0) : a = 0 :=
  by_contra fun a0 => by
    obtain ⟨F, ackermann_13, solve_linear_system, zmod_two⟩ := divisibility_lift_from_elements (T := T) one_point_weighted_sum_probabilistic_independence_bounds {a} (le_trans (by simp) (implies_nine_le one_point_weighted_sum_probabilistic_independence_bounds)) (by simpa using h)
    exact ackermann_13 (ind F solve_linear_system (by rw [← val_phi_aeval ev (mem_adjoin_of_mem_transcendence_valuation_bounds T), ← div_mul_cancel₀ (aeval T F) a0]; exact
      (val_map_mul ev (subset_transcendence_valuation_bounds (zmod_two   a (Finset.mem_singleton_self a)).bounded_mem) (subset_transcendence_valuation_bounds h.bounded_mem)).trans (by rw [z, mul_zero])))
theorem mem_open_map_mul (one_point_weighted_sum_probabilistic_independence_bounds : approximation_growth_bounds.growth_param_conditions Z) (gp : ∀ a, theta_function_properties_trace_identities_and_valuation_bounds T a (E 1 Z) → val ev a = 0 → a = 0) {τ : Type} [Fintype τ] {w : τ → L} {ν : ℕ}
    {f : MvPolynomial τ ℤ} (a : Fintype.card τ ≤ Z) (b : 0 < ν) (c : ν ≤ Z) (d : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds T (ν * w i) Z) (g : polynomial_height_bounds_2.analytic_path_structure f Z)
    (z : aeval (fun i => val ev (w i)) f = 0) : aeval w f = 0 := by
  have q : ∀ i, w i ∈ integral_closure_with_rationals T := fun i => torsion_free_integral_domain b (subset_transcendence_valuation_bounds (d i).bounded_mem)
  exact (mul_eq_zero.1 (gp _ (trace_divisibility_bound _ τ L T w _ _ ν one_point_weighted_sum_probabilistic_independence_bounds a b c d (ideal_smul_adjoin_characterization one_point_weighted_sum_probabilistic_independence_bounds g)) (by
    rw [val_map_mul ev (pow_mem (natCast_mem _ _) _) (aeval_in_subfield _ q f), val_phi_aeval ev q, z, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 b.ne'))
theorem sup_subspace_bound {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ X) : P.support.card ≤ (X + 1) ^ Fintype.card κ := by
  classical
  exact (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (X + 1)) (fun μ : κ →₀ ℕ => (μ : κ → ℕ))
    (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans
      ((degreeOf_le_totalDegree P i).trans h)))) fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem integrality_of_factorial_multiple (hX : approximation_growth_bounds.growth_param_conditions X) {N : ℕ} (triangular_action_conditions : 0 < N) (nu_nonzero_parabolic : N * X.factorial ≤ E 1 X) (h : vanishing_ideal_cone_geometry X z) :
    theta_function_properties_trace_identities_and_valuation_bounds T ((N * X.factorial : ℕ) * z) (E 1 (E 1 (E 1 X))) := by
  obtain ⟨c, c0, c1, c2⟩ := integer_clearing_denominators_bounded_growth_height_transcendence T hX h
  obtain ⟨d, hd⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1).mul_left N))
  have := c2.linear_combination_of_evaluations (hX.E 1) c2 d 0 (le_trans (Nat.le_of_dvd (mul_pos triangular_action_conditions X.factorial_pos)
    (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 (Dvd.intro_left c hd.symm)))) nu_nonzero_parabolic) (Nat.zero_le _)
  rwa [Int.cast_zero, zero_mul, sub_zero, ← mul_assoc, ← Int.cast_mul, mul_comm d, ← hd, Int.cast_natCast] at this
theorem eval_transfer_via_ring_homomorphism (hX : approximation_growth_bounds.growth_param_conditions X) {κ : Type} [Fintype κ] (variable_in_iterated_poly_has_degree_one : Fintype.card κ ≤ X) {ξ : κ → L} {N : ℕ} (triangular_action_conditions : 0 < N) (height_bound_implications : N ≤ X)
    (int : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds T (N * ξ i) X) (gp : ∀ a, theta_function_properties_trace_identities_and_valuation_bounds T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) {j : L →+* ℂ}
    (hj : ∀ a, IsAlgebraic ℚ a → j a = val ev a) {P : MvPolynomial κ ℂ} (hP : analytic_path_structure X P) (z : eval (fun i => val ev (ξ i)) P = 0) :
    eval (fun i => j (ξ i)) P = 0 := by
  have nu_nonzero_parabolic : N * X.factorial ≤ E 1 X := single_index hX
  have f1 : X.factorial ≤ E 1 X := single_index hX
  have c1 : Fintype.card κ + (X + 1) ^ Fintype.card κ ≤ E 1 X := single_index hX
  have l1 := E_geq_R_monotone_lower_bound 1 X
  have c2 : E 1 X + (1 + X) ≤ E 1 (E 1 X) := single_index (hX.E 1)
  have m_divisible_by_three := E_geq_R_monotone_lower_bound 1 (E 1 (E 1 X))
  have cs := sup_subspace_bound hP.1
  choose y one_le_y_x y2 h_zero_set_cover using fun μ => algebraic_lift_with_height j (hP.2 μ)
  obtain ⟨f, f2, v⟩ : ∃ f : MvPolynomial (κ ⊕ P.support) ℤ, polynomial_height_bounds_2.analytic_path_structure f (E 1 X + (1 + X)) ∧ ∀ φ : L → ℂ, (∀ μ, φ (y μ) = P.coeff μ) →
      aeval (fun i => φ (Sum.elim ξ (fun μ : P.support => y μ.1) i)) f = eval (fun i => φ (ξ i)) P :=
    ⟨∑ μ : P.support, MvPolynomial.X (.inr μ) * rename .inl (monomial μ.1 (1 : ℤ)), valuation_finsum (fun μ _ =>
      mv_poly_height_bound_mul (variable_satisfies _) (rename_preserves_coeff_bound _ (monomial_integral_element_bounds ((le_totalDegree μ.2).trans hP.1)))) (by
        rw [Finset.card_univ, Fintype.card_coe]; exact le_trans (by omega) Nat.lt_two_pow_self.le), fun φ h => by
      rw [eval_eq, map_sum, ← Finset.sum_coe_sort P.support]
      exact Finset.sum_congr rfl fun μ _ => by simp [aeval_rename, aeval_monomial, h, Finsupp.prod]⟩
  have := mem_open_map_mul (((hX.E 1).E 1).E 1) gp (w := Sum.elim ξ fun μ : P.support => y μ.1) (f := f)
    (by rw [Fintype.card_sum, Fintype.card_coe]; omega) (mul_pos triangular_action_conditions X.factorial_pos) (by omega) (Sum.forall.2 ⟨fun i => by
      rw [Nat.cast_mul, mul_right_comm]
      exact (((int i).up 1).mul (hX.E 1) (bounded_nat (hX.E 1) f1)).up 1, fun μ => integrality_of_factorial_multiple hX triangular_action_conditions nu_nonzero_parabolic (y2 μ)⟩) (mv_poly_height_bound_mono f2 (c2.trans m_divisible_by_three))
    ((v _ fun μ => (hj _ (h_zero_set_cover μ)).symm.trans (one_le_y_x μ)).trans z)
  rw [← v j one_le_y_x, ← valuation_injectivity_ring_hom.ring_hom_commutes_aeval_valuation_injectivity_ring_hom, this, map_zero]
end

theorem alpha_k_is_integer {c : ℤ} (h : |c| ≤ 1) (l : 1 ≤ Y) : vanishing_ideal_cone_geometry Y (c : ℂ) := denominator_monotone ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c,
  (Polynomial.natDegree_X_sub_C c).le, fun i => by
    rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, h, -eq_intCast], by simp⟩ l
theorem integrality_preserved_under_rename {τ : Type} {e : σ → τ} (inj : Function.Injective e) {P : MvPolynomial σ ℂ} (h : analytic_path_structure Y P) (l : 1 ≤ Y) : analytic_path_structure Y (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases q : ∃ u, Finsupp.mapDomain e u = m
    · obtain ⟨u, rfl⟩ := q
      rw [coeff_rename_mapDomain e inj]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u hu => (q ⟨u, hu⟩).elim]
      simpa using alpha_k_is_integer (c := 0) (by simp) l⟩
variable {D : almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {R Z : ℕ}
theorem valuation_injectivity_condition.mono {m c c' : ℕ} (h : valuation_injectivity_condition 𝒞 ζ m c) (l : c ≤ c') : valuation_injectivity_condition 𝒞 ζ m c' := fun p Y Λ y x a c₀ b => (h p Y Λ y x a c₀ b).imp
  fun _ h => ⟨h.1, h.2.1.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) l)), h.2.2⟩
theorem existence_of_good_point_via_injective_embedding (h : main_hypothesis_structure_hypothesis_chains_and_bounded_existence 𝒞 ζ R) (l : R ≤ Y) {κ : Type} {s : κ → ℂ} {G : isomorphism_data_affine_map_intertwining κ} {pt} (g : transcendence_structure_bounded_growth_height_transcendence s G pt Y Z) {e : Option (Fin (𝒞.r 3)) → κ}
    (inj : Function.Injective e) {x c₀} (hx : x ∈ D.X) (x0 : 𝒞.θ 3 x c₀ ≠ 0) (hs : ∀ o, s (e o) = o.elim ζ (matrix_quadratic_form_bounds.F.proportional_entries_from (𝒞.θ 3) c₀ x)) :
    ∃ p ∈ D.X, 𝒞.θ 3 p c₀ ≠ 0 ∧ ∀ o, G.j (G.ξ (e o)) = o.elim ζ (matrix_quadratic_form_bounds.F.proportional_entries_from (𝒞.θ 3) c₀ p) := by
  classical
  obtain ⟨-, r, z, h⟩ := h
  obtain ⟨𝓟, p1, p2⟩ := h c₀
  have eigenvalue_condition_pullback : 1 ≤ Y := by omega
  obtain ⟨U, u, t0⟩ := (𝒞.base 3 three_pos dvd_rfl).1.model.Z_F_family x hx
  have t : ∀ c ∈ U, matrix_quadratic_form_bounds.F.proportional_entries_from (𝒞.θ 3) c₀ x c ≠ 0 := fun c m => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 c m) x0
  obtain ⟨p, a, b, d⟩ := (p2 (fun c => G.j (G.ξ (e (some c)))) ⟨U, u, Finset.prod_ne_zero_iff.2 fun c m q => t c m
    ((hs (some c)).symm.trans (by rw [← g.ev, (map_eq_zero G.j).1 q, val_phi_zero]))⟩).1 fun P m => (eval_rename (e ∘ some) (fun i => G.j (G.ξ i)) P).symm.trans
      (g.alg _ (integrality_preserved_under_rename (inj.comp (Option.some_injective _)) ⟨(p1 P m).1.trans l, fun μ => denominator_monotone ((p1 P m).2 μ) l⟩ eigenvalue_condition_pullback) (by
        rw [eval_rename, show s ∘ e ∘ some = _ from _root_.funext fun c => hs (some c)]
        exact (p2 _ ⟨U, u, Finset.prod_ne_zero_iff.2 t⟩).2 ⟨x, hx, x0, rfl⟩ P m))
  refine ⟨p, a, b, Option.forall.2 ⟨?_, fun c => (congrFun d c).symm⟩⟩
  have := g.alg (C ζ - MvPolynomial.X (e none)) ⟨(totalDegree_sub _ _).trans (by simpa using eigenvalue_condition_pullback), fun m => by
    rw [coeff_sub, coeff_C, MvPolynomial.X, coeff_monomial]
    split_ifs with a b
    · exact absurd (b.trans a.symm) (by simp)
    · simpa using denominator_monotone z l
    · simpa using alpha_k_is_integer (c := -1) (by simp) eigenvalue_condition_pullback
    · simpa using alpha_k_is_integer (c := 0) (by simp) eigenvalue_condition_pullback⟩ (by simp [hs])
  rw [map_sub, eval_C, eval_X, sub_eq_zero] at this
  exact this.symm

end fast_growing_bounds_algebraic.bounded_growth_height_transcendence
