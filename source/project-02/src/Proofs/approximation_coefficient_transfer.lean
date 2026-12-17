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


namespace approximation_coefficient_bounds

theorem algebra_map_preserves_relation {K L τ : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (hφ : Function.Injective φ) {g : ℕ} {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant g (φ ∘ y) (φ x)) : bounded_dependence_with_constant g y x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩ := h
  refine ⟨H, h_alg_indep_apply, h_second_component_24, hφ ?_⟩
  have e : (fun o : Option τ => o.elim (φ x) (φ ∘ y)) =
      φ ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← hH, e]
  exact DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := ℤ) (f := fun o : Option τ => o.elim x y) φ.toIntAlgHom) H

theorem evaluation_divisibility_monotone {K τ : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K}
    {x : K} (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩ := h
  exact ⟨H, h_alg_indep_apply, (bounded_poly_closure_properties_holds (Option τ) Empty g g' H 0).1 hg h_second_component_24, hH⟩

theorem aeval_option_elim_eq_eval {K σ : Type} [CommRing K] (z : σ → K) (r : K)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim r z) R =
      (optionEquivLeft ℤ σ R).eval₂ (aeval z).toRingHom r := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem cone_pred_power_degree_bound {K : Type} [CommRing K] {n b : ℕ} (z : Fin n → K)
    (W : Polynomial (MvPolynomial (Fin n) ℤ)) (hW : W.Monic) (hb : bounded_univariate_poly_of_mv b W) (r : K)
    (hr : W.eval₂ (aeval z).toRingHom r = 0) : bounded_dependence_with_constant (2 * b + 1) z r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, apply_bound_lemma⟩ :=
    bounded_poly_closure_properties_holds (Fin n) Empty b b 0 0
  refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
  · simpa using hW.ne_zero
  · exact apply_bound_lemma _ (by simpa using hb)
  · rw [aeval_option_elim_eq_eval]; simpa using hr

theorem interpolant_base_case {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (z : Fin n → K)
    (l : Fin n) : bounded_dependence_with_constant 2 z (z l) := by
  obtain ⟨-, -, h3, -, -, -, -⟩ := bounded_poly_closure_properties_holds (Option (Fin n)) Empty 1 1 0 0
  obtain ⟨-, -, -, -, h5, -⟩ := bounded_poly_closure_properties_holds (Option (Fin n)) Empty 1 1 (X (some l)) 0
  obtain ⟨-, -, -, -, -, reduction_coordinate_height_dichotomy, -⟩ := bounded_poly_closure_properties_holds (Option (Fin n)) Empty 1 1 (X none) (-X (some l))
  refine ⟨X none - X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]; intro h
    exact Option.some_ne_none l (MvPolynomial.X_injective h).symm
  · rw [sub_eq_add_neg]; exact reduction_coordinate_height_dichotomy (h3 _) (h5 (h3 _))
  · simp

theorem height_esymm (m j : ℕ) :
    bounded_height_number_field_structure (j + m.choose j) (MvPolynomial.esymm (Fin m) ℤ j) := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := bounded_poly_closure_properties_holds (Fin m) (Fin m) 1 0 0 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, term_lziaos, -⟩ :=
    bounded_poly_closure_properties_holds (Fin m) (Finset (Fin m)) j 0 0 0
  have H_product_rule : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      bounded_height_number_field_structure j (∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) := by
    intro t ht
    have hc := (Finset.mem_powersetCard.mp ht).2
    simpa [hc] using (h13 t (fun i => X i) (fun i _ => h3 i)).2
  have := (term_lziaos _ (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) H_product_rule).1
  simpa [MvPolynomial.esymm, Finset.card_powersetCard] using this

theorem derivation_combo_coefficient_height_bound (G : ℕ → ℕ) (h_intro_var_49 : has_nat_size.number_field_p_adic_transfer G) (EB : alg_indep_data_algebraic_independence_bounding) (p : Polynomial EB.K)
    (hp : p.Monic) (hsplit : p.roots.card = p.natDegree) (b M g2 : ℕ)
    (bounded_integral_power_and_root : ∀ r ∈ p.roots, bounded_dependence_with_constant b EB.y r) (total_coeff_degree : p.natDegree ≤ M) (hb : b ≤ g2)
    (hM : M + 2 ^ M ≤ g2) (k : ℕ) (hk : k ≤ p.natDegree) :
    bounded_dependence_with_constant (G g2) EB.y (p.coeff k) := by
  have frame_derivative_formula := Polynomial.coeff_eq_esymm_roots_of_card hsplit hk
  rw [hp.leadingCoeff, one_mul] at frame_derivative_formula
  set j := p.natDegree - k with h_j_def_2
  have hj : j ≤ M := by omega
  set R := p.roots
  let v : Fin R.toList.length → EB.K := R.toList.get
  have hv' : R.esymm j = aeval v (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map, List.ofFn_get,
      Multiset.coe_toList]
  have hlen : R.toList.length = p.natDegree := by rw [Multiset.length_toList, hsplit]
  have hvs : ∀ i, bounded_dependence_with_constant g2 EB.y (v i) := fun i =>
    evaluation_divisibility_monotone hb (bounded_integral_power_and_root _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hB : bounded_height_number_field_structure g2 (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    have h1 := height_esymm R.toList.length j
    have h2 := Nat.choose_le_two_pow R.toList.length j
    have h3 : 2 ^ R.toList.length ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (bounded_poly_closure_properties_holds _ Empty _ g2 _ 0).1 (by omega) h1
  have hB1 : bounded_height_number_field_structure g2 (1 : MvPolynomial (Fin R.toList.length) ℤ) := by
    have := (bounded_poly_closure_properties_holds (Fin R.toList.length) Empty g2 0 0 0).2.2.2.1 1
      (by simpa using Nat.one_le_two_pow)
    simpa using this
  refine (h_intro_var_49 EB g2 (Fin R.toList.length)).1 v _ hvs ?_
  rcases neg_one_pow_eq_or EB.K j with h1 | h1
  · refine ⟨_, 1, hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, frame_derivative_formula, h1, one_mul, hv']
  · refine ⟨_, 1, (bounded_poly_closure_properties_holds _ Empty g2 0 _ 0).2.2.2.2.1 hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, frame_derivative_formula, h1, neg_one_mul, hv', map_neg]

end approximation_coefficient_bounds


theorem approximation_coefficient_bounds : cone_lift_transfer_3 := by
  intro term_czmjvd G G' h_inj_result hL symplectic_faithful s n X Y ι hι hS
  obtain ⟨-, h_intro_var_49, -⟩ := hL
  have h_bounded_4 := h_inj_result.1
  obtain ⟨y, W, ⟨h_int_structure, cont_diff_at, -, hgen⟩, h_bound_99, -⟩ := symplectic_faithful s Y.K n Y.τ hS
  let f : X.K →ₐ[ℚ] Y.K := ι.toRatAlgHom
  have hfinj : Function.Injective f := ι.injective
  let L : IntermediateField ℚ Y.K := f.fieldRange
  have hfτ : ∀ l, f (X.τ l) = Y.τ l := fun l => congrFun hι l
  have h_gen_le_l : gen Y.τ ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨l, rfl⟩; exact ⟨X.τ l, hfτ l⟩)
  let ackermann_13 := gen Y.τ
  let K : IntermediateField ackermann_13 Y.K := IntermediateField.extendScalars h_gen_le_l
  let phi_is_nonzero : MvPolynomial (Fin n) ℤ →+* ackermann_13 :=
    (aeval fun i => (⟨Y.τ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : ackermann_13)).toRingHom
  have phi_bound : (algebraMap ackermann_13 Y.K).comp phi_is_nonzero = (aeval Y.τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [phi_is_nonzero]
    · intro i; simp [phi_is_nonzero]
  have hy0 : Polynomial.aeval y (W.map phi_is_nonzero) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, phi_bound]; exact cont_diff_at
  have hint : IsIntegral ackermann_13 y := ⟨W.map phi_is_nonzero, h_int_structure.map phi_is_nonzero, by rwa [Polynomial.aeval_def] at hy0⟩
  have hprim : IntermediateField.adjoin ackermann_13 {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen]
    congr 1
    ext x; simp [Option.exists, eq_comm]
  have := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ackermann_13 Y.K :=
    LinearEquiv.finiteDimensional
      ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv).toLinearEquiv
  have h_lift_bound_3 := IntermediateField.adjoin_minpoly_coeff_of_exists_primitive_element ackermann_13 hprim K
  have all_integral : IsIntegral K y := hint.tower_top
  set g := (minpoly K y).map (algebraMap K Y.K) with hg
  set M := (minpoly K y).natDegree with hM
  have h_nat_degree_le_p : g.natDegree = M := by simp [g, M, Polynomial.natDegree_map]
  let c : Fin (M + 1) → Y.K := fun k => g.coeff k
  have h_alg_map_in_e : ∀ k, c k ∈ K := fun k => by simp [c, g, Polynomial.coeff_map]
  have hKc : IntermediateField.adjoin ackermann_13 (Set.range c) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨k, rfl⟩; exact h_alg_map_in_e k
    · rw [← h_lift_bound_3]; apply IntermediateField.adjoin.mono
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
      have : k ≤ M := h_nat_degree_le_p ▸ Polynomial.le_natDegree_of_mem_supp k hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  have hLc : L = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) := by
    rw [← IntermediateField.adjoin_adjoin_left, hKc]; rfl
  have hpre : ∀ k, ∃ x, f x = c k := fun k => h_alg_map_in_e k
  choose pre hpre using hpre
  let w : Fin (n + (M + 1)) → X.K := Fin.append X.τ pre
  let E := AlgebraicClosure Y.K
  let e : Y.K →+* E := algebraMap Y.K E
  let EB : alg_indep_data_algebraic_independence_bounding := ⟨E, Fin n, e ∘ Y.τ, Y.basis.1.map' (f := e.toRatAlgHom) e.injective⟩
  let valuation_edge_monotonicity : Polynomial E := W.map (aeval (e ∘ Y.τ)).toRingHom
  have h_w_le_lift : valuation_edge_monotonicity.Monic := h_int_structure.map _
  have hdvd : g.map e ∣ valuation_edge_monotonicity := by
    have h1 : minpoly K y ∣ (W.map phi_is_nonzero).map (algebraMap ackermann_13 K) :=
      (minpoly.dvd_map_of_isScalarTower ackermann_13 K y).trans
        (Polynomial.map_dvd _ (minpoly.dvd ackermann_13 y hy0))
    have h2 := Polynomial.map_dvd e (Polynomial.map_dvd (algebraMap K Y.K) h1)
    have h3 : ((((W.map phi_is_nonzero).map (algebraMap ackermann_13 K)).map (algebraMap K Y.K)).map e) = valuation_edge_monotonicity := by
      simp only [Polynomial.map_map, valuation_edge_monotonicity]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [phi_is_nonzero, e]
    rwa [h3] at h2
  have h_witt_in_filter : (g.map e).Monic := ((minpoly.monic all_integral).map _).map _
  have hsplit : (g.map e).roots.card = (g.map e).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have h_deg_le_e : (g.map e).natDegree = M := by rw [Polynomial.natDegree_map, h_nat_degree_le_p]
  have hle : (g.map e).roots ≤ valuation_edge_monotonicity.roots := Polynomial.roots.le_of_dvd h_w_le_lift.ne_zero hdvd
  have place_log_norm_bound : M ≤ G s := by
    have a1 := Multiset.card_le_card hle
    have a2 := Polynomial.card_roots' valuation_edge_monotonicity
    have a3 : valuation_edge_monotonicity.natDegree ≤ W.natDegree := Polynomial.natDegree_map_le
    have a_le_t_minus_invR_times_J_with_Q := h_bound_99.1
    omega
  have bounded_integral_power_and_root : ∀ r ∈ (g.map e).roots, bounded_dependence_with_constant (2 * G s + 1) EB.y r := by
    intro r hr
    have hr' : valuation_edge_monotonicity.IsRoot r := (Polynomial.mem_roots h_w_le_lift.ne_zero).mp (Multiset.mem_of_le hle hr)
    apply approximation_coefficient_bounds.cone_pred_power_degree_bound (e ∘ Y.τ) W h_int_structure h_bound_99 r
    have := hr'.eq_zero
    rwa [Polynomial.eval_map] at this
  obtain ⟨lie_adjoint_and_bilinear_forms, hP2⟩ : ∃ lie_adjoint_and_bilinear_forms, 2 ^ G s = lie_adjoint_and_bilinear_forms := ⟨_, rfl⟩
  obtain ⟨g2, g2_eq_expr⟩ : ∃ g2, g2 = 2 * G s + 1 + lie_adjoint_and_bilinear_forms := ⟨_, rfl⟩
  have hg2 : G g2 ≤ G' s := by
    have exponential_size_bound : G s ≤ G^[1] s := le_rfl
    have product_le_exponential : 2 ≤ G^[1] s := by
      have := h_bounded_4.grows_at_least_b_plus_two s; simp only [Function.iterate_one]; omega
    have card_le_two_pow_threshold : 2 * G s ≤ G^[2] s := h_bounded_4.entropy_subadditive product_le_exponential exponential_size_bound
    have complex_expression_le_bound : 1 ≤ G^[2] s := h_bounded_4.up (by omega : 1 ≤ G^[1] s) (by norm_num)
    have bound_le_two_pow_threshold : 2 * G s + 1 ≤ G^[3] s := h_bounded_4.c_plus_8_le_C card_le_two_pow_threshold complex_expression_le_bound
    have poly_struct_invariance : lie_adjoint_and_bilinear_forms ≤ G^[3] s := hP2 ▸ h_bounded_4.up (h_bounded_4.two_pow_leq_growth exponential_size_bound) (by norm_num)
    have p_adic_quotient_comp : g2 ≤ G^[4] s := g2_eq_expr ▸ h_bounded_4.c_plus_8_le_C bound_le_two_pow_threshold poly_struct_invariance
    exact h_inj_result.le (h_bounded_4.iterate_bound_apply_g p_adic_quotient_comp) (by norm_num)
  have h_deg : ∀ k, bounded_dependence_with_constant (G' s) X.τ (pre k) := by
    intro k
    have hk : (k : ℕ) ≤ (g.map e).natDegree := by rw [h_deg_le_e]; omega
    have two_pow_le_bound : 2 ^ M ≤ lie_adjoint_and_bilinear_forms := hP2 ▸ Nat.pow_le_pow_right (by norm_num) place_log_norm_bound
    have hE : bounded_dependence_with_constant (G g2) EB.y ((g.map e).coeff k) :=
      approximation_coefficient_bounds.derivation_combo_coefficient_height_bound G h_intro_var_49 EB _ h_witt_in_filter hsplit (2 * G s + 1) M g2 bounded_integral_power_and_root h_deg_le_e.le
        (by omega) (g2_eq_expr ▸ Nat.add_le_add (by omega) two_pow_le_bound) k hk
    rw [Polynomial.coeff_map] at hE
    have hY : bounded_dependence_with_constant (G g2) Y.τ (c k) := approximation_coefficient_bounds.algebra_map_preserves_relation e e.injective hE
    rw [← hpre k, ← hι] at hY
    exact approximation_coefficient_bounds.evaluation_divisibility_monotone hg2
      (approximation_coefficient_bounds.algebra_map_preserves_relation ι ι.injective hY)
  have hsG : s ≤ G s := (h_bounded_4.lower_tail_sup s).le
  have h_iso : 2 * G s + 1 ≤ G' s := le_trans (by omega) (le_trans (h_bounded_4.lower_tail_sup g2).le hg2)
  refine ⟨X.basis.1, by have := hS.2.1; omega, n + (M + 1), by have := hS.2.1; omega, w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun l => ?_) (fun k => ?_) i
    · have h2 := h_bounded_4.grows_at_least_b_plus_two s
      simpa [w] using approximation_coefficient_bounds.evaluation_divisibility_monotone (g' := G' s) (by omega)
        (approximation_coefficient_bounds.interpolant_base_case X.τ l)
    · simpa [w] using h_deg k
  · rw [eq_top_iff]; intro x _
    have hx : f x ∈ L := ⟨x, rfl⟩
    rw [hLc] at hx
    have hsub :
        IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) ≤ (gen w).map f := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨X.τ l,
          IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ l, by simp [w]⟩, hfτ l⟩
      · exact ⟨pre k,
          IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ k, by simp [w]⟩, hpre k⟩
    obtain ⟨z, hz, hzx⟩ := hsub hx
    rwa [← hfinj hzx]

end bounded_height_framework.height_bound_conjectures_2.Cone
