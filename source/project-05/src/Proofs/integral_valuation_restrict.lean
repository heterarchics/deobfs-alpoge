module
public import Proofs.jacobian_recursive_id
public import Proofs.transcendence_basis_derivations
public import Proofs.indexed_sum_equivalences
public import Proofs.derivation_algebraic_dependence
public import Proofs.finite_place_norm_bounds
public import Proofs.height_bound_coefficients_2
public import Proofs.g_bounded_iterate_growth
public import Proofs.finite_place_height_bounds_2
public import Proofs.valuation_ring_homomorphism_7
public import Proofs.number_field_valuation_bounds
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
open NumberField Height Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem ring_hom_comm_aeval {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : φ (aeval x Q) = aeval (φ ∘ x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem algebraic_independence_sum_extension {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {e : ℕ} {w : τ → A}
    {x : A} (h : bounded_dependence_with_constant e w x) : bounded_dependence_with_constant e (φ ∘ w) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hc : (fun o : Option τ => o.elim (φ x) (φ ∘ w)) = φ ∘ fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  rw [hc, ← ring_hom_comm_aeval, he, map_zero]

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ R : Type} [CommRing R] (v : τ → R) : bounded_dependence_with_constant 1 v 0 :=
  ⟨X none, X_ne_zero _, (bounded_poly_closure_properties_holds (Option τ) τ 1 1 0 0).2.2.1 none, by simp⟩

private theorem degree_bound_aeval_2 {τ R : Type} [CommRing R] (v : τ → R) {e : ℕ} (he : 1 ≤ e)
    {H : MvPolynomial τ ℤ} (hH : bounded_height_number_field_structure e H) : bounded_dependence_with_constant (e + 1) v (aeval v H) := by
  have hX : bounded_height_number_field_structure e (X none : MvPolynomial (Option τ) ℤ) :=
    (bounded_poly_closure_properties_holds (Option τ) τ 1 e (X none) 0).1 he ((bounded_poly_closure_properties_holds (Option τ) τ 1 e 0 0).2.2.1 none)
  have hR : bounded_height_number_field_structure e (-(rename some H)) :=
    (bounded_poly_closure_properties_holds (Option τ) τ e e (rename some H) 0).2.2.2.2.1
      ((bounded_poly_closure_properties_holds τ (Option τ) e e H 0).2.2.2.2.2.2.2.2.2.1 hH some)
  refine ⟨X none + -(rename some H), ?_, (bounded_poly_closure_properties_holds (Option τ) τ e e _ _).2.2.2.2.2.1 hX hR, ?_⟩
  · intro h0
    have e1 : eval (fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have e0 : eval (fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) (rename some H) =
        eval (fun _ => (0 : ℤ)) H := by rw [eval_rename]; rfl
    have h1 := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h0
    have h2 := congrArg (eval fun o : Option τ => o.elim (0 : ℤ) fun _ => 0) h0
    rw [map_add, map_neg, eval_X, e1, map_zero] at h1
    rw [map_add, map_neg, eval_X, e0, map_zero] at h2
    simp only [Option.elim] at h1 h2
    omega
  · have hc : (fun o : Option τ => o.elim (aeval v H) v) ∘ some = v := rfl
    rw [map_add, map_neg, aeval_X, aeval_rename, hc]
    simp

private theorem approx_monotone_in_bound_v2 {τ R : Type} [CommRing R] {e e' : ℕ} {w : τ → R} {x : R} (h : e ≤ e')
    (hx : bounded_rational_expression e w x) : bounded_rational_expression e' w x := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  exact ⟨a, b, (bounded_poly_closure_properties_holds _ ℤ _ _ a a).1 h ha, (bounded_poly_closure_properties_holds _ ℤ _ _ b b).1 h hb, corollary_Q, hab⟩

private theorem valuation_ring_aeval_property {K F σ : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : K) : K) ∈ z.A := intCast_mem z.A a
    refine ⟨by simpa using ha, ?_⟩
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a,
      height_and_valuation_bounds.valuation_agrees_with_phi z ha]
    have : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [height_and_valuation_bounds.val_additive_on_A_height_and_valuation_bounds z hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [height_and_valuation_bounds.valuation_preserves_multiplication_algebraic_independence_derivations_2 z hp.1 (hx i), hp.2]⟩

private def valuation_restriction_derivation_valuation_restriction_tools_dup {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : pointed_stalk_hom K F) : pointed_stalk_hom L F where
  A := z.A.comap φ
  φ := z.φ.comp (φ.restrict (z.A.comap φ) z.A fun _ h => h)

private theorem valuation_restriction_evaluates {L K F : Type} [Field L] [Field K] [Field F] (φ : L →+* K) (z : pointed_stalk_hom K F) (x : L) :
    (valuation_restriction_derivation_valuation_restriction_tools_dup φ z).val x = z.val (φ x) := by
  unfold pointed_stalk_hom.val
  by_cases h : φ x ∈ z.A
  · rw [dif_pos (show x ∈ (valuation_restriction_derivation_valuation_restriction_tools_dup φ z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show x ∉ (valuation_restriction_derivation_valuation_restriction_tools_dup φ z).A from h), dif_neg h]

private theorem product_formula_for_number_field {F : Type} [Field F] [NumberField F] {q : F} (hq : q ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v q) + ∑ᶠ w : FinitePlace F, Real.log (w q) = 0 := by
  classical
  have boolean_component_weight : ∀ v : InfinitePlace F, 0 < v q := fun v => v.1.pos hq
  have hw : ∀ w : FinitePlace F, 0 < w q := fun w => w.1.pos hq
  have hfin : (Function.mulSupport fun w : FinitePlace F => w q).Finite := FinitePlace.hasFiniteMulSupport hq
  set S := hfin.toFinset
  have hS : ∀ w, w ∉ S → w q = 1 := fun w hw => by
    simpa [S, Function.mem_mulSupport] using hw
  have h_forall_in_s : ∏ᶠ w : FinitePlace F, w q = ∏ w ∈ S, w q :=
    finprod_eq_prod_of_mulSupport_subset _ fun w hw => by simpa [S] using hw
  have base_sieve_def : ∑ᶠ w : FinitePlace F, Real.log (w q) = ∑ w ∈ S, Real.log (w q) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      by_contra h
      exact hw (show Real.log (w q) = 0 by rw [hS w h, Real.log_one])
  have H_product_rule := NumberField.prod_abs_eq_one hq
  rw [h_forall_in_s] at H_product_rule
  have h := congrArg Real.log H_product_rule
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (boolean_component_weight v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · rw [base_sieve_def]
    simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (boolean_component_weight v) _).ne'

theorem height_bound_with_auxiliary_functions {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hT : derivation_height_bounds G) {g : ℕ} {γ k : Type}
    [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    {Φ : ω.good_basis_structure_derivation_height_main o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} (hΦ : Φ.setup_satisfies_conditions g c U T) {Y : Type}
    [Fintype Y] (y : Y → Fin Φ.n → K) (hY : Fintype.card Y ≤ G^[20] g)
    (hy : ∀ f m, bounded_dependence_with_constant (G^[20] g) (vars_avoiding_subgroup c U ξ T) (y f m)) (h_extra_51 : ∀ f, jacobian_determinant_height_and_valuation_bounds Φ (y f) ≠ 0)
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (hz : has_basis_decomposition (G' g) (vars_avoiding_subgroup c U ξ T) z)
    (a : InfinitePlace F → Y) (b : FinitePlace F → Y) :
    height_sum_diophantine_approximation_framework_2_2 (fun f => z.val (jacobian_determinant_height_and_valuation_bounds Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      (1 / (g + 1) : ℝ) * logHeight (fun l => z.val (ξ l)) +
        (G' g / 4 : ℝ) * ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) +
        (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  haveI := height_and_valuation_bounds.scalar_tower_rat_k_K (k := k) (K := K)
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have schanuel_style_algebraicity := growth_hierarchy_axioms_holds G hG
  have h_inj_result : ∀ b, G^[99] b ≤ G' b := ((schanuel_style_algebraicity.2.2.2.2.2.2.2.2.2.2 0 G' left_kernel_of_one_minus_eps).1).2
  have hmono : ∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b' := schanuel_style_algebraicity.2.2.2.1
  have reduce_polynomial_identity_to_S : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b :=
    fun i b x y hx hy => ⟨(schanuel_style_algebraicity.2.2.2.2.1 i b x y hx hy).1, (schanuel_style_algebraicity.2.2.2.2.1 i b x y hx hy).2.1⟩
  have homogeneous_component_id : ∀ i b, b ≤ G^[i] b := fun i b => hmono 0 i b b (Nat.zero_le _) le_rfl
  have h_det_norm_lower_bound : ∀ i b, 3 ≤ i → 10 ^ 9 ≤ G^[i] b := fun i b hi => (schanuel_style_algebraicity.2.2.2.2.2.1 b).trans (hmono 3 i b b hi le_rfl)
  have hG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (hmono i 99 b b hi le_rfl).trans (h_inj_result b)
  have hsucc : ∀ i b, G (G^[i] b) = G^[i + 1] b := fun i b => (Function.iterate_succ_apply' G i b).symm
  have hL : size_bound_class.entropy_admissibility G := hT.1
  have hind : AlgebraicIndependent ℚ (vars_avoiding_subgroup c U ξ T) := hΦ.2.2.2.2.1
  have hn : Φ.n = T.card := pair_nonvanishing_indexed_family.phi_cardinality_equality hΦ
  have hcard : Fintype.card γ + r + 1 ≤ g := by have := hΦ.2.1; omega
  have h_symplectic_invariance : T.card ≤ r + 1 := by simpa using T.card_le_univ
  have hng : Φ.n ≤ g := by omega
  have hUg : Fintype.card U ≤ g := by
    rw [Fintype.card_coe]
    exact U.card_le_univ.trans (by omega)
  have hy0 : ∀ f m, y f m ≠ 0 := by
    intro f m h0
    apply h_extra_51 f
    unfold jacobian_determinant_height_and_valuation_bounds
    exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0]
  have constants_alg_indep : ∀ j, bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (algebraMap k K (c j)) := special_inverse_set.constants_algebraically_independent hΦ
  have h_bounded_dependence_8 : ∀ i l, bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (Φ.D i (ξ l)) := fun i l => (hΦ.2.2.2.2.2.2 l).2 i
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant (G^[27] g) (vars_avoiding_subgroup c U ξ T) (pair_nonvanishing_indexed_family.denominators_finset c ξ y i) := by
    rintro ((j | l) | ⟨f, m⟩)
    · exact special_inverse_set.evaluation_divisibility_monotone (homogeneous_component_id 27 g) (constants_alg_indep j)
    · exact special_inverse_set.evaluation_divisibility_monotone (homogeneous_component_id 27 g) (hΦ.2.2.2.2.2.2 l).1
    · exact special_inverse_set.evaluation_divisibility_monotone (hmono 20 27 g g (by omega) le_rfl) (hy f m)
  have hm : Fintype.card (pair_nonvanishing_indexed_family.witt_eval2_map_commute γ r Y Φ.n) + 2 ≤ G^[27] g := by
    have h1 : Fintype.card Y * Φ.n ≤ G^[21] g :=
      (reduce_polynomial_identity_to_S 20 g _ _ hY ((hng.trans (homogeneous_component_id 20 g)))).2
    have h2 : Fintype.card γ + (r + 1) + 2 ≤ G^[21] g :=
      (reduce_polynomial_identity_to_S 20 g _ _ ((by omega : Fintype.card γ + (r + 1) ≤ g).trans (homogeneous_component_id 20 g))
        ((by norm_num : 2 ≤ 10 ^ 9).trans (h_det_norm_lower_bound 20 g (by omega)))).1
    have h3 : Fintype.card Y * Φ.n + (Fintype.card γ + (r + 1) + 2) ≤ G^[22] g := (reduce_polynomial_identity_to_S 21 g _ _ h1 h2).1
    have h4 := hmono 22 27 g g (by omega) le_rfl
    have hc : Fintype.card (pair_nonvanishing_indexed_family.witt_eval2_map_commute γ r Y Φ.n) = Fintype.card γ + (r + 1) + Fintype.card Y * Φ.n := by
      simp [pair_nonvanishing_indexed_family.witt_eval2_map_commute]
    omega
  obtain ⟨P, coordinate_projection_probabilistic_independence_bounds, emb, e, u, σ, h_next_component, theta_in_nonunits, h_matrix_identity_2, h_mem_t_4, h_log_height_sum, hquot, hframe, det_ratio_eq⟩ :=
    pair_nonvanishing_indexed_family.geodesic_point_bound hL hG hn hind y hy0 hm log_height_upper_bound_height_bounds_and_monotonicity
  set g₀ := G (G^[27] g) with hg₀
  have g_succ_eq_pow : g₀ = G^[28] g := hsucc 27 g
  have h_growth_rate : G g₀ = G^[29] g := by rw [g_succ_eq_pow, hsucc]
  have h_one_le_g0 : 1 ≤ g₀ := g_succ_eq_pow ▸ (by norm_num : 1 ≤ 10 ^ 9).trans (h_det_norm_lower_bound 28 g (by omega))
  have wronskian_valuation_bounds_2 : G g₀ + 1 ≤ G^[30] g := h_growth_rate ▸ (reduce_polynomial_identity_to_S 29 g _ _ le_rfl
    ((by norm_num : 1 ≤ 10 ^ 9).trans (h_det_norm_lower_bound 29 g (by omega)))).1
  have h_ih_result_5 : ∀ x, bounded_dependence_with_constant (G^[30] g) (vars_avoiding_subgroup c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun x hx => hz x (special_inverse_set.evaluation_divisibility_monotone (hG' 30 (by omega) g) hx)
  have h_exists_poly : ∀ a, vars_avoiding_subgroup c U ξ T a ∈ z.A := by
    intro a
    have h := degree_bound_aeval_2 (vars_avoiding_subgroup c U ξ T) le_rfl ((bounded_poly_closure_properties_holds (U ⊕ T) ℤ 1 1 0 0).2.2.1 a)
    rw [aeval_X] at h
    exact (h_ih_result_5 _ (special_inverse_set.evaluation_divisibility_monotone ((by norm_num : 2 ≤ 10 ^ 9).trans (h_det_norm_lower_bound 30 g (by omega))) h)).1
  have h_card_le_g_3 : Fintype.card Y ≤ g₀ := hY.trans ((hmono 20 28 g g (by omega) le_rfl).trans g_succ_eq_pow.ge)
  have regular_and_invertible_2 : ∀ f s, bounded_rational_expression g₀ P.x (u f s) := fun f s => approx_monotone_in_bound_v2 h_one_le_g0 (hquot f s)
  have h_log_norm_eq_2 : ∀ f, P.determinant_ratio (u f) ≠ 0 := fun f h0 => h_extra_51 f (by rw [det_ratio_eq f, h0, map_zero, mul_zero])
  obtain ⟨𝒢, h_g, h𝒢⟩ := hT.2.2.2.2.2.2.2.2 g₀ P coordinate_projection_probabilistic_independence_bounds Y u theta_in_nonunits h_matrix_identity_2 h_card_le_g_3 regular_and_invertible_2 h_log_norm_eq_2
  have h_sign : ∀ x, (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val x = z.val (emb x) := valuation_restriction_evaluates emb z
  have h_g_in_a : ∀ f ∈ 𝒢, f ∈ (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).A := by
    intro f hf
    have h1 := algebraic_independence_sum_extension emb (h_g.2 f hf)
    have h2 : emb ∘ (P.x ∘ coordinate_projection_probabilistic_independence_bounds) = vars_avoiding_subgroup c U ξ T ∘ e := funext h_mem_t_4
    rw [h2] at h1
    have h3 := pair_nonvanishing_indexed_family.invariant_under_equiv_aeval_homogeneous_invariance e.symm h1
    have h4 : (vars_avoiding_subgroup c U ξ T ∘ e) ∘ e.symm = vars_avoiding_subgroup c U ξ T := by
      funext a
      simp
    rw [h4] at h3
    exact (h_ih_result_5 _ (special_inverse_set.evaluation_divisibility_monotone (h_growth_rate ▸ hmono 29 30 g g (by omega) le_rfl) h3)).1
  rcases h𝒢 F (valuation_restriction_derivation_valuation_restriction_tools_dup emb z) h_g_in_a with hex | hsum
  · exfalso
    obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := hex
    have height_pos_x : rename e H ≠ 0 := fun h => h_alg_indep_apply (rename_injective e e.injective (by rw [h, map_zero]))
    have h_exists_hom : bounded_height_number_field_structure (G g₀) (rename e H) := (bounded_poly_closure_properties_holds _ (U ⊕ T) (G g₀) (G g₀) H 0).2.2.2.2.2.2.2.2.2.1 h_second_component_16 e
    have h_sum_elim_eq_2 : (fun a => z.val (vars_avoiding_subgroup c U ξ T a)) ∘ e = fun i => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (P.x (coordinate_projection_probabilistic_independence_bounds i)) := by
      funext i
      simp only [Function.comp_apply, h_sign, h_mem_t_4]
    have house_zero_eq_zero_house_function_and_theta_polynomials : aeval (fun a => z.val (vars_avoiding_subgroup c U ξ T a)) (rename e H) = 0 := by
      rw [aeval_rename, h_sum_elim_eq_2, h_coeff_degree_3]
    have kernel_nonzero : aeval (vars_avoiding_subgroup c U ξ T) (rename e H) ≠ 0 := by
      intro h0
      apply height_pos_x
      refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
      rw [map_zero]
      refine algebraicIndependent_iff.1 hind _ ?_
      rw [MvPolynomial.aeval_map_algebraMap]
      exact h0
    have hsz' := degree_bound_aeval_2 (vars_avoiding_subgroup c U ξ T) (h_one_le_g0.trans (homogeneous_component_id 1 g₀)) h_exists_hom
    have hd := h_ih_result_5 _ (special_inverse_set.evaluation_divisibility_monotone wronskian_valuation_bounds_2 hsz')
    apply hd.2 kernel_nonzero
    rw [(valuation_ring_aeval_property z _ h_exists_poly _).2]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hR : parametrized_height_bounds.log_height_bounds_2 G := hT.2.2.2.2.2.2.1
  set δ := (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det with hδ
  set exponential_nilpotent := ∏ j : U, algebraMap k K (c j) with hPc
  have h_nonzero_6 : δ * exponential_nilpotent ≠ 0 := by
    intro h0
    apply h_extra_51 (a v₀)
    rw [det_ratio_eq, h0, zero_mul]
  have nat_cast_mul_eq : 1 ≤ g := by omega
  have h_intro_var_38 := hL.2.1 (special_inverse_set.phi_to_algebraic_indep_data hΦ)
  have h_extra_34 := hL.1 (special_inverse_set.phi_to_algebraic_indep_data hΦ)
  have bounded_dep : bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) δ :=
    (h_intro_var_38 g (Fin Φ.n)).2 _ (by simpa using hng) fun i' i => h_bounded_dependence_8 i _
  have bounded_dependence_4 : bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) exponential_nilpotent := by
    have h : bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) (Matrix.diagonal fun j : U => algebraMap k K (c j)).det :=
      (h_intro_var_38 g U).2 (Matrix.diagonal fun j : U => algebraMap k K (c j)) hUg fun i j => by
        show bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (Matrix.diagonal (fun j : U => algebraMap k K (c j)) i j)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq]
          exact constants_alg_indep i
        · rw [Matrix.diagonal_apply_ne _ hij]
          exact special_inverse_set.evaluation_divisibility_monotone nat_cast_mul_eq (divisibility_at_zero_divisibility_degree_wronskian_bound (vars_avoiding_subgroup c U ξ T))
    rwa [Matrix.det_diagonal] at h
  have hτ : Fintype.card (U ⊕ T) ≤ G^[20] g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := U.card_le_univ
    have h2 := homogeneous_component_id 20 g
    omega
  have nonvanishing_log : ∀ f, bounded_dependence_with_constant (G^[24] g) (vars_avoiding_subgroup c U ξ T) (jacobian_determinant_height_and_valuation_bounds Φ (y f)) := by
    intro f
    have hentry : ∀ m t, bounded_dependence_with_constant (G^[23] g) (vars_avoiding_subgroup c U ξ T) (Φ.D t (y f m) / y f m) := by
      intro m t
      have weighted_monomial_function : (special_inverse_set.phi_to_algebraic_indep_data hΦ).good_tuple_structure_truncated_gauge_approximation (G^[20] g)
          fun i => ((Φ.D t).restrictScalars ℚ) ((special_inverse_set.phi_to_algebraic_indep_data hΦ).y i) := by
        refine ⟨show Fintype.card (U ⊕ T) ≤ _ from hτ, show Fintype.card (U ⊕ T) ≤ _ from hτ, ?_⟩
        rintro (j | t')
        · show bounded_dependence_with_constant (G^[20] g) (vars_avoiding_subgroup c U ξ T) (Φ.D t (algebraMap k K (c j)))
          rw [Derivation.map_algebraMap]
          exact special_inverse_set.evaluation_divisibility_monotone (nat_cast_mul_eq.trans (homogeneous_component_id 20 g)) (divisibility_at_zero_divisibility_degree_wronskian_bound _)
        · exact special_inverse_set.evaluation_divisibility_monotone (homogeneous_component_id 20 g) (h_bounded_dependence_8 t t')
      have hD := hL.2.2.2.2.2.2.2.1 (special_inverse_set.phi_to_algebraic_indep_data hΦ) (G^[20] g) ((Φ.D t).restrictScalars ℚ) (y f m) weighted_monomial_function
        (hy f m)
      have hinv := (h_extra_34 (G^[20] g) (y f m) (y f m) (hy f m) (hy f m)).2.2.2.1
      have hq := (h_extra_34 (G (G^[20] g)) _ _ hD hinv).2.1
      rw [div_eq_mul_inv]
      exact special_inverse_set.evaluation_divisibility_monotone (by rw [hsucc, hsucc]; exact hmono 22 23 g g (by omega) le_rfl) hq
    have det_bound_divisibility := (h_intro_var_38 (G^[23] g) (Fin Φ.n)).2 (Matrix.of fun m t => Φ.D t (y f m) / y f m)
      (by simpa using hng.trans (homogeneous_component_id 23 g)) fun m t => hentry m t
    rw [hsucc] at det_bound_divisibility
    exact det_bound_divisibility
  have h_comap_eq : ∀ f, emb (P.determinant_ratio (u f)) = jacobian_determinant_height_and_valuation_bounds Φ (y f) * (δ * exponential_nilpotent)⁻¹ := fun f => by
    rw [det_ratio_eq f, mul_comm (δ * exponential_nilpotent), mul_assoc, mul_inv_cancel₀ h_nonzero_6, mul_one]
  have bounded_dep_iterated : ∀ f, bounded_dependence_with_constant (G^[25] g) (vars_avoiding_subgroup c U ξ T) (emb (P.determinant_ratio (u f))) := by
    intro f
    rw [h_comap_eq f]
    have h1 := (h_extra_34 (G g) δ exponential_nilpotent bounded_dep bounded_dependence_4).2.1
    have h2 := (h_extra_34 (G (G g)) _ _ h1 h1).2.2.2.1
    have h3 := (h_extra_34 (G^[24] g) _ _ (nonvanishing_log f) (special_inverse_set.evaluation_divisibility_monotone (hmono 3 24 g g (by omega) le_rfl) h2)).2.1
    rw [hsucc] at h3
    exact h3
  have h_bounded_dep_17 : ∀ i ≤ 30, ∀ x, bounded_dependence_with_constant (G^[i] g) (vars_avoiding_subgroup c U ξ T) x → x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) :=
    fun i hi x hx => h_ih_result_5 x (special_inverse_set.evaluation_divisibility_monotone (hmono i 30 g g hi le_rfl) hx)
  have hyA : ∀ f m, y f m ∈ z.A ∧ z.val (y f m) ≠ 0 := fun f m =>
    ⟨(h_bounded_dep_17 20 (by omega) _ (hy f m)).1, (h_bounded_dep_17 20 (by omega) _ (hy f m)).2 (hy0 f m)⟩
  have hcU : ∀ j : U, z.val (algebraMap k K (c j)) ≠ 0 := fun j =>
    (h_bounded_dep_17 0 (by omega) _ (constants_alg_indep j)).2 (hind.ne_zero (.inl j))
  have h_aeval_ne_zero_12 := h_bounded_dep_17 1 (by omega) δ bounded_dep
  have h_domain_apply := h_bounded_dep_17 1 (by omega) exponential_nilpotent bounded_dependence_4
  have h_coeff_bounded : δ * exponential_nilpotent ∈ z.A := mul_mem h_aeval_ne_zero_12.1 h_domain_apply.1
  have zero_character_bounded_denominator : z.val (δ * exponential_nilpotent) ≠ 0 := by
    rw [height_and_valuation_bounds.valuation_preserves_multiplication_algebraic_independence_derivations_2 z h_aeval_ne_zero_12.1 h_domain_apply.1]
    exact mul_ne_zero (h_aeval_ne_zero_12.2 (left_ne_zero_of_mul h_nonzero_6)) (h_domain_apply.2 (right_ne_zero_of_mul h_nonzero_6))
  have h_witness_49 : ∀ f, emb (P.determinant_ratio (u f)) ∈ z.A ∧ z.val (emb (P.determinant_ratio (u f))) ≠ 0 := fun f =>
    ⟨(h_bounded_dep_17 25 (by omega) _ (bounded_dep_iterated f)).1, (h_bounded_dep_17 25 (by omega) _ (bounded_dep_iterated f)).2
      fun h0 => h_log_norm_eq_2 f (h_next_component (h0.trans (map_zero emb).symm))⟩
  have h_j_in_q : ∀ f, z.val (jacobian_determinant_height_and_valuation_bounds Φ (y f)) =
      z.val (δ * exponential_nilpotent) * (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (P.determinant_ratio (u f)) := by
    intro f
    rw [h_sign, det_ratio_eq f, height_and_valuation_bounds.valuation_preserves_multiplication_algebraic_independence_derivations_2 z h_coeff_bounded (h_witness_49 f).1]
  have hu' : ∀ f s, (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (u f s) ≠ 0 := by
    intro f s
    rw [h_sign]
    rcases hframe f s with ⟨j, hj⟩ | ⟨m, hm⟩
    · rw [hj]
      exact hcU j
    · rw [hm]
      exact (hyA f m).2
  have scalar_point_eq_zero := pair_nonvanishing_indexed_family.finite_places_nonunit_finite_and_sum_bound (fun j : U => z.val (algebraMap k K (c j))) hcU
  have h_support_finite_5 : (Function.support fun w : FinitePlace F => Real.log (w (z.val (δ * exponential_nilpotent)))).Finite :=
    (FinitePlace.hasFiniteMulSupport zero_character_bounded_denominator).subset fun w hw h1 => hw (by simp [h1])
  have hcomp := height_and_valuation_bounds.height_comparison_inequality_height_and_valuation_bounds
    (fun f => z.val (jacobian_determinant_height_and_valuation_bounds Φ (y f))) (fun f m => z.val (y f m)) a b
    (fun f => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (P.determinant_ratio (u f))) (fun f s => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (u f s)) a b
    (fun f m => (hyA f m).2) hu' (fun v => Real.log (v (z.val (δ * exponential_nilpotent))))
    (fun w => Real.log (w (z.val (δ * exponential_nilpotent)))) h_support_finite_5
    (fun w => ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1) scalar_point_eq_zero.1
    (fun v => by
      beta_reduce
      rw [h_j_in_q, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 zero_character_bounded_denominator).ne'
        (InfinitePlace.pos_iff.2 (by rw [h_sign]; exact (h_witness_49 _).2)).ne'])
    (fun w => by
      beta_reduce
      have hN : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
      rw [h_j_in_q, map_mul, Real.log_mul (FinitePlace.pos_iff.2 zero_character_bounded_denominator).ne'
        (FinitePlace.pos_iff.2 (by rw [h_sign]; exact (h_witness_49 _).2)).ne']
      by_cases hA : ∃ t, w (z.val (y (b w) t)) ≠ 1 <;>
      by_cases hB : ∃ s, w ((valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (u (b w) s)) ≠ 1 <;>
      by_cases hC : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1 <;>
      simp only [hA, hB, hC, if_true, if_false] <;> first
        | linarith
        | (exfalso
           obtain ⟨s, hs⟩ := hB
           rcases hframe (b w) s with ⟨j, hj⟩ | ⟨m, hm⟩
           · exact hC ⟨j, by rwa [h_sign, hj] at hs⟩
           · exact hA ⟨m, by rwa [h_sign, hm] at hs⟩))
  have H_product_rule := product_formula_for_number_field zero_character_bounded_denominator
  have h_norm_bound : 0 ≤ logHeight (fun l => z.val (ξ l)) := logHeight_nonneg _
  have h_continuous_on : 0 ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_log_height_sum_2 : ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    rw [Finset.sum_coe_sort U (fun j => logHeight₁ (z.val (algebraMap k K (c j))))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ => zero_le_logHeight₁ _
  have log_bound_2 : height_sum_diophantine_approximation_framework_2_2 (fun f => z.val (jacobian_determinant_height_and_valuation_bounds Φ (y f))) (fun f m => z.val (y f m)) a b ≤
      height_sum_diophantine_approximation_framework_2_2 (fun f => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (P.determinant_ratio (u f))) (fun f s => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (u f s)) a b
        + 2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := by
    have h := hcomp
    have h2 := scalar_point_eq_zero.2
    beta_reduce at h h2
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (z.val (δ * exponential_nilpotent))) +
        ∑ᶠ w : FinitePlace F, Real.log (w (z.val (δ * exponential_nilpotent))) = 0 := H_product_rule
    refine h.trans ?_
    rw [add_assoc (height_sum_diophantine_approximation_framework_2_2 (fun f => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (P.determinant_ratio (u f)))
      (fun f s => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (u f s)) a b), e, add_zero]
    have h4 := h2.trans (by linarith [h_log_height_sum_2] : 2 * ∑ j : U, logHeight₁ (z.val (algebraMap k K (c j))) ≤
      2 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))))
    convert add_le_add (le_refl (height_sum_diophantine_approximation_framework_2_2 (fun f => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (P.determinant_ratio (u f)))
      (fun f s => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (u f s)) a b)) h4 using 3
    congr 1
    funext w
    by_cases hc : ∃ j : U, w (z.val (algebraMap k K (c j))) ≠ 1
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
  have h_inr_eq_one : z.val (ξ o) = 1 := by
    rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1]
    exact height_and_valuation_bounds.valuation_preserves_one_algebraic_independence_derivations_2 z
  have h_bounded_point_exist : ∀ l, logHeight₁ (z.val (ξ l)) ≤ logHeight (fun l => z.val (ξ l)) := by
    intro l
    rw [logHeight₁_eq_logHeight]
    have h : ![z.val (ξ l), 1] = (fun l => z.val (ξ l)) ∘ ![l, o] := by
      ext i
      fin_cases i
      · rfl
      · exact h_inr_eq_one.symm
    rw [h]
    exact logHeight_comp_le _ _
  have log_height_sum : ∑ a', logHeight₁ (z.val (vars_avoiding_subgroup c U ξ T a')) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) := by
    rw [Fintype.sum_sum_type]
    have h2 : ∑ t : T, logHeight₁ (z.val (ξ t)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _t : T, logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun t _ => h_bounded_point_exist t
        _ = (T.card : ℝ) * logHeight (fun l => z.val (ξ l)) := by simp
        _ ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_symplectic_invariance) h_norm_bound
    exact add_le_add h_log_height_sum_2 h2
  have h_pow_le_pow_6 : G^[20] g + 1 ≤ G' g := by
    have h1 : G^[20] g < G^[21] g := by
      have h := schanuel_style_algebraicity.1 (G^[20] g)
      rw [hsucc] at h
      exact h
    have h2 := hG' 21 (by omega) g
    omega
  have h_choose_4 : ∀ f m, logHeight₁ (z.val (y f m)) ≤
      (G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))) := by
    intro f m
    have h := pair_nonvanishing_indexed_family.logHeight_bound_iterated hR hind h_pow_le_pow_6 (hy f m) z hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith
  have hW : ∑ i, logHeight₁ (z.val (pair_nonvanishing_indexed_family.denominators_finset c ξ y i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [pair_nonvanishing_indexed_family.denominators_finset, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ l, logHeight₁ (z.val (ξ l)) ≤ (r + 1) * logHeight (fun l => z.val (ξ l)) := by
      calc _ ≤ ∑ _l : Fin (r + 1), logHeight (fun l => z.val (ξ l)) := Finset.sum_le_sum fun l _ => h_bounded_point_exist l
        _ = (r + 1) * logHeight (fun l => z.val (ξ l)) := by simp
    have h2 : ∑ f, ∑ m, logHeight₁ (z.val (y f m)) ≤ ((Fintype.card Y : ℝ) * Φ.n) *
        ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
      calc _ ≤ ∑ _f : Y, ∑ _m : Fin Φ.n,
            ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) :=
            Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun m _ => h_choose_4 f m
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    linarith
  have log_bound_5 : logHeight (fun i => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (P.x i)) ≤ (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l))))) := by
    have h : (fun i => (valuation_restriction_derivation_valuation_restriction_tools_dup emb z).val (P.x i)) = fun i => z.val (emb (P.x i)) := funext fun i => h_sign _
    rw [h]
    exact (h_log_height_sum F z).trans hW
  have g22_ge_one : 1 ≤ G^[22] g := (by norm_num : 1 ≤ 10 ^ 9).trans (h_det_norm_lower_bound 22 g (by omega))
  have n1 : Fintype.card Y * Φ.n ≤ G^[21] g := (reduce_polynomial_identity_to_S 20 g _ _ hY (hng.trans (homogeneous_component_id 20 g))).2
  have shift_two : Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[22] g := by
    rw [hsucc]
    exact (reduce_polynomial_identity_to_S 21 g _ _ n1 le_rfl).2
  have degree_triple : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ G^[23] g := (reduce_polynomial_identity_to_S 22 g _ _ g22_ge_one shift_two).1
  have square_cubic_bound : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) ≤ G^[24] g :=
    (reduce_polynomial_identity_to_S 23 g _ _ ((by omega : r + 1 ≤ g).trans (homogeneous_component_id 23 g)) degree_triple).2
  have hg1 : g + 1 ≤ G^[24] g := (schanuel_style_algebraicity.1 g).trans_le (hmono 1 24 g g (by omega) le_rfl)
  have triple_product_cubic_bound : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ G^[25] g :=
    (reduce_polynomial_identity_to_S 24 g _ _ square_cubic_bound hg1).2
  have product_bound_cubic_analytic_iteration_bounds : G^[25] g ≤ g₀ := (hmono 25 28 g g (by omega) le_rfl).trans g_succ_eq_pow.ge
  have main_hypotheses_chain_one : G^[23] g ≤ g₀ := (hmono 23 28 g g (by omega) le_rfl).trans g_succ_eq_pow.ge
  have hB : 12 ≤ G' g := (by norm_num : 12 ≤ 10 ^ 9).trans ((h_det_norm_lower_bound 3 g le_rfl).trans (hG' 3 (by omega) g))
  have hC : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G' (g + finrank ℚ F) := by
    have c1 : g₀ ≤ G^[28] (g + finrank ℚ F) := g_succ_eq_pow.le.trans (hmono 28 28 _ _ le_rfl (by omega))
    have c2 : finrank ℚ F ≤ G^[28] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (homogeneous_component_id 28 _)
    have matrix_divisibility_implies_subspace_preservation := (reduce_polynomial_identity_to_S 28 _ _ _ c1 c2).1
    have four_element_fin_vector : G (g₀ + finrank ℚ F) ≤ G^[30] (g + finrank ℚ F) := by
      have h : G (g₀ + finrank ℚ F) ≤ G (G^[29] (g + finrank ℚ F)) := hmono 1 1 _ _ le_rfl matrix_divisibility_implies_subspace_preservation
      rw [hsucc] at h
      exact h
    have shifted_cl_index : finrank ℚ F ≤ G^[30] (g + finrank ℚ F) := (by omega : finrank ℚ F ≤ g + finrank ℚ F).trans (homogeneous_component_id 30 _)
    have main_result_146 := (reduce_polynomial_identity_to_S 30 _ _ _ shifted_cl_index four_element_fin_vector).1
    have main_classification_result := (reduce_polynomial_identity_to_S 31 _ _ _ ((by norm_num : 4 ≤ 10 ^ 9).trans (h_det_norm_lower_bound 31 _ (by omega))) main_result_146).2
    exact (main_classification_result : 4 * (finrank ℚ F + G (g₀ + finrank ℚ F)) ≤ G^[32] (g + finrank ℚ F)).trans
      (hG' 32 (by omega) _)
  have h_theta_3 : 1 ≤ 1 + Real.log |(discr F : ℝ)| := height_and_valuation_bounds.log_discriminant_bound_good_points_derivations F
  have moller_character_formula : (0 : ℝ) ≤ (finrank ℚ F : ℝ) := Nat.cast_nonneg _
  have valuation_bound_submodule_2 : 0 ≤ ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) := by positivity
  have pow_g_plus_one_pos : (0 : ℝ) < (g₀ : ℝ) + 1 := by positivity
  have hα1 : (1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) ≤ 1 / ((g : ℝ) + 1) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ pow_g_plus_one_pos (by positivity)]
    have hc : ((((r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (r + 1) * (1 + Fintype.card Y * Φ.n * G (G^[20] g)) * (g + 1) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα2 : (1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one pow_g_plus_one_pos]
    have hc : (((1 + Fintype.card Y * Φ.n * G (G^[20] g) : ℕ) : ℝ)) ≤ ((g₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + Fintype.card Y * Φ.n * G (G^[20] g) ≤ g₀ + 1)
    push_cast at hc
    linarith
  have hα0 : (0 : ℝ) ≤ 1 / ((g₀ : ℝ) + 1) := by positivity
  have hα3 : (1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)) ≤ 1 := by nlinarith
  have hs := hsum a b
  have mul_le_mul_result := mul_le_mul_of_nonneg_left log_bound_5 hα0
  have exp_nilpotent_intertiner : (1 / ((g₀ : ℝ) + 1)) * ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)) +
      ((Fintype.card Y : ℝ) * Φ.n) * ((G (G^[20] g) : ℝ) * ((finrank ℚ F : ℝ) + ((∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + (r + 1) * logHeight (fun l => z.val (ξ l)))))) =
      ((1 / ((g₀ : ℝ) + 1)) * ((r + 1) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))))) * logHeight (fun l => z.val (ξ l)) +
        ((1 / ((g₀ : ℝ) + 1)) * (1 + ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ)))) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) + ((1 / ((g₀ : ℝ) + 1)) * ((Fintype.card Y : ℝ) * Φ.n * (G (G^[20] g) : ℝ))) * (finrank ℚ F : ℝ) := by
    ring
  have t1 := mul_le_mul_of_nonneg_right hα1 h_norm_bound
  have t2 := mul_le_mul_of_nonneg_right hα2 h_continuous_on
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_right hα3 moller_character_formula
  have hB' : (12 : ℝ) ≤ G' g := by exact_mod_cast hB
  have symplectic_action_implies_matrix_en : 3 * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ (G' g / 4 : ℝ) * (∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) := mul_le_mul_of_nonneg_right (by linarith) h_continuous_on
  have hC' : (4 : ℝ) * ((finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ)) ≤ (G' (g + finrank ℚ F) : ℝ) := by
    exact_mod_cast hC
  have height_decrease_and_nor_bound_conclusion : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G' (g + finrank ℚ F) / 4 : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have iterated_deriv_eq : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right moller_character_formula h_theta_3
    have hle : (finrank ℚ F : ℝ) + (G (g₀ + finrank ℚ F) : ℝ) ≤ (G' (g + finrank ℚ F) / 4 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hle (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    rw [add_mul] at this
    linarith
  linarith

end valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
