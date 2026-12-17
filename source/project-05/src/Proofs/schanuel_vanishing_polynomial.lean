module
public import Proofs.combined_field_map
public import Proofs.transcendence_basis_derivations
public import Proofs.schanuel_transition_det
public import Proofs.iterate_growth_degree
public import Proofs.height_bound_derivations
public import Proofs.bounded_poly_cardinality
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms
public import Proofs.iterate_dependence_bounds
public import Proofs.multiplicative_height_bounds
public import Proofs.height_bound_nonvanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
open NumberField Height Module MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem algebraic_independent_adjoin_algebraic {K τ : Type} [Field K] [CharZero K] {u : τ → K}
    (hu : AlgebraicIndependent ℚ u) {e : ℕ} {x : K} (hx : bounded_dependence_with_constant e u x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range u)) x := by
  obtain ⟨binomial_poly_def, hp0, hpx⟩ := size_bound_class.coefficient_norm_and_ball_containment.approximant_is_algebraic hu hx
  let f : Algebra.adjoin ℚ (Set.range u) →+* IntermediateField.adjoin ℚ (Set.range u) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range u))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨binomial_poly_def.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem valuation_ring_aeval_property {K F σ : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a]
    exact ⟨intCast_mem z.A a, z.val_int a⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.val_additive_on_A_height_and_valuation_bounds hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.valuation_preserves_multiplication_algebraic_independence_derivations_2 hp.1 (hx i), hp.2]⟩

private theorem pair_bound_monotone {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : pair_good_condition g P T) : pair_good_condition g' P T := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨h1.trans h, h2, fun b => ?_, fun j => (bounded_poly_closure_properties_holds _ ℤ _ _ _ (P.g j)).1 h (h4 j)⟩
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩ := h3 b
  exact ⟨H, h_alg_indep_apply, (bounded_poly_closure_properties_holds _ ℤ _ _ H H).1 h h_second_component_16, h_def_eq⟩

open Classical in
private def vanishing_polynomial_coefficient {C ι : Type} [Field C] [Fintype ι] (W : ι → C) (b : Fin (Fintype.card ι + 1)) :
    MvPolynomial ι ℤ :=
  (Fin.cons 1 (fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else X ((Fintype.equivFin ι).symm b)) :
    Fin (Fintype.card ι + 1) → MvPolynomial ι ℤ) b

open Classical in
private def vanishing_element_tuple {C F ι : Type} [Field C] [Field F] [Fintype ι] (W : ι → C) (x : ι → F) :
    Fin (Fintype.card ι + 1) → F :=
  Fin.cons (1 : F) fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else x ((Fintype.equivFin ι).symm b)

private theorem coordinate_polynomial_eval {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (b : Fin (Fintype.card ι + 1)) : aeval x (vanishing_polynomial_coefficient W b) = vanishing_element_tuple W x b := by
  classical
  induction b using Fin.cases with
  | zero => simp [vanishing_polynomial_coefficient, vanishing_element_tuple]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [vanishing_polynomial_coefficient, vanishing_element_tuple, h]

private theorem vanishing_tuple_self_eq {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C) :
    vanishing_element_tuple W W = cons_one_nonzero_or_one W := by
  classical
  funext b
  induction b using Fin.cases with
  | zero => simp [vanishing_element_tuple, cons_one_nonzero_or_one]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [vanishing_element_tuple, cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, h]

private theorem aeval_gen_eq_aeval {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) : ((aeval (pad_with_one W) Q : gen W) : C) = aeval (cons_one_nonzero_or_one W) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => simp [hp, pad_with_one]

private theorem bind_vanishing_polynomial_aeval {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval x (bind₁ (vanishing_polynomial_coefficient W) Q) = aeval (vanishing_element_tuple W x) Q := by
  rw [aeval_bind₁]
  exact congrArg (fun v => aeval v Q) (funext fun b => coordinate_polynomial_eval W x b)

private theorem bind_vanishing_polynomial_at_W {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval W (bind₁ (vanishing_polynomial_coefficient W) Q) = ((aeval (pad_with_one W) Q : gen W) : C) := by
  rw [bind_vanishing_polynomial_aeval, vanishing_tuple_self_eq, aeval_gen_eq_aeval]

private theorem ring_hom_preserves_zero_schanuel_main_existence {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [pointed_stalk_hom.val, dif_pos (zero_mem z.A)]
  exact map_zero z.φ

private theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  exact ⟨a, b, (bounded_poly_closure_properties_holds _ ℤ _ _ a a).1 h ha, (bounded_poly_closure_properties_holds _ ℤ _ _ b b).1 h hb, corollary_Q, hab⟩

private theorem monotone_in_exponent_perturbed_variable_systems {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g w x) : bounded_dependence_with_constant g' w x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩ := hx
  exact ⟨H, h_alg_indep_apply, (bounded_poly_closure_properties_holds _ ℤ _ _ H H).1 h h_second_component_16, h_def_eq⟩

theorem height_bound_main_theorem_schanuel_main_existence {G : ℕ → ℕ} (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (S : number_field_setup) (g : ℕ)
    (θ : S.k) (hS : S.setup_satisfies_conditions g θ) (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C)
    (hN : 0 < N) (is_homogeneous_2 : ∀ i, bounded_algebraic_dependence g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.base_point_condition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j) (fun l => y (j, l)) D = n j • w D i)
    (h_threshold : ∀ D, determinant_height_bound w D → D = 0) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hT₀ : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => tree_eval θ lam y t)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (fun t : T₀ => tree_eval θ lam y t) (tree_eval θ lam y i)) :
    ∃ h : MvPolynomial (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ, bounded_height_number_field_structure (G^[90] m) h ∧
      aeval (tree_eval θ lam y) h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), structure_equivalence_under_substitution (tree_eval θ lam y) x →
      aeval x h ≠ 0 → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, dominant_coordinate_at_place S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G^[90] m * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G^[90] (m + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨-, -, -, hmono, h_growth_2, -⟩ := growth_hierarchy_axioms_holds G h_bounded_3
  obtain ⟨hL, -, h_meromorphic_entries, -, -, -, -, h_diff_implies_strict, h_le_hi⟩ := hT
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  have hθ : IntermediateField.adjoin ℚ {θ} = ⊤ := hD.1
  set W := tree_eval θ lam y with h_span
  have exponential_inverse_for_level_two : m + 2 ≤ G m := by
    have h1 : m + 2 ≤ (m + 2) ^ (m + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (h_bounded_3.2 m)
  set m₁ := G m with m1_def
  have h_destruct : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m₁ := by omega
  have h_represent : g ≤ m₁ := by omega
  have hsz₁ : ∀ i, bounded_dependence_with_constant m₁ (fun t : T₀ => W t) (W i) := fun i => by
    obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩ := log_height_upper_bound_height_bounds_and_monotonicity i
    exact ⟨H, h_alg_indep_apply, (bounded_poly_closure_properties_holds _ ℤ _ _ H H).1 (by omega) h_second_component_16, h_def_eq⟩
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i) :=
    fun i => algebraic_independent_adjoin_algebraic hind (log_height_upper_bound_height_bounds_and_monotonicity i)
  obtain ⟨shift_deriv, h_matrix_identity_2⟩ := exists_map_global W T₀ hind halg
  set P := pair_instance_from_basis W shift_deriv with h_p_def_3
  have theta_in_nonunits : pair_good_condition (G m₁) P (index_map_x T₀) := height_bound_for_independent_family hL h_bounded_3 W T₀ shift_deriv m₁ h_destruct hind hsz₁
  set j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨J, j_squared_eq_neg_one, h_indep_subset_2⟩ := schanuel_main_existence S g θ hθ C N p n o y lam w hy h_threshold T₀ hT₀ hind halg shift_deriv j₀
  set f : Fin (T₀.card + 1) → P.K := fun s => cross_product_symmetry S θ lam y hθ n o j₀ shift_deriv (J s) with hf_def
  obtain ⟨hQf, h_good_sequence⟩ := main_approximation_theorem_schanuel_main_existence hL h_bounded_3 S g θ hS hθ C N p n o y lam is_homogeneous_2
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m₁ h_represent h_destruct T₀ hind hsz₁ shift_deriv h_matrix_identity_2 j₀ (J 0) j_squared_eq_neg_one
  obtain ⟨B, h_decomp_bound, card_b_le_g, hB, h_extra_15, pos_log_bound⟩ := height_bound_via_derivations_schanuel_main_existence hL h_bounded_3 S g θ hS hθ C N p n o y lam w is_homogeneous_2 hy m₁ h_represent
    h_destruct T₀ hind hsz₁ shift_deriv h_matrix_identity_2 j₀ J
  set g₂ := G^[20] m₁ with g2_def_eq
  set g' := 2 * G g₂ with h_g_def
  have hle : ∀ i j b, i ≤ j → G^[i] b ≤ G^[j] b := fun i j b hij => hmono i j b b hij le_rfl
  have h_g_le_g2 : G m₁ ≤ g₂ := hle 1 20 m₁ (by norm_num)
  have h_m_le_gm : m₁ ≤ G m₁ := hle 0 1 m₁ (by norm_num)
  have g2_exceeds_bound : g₂ ≤ G g₂ := hle 0 1 g₂ (by norm_num)
  have h_g_le_g_prime : G g₂ ≤ g' := by omega
  have h_degree_le : g' ≤ G g' := hle 0 1 g' (by norm_num)
  have wronskian_valuation_bounds_2 : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (h_bounded_3.2 b)
  have h_deriv_ge_two : 2 ≤ g' := by have := wronskian_valuation_bounds_2 g₂; omega
  obtain ⟨pp, q, hpq, h_def_eq⟩ := h_diff_implies_strict g₂ P (index_map_x T₀) f (pair_bound_monotone h_g_le_g2 theta_in_nonunits) h_indep_subset_2 fun i => hQf (J i)
  have card_b_le_gp : Fintype.card B ≤ g' := by
    rw [Fintype.card_coe]; exact card_b_le_g.trans (g2_exceeds_bound.trans h_g_le_g_prime)
  obtain ⟨h_obtain_triple, h_main_result_7, h_extra_hypothesis_4⟩ := h_le_hi g' P (index_map_x T₀) B (fun β => β.1)
    (pair_bound_monotone (h_g_le_g2.trans (g2_exceeds_bound.trans h_g_le_g_prime)) theta_in_nonunits) h_matrix_identity_2 card_b_le_gp
    (fun β i => approx_monotone_in_bound_v2 (by omega) ((hB β.1 β.2).1 i)) fun β => (hB β.1 β.2).2
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin T₀.card, y := P.x ∘ index_map_x T₀, indep := theta_in_nonunits.2.1 }
  set g₃ := G^[4] g' with g3_def
  set 𝒢 : Finset P.K := h_obtain_triple ∪ h_decomp_bound ∪ Finset.univ.image f ∪ {(f 0)⁻¹} with h_gset_def
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := j_squared_eq_neg_one
  have h_card_avoidance : Field.bounded_family_operations g₃ E.y 𝒢 := by
    have g_prime_le_g3 : G g' ≤ g₃ := hle 1 4 g' (by norm_num)
    refine ⟨?_, ?_⟩
    · have hc1 : 𝒢.card ≤ ((h_obtain_triple.card + h_decomp_bound.card) + (Finset.univ.image f).card) + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
      have hi : (Finset.univ.image f).card ≤ T₀.card + 1 := Finset.card_image_le.trans (by simp)
      have h_card_bound_2 : T₀.card ≤ Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) :=
        Finset.card_le_univ T₀
      have ha : h_obtain_triple.card ≤ G^[1] g' := h_main_result_7.1
      have hb : h_decomp_bound.card ≤ G^[1] g' := h_extra_15.1.trans (g2_exceeds_bound.trans (h_g_le_g_prime.trans h_degree_le))
      have hc : (Finset.univ.image f).card ≤ G^[2] g' :=
        hi.trans ((by omega : T₀.card + 1 ≤ g₂).trans (g2_exceeds_bound.trans (h_g_le_g_prime.trans (h_degree_le.trans (hle 1 2 g' (by norm_num))))))
      have s1 := (h_growth_2 1 g' _ _ ha hb).1
      have s2 := (h_growth_2 2 g' _ _ s1 hc).1
      have h3 : 1 ≤ G^[3] g' := by
        have := wronskian_valuation_bounds_2 (G^[2] g'); rwa [← Function.iterate_succ_apply' G] at this
      have main_theorem_chain_2_main_implication_chains := (h_growth_2 3 g' _ _ s2 h3).1
      exact hc1.trans main_theorem_chain_2_main_implication_chains
    · intro t ht
      rw [h_gset_def] at ht
      rcases Finset.mem_union.1 ht with ht | ht
      · rcases Finset.mem_union.1 ht with ht | ht
        · rcases Finset.mem_union.1 ht with ht | ht
          · exact monotone_in_exponent_perturbed_variable_systems g_prime_le_g3 (h_main_result_7.2 t ht)
          · exact monotone_in_exponent_perturbed_variable_systems ((g2_exceeds_bound.trans (h_g_le_g_prime.trans h_degree_le)).trans g_prime_le_g3) (h_extra_15.2 t ht)
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
          exact monotone_in_exponent_perturbed_variable_systems ((g2_exceeds_bound.trans (h_g_le_g_prime.trans h_degree_le)).trans g_prime_le_g3) (h_good_sequence (J s))
      · rw [Finset.mem_singleton.1 ht]
        have h := ((hL.1 E g₂ (f 0) (f 0) (h_good_sequence (J 0)) (h_good_sequence (J 0))).2.2.2.1)
        exact monotone_in_exponent_perturbed_variable_systems ((h_g_le_g_prime.trans h_degree_le).trans g_prime_le_g3) h
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation g₃ P.x := by
    have h_m1_le_g3 : m₁ ≤ g₃ := (hle 0 1 m₁ (by norm_num)).trans (h_g_le_g2.trans (g2_exceeds_bound.trans (h_g_le_g_prime.trans
      (hle 0 4 g' (by norm_num)))))
    have field_descent_to_valuation : G m₁ ≤ g₃ := h_g_le_g2.trans (g2_exceeds_bound.trans (h_g_le_g_prime.trans (hle 0 4 g' (by norm_num))))
    refine ⟨?_, ?_, fun l => monotone_in_exponent_perturbed_variable_systems field_descent_to_valuation (theta_in_nonunits.2.2.1 l)⟩
    · show Fintype.card (Fin T₀.card) ≤ g₃
      rw [Fintype.card_fin]
      exact (Finset.card_le_univ T₀).trans ((by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕
        (Fin N × Fin (S.r + 1)))) ≤ m₁).trans h_m1_le_g3)
    · show Fintype.card (Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)) ≤ g₃
      rw [Fintype.card_fin]
      exact (by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₁).trans h_m1_le_g3
  obtain ⟨h₁, hb₁, special_eigenvector_2, existence_special_eigenvector⟩ := h_meromorphic_entries E g₃ (Fin (P.M + 1)) P.x 𝒢 weighted_monomial_function P.adjoin_eq_top_4 h_card_avoidance
  obtain ⟨restricted_subring_mem, hQb, h_nonvanishing_8, nonvanishing_poly⟩ := existence_nonvanishing_polynomial_schanuel_main_existence h_bounded_3 (G g') (Fin T₀.card)
  set h' : MvPolynomial (Fin (P.M + 1)) ℤ :=
    h₁ * (if q = 0 then 1 else pp 0) * rename (τ := Fin (P.M + 1)) (index_map_x T₀) restricted_subring_mem
    with h_map_def
  refine ⟨bind₁ (vanishing_polynomial_coefficient W) h', ?_, ?_, ?_⟩
  ·
    have it : ∀ i j, G^[i] (G^[j] m) = G^[i + j] m := fun i j => (Function.iterate_add_apply G i j m).symm
    have term_swqmic : g₂ = G^[21] m := it 20 1
    have h_g_iterate : G g₂ = G^[22] m := by rw [term_swqmic, ← Function.iterate_succ_apply' G]
    have g_le_iterate_2 : g' ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (h_growth_2 22 m (G g₂) (G g₂) h_g_iterate.le h_g_iterate.le).1
      rw [h_g_def]; omega
    have h_g_le_iterate : G g' ≤ G^[24] m := (h_growth_2 23 m g' g' g_le_iterate_2 g_le_iterate_2).2.2.2.2.2
    have h_iterate_le_3 : g₃ ≤ G^[27] m := (hmono 4 4 _ _ le_rfl g_le_iterate_2).trans (it 4 23).le
    have h_g3_bound : G g₃ ≤ G^[28] m := (h_growth_2 27 m g₃ g₃ h_iterate_le_3 h_iterate_le_3).2.2.2.2.2
    have preservation : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G^[24] m :=
      hcard.trans (hle 0 24 m (by norm_num))
    have prime_le_pb : G^[3] (G g' + Fintype.card (Fin T₀.card)) ≤ G^[28] m := by
      have hc : Fintype.card (Fin T₀.card) ≤ G^[24] m := by
        rw [Fintype.card_fin]; exact (Finset.card_le_univ T₀).trans preservation
      have := (h_growth_2 24 m _ _ h_g_le_iterate hc).1
      exact (hmono 3 3 _ _ le_rfl this).trans (it 3 25).le
    have hpp : G g₂ ≤ G^[28] m := h_g_iterate.le.trans (hle 22 28 m (by norm_num))
    have hb1 : bounded_height_number_field_structure (G^[28] m) h₁ := (bounded_poly_closure_properties_holds _ ℤ _ _ h₁ h₁).1 h_g3_bound hb₁
    have hb2 : bounded_height_number_field_structure (G^[28] m) (if q = 0 then 1 else pp 0) := by
      split_ifs
      · have h1 := (bounded_poly_closure_properties_holds (Fin (P.M + 1)) ℤ (G^[28] m) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using h1
      · exact (bounded_poly_closure_properties_holds _ ℤ _ _ (pp 0) (pp 0)).1 hpp (hpq 0).1
    have h_growth_bound_17 : bounded_height_number_field_structure (G^[28] m) (rename (τ := Fin (P.M + 1)) (index_map_x T₀) restricted_subring_mem) :=
      (bounded_poly_closure_properties_holds _ _ _ 0 restricted_subring_mem restricted_subring_mem).2.2.2.2.2.2.2.2.2.1 ((bounded_poly_closure_properties_holds _ ℤ _ _ restricted_subring_mem restricted_subring_mem).1 prime_le_pb hQb) _
    have H_product_rule : bounded_height_number_field_structure (G^[28] m + G^[28] m + G^[28] m) h' :=
      (bounded_poly_closure_properties_holds _ ℤ _ _ _ _).2.2.2.2.2.2.1 ((bounded_poly_closure_properties_holds _ ℤ _ _ _ _).2.2.2.2.2.2.1 hb1 hb2) h_growth_bound_17
    have hcp : ∀ b, bounded_height_number_field_structure 1 (vanishing_polynomial_coefficient W b) := by
      intro b
      induction b using Fin.cases with
      | zero =>
        have h1 := (bounded_poly_closure_properties_holds (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
          (by norm_num)
        simpa [vanishing_polynomial_coefficient] using h1
      | succ b =>
        simp only [vanishing_polynomial_coefficient, Fin.cons_succ]
        split_ifs
        · have h1 := (bounded_poly_closure_properties_holds (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
            (by norm_num)
          simpa using h1
        · exact (bounded_poly_closure_properties_holds (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.1 _
    have h_alg_indep_b := (bounded_poly_closure_properties_holds _ _ _ 1 h' h').2.2.2.2.2.2.2.2.2.2.2.1 H_product_rule (vanishing_polynomial_coefficient W) hcp
    refine (bounded_poly_closure_properties_holds _ ℤ _ _ (bind₁ (vanishing_polynomial_coefficient W) h') (bind₁ (vanishing_polynomial_coefficient W) h')).1 ?_ h_alg_indep_b
    have s1 := (h_growth_2 28 m _ _ le_rfl le_rfl).1
    have s2 := (h_growth_2 29 m _ _ s1 (hle 28 29 m (by norm_num))).1
    have main_theorem_chain_2_main_implication_chains := (h_growth_2 30 m _ _ s2 s2).1
    rw [mul_one]
    exact main_theorem_chain_2_main_implication_chains.trans (hle 31 90 m (by norm_num))
  ·
    have hxW : aeval P.x h' ≠ 0 := by
      simp only [h_map_def, map_mul]
      refine mul_ne_zero (mul_ne_zero special_eigenvector_2 ?_) ?_
      · split_ifs with hq
        · simp
        · rw [← (hpq 0).2]; exact mul_ne_zero hq rational_in_zmultiples_implies_zero
      · exact fun h0 => nonvanishing_poly (P.x ∘ index_map_x T₀) theta_in_nonunits.2.1 ((aeval_rename _ _ _).symm.trans h0)
    exact fun h0 => hxW (Subtype.ext ((bind_vanishing_polynomial_at_W W h').symm.trans h0))
  · intro F _ _ x hx hxh T hTi
    set x' : Fin (P.M + 1) → F := vanishing_element_tuple W x with x_prime_def_2
    have hspec : structure_equivalence_under_substitution P.x x' := fun Q hQ => by
      have h1 : aeval W (bind₁ (vanishing_polynomial_coefficient W) Q) = 0 :=
        (bind_vanishing_polynomial_at_W W Q).trans (by rw [show (aeval (pad_with_one W) Q : gen W) = 0 from hQ]; rfl)
      exact (bind_vanishing_polynomial_aeval W x Q).symm.trans (hx _ h1)
    replace hxh : aeval x' h' ≠ 0 := fun h0 => hxh ((bind_vanishing_polynomial_aeval W x h').trans h0)
    simp only [h_map_def, map_mul] at hxh
    have norm_le_one_2 : aeval x' h₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have h_infimum : aeval x' (if q = 0 then 1 else pp 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have obtain_last_component : aeval x' (rename (τ := Fin (P.M + 1)) (index_map_x T₀) restricted_subring_mem) ≠ 0 := right_ne_zero_of_mul hxh
    obtain ⟨z, h_z_mem, hzx⟩ := existence_special_eigenvector F x' hspec norm_le_one_2
    have h_z_in_analytic : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
    have quotient_mk : (fun i => z.val (P.x i)) = x' := funext fun l => (hzx l).2
    have h_aux : ¬ bounded_algebraic_dependence (G g') (x' ∘ index_map_x T₀) :=
      h_nonvanishing_8 (x' ∘ index_map_x T₀) fun h0 => obtain_last_component ((aeval_rename _ _ _).trans h0)
    have h_extra_43 : ∀ e ≤ G g', ¬ bounded_algebraic_dependence e (x' ∘ index_map_x T₀) := fun e he ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩ =>
      h_aux ⟨H, h_alg_indep_apply, (bounded_poly_closure_properties_holds _ ℤ _ _ H H).1 he h_second_component_16, h_def_eq⟩
    have hypothesis_z : (fun i => z.val (P.x (index_map_x T₀ i))) = x' ∘ index_map_x T₀ := funext fun i => (hzx _).2
    have not_algebraic_dependent : ¬ bounded_algebraic_dependence (G g') (fun i => z.val (P.x (index_map_x T₀ i))) := by
      have e : (fun i => z.val (P.x (index_map_x T₀ i))) = x' ∘ index_map_x T₀ := funext fun i => (hzx _).2
      rw [e]; exact h_aux
    have aux_result_2 := (h_extra_hypothesis_4 F z fun t ht => h_z_mem t (by
      rw [h_gset_def]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))).resolve_left not_algebraic_dependent
    have resolve_left_result := (h_def_eq F x' hspec).resolve_left (h_extra_43 _ (hmono 1 1 _ _ le_rfl (g2_exceeds_bound.trans h_g_le_g_prime)))
    have hfA : ∀ s, f s ∈ z.A := fun s => h_z_mem _ (by
      rw [h_gset_def]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ s))))
    have f_inv_in_a : f 0 ∈ z.A := hfA 0
    have inv_f_in_z : (f 0)⁻¹ ∈ z.A := h_z_mem _ (by rw [h_gset_def]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have h_val_nonzero_2 : z.val (f 0) ≠ 0 := (valuation_height_bounds_5.val_inverse_on_A z f_inv_in_a inv_f_in_z rational_in_zmultiples_implies_zero).1
    have hint : ∀ v ∉ T, ∃ j, dominant_coordinate_at_place S.ω.Λ v fun l => z.val (lift_to_away_den S θ lam y j l) := by
      intro v boolean_component_weight
      obtain ⟨j, hj⟩ := hTi v boolean_component_weight
      refine ⟨j, ?_⟩
      convert hj using 2 with l
      by_cases h_w_nonneg : W (some (.inr (j, l))) = 0
      · have hp0 : lift_to_away_den S θ lam y j l = 0 := Subtype.ext h_w_nonneg
        have hx0 := hx (X (some (.inr (j, l)))) (by simpa [aeval_X] using h_w_nonneg)
        rw [aeval_X] at hx0
        rw [hp0, hx0]
        exact ring_hom_preserves_zero_schanuel_main_existence z
      · set b := (Fintype.equivFin (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) (some (.inr (j, l)))).succ
        have hpx : lift_to_away_den S θ lam y j l = pad_with_one W b := Subtype.ext (by simp [b, pad_with_one, cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, h_w_nonneg]; rfl)
        have boolean_component_weight : z.val (lift_to_away_den S θ lam y j l) = x' b := by rw [hpx]; exact (hzx b).2
        rw [boolean_component_weight]
        simp [x_prime_def_2, b, vanishing_element_tuple, h_w_nonneg]
    obtain ⟨a, b, h_def_2⟩ := pos_log_bound F z (fun t ht => h_z_mem t (by
      rw [h_gset_def]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))) h_z_in_analytic ⟨0, h_val_nonzero_2⟩ T hint
    have h_log_height_bound_5 : logHeight x' ≤ G g₂ * (finrank ℚ F + logHeight fun s : Fin (T₀.card + 1) => aeval x' (pp s)) := resolve_left_result
    have cone_witt_cond : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ logHeight fun s => z.val (f s) := by
      by_cases hq : q = 0
      · have h0 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) = 0 := funext fun s =>
          hspec _ (by rw [← (hpq s).2, hq, zero_mul])
        rw [h0, logHeight_zero]
        exact logHeight_nonneg _
      · have hp0 : aeval x' (pp 0) ≠ 0 := by simpa [hq] using h_infimum
        have hrel : ∀ s, aeval x' (pp s) * z.val (f 0) = aeval x' (pp 0) * z.val (f s) := by
          intro s
          have hK : aeval P.x (pp s) * f 0 = aeval P.x (pp 0) * f s := by
            have e1 : q * f s = aeval P.x (pp s) := (hpq s).2
            have e2 : q * f 0 = aeval P.x (pp 0) := (hpq 0).2
            rw [← e1, ← e2, mul_right_comm]
          have h1 := valuation_ring_aeval_property z P.x h_z_in_analytic (pp s)
          have h2 := valuation_ring_aeval_property z P.x h_z_in_analytic (pp 0)
          rw [quotient_mk] at h1 h2
          have h3 := congrArg z.val hK
          rw [z.valuation_preserves_multiplication_algebraic_independence_derivations_2 h1.1 f_inv_in_a, z.valuation_preserves_multiplication_algebraic_independence_derivations_2 h2.1 (hfA s), h1.2, h2.2] at h3
          exact h3
        have aeval_homogeneous_scaling_span_integrality_transcendence : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) =
            (aeval x' (pp 0) / z.val (f 0)) • fun s => z.val (f s) := by
          funext s
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hrel s
        rw [aeval_homogeneous_scaling_span_integrality_transcendence, logHeight_smul_eq_logHeight _ (div_ne_zero hp0 h_val_nonzero_2)]
    have h_height_sum_framework : height_sum_diophantine_approximation_framework_2_2 (fun β : B => z.val ((pair_instance_from_basis W shift_deriv).determinant_ratio (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b ≤
        1 / ((g' : ℝ) + 1) * logHeight x' + G (g' + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
      have := aux_result_2 a b
      rw [quotient_mk] at this
      exact_mod_cast this
    set Hx := logHeight x'
    set partial_sum_of_derivative_norms := logHeight fun s => z.val (f s)
    set dual_pair_separation := height_sum_diophantine_approximation_framework_2_2 (fun β : B => z.val ((pair_instance_from_basis W shift_deriv).determinant_ratio (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b
    set ST := ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
    set D := 1 + Real.log |(discr F : ℝ)|
    set A : ℝ := ((G g₂ : ℕ) : ℝ) with ha_def_2
    set c1 : ℝ := ((G^[20] (m₁ + finrank ℚ F) : ℕ) : ℝ) with c1_def
    set c2 : ℝ := ((G (g' + finrank ℚ F) : ℕ) : ℝ) with c2_def
    set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_diff_def
    have h_height_bound_6 : Hx ≤ A * (d + logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s))) := h_log_height_bound_5
    have h_log_height_bound_14 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ partial_sum_of_derivative_norms := cone_witt_cond
    have h_partial_sum_bound : partial_sum_of_derivative_norms ≤ dual_pair_separation + ST + c1 := h_def_2
    have h_dual_pair_bound : dual_pair_separation ≤ 1 / ((g' : ℝ) + 1) * Hx + c2 * D := h_height_sum_framework
    have h_poly_coeff_nonneg : 0 ≤ A := Nat.cast_nonneg _
    have h_log_height_nonneg_3 : 0 ≤ Hx := logHeight_nonneg _
    have st_nonneg : 0 ≤ ST := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have moller_character_formula : 0 ≤ d := Nat.cast_nonneg _
    have c1_nonneg : 0 ≤ c1 := Nat.cast_nonneg _
    have h_nu_eval : 0 ≤ c2 := Nat.cast_nonneg _
    have g_prime_in_set : (g' : ℝ) = 2 * A := by simp [h_g_def, A]
    have hAε : A * (1 / ((g' : ℝ) + 1)) ≤ 1 / 2 := by
      rw [g_prime_in_set, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h1 : Hx ≤ A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) :=
      h_height_bound_6.trans (mul_le_mul_of_nonneg_left (by linarith [h_log_height_bound_14, h_partial_sum_bound, h_dual_pair_bound]) h_poly_coeff_nonneg)
    have h2 : A * (1 / ((g' : ℝ) + 1) * Hx) ≤ 1 / 2 * Hx := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAε h_log_height_nonneg_3
    have h_remaining_13 : Hx ≤ 2 * A * (d + c2 * D + ST + c1) := by
      have : A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) =
        A * (1 / ((g' : ℝ) + 1) * Hx) + A * (d + c2 * D + ST + c1) := by ring
      nlinarith
    have hypothesis_name : ∀ i, logHeight₁ (x i) ≤ Hx := by
      intro i
      by_cases h_w_nonneg : W i = 0
      · have hx0 := hx (X i) (by simpa [aeval_X] using h_w_nonneg)
        rw [aeval_X] at hx0
        rw [hx0, logHeight₁_zero]
        exact h_log_height_nonneg_3
      · have h := homogeneous_aeval_and_localization.logHeight_one_le_cons_height (fun b => if W ((Fintype.equivFin _).symm b) = 0 then 1
          else x ((Fintype.equivFin _).symm b)) (Fintype.equivFin _ i)
        simp only [Equiv.symm_apply_apply, h_w_nonneg, if_false] at h
        exact h
    set K := Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) with h_k_def_2
    have hsum : ∑ i, logHeight₁ (x i) ≤ K * Hx := by
      calc ∑ i, logHeight₁ (x i) ≤ ∑ _i : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))), Hx :=
            Finset.sum_le_sum fun i _ => hypothesis_name i
        _ = K * Hx := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h_g_iterate : G g₂ = G^[22] m := by
      have e1 : g₂ = G^[21] m := (Function.iterate_add_apply G 20 1 m).symm
      rw [e1, ← Function.iterate_succ_apply' G]
    have h_two_g_le_iter : 2 * G g₂ ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (h_growth_2 22 m _ _ h_g_iterate.le h_g_iterate.le).1
      omega
    have term_hywejd : K ≤ G^[23] m := hcard.trans (hle 0 23 m (by norm_num))
    have h_group_bound : K * (2 * G g₂) ≤ G^[24] m := (h_growth_2 23 m _ _ term_hywejd h_two_g_le_iter).2.1
    have rational_integer_val_bound : K * (2 * G g₂) ≤ G^[90] m := h_group_bound.trans (hle 24 90 m (by norm_num))
    have height_bound_ineq : K * (2 * G g₂) * (finrank ℚ F + G (g' + finrank ℚ F) + G^[20] (m₁ + finrank ℚ F)) ≤
        G^[90] (m + finrank ℚ F) := by
      set tower_function_growth_tower_construction := m + finrank ℚ F with h_place_height_2
      have hmb : m ≤ tower_function_growth_tower_construction := by rw [h_place_height_2]; exact Nat.le_add_right _ _
      have corollary_result : finrank ℚ F ≤ tower_function_growth_tower_construction := by rw [h_place_height_2]; exact Nat.le_add_left _ _
      have valuation_subring_matrix_transfer : K * (2 * G g₂) ≤ G^[24] tower_function_growth_tower_construction := h_group_bound.trans (hmono 24 24 m tower_function_growth_tower_construction le_rfl hmb)
      have h_growth_bound_16 : g' ≤ G^[23] tower_function_growth_tower_construction := (by rw [h_g_def]; exact h_two_g_le_iter : g' ≤ G^[23] m).trans (hmono 23 23 m tower_function_growth_tower_construction le_rfl hmb)
      have hdb : ∀ i, finrank ℚ F ≤ G^[i] tower_function_growth_tower_construction := fun i => hmono 0 i _ _ (Nat.zero_le _) corollary_result
      have s := (h_growth_2 23 tower_function_growth_tower_construction _ _ h_growth_bound_16 (hdb 23)).1
      have h_growth_bound_5 : G (g' + finrank ℚ F) ≤ G^[25] tower_function_growth_tower_construction := (h_growth_2 24 tower_function_growth_tower_construction _ _ s s).2.2.2.2.2
      have tower_mono_bound : m₁ ≤ G^[1] tower_function_growth_tower_construction := hmono 1 1 m tower_function_growth_tower_construction le_rfl hmb
      have s' := (h_growth_2 1 tower_function_growth_tower_construction _ _ tower_mono_bound (hdb 1)).1
      have h_iterate_bound_29 : G^[20] (m₁ + finrank ℚ F) ≤ G^[22] tower_function_growth_tower_construction :=
        (hmono 20 20 _ _ le_rfl s').trans (Function.iterate_add_apply G 20 2 tower_function_growth_tower_construction).symm.le
      have t1 := (h_growth_2 25 tower_function_growth_tower_construction _ _ (hdb 25) h_growth_bound_5).1
      have t2 := (h_growth_2 26 tower_function_growth_tower_construction _ _ t1 (h_iterate_bound_29.trans (hle 22 26 tower_function_growth_tower_construction (by norm_num)))).1
      have bound_on_bind_one_pow_lie_lattice_entry_bounds := (h_growth_2 27 tower_function_growth_tower_construction _ _ (valuation_subring_matrix_transfer.trans (hle 24 27 tower_function_growth_tower_construction (by norm_num))) t2).2.1
      exact bound_on_bind_one_pow_lie_lattice_entry_bounds.trans (hle 28 90 tower_function_growth_tower_construction (by norm_num))
    have r1 : (K : ℝ) * (2 * A) ≤ G^[90] m := by rw [ha_def_2]; exact_mod_cast rational_integer_val_bound
    have r2 : (K : ℝ) * (2 * A) * (d + c2 + c1) ≤ G^[90] (m + finrank ℚ F) := by
      rw [ha_def_2, c1_def, c2_def, h_diff_def]; exact_mod_cast height_bound_ineq
    have hK0 : (0 : ℝ) ≤ K * (2 * A) := by positivity
    calc ∑ i, logHeight₁ (x i) ≤ K * Hx := hsum
      _ ≤ K * (2 * A * (d + c2 * D + ST + c1)) := mul_le_mul_of_nonneg_left h_remaining_13 (Nat.cast_nonneg _)
      _ = (K * (2 * A)) * ST + (K * (2 * A)) * (d + c2 * D + c1) := by ring
      _ ≤ G^[90] m * ST + G^[90] (m + finrank ℚ F) * D := by
        have e1 : (K * (2 * A)) * ST ≤ G^[90] m * ST := mul_le_mul_of_nonneg_right r1 st_nonneg
        have e2 : d + c2 * D + c1 ≤ (d + c2 + c1) * D := by
          have hnn : 0 ≤ (d + c1) * (D - 1) := mul_nonneg (add_nonneg moller_character_formula c1_nonneg) (sub_nonneg.2 hD1)
          have fiber_product_construction : d + c2 * D + c1 = (d + c2 + c1) * D - (d + c1) * (D - 1) := by ring
          rw [fiber_product_construction]; linarith
        have eval_rename_sum_inr_eq_aeval_map : (K * (2 * A)) * (d + c2 * D + c1) ≤ (K * (2 * A)) * ((d + c2 + c1) * D) :=
          mul_le_mul_of_nonneg_left e2 hK0
        have bounded_rational_projection_from_linear_map : (K * (2 * A)) * ((d + c2 + c1) * D) ≤ G^[90] (m + finrank ℚ F) * D := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r2 (by linarith)
        linarith

end valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
