module
public import Proofs.lift_height_bound_props
public import Proofs.coordinate_derivations
public import Proofs.log_height_sum_bound_3
public import Proofs.mv_polynomial_l1_norm
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.bounded_height_number_field_structure.equal_sums_powers_main

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding
open scoped IntermediateField.algebraAdjoinAdjoin

namespace valuation_homomorphism_properties

theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (he : bounded_algebraic_dependence e t) :
    bounded_algebraic_dependence e' t :=
  let ⟨H, hH, hb, hz⟩ := he
  ⟨H, hH, polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {u : K} (hu : u ∈ z.A) :
    z.val u = z.φ ⟨u, hu⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, hu]

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {K F ι : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {u : ι → K} (hu : ∀ i, u i ∈ z.A)
    (c : MvPolynomial ι ℤ) : aeval u c ∈ z.A ∧ z.val (aeval u c) = aeval (fun i => z.val (u i)) c := by
  let u' : ι → z.A := fun i => ⟨u i, hu i⟩
  have h1 : aeval u c = ((aeval u' c : z.A) : K) := (comp_aeval_apply (f := u') z.A.subtype.toIntAlgHom c).symm
  have hm : aeval u c ∈ z.A := h1 ▸ (aeval u' c).2
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hm]
  have h2 : (⟨aeval u c, hm⟩ : z.A) = aeval u' c := Subtype.ext h1
  have h3 : z.φ (aeval u' c) = aeval (fun i => z.φ.toIntAlgHom (u' i)) c := comp_aeval_apply (f := u') z.φ.toIntAlgHom c
  rw [h2, h3]
  exact congrArg (fun v => aeval v c) (funext fun i => (val_agrees_with_phi_height_bound_roth_theorem_2 z (hu i)).symm)

theorem valuation_val_mul {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {u v : K} (hu : u ∈ z.A) (frame_derivative_formula : v ∈ z.A) :
    z.val (u * v) = z.val u * z.val v := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem hu frame_derivative_formula), val_agrees_with_phi_height_bound_roth_theorem_2 z hu, val_agrees_with_phi_height_bound_roth_theorem_2 z frame_derivative_formula, ← map_mul]
  rfl

theorem ring_hom_invertible_nonzero {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {u : K} (hu : u ∈ z.A)
    (hi : u⁻¹ ∈ z.A) (h0 : u ≠ 0) : z.val u ≠ 0 := by
  intro h
  have h1 := valuation_val_mul z hu hi
  rw [mul_inv_cancel₀ h0, val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem, h, zero_mul] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

theorem valuation_zero_at_zero_valuation_residue_field_approximation {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem]
  exact map_zero z.φ

theorem option_equiv_eval_const {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem alg_indep_aeval_nonzero_parametrized_height_bounds_2 {σ K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem constraint_vector {G : ℕ → ℕ} (f_is_additive : has_nat_size.entropy_admissibility G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : pair_good_condition g P T) (hn : P.n + 1 ≤ G g) (hg : g ≤ G g) {r : Fin P.n → P.K}
    (hr : AlgebraicIndependent ℚ r) (hrs : ∀ i, bounded_dependence_with_constant (G g) (P.x ∘ T) (r i)) (b : Fin (P.M + 1)) :
    ∃ H : MvPolynomial (Option (Fin P.n)) ℤ, H ≠ 0 ∧ bounded_height_number_field_structure (G (G g)) H ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) r) H = 0 := by
  let E : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G g) (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_fin]
      exact hn
    · rintro (_ | i)
      · exact eval_vanishes_monotone hg (hP.2.2.1 b)
      · exact hrs i
  have not_indep_x : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    intro h
    have ht := (hr.option_iff_transcendental (P.x b)).1 h
    rw [← IntermediateField.transcendental_adjoin_iff] at ht
    exact ht ((algebraic_independence_implies_algebraicity_height_bounds_valuations_2 P r hr).isAlgebraic (P.x b))
  exact f_is_additive.2.2.1 E (G g) _ _ weighted_monomial_function not_indep_x

end valuation_homomorphism_properties

open valuation_homomorphism_properties in
theorem main_theorem_lift_preserves_height_bound_2 : valuation_homomorphism_properties := by
  classical
  intro G G' hL f_is_additive point root g P T f hP hind hq
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have bound_monotone_exponent : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.lift_iterate_monotone h le_rfl
  have hr1 : 0 < P.r := by
    obtain ⟨j, _⟩ := P.proper
    exact j.pos
  have hm_root : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_g_dominates : g < G^[1] g := hG.lower_tail_sup g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hP.1; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hP.1; omega
  have hg2 : g + P.n * g ≤ G^[2] g := by
    have := hG.entropy_subadditive (i := 1) hn1 h_g_dominates.le
    calc g + P.n * g = (P.n + 1) * g := by ring
      _ ≤ _ := this
  choose a b ha hb corollary_Q hab using hq
  obtain ⟨p, hp⟩ : ∃ p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ,
      ∀ i, p i = a i * ∏ j ∈ Finset.univ.erase i, b j := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : P.K, q = (∏ j, aeval P.x (b j)) / f 0 := ⟨_, rfl⟩
  have cone_witt_cond : ∀ i, q * f i = aeval P.x (p i) := by
    intro i
    rw [hp, hq, map_mul, map_prod, ← hab i,
      ← Finset.mul_prod_erase Finset.univ (fun j => aeval P.x (b j)) (Finset.mem_univ i)]
    ring
  have hpb : ∀ i, bounded_height_number_field_structure (G^[2] g) (p i) := by
    intro i
    rw [hp]
    have h1 := polynomial_l1_norm_height.valuation_mul_ball_containment_transcendence (ha i) (polynomial_l1_norm_height.height_finset_prod_number_field_approximation_and_witt_vectors (Finset.univ.erase i) b fun j _ => hb j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    exact polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hg2 h1
  refine ⟨p, q, fun i => ⟨polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (hL.le (i := 2) le_rfl (by norm_num)) (hpb i), cone_witt_cond i⟩, ?_⟩
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with hr
  let E : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hx : ∀ l, bounded_dependence_with_constant g (P.x ∘ T) (P.x l) := hP.2.2.1
  have hxm : ∀ {e}, g ≤ e → ∀ l, bounded_dependence_with_constant e (P.x ∘ T) (P.x l) := fun he l => eval_vanishes_monotone he (hx l)
  have hrs : ∀ i, bounded_dependence_with_constant (G g) (P.x ∘ T) (r i) := fun i =>
    (f_is_additive.2.1 E g (Fin (P.M + 1))).1 P.x (r i) hx ⟨a i.succ, b i.succ, ha _, hb _, corollary_Q _, hab _⟩
  choose H h_alg_indep_apply h_second_component_24 h_coeff_degree_3 using fun l => constraint_vector f_is_additive hP hn1 h_g_dominates.le hind hrs l
  obtain ⟨R, hR⟩ : ∃ R : Fin (P.M + 1) → Polynomial (MvPolynomial (Fin P.n) ℤ),
      ∀ l, R l = optionEquivLeft ℤ (Fin P.n) (H l) := ⟨_, fun _ => rfl⟩
  have r_nonneg : ∀ l, R l ≠ 0 := fun l => by
    rw [hR]
    exact (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin P.n)).injective).2 (h_alg_indep_apply l)
  have hRb : ∀ l, bounded_univariate_poly_of_mv (G^[2] g) (R l) := fun l => by
    rw [hR]
    exact polynomial_l1_norm_height.g_tightness_option_equiv (h_second_component_24 l)
  have h_basis_ext : ∀ l, aeval r (R l).leadingCoeff ≠ 0 := fun l =>
    alg_indep_aeval_nonzero_parametrized_height_bounds_2 hind (Polynomial.leadingCoeff_ne_zero.2 (r_nonneg l))
  have log_height_rational_bound : ∀ {ι : Type} (w : ι → P.K) (v : P.K), (∀ l, bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (w l)) →
      bounded_rational_expression (G^[2] g) w v → bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) v := fun w v hw frame_derivative_formula =>
    (f_is_additive.2.1 E (G^[2] g) _).1 w v hw frame_derivative_formula
  have hinv : ∀ {ι : Type} (w : ι → P.K) (c : MvPolynomial ι ℤ), bounded_height_number_field_structure (G^[2] g) c →
      (∀ l, bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (w l)) → bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (aeval w c)⁻¹ := by
    intro ι w c hc hw
    have h1 : bounded_height_number_field_structure (G^[2] g) (C 1 : MvPolynomial ι ℤ) := polynomial_l1_norm_height.height_constant_number_field_approximation_and_witt_vectors (by simpa using Nat.one_le_two_pow)
    by_cases h0 : aeval w c = 0
    · rw [h0, inv_zero]
      exact log_height_rational_bound w 0 hw ⟨0, C 1, polynomial_l1_norm_height.zero_polynomial_satisfies_property _, h1, by simp, by simp⟩
    · exact log_height_rational_bound w _ hw ⟨C 1, c, h1, hc, h0, by simp [h0]⟩
  let 𝒢 : Finset P.K := Finset.univ.image r ∪
    insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
  have h_card_avoidance : Field.uniform_measure_bound (G^[3] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have c1 : (Finset.univ.image r).card ≤ P.n := Finset.card_image_le.trans (by simp)
      have c2 : (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹).card ≤ P.M + 1 :=
        Finset.card_image_le.trans (by simp)
      have matrix_divisibility_implies_subspace_preservation := Finset.card_union_le (Finset.univ.image r)
        (insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹))
      have four_element_fin_vector := Finset.card_insert_le (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
      have h1 : P.n + 1 + (P.M + 1) ≤ G^[2] g := hG.c_plus_8_le_C (i := 1) hn1 hM1
      have h2 := bound_monotone_exponent (show 2 ≤ 3 by norm_num)
      change (Finset.univ.image r ∪ insert (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)).card ≤ G^[3] g
      omega
    · intro v frame_derivative_formula
      simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at frame_derivative_formula
      rcases frame_derivative_formula with ⟨i, rfl⟩ | rfl | ⟨l, rfl⟩
      · exact eval_vanishes_monotone (bound_monotone_exponent (by norm_num : 1 ≤ 3)) (hrs i)
      · exact hinv P.x (p 0) (hpb 0) (hxm (bound_monotone_exponent (by norm_num : 0 ≤ 2)))
      · exact hinv r _ ((hRb l).2 _) fun i => eval_vanishes_monotone (bound_monotone_exponent (by norm_num : 1 ≤ 2)) (hrs i)
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G^[3] g) P.x := by
    refine ⟨?_, ?_, hxm (bound_monotone_exponent (by norm_num : 0 ≤ 3))⟩
    · change Fintype.card (Fin P.n) ≤ _
      have := bound_monotone_exponent (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
    · have := bound_monotone_exponent (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
  obtain ⟨h, h_bounded_poly, height_bound_with_discriminant_height_and_lattice_definitions, existence_special_eigenvector⟩ := point E (G^[3] g) (Fin (P.M + 1)) P.x 𝒢 weighted_monomial_function P.adjoin_eq_top_4 h_card_avoidance
  obtain ⟨N, valuation_bound_submodule_2, h_sc_reaches, theta_nonvanishing⟩ := f_is_additive.2.2.2.2.2.2.2.2.1 E (G (G^[3] g)) (Fin (P.M + 1)) P.x T h rfl
    (hxm (bound_monotone_exponent (by norm_num : 0 ≤ 4))) h_bounded_poly height_bound_with_discriminant_height_and_lattice_definitions
  intro F _ _ y hy
  by_cases hyh : aeval y h = 0
  · left
    exact ⟨N, valuation_bound_submodule_2, polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (hL.le (i := 5) le_rfl (by norm_num)) h_sc_reaches, theta_nonvanishing F y hy hyh⟩
  right
  obtain ⟨z, h_z_mem, hzx⟩ := existence_special_eigenvector F y hy hyh
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have r_le_a_prime : ∀ i, r i ∈ z.A := fun i =>
    h_z_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have h_44 : ∀ j, aeval P.x (p j) ∈ z.A ∧ z.val (aeval P.x (p j)) = aeval y (p j) := by
    intro j
    obtain ⟨h1, h2⟩ := valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hxA (p j)
    exact ⟨h1, h2.trans (congrArg (fun v => aeval v (p j)) (funext fun l => (hzx l).2))⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin P.n → F, w = fun i => z.val (r i) := ⟨_, rfl⟩
  have hwq : ∀ i, w i = aeval y (p i.succ) / aeval y (p 0) := by
    intro i
    have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := fun h0 => hind.ne_zero i (by simp [hr, h0])
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← cone_witt_cond, hq, div_mul_cancel₀ _ rational_in_zmultiples_implies_zero]
      exact Finset.prod_ne_zero_iff.2 fun j _ => corollary_Q j
    have h_inv_aeval_mem : (aeval P.x (p 0))⁻¹ ∈ z.A :=
      h_z_mem _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy0 : aeval y (p 0) ≠ 0 := by
      rw [← (h_44 0).2]
      exact ring_hom_invertible_nonzero z (h_44 0).1 h_inv_aeval_mem hp0
    have hrel : r i * aeval P.x (p 0) = aeval P.x (p i.succ) := by
      rw [← cone_witt_cond, ← cone_witt_cond, hr]
      field_simp
    have h1 := valuation_val_mul z (r_le_a_prime i) (h_44 0).1
    rw [hrel, (h_44 0).2, (h_44 i.succ).2] at h1
    rw [hw]
    exact eq_div_of_mul_eq hy0 h1.symm
  set L := logHeight fun j => aeval y (p j) with hessian_def
  have linear_map_diff : ∀ i, ht (w i) ≤ L / finrank ℚ F := by
    intro i
    rw [ht, hwq i, logHeight₁_div_eq_logHeight]
    gcongr
    have h1 : (![aeval y (p i.succ), aeval y (p 0)] : Fin 2 → F) = (fun j => aeval y (p j)) ∘ ![i.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [h1]
    exact logHeight_comp_le _ _
  have bounded_integral_power_and_root : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (w i)) := by
    intro l
    have hermitian_matrix_eq := valuation_commutes_with_aeval_algebraic_independence_derivations_2 z r_le_a_prime (R l).leadingCoeff
    have hci : (aeval r (R l).leadingCoeff)⁻¹ ∈ z.A :=
      h_z_mem _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
    have h_aeval_eq_submodule : aeval w ((R l).coeff (R l).natDegree) ≠ 0 := by
      rw [hw, ← Polynomial.leadingCoeff, ← hermitian_matrix_eq.2]
      exact ring_hom_invertible_nonzero z hermitian_matrix_eq.1 hci (h_basis_ext l)
    have hu : ∀ o : Option (Fin P.n), o.elim (P.x l) r ∈ z.A := by
      rintro (_ | i)
      · exact hxA l
      · exact r_le_a_prime i
    have h0 : z.val (aeval (fun o : Option (Fin P.n) => o.elim (P.x l) r) (H l)) =
        aeval (fun o : Option (Fin P.n) => z.val (o.elim (P.x l) r)) (H l) := (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hu (H l)).2
    rw [h_coeff_degree_3 l, valuation_zero_at_zero_valuation_residue_field_approximation] at h0
    have h_sum_elim_eq_2 : (fun o : Option (Fin P.n) => o.elim (y l) w) = fun o => z.val (o.elim (P.x l) r) := by
      funext o
      cases o <;> simp [(hzx l).2, hw]
    have heval : (R l).eval₂ (aeval w).toRingHom (y l) = 0 := by
      rw [hR, option_equiv_eval_const, h_sum_elim_eq_2, ← h0]
    exact root (G^[2] g) F (Fin P.n) w (y l) (R l) (hRb l) ⟨_, h_aeval_eq_submodule⟩ heval
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have l_pos : 0 ≤ L := logHeight_nonneg _
  have hypothesis_name : ∀ l, logHeight₁ (y l) ≤ (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) := by
    intro l
    have h1 : ∑ i, ht (w i) ≤ P.n * (L / finrank ℚ F) := by
      calc ∑ i, ht (w i) ≤ ∑ _i : Fin P.n, L / finrank ℚ F := Finset.sum_le_sum fun i _ => linear_map_diff i
        _ = P.n * (L / finrank ℚ F) := by simp
    have h2 : ht (y l) ≤ G (G^[2] g) * (1 + P.n * (L / finrank ℚ F)) := (bounded_integral_power_and_root l).trans (by gcongr)
    have opaque_theorem_in_namespace_Y : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]
      field_simp
    have valuation_compat_4 : (0 : ℝ) ≤ G (G^[2] g) := Nat.cast_nonneg _
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
    rw [opaque_theorem_in_namespace_Y]
    calc (finrank ℚ F : ℝ) * ht (y l) ≤ finrank ℚ F * (G (G^[2] g) * (1 + P.n * (L / finrank ℚ F))) := by
          gcongr
      _ = G (G^[2] g) * (finrank ℚ F + P.n * L) := by
          field_simp
      _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg (mul_nonneg valuation_compat_4 quadratic_form_real_part_nonnegativity) hd.le, mul_nonneg valuation_compat_4 l_pos]
  have h_det_norm_lower_bound : (P.M + 1) * ((P.n + 1) * G (G^[2] g)) ≤ G' g := by
    have e1 : (P.n + 1) * G (G^[2] g) ≤ G^[4] g := hG.entropy_subadditive (i := 3) (hn1.trans (bound_monotone_exponent (by norm_num))) le_rfl
    exact hL.le (hG.entropy_subadditive (i := 4) (hM1.trans (bound_monotone_exponent (by norm_num))) e1) (by norm_num)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := log_height_le_sum_log_height_one_height_bounds_valuations y
    _ ≤ ∑ _l : Fin (P.M + 1), (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) :=
        Finset.sum_le_sum fun l _ => hypothesis_name l
    _ = (((P.M + 1) * ((P.n + 1) * G (G^[2] g)) : ℕ) : ℝ) * (finrank ℚ F + L) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ G' g * (finrank ℚ F + L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_det_norm_lower_bound) (by positivity)

end bounded_height_framework.V.bounded_height_number_field_structure.equal_sums_powers_main
