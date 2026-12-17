import Proofs.transcendence_parametrization
import Proofs.poly_coeff_norm
import Proofs.dehomogenize_weighted_homogeneous

noncomputable section

namespace bounded_height_framework.transcendence_schanuel

open MvPolynomial NumberField Module Height V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation transcendence_height_bounds_2

namespace swap_zero_linear_maps

theorem continuous_linear_map_preserves_condition {N N' : ℕ} (ι : complex_vector_main_multivariable_approximation N' →L[ℂ] complex_vector_main_multivariable_approximation N) {S : Set (complex_vector_main_multivariable_approximation N)} {S' : Set (complex_vector_main_multivariable_approximation N')}
    (hS : ∀ p ∈ S', ι p ∈ S) {L : ℝ} {p q : complex_vector_main_multivariable_approximation N'} (hc : chain_of_boxes S' L p q) : chain_of_boxes S L (ι p) (ι q) := by
  induction hc with
  | refl p c hc0 =>
    rw [map_smul]
    exact .refl _ c hc0
  | step L p X a c hX h_step_cond ha hc0 _ ih =>
    rw [map_smul]
    exact .step L (ι p) (ι ∘ X) a c (ι.differentiable.comp_differentiableOn hX)
      (fun z hz => hS _ (h_step_cond z hz)) ha hc0 ih

theorem continuous_linear_map_transfers_property {N N' : ℕ} (ι : complex_vector_main_multivariable_approximation N' →L[ℂ] complex_vector_main_multivariable_approximation N) {S Δ : Set (complex_vector_main_multivariable_approximation N)}
    {S' Δ' : Set (complex_vector_main_multivariable_approximation N')} (h : separated_set_condition S Δ) (hS : ∀ p ∈ S', ι p ∈ S)
    (hΔ : ∀ p ∈ S', ι p ∈ Δ → p ∈ Δ')
    (hinj : ∀ p ∈ S', ∀ q ∈ S', ∀ c : ℂ, ι q = c • ι p → q = c • p) : separated_set_condition S' Δ' := by
  intro p hp q hq hpq
  rcases h (ι p) (hS p hp) (ι q) (hS q hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, continuous_linear_map_preserves_condition ι hS hL.2⟩ with ⟨c, hc⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨c, hinj p hp q hq c hc⟩
  · exact Or.inr ⟨hΔ p hp h1, hΔ q hq h2⟩

variable {M : ℕ} {K : Type} [Field K]

open Classical in
def swap_zero_eval (b : Fin (M + 1)) (w : Fin (M + 1) → K) {R : Type} [Zero R] (v : Fin (M + 1) → R) :
    Fin (M + 1) → R :=
  fun i => if w i = 0 then 0 else v (Equiv.swap 0 b i)

def residue_extraction_map (b : Fin (M + 1)) (w : Fin (M + 1) → K) : complex_vector_main_multivariable_approximation (M + 1) →L[ℂ] complex_vector_main_multivariable_approximation (M + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := swap_zero_eval b w
      map_add' := fun u v => by
        funext i
        simp only [swap_zero_eval, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext i
        simp only [swap_zero_eval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem swap_zero_coeq (b : Fin (M + 1)) (w : Fin (M + 1) → K) (v : complex_vector_main_multivariable_approximation (M + 1)) :
    residue_extraction_map b w v = swap_zero_eval b w v :=
  rfl

open Classical in
def conditional_value (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Fin (M + 1) → K :=
  fun j => if w (Equiv.swap 0 b j) = 0 then 1 else w (Equiv.swap 0 b j)

variable {b : Fin (M + 1)} {w : Fin (M + 1) → K}

theorem swap_zero_weighted_fill_at_zero (hb : w b = 1) : conditional_value b w 0 = 1 := by
  simp [conditional_value, hb]

theorem x_x_nonzero (j : Fin (M + 1)) : conditional_value b w j ≠ 0 := by
  unfold conditional_value
  split_ifs with h
  exacts [one_ne_zero, h]

theorem swap_zero_eval_recovers_w : swap_zero_eval b w (conditional_value b w) = w := by
  funext i
  by_cases hi : w i = 0 <;> simp [swap_zero_eval, conditional_value, hi]

theorem swap_zero_weighted_fill_entries_in_w (hb : w b = 1) (j : Fin (M + 1)) : ∃ i, conditional_value b w j = w i := by
  by_cases h : w (Equiv.swap 0 b j) = 0
  · exact ⟨b, by simp [conditional_value, h, hb]⟩
  · exact ⟨Equiv.swap 0 b j, by simp [conditional_value, h]⟩

theorem swap_zero_weighted_fill_zero_case (hb : w b = 1) {j : Fin (M + 1)} (hj : w (Equiv.swap 0 b j) = 0) :
    conditional_value b w j = conditional_value b w 0 := by
  simp [conditional_value, hj, hb]

theorem swap_zero_eval_injective (hb : w b ≠ 0) {v : complex_vector_main_multivariable_approximation (M + 1)} (fatou_component : ∀ j, w (Equiv.swap 0 b j) = 0 → v j = v 0)
    (h0 : swap_zero_eval b w v = 0) : v = 0 := by
  have key : ∀ j, w (Equiv.swap 0 b j) ≠ 0 → v j = 0 := fun j hj => by
    have := congrFun h0 (Equiv.swap 0 b j)
    simpa [swap_zero_eval, hj] using this
  have h_val_bound_13 : v 0 = 0 := key 0 (by simpa using hb)
  funext j
  by_cases hj : w (Equiv.swap 0 b j) = 0
  · rw [fatou_component j hj, h_val_bound_13]
    rfl
  · exact key j hj

open Classical in
def submodule_x {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) fun i => if w i = 0 then 0 else X (Equiv.swap 0 b i)) P

theorem dual_to_mvpolynomial_homogeneous {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k) {a : ℕ}
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) a) :
    (submodule_x b w c P).IsHomogeneous a :=
  algebraic_independence_derivations.aeval_preserves_weighted_homogeneity_algebraic_independence_derivations_3 hP fun o => by
    cases o with
    | none => exact isHomogeneous_C _ _
    | some i =>
      simp only [Option.elim]
      split_ifs
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]

theorem homogeneous_poly_aeval {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (b : Fin (M + 1))
    (w : Fin (M + 1) → K) (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (v : Fin (M + 1) → A) :
    aeval v (submodule_x b w c P) = extend_eval_to_K (algebraMap k A c) (swap_zero_eval b w v) P := by
  rw [submodule_x, extend_eval_to_K, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval v), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o with
  | none => simp
  | some i => by_cases hi : w i = 0 <;> simp [swap_zero_eval, hi]


def gen (M g : ℕ) (b : Fin (M + 1)) : Option (Fin (M + 1)) → Fin (polynomial_norm_transformations.dim M g + 1) :=
  fun o => o.elim (polynomial_norm_transformations.top_index M g b (b, 1)) fun i => polynomial_norm_transformations.top_index M g b (i, 0)

theorem aeval_rename_gen {R : Type} [CommRing R] (M g : ℕ) (b : Fin (M + 1))
    (z : Fin (polynomial_norm_transformations.dim M g + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval z (rename (gen M g b) P) =
      extend_eval_to_K (z (polynomial_norm_transformations.top_index M g b (b, 1))) (fun i => z (polynomial_norm_transformations.top_index M g b (i, 0))) P := by
  rw [aeval_rename, extend_eval_to_K]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem rename_gen_preserves_degree (M g : ℕ) (b : Fin (M + 1)) {h : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : main_estimates_and_descent h P) : main_estimates_and_descent h (rename (gen M g b) P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (polynomial_norm_transformations.sum_abs_coeffs_rename_le _ _).trans hP.2⟩

theorem aeval_lift_rename_eq_scaled_eval {F : Type} [Field F] (M g : ℕ) {b : Fin (M + 1)} (θ : F) {y : Fin (M + 1) → F}
    (hb : y b ≠ 0) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval (polynomial_norm_transformations.lift M g b θ y) (rename (gen M g b) P) = extend_eval_to_K θ ((y b)⁻¹ • y) P := by
  rw [aeval_rename_gen]
  congr 1
  · rw [polynomial_norm_transformations.lift_indexed_eval]
    simp [hb]
  · funext i
    rw [polynomial_norm_transformations.lift_indexed_eval]
    simp

theorem valuation_subring_transfer_swap_zero_linear_maps {k : Type} [Field k] [Algebra k K] {g r e N : ℕ} (b : Fin (M + 1))
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} (hB : ∀ j, separated_uniform_bound g e (B j))
    {z : Fin (polynomial_norm_transformations.dim M g + 1) → K} {t : K} {w : Fin (M + 1) → K}
    (hz : ∀ i l, z (polynomial_norm_transformations.top_index M g b (i, l)) = t ^ (l : ℕ) * w i)
    {block_count_with_ceil : Fin r → MvPolynomial (Fin N) k} {x : Fin N → K} (hgx : ∀ j, aeval x (block_count_with_ceil j) = extend_eval_to_K t w (B j))
    (hxz : ∀ c, ∃ i, x c = w i) {O : ValuationSubring K} {tower_bound_intermediate : Fin (polynomial_norm_transformations.dim M g + 1)}
    (hO : ∀ i, z i / z tower_bound_intermediate ∈ O)
    (hoff : ∃ j, O.valuation (aeval (fun i => z i / z tower_bound_intermediate)
      (polynomial_norm_transformations.trace_and_rank_formula M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))) = 1) :
    cone_bound_implication_chain.bounded_evaluation_condition_cone_bound_implication_chain block_count_with_ceil e x O := by
  intro b' hb' _
  obtain ⟨j, hj⟩ := hoff
  obtain ⟨choice_I2_lower_bound, hi1⟩ := hxz b'
  refine ⟨(finProdFinEquiv.symm j).1, ?_⟩
  rw [hi1] at hb' ⊢
  rw [hgx]
  have hw : ∀ i, z (polynomial_norm_transformations.top_index M g b (i, 0)) = w i := fun i => by simpa using hz i 0
  set c := (finProdFinEquiv.symm j).2
  set j' := (finProdFinEquiv.symm j).1
  have total_coeff_degree : (B j').totalDegree ≤ g + 1 := by have := (hB j').2.1; omega
  have e1 : (fun i => z i / z tower_bound_intermediate) = fun i => (z tower_bound_intermediate)⁻¹ ^ (1 : Fin (polynomial_norm_transformations.dim M g + 1) → ℕ) i * z i :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [e1, algebraic_independence_derivations.aeval_scaled_weighted_homogeneous (polynomial_norm_transformations.transformed_poly_homogeneous M g b c (B j') (hB j').1),
    polynomial_norm_transformations.aeval_transformed_poly_eval M g b c (B j') total_coeff_degree z t w hz] at hj
  have key : (z tower_bound_intermediate)⁻¹ ^ (e + 1) * (w c * extend_eval_to_K t w (B j')) =
      w c / z tower_bound_intermediate * ((w choice_I2_lower_bound / z tower_bound_intermediate) ^ e * (extend_eval_to_K t w (B j') / w choice_I2_lower_bound ^ e)) := by
    have h1 : w choice_I2_lower_bound ^ e * (w choice_I2_lower_bound ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb')
    calc (z tower_bound_intermediate)⁻¹ ^ (e + 1) * (w c * extend_eval_to_K t w (B j'))
        = (z tower_bound_intermediate)⁻¹ ^ (e + 1) * (w c * extend_eval_to_K t w (B j')) * (w choice_I2_lower_bound ^ e * (w choice_I2_lower_bound ^ e)⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [key, map_mul, map_mul, map_pow] at hj
  have hp : O.valuation (w c / z tower_bound_intermediate) ≤ 1 := (O.valuation_le_one_iff _).mpr (by rw [← hw]; exact hO _)
  have hq : O.valuation (w choice_I2_lower_bound / z tower_bound_intermediate) ^ e ≤ 1 :=
    pow_le_one' ((O.valuation_le_one_iff (w choice_I2_lower_bound / z tower_bound_intermediate)).mpr (by rw [← hw]; exact hO _)) e
  calc (1 : O.ValueGroup) = _ := hj.symm
    _ ≤ 1 * (1 * O.valuation (extend_eval_to_K t w (B j') / w choice_I2_lower_bound ^ e)) := mul_le_mul' hp (mul_le_mul' hq le_rfl)
    _ = _ := by rw [one_mul, one_mul]

theorem liouville_type_approximation_bound_swap_zero_linear_maps {F : Type} [Field F] [NumberField F] (h_homogeneous_3 : cone_bound_implication_chain.homogeneous_nonvanishing_implies_witness) (h_growth_conditions : main_implication_statement_transcendence_schanuel)
    {g r s e a' t : ℕ} {E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ} {a : Fin s → ℕ}
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} {h : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hE : ∀ i, separated_uniform_bound g (a i) (E i)) (hB : ∀ j, separated_uniform_bound g e (B j)) (hh : separated_uniform_bound t a' h)
    (σ : F →+* ℂ) (θ : F) (hθ : bounded_algebraic_dependence g ![θ])
    (h_house_bound_4 : separated_set_condition (span_set (σ θ) E B) {x | extend_eval_to_K (σ θ) x h = 0}) {y : Fin (M + 1) → F}
    (h_y_witness_2 : ∀ i, extend_eval_to_K θ y (E i) = 0) (h_choose_4 : ∃ j, extend_eval_to_K θ y (B j) ≠ 0) (hyh : extend_eval_to_K θ y h ≠ 0)
    {b : Fin (M + 1)} (hb : y b ≠ 0) {g' : ℕ} (hg' : g + 2 ≤ g') (X : transcendence_data_transcendence_height_bounds_2 (polynomial_norm_transformations.dim M g))
    (h_n_plus_one_x_lt_one : 0 < X.n) (homogeneous_submodule_as_span : val_in_adjoin X.x (polynomial_norm_transformations.lift M g b θ y))
    (hrel : ∀ ρ, main_estimates_and_descent g' ρ → aeval (polynomial_norm_transformations.lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    admits_good_parametrization X fun j : Fin (r * (M + 1)) =>
      polynomial_norm_transformations.trace_and_rank_formula M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1) := by
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (polynomial_norm_transformations.dim M g + 1)) ℤ}, h ≤ g' → main_estimates_and_descent h ρ →
      main_estimates_and_descent g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, polynomial_norm_transformations.lift M g b θ y (polynomial_norm_transformations.top_index M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    polynomial_norm_transformations.lift_indexed_eval M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (polynomial_norm_transformations.top_index M g b (b, 1)) with ht'
  have hx0 : X.x (polynomial_norm_transformations.top_index M g b (b, 0)) = 1 := by rw [polynomial_norm_transformations.maps_b0_to_zero]; exact X.one
  have hx : ∀ i l, X.x (polynomial_norm_transformations.top_index M g b (i, l)) = t' ^ (l : ℕ) * X.x (polynomial_norm_transformations.top_index M g b (i, 0)) := by
    intro i l
    have h := hrel (polynomial_norm_transformations.rel M g b i l) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure hg' (polynomial_norm_transformations.rel_degree_bound M g b i l)) (by
      simp only [polynomial_norm_transformations.rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [polynomial_norm_transformations.rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, h_alg_indep_apply, h_second_component_18, h_exists_h⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => polynomial_norm_transformations.top_index M g b (b, 1)) H)
      (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by omega) ⟨(totalDegree_rename_le _ _).trans h_second_component_18.1, (polynomial_norm_transformations.sum_abs_coeffs_rename_le _ _).trans h_second_component_18.2⟩) (by
        have hc : (polynomial_norm_transformations.lift M g b θ y ∘ fun _ => polynomial_norm_transformations.top_index M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact h_exists_h)
    rw [aeval_rename] at h
    exact polynomial_norm_transformations.root_implies_integral t' H h_alg_indep_apply h
  have bounded_integral_power_and_root : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine polynomial_norm_transformations.root_transfer_to_minpoly_roots t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (polynomial_norm_transformations.top_index M g b (b, 1)) : MvPolynomial (Fin (polynomial_norm_transformations.dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (polynomial_norm_transformations.lift M g b θ y))
      (MvPolynomial.X (polynomial_norm_transformations.top_index M g b (b, 1)) : MvPolynomial (Fin (polynomial_norm_transformations.dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := homogeneous_submodule_as_span _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, bounded_integral_power_and_root⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t'}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {t'}) := ⟨⟩
  let _ : Algebra (IntermediateField.adjoin ℚ {t'}) ℂ := σ'.toRingHom.toAlgebra
  have h_alg_map_in_e : algebraMap (IntermediateField.adjoin ℚ {t'}) X.K (IntermediateField.AdjoinSimple.gen ℚ t') = t' :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ t'
  have h_witness_77 : algebraMap (IntermediateField.adjoin ℚ {t'}) ℂ (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ := hσ'
  have pred_trace : has_transcendence_basis (IntermediateField.adjoin ℚ {t'}) X.K X.n := by
    have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {t'}) := Algebra.IsAlgebraic.of_finite _ _
    exact ⟨X.x ∘ X.T, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (IntermediateField.adjoin ℚ {t'})).mp X.basis⟩
  obtain ⟨v0, cons_le_sum_pairs⟩ : ∃ v0 : Fin (M + 1) → X.K, ∀ i, X.x (polynomial_norm_transformations.top_index M g b (i, 0)) = v0 i :=
    ⟨_, fun _ => rfl⟩
  have hz : ∀ i l, X.x (polynomial_norm_transformations.top_index M g b (i, l)) = t' ^ (l : ℕ) * v0 i := fun i l => by rw [hx, cons_le_sum_pairs]
  have hvb : v0 b = 1 := by rw [← cons_le_sum_pairs, hx0]
  have complex_sign_to_zmod2 : ∀ P, aeval X.x (rename (gen M g b) P) = extend_eval_to_K t' v0 P := fun P => by
    rw [aeval_rename_gen]
    congr 1
    funext i
    exact cons_le_sum_pairs i
  have hlift : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      aeval (polynomial_norm_transformations.lift M g b θ y) (rename (gen M g b) P) = (y b)⁻¹ ^ c * extend_eval_to_K θ y P :=
    fun hP => by rw [aeval_lift_rename_eq_scaled_eval M g θ hb, algebraic_independence_derivations.eval_scaled_weighted_homogeneous hP]
  have h_theta_transformations : ∀ i, extend_eval_to_K t' v0 (E i) = 0 := fun i => by
    rw [← complex_sign_to_zmod2]
    refine hrel _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by omega) (rename_gen_preserves_degree M g b (hE i).2)) ?_
    rw [hlift (hE i).1, h_y_witness_2 i, mul_zero]
  have kernel_nonzero : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      extend_eval_to_K θ y P ≠ 0 → extend_eval_to_K t' v0 P ≠ 0 := fun {c P} hP hP0 h0 => by
    have h1 := homogeneous_submodule_as_span (rename (gen M g b) P) (by rw [complex_sign_to_zmod2]; exact h0)
    rw [hlift hP] at h1
    exact hP0 ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hb)))
  have hadj : IntermediateField.adjoin (IntermediateField.adjoin ℚ {t'}) (Set.range (conditional_value b v0)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hz' : z ∈ IntermediateField.adjoin ℚ (Set.range X.x) := by rw [X.top]; trivial
    refine (IntermediateField.mem_restrictScalars _).mp (IntermediateField.adjoin_le_iff.mpr ?_ hz')
    rintro _ ⟨m, rfl⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (polynomial_norm_transformations.top_index M g b).surjective m
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, hz]
    refine mul_mem (pow_mem ?_ _) ?_
    · rw [← h_alg_map_in_e]
      exact IntermediateField.algebraMap_mem _ _
    · by_cases hi : v0 i = 0
      · rw [hi]
        exact zero_mem _
      · refine IntermediateField.subset_adjoin _ _ ⟨Equiv.swap 0 b i, ?_⟩
        simp [conditional_value, hi]
  let Y : presentation_data_descent_data_frobenius_lifting (IntermediateField.adjoin ℚ {t'}) X.K := ⟨M, conditional_value b v0, swap_zero_weighted_fill_at_zero hvb, x_x_nonzero, hadj⟩
  have group_convolution_form : ∀ P, aeval (conditional_value b v0) (submodule_x b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = extend_eval_to_K t' v0 P :=
    fun P => by
    rw [homogeneous_poly_aeval, h_alg_map_in_e, swap_zero_eval_recovers_w]
  have h_lifting : ∀ P (u : complex_vector_main_multivariable_approximation (M + 1)),
      aeval u (submodule_x b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = extend_eval_to_K (σ θ) (residue_extraction_map b v0 u) P :=
    fun P u => by rw [homogeneous_poly_aeval, h_witness_77, swap_zero_coeq]
  have h_linear_map_3 : ∀ u : complex_vector_main_multivariable_approximation (M + 1), schneider_transcendence_height.specialization_property_schneider_transcendence_height Y u → ∀ j, v0 (Equiv.swap 0 b j) = 0 → u j = u 0 := by
    intro u hu j hj
    have h1 := hu.2
      (MvPolynomial.X j - MvPolynomial.X 0 : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {t'})) 1
      ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)) (by
        simp only [map_sub, aeval_X]
        exact sub_eq_zero.mpr (swap_zero_weighted_fill_zero_case hvb hj))
    simpa [sub_eq_zero] using h1
  have hb1 : v0 b ≠ 0 := by rw [hvb]; exact one_ne_zero
  have separated_set_cond : separated_set_condition {u : complex_vector_main_multivariable_approximation (Y.M + 1) | schneider_transcendence_height.specialization_property_schneider_transcendence_height Y u ∧
      ∃ l, aeval u (submodule_x b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l)) ≠ 0}
      {u | aeval u (submodule_x b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) = 0} := by
    refine continuous_linear_map_transfers_property (residue_extraction_map b v0) h_house_bound_4 ?_ ?_ ?_
    · rintro u ⟨hu, l, hl⟩
      refine ⟨fun h0 => hu.1 (swap_zero_eval_injective hb1 (h_linear_map_3 u hu) h0), fun i => ?_, l, ?_⟩
      · rw [← h_lifting]
        exact hu.2 _ _ (dual_to_mvpolynomial_homogeneous b v0 _ (hE i).1) ((group_convolution_form _).trans (h_theta_transformations i))
      · rwa [← h_lifting]
    · rintro u - hu
      show aeval u _ = 0
      rw [h_lifting]
      exact hu
    · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ c hc
      have h0 := swap_zero_eval_injective (v := q - c • p) hb1
        (fun j hj => by simp only [Pi.sub_apply, Pi.smul_apply, h_linear_map_3 q hq j hj, h_linear_map_3 p hp j hj])
        (by rw [← swap_zero_coeq, map_sub, map_smul, hc, sub_self])
      exact sub_eq_zero.mp h0
  have nonvanishing_log_representation := h_homogeneous_3 (IntermediateField.adjoin ℚ {t'}) X.K Y X.n r e a'
    (fun l => submodule_x b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (submodule_x b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) h_n_plus_one_x_lt_one pred_trace
    (fun l => dual_to_mvpolynomial_homogeneous b v0 _ (hB l).1)
    (by
      obtain ⟨j, hj⟩ := h_choose_4
      exact ⟨j, fun h0 => kernel_nonzero (hB j).1 hj ((group_convolution_form (B j)).symm.trans h0)⟩)
    (dual_to_mvpolynomial_homogeneous b v0 _ hh.1) (fun h0 => kernel_nonzero hh.1 hyh ((group_convolution_form h).symm.trans h0)) separated_set_cond
  exact h_growth_conditions (polynomial_norm_transformations.dim M g) (r * (M + 1)) (M + 1) r e X _ (IntermediateField.adjoin ℚ {t'})
    (fun l => submodule_x b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (conditional_value b v0) h_n_plus_one_x_lt_one nonvanishing_log_representation fun O tower_bound_intermediate destructured_hyp eval_linear_fiber_at_infinity => valuation_subring_transfer_swap_zero_linear_maps b hB hz (fun j => group_convolution_form (B j)) (swap_zero_weighted_fill_entries_in_w hvb)
      destructured_hyp.2.2 eval_linear_fiber_at_infinity

end swap_zero_linear_maps

open swap_zero_linear_maps in
theorem swap_zero_linear_maps : lift_construction := by
  intro _ h_homogeneous_3 h_growth_conditions G G' h_inj_result h_meromorphic_entries g M r s e a' t E a B h hMr hE hB hh F _ _ σ θ hθ h_house_bound_4 y hy hyh
  obtain ⟨hy0, h_y_witness_2, h_choose_4⟩ := hy
  obtain ⟨b, corollary_Q⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := corollary_Q
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have matrix_step_data : bounded_degree_polynomial_system ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => polynomial_norm_transformations.trace_and_rank_formula M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun _ => e + 1) ![] := by
    refine ⟨polynomial_norm_transformations.support_size_decreases g M r hMr, fun j => ⟨polynomial_norm_transformations.transformed_poly_homogeneous _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (polynomial_norm_transformations.transformed_poly_total_degree_bound_polynomial_norm_transformations _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (polynomial_norm_transformations.reencode_preserves_coefficient_norm _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_y_ne_zero_2 : polynomial_norm_transformations.lift M g b (θ : F) y 0 = 1 := by
    rw [← polynomial_norm_transformations.maps_b0_to_zero M g b, polynomial_norm_transformations.lift_indexed_eval]; simp [hb]
  have h_aeval_exists : ∃ j, aeval (polynomial_norm_transformations.lift M g b (θ : F) y)
      (polynomial_norm_transformations.trace_and_rank_formula M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨ring_int_embedding, hj0⟩ := h_choose_4
    refine ⟨finProdFinEquiv (ring_int_embedding, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [polynomial_norm_transformations.aeval_lift_transformed_poly M g b b (θ : F) y (B ring_int_embedding) (hB ring_int_embedding)]
    simp [hb, hj0]
  rcases h_meromorphic_entries ((g + 2) ^ (g + 3)) (polynomial_norm_transformations.dim M g) (r * (M + 1)) _ _ matrix_step_data F
      (polynomial_norm_transformations.lift M g b (θ : F) y) h_y_ne_zero_2 h_aeval_exists with key | ⟨X, h_n_plus_one_x_lt_one, -, homogeneous_submodule_as_span, hrel, hnot⟩
  swap
  · exact absurd (liouville_type_approximation_bound_swap_zero_linear_maps h_homogeneous_3 h_growth_conditions hE hB hh σ (θ : F) hθ h_house_bound_4 h_y_witness_2 h_choose_4 hyh hb hg2 X h_n_plus_one_x_lt_one homogeneous_submodule_as_span hrel) hnot
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := polynomial_norm_transformations.mulHeightBound_le_6912_pow_totalWeight G G' h_inj_result g (finrank ℚ F) hd
  have h_min_spec : G ((g + 2) ^ (g + 3)) ≤ G' g := by
    obtain ⟨⟨hmono, cone_satisfaction⟩, is_match_at⟩ := h_inj_result
    have fiber_product_construction : ∀ x, x ≤ G x := fun x =>
      le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (cone_satisfaction x)
    have h1 : (g + 2) ^ (g + 3) ≤ G (G g) := by
      calc (g + 2) ^ (g + 3) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
            rw [show g + 1 + 2 = g + 3 by omega]
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ G (g + 1) := cone_satisfaction (g + 1)
        _ ≤ G (G g) := hmono (le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2)) |>.trans (cone_satisfaction g))
    have h_nat_degree_bound_2 := hmono.monotone_iterate_of_le_map (fiber_product_construction g)
    calc G ((g + 2) ^ (g + 3)) ≤ G (G (G g)) := hmono h1
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := h_nat_degree_bound_2 (by norm_num)
      _ ≤ G' g := is_match_at g
  have hc := polynomial_norm_transformations.count_scaled g θ B (fun _ => e) hB y b hb h_choose_4
  have h_floor_log_nonneg : 0 ≤ fiber_card (fun j : Fin (r * (M + 1)) => polynomial_norm_transformations.trace_and_rank_formula M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun _ => e + 1) (polynomial_norm_transformations.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (polynomial_norm_transformations.lift M g b (θ : F) y) :=
        polynomial_norm_transformations.lift_log_height_bound M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := add_le_add (mul_le_mul (by exact_mod_cast h_min_spec) hc h_floor_log_nonneg (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by linarith))

end bounded_height_framework.transcendence_schanuel
