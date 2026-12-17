module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Polynomial

open Classical in
private theorem monomial_map_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_j0_t j₀ t).map f = weierstrass_curve_j0_t j₀ (f t) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;> simp [map_ofNat]

open Classical in
private theorem short_nf_base_change {R S : Type} [Field R] [Field S] [Algebra R S]
    (j₀ : ℤ) : (weierstrass_curve_j0_t j₀ (0 : R)).baseChange S = weierstrass_curve_j0_t j₀ (0 : S) := by
  rw [baseChange, monomial_map_commutes, map_zero]

open Classical in
private theorem discriminant_nonzero_special_j {K : Type} [Field K] [CharZero K] {j₀ : ℤ}
    (hj : j₀ = 0 ∨ j₀ = 1728) : (weierstrass_curve_j0_t j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    simp [weierstrass_curve_j0_t, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem same_x_implies_equal_or_negation {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
  rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 h with hy | hy
  · left
    subst h hy
    rfl
  · right
    subst h hy
    rfl

open Classical in
private theorem char_p_scalar_annihilates {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

open Classical in
private theorem pre_psi_p_separable (hB : p_torsion_product_number_field_valuation_height_bounds_5_3) (hR : division_polynomial_vanishing) {j₀ : ℤ}
    {p : ℕ} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((weierstrass_curve_j0_t j₀ (0 : ℚ)).preΨ p).Separable := by
  have := Fact.mk hp
  set W := weierstrass_curve_j0_t j₀ (0 : ℚ) with hW
  obtain ⟨e, ⟨hinj, -⟩, -⟩ := hB ℚ W p (discriminant_nonzero_special_j hj) (by omega)
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := AlgebraicClosure ℚ
  have : CharZero algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := (RingHom.charZero_iff (algebraMap ℚ algebraic_closure_zmod_p_probabilistic_independence_bounds_2).injective).1 inferInstance
  set f := (W.baseChange algebraic_closure_zmod_p_probabilistic_independence_bounds_2).preΨ p with hf
  have h_map_eval_commute : f = (W.preΨ p).map (algebraMap ℚ algebraic_closure_zmod_p_probabilistic_independence_bounds_2) := map_preΨ _ _ _
  have hp0 : ((p : ℤ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := preΨ_ne_zero _ hp0
  have total_coeff_degree : f.natDegree = (p ^ 2 - 1) / 2 := by
    rw [hf, natDegree_preΨ _ hp0]
    have : ¬ Even (p : ℤ) := by
      rw [Int.not_even_iff_odd]
      exact_mod_cast hodd
    simp [this]
  have hΔ : (W.baseChange algebraic_closure_zmod_p_probabilistic_independence_bounds_2).Δ ≠ 0 := by
    rw [hW, short_nf_base_change]
    exact discriminant_nonzero_special_j hj
  have bounded_integral_power_and_root : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (e v).xRep 0 ∈ f.roots.toFinset := by
    intro v boolean_component_weight
    have kernel_nonzero : e v ≠ 0 := fun h => boolean_component_weight (hinj (h.trans (map_zero e).symm))
    have h_forall_b_y : p • e v = 0 := by rw [← map_nsmul, char_p_scalar_annihilates, map_zero]
    have := (hR algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (W.baseChange algebraic_closure_zmod_p_probabilistic_independence_bounds_2) (e v) p hΔ hodd (by exact_mod_cast hp0) kernel_nonzero).1 h_forall_b_y
    rw [Multiset.mem_toFinset, mem_roots rational_in_zmultiples_implies_zero]
    exact this
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0
  have hs : s.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have last_component : ∀ b ∈ s.image (fun v => (e v).xRep 0),
      (s.filter (fun a => (e a).xRep 0 = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_image.1 hb
    have cons_le_sum_pairs : v ≠ 0 := (Finset.mem_erase.1 boolean_component_weight).1
    have hsub : s.filter (fun a => (e a).xRep 0 = (e v).xRep 0) ⊆ {v, -v} := by
      intro u hu
      obtain ⟨hus, h_tendsto_sum⟩ := Finset.mem_filter.1 hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.1 hus).1
      have kernel_nonzero : ∀ z : Fin 2 → ZMod p, z ≠ 0 → e z ≠ 0 :=
        fun z hz h => hz (hinj (h.trans (map_zero e).symm))
      rcases same_x_implies_equal_or_negation (kernel_nonzero u hu0) (kernel_nonzero v cons_le_sum_pairs) h_tendsto_sum with h | h
      · simp [hinj h]
      · rw [← map_neg] at h
        simp [hinj h]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have h_factorization_8 := Finset.card_le_mul_card_image s 2 last_component
  have h_zero_locus_prop : (s.image (fun v => (e v).xRep 0)).card ≤ f.roots.toFinset.card := by
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_image.1 hb
    exact bounded_integral_power_and_root v (Finset.mem_erase.1 boolean_component_weight).1
  have h1 := Multiset.toFinset_card_le f.roots
  have h2 := card_roots' f
  have heq : f.roots.toFinset.card = f.roots.card := by omega
  have roots_nodup := Multiset.toFinset_card_eq_card_iff_nodup.1 heq
  have hsep := (nodup_roots_iff_of_splits rational_in_zmultiples_implies_zero (IsAlgClosed.splits f)).1 roots_nodup
  rw [h_map_eval_commute] at hsep
  exact (separable_map (algebraMap ℚ algebraic_closure_zmod_p_probabilistic_independence_bounds_2)).1 hsep

open Classical in
private theorem pre_psi_base_change {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (n : ℤ) :
    (weierstrass_curve_j0_t j₀ (0 : K)).preΨ n =
      ((weierstrass_curve_j0_t j₀ (0 : ℚ)).preΨ n).map (algebraMap ℚ K) := by
  rw [← map_preΨ, ← baseChange, short_nf_base_change]

open Classical in
private theorem derivative_nonzero_charZero (hB : p_torsion_product_number_field_valuation_height_bounds_5_3) (hR : division_polynomial_vanishing)
    {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {p : ℕ}
    {P : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) :
    ((weierstrass_curve_j0_t j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 := by
  have kernel_nonzero : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have h_forall_b_y : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hx := (hR K _ P p (discriminant_nonzero_special_j hj) hodd (by exact_mod_cast hp.ne_zero)
    kernel_nonzero).1 h_forall_b_y
  have hsep : ((weierstrass_curve_j0_t j₀ (0 : K)).preΨ p).Separable := by
    rw [pre_psi_base_change]
    exact (pre_psi_p_separable hB hR hj hp h5).map
  exact hsep.eval₂_derivative_ne_zero (RingHom.id K) hx

open Classical in
private noncomputable def weierstrass_torsion_points_set {E : Type} [Field E] {W : WeierstrassCurve E} :
    W.toAffine.Point → Finset E
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem intermediate_field_surj_onto {K : Type} [Field K] (W : WeierstrassCurve K)
    (M : IntermediateField K (AlgebraicClosure K))
    (T : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hT : ∀ z ∈ weierstrass_torsion_points_set T, z ∈ M) :
    ∃ Q : (W.baseChange M).toAffine.Point, Affine.Point.map (W' := W) M.val Q = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hx : x ∈ M := hT x (by simp [weierstrass_torsion_points_set])
    have hy : y ∈ M := hT y (by simp [weierstrass_torsion_points_set])
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩
      ((Affine.baseChange_nonsingular (W := W) (f := M.val) M.val.injective ⟨x, hx⟩
        ⟨y, hy⟩).1 h),
      rfl⟩

open Classical in
private theorem torsion_free_in_with_zero_int {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

open Classical in
private theorem derivative_valuation_one_for_squarefree (hB : p_torsion_product_number_field_valuation_height_bounds_5_3) (hS : valuation_separation_of_torsion)
    {K : Type} [Field K] [NumberField K] {j₀ : ℤ} {p : ℕ}
    {P : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K (6 * p : K) = 1) :
    w.valuation K (((weierstrass_curve_j0_t j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  have kernel_nonzero : P ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne (addOrderOf_zero (G := (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point) ▸ hP)
  have h_forall_b_y : p • P = 0 := by
    rw [← hP]
    exact addOrderOf_nsmul_eq_zero P
  have := Fact.mk hp
  obtain ⟨e, ⟨hinj, -⟩, -⟩ :=
    hB K (weierstrass_curve_j0_t j₀ (0 : K)) p (discriminant_nonzero_special_j hj) (by omega)
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := AlgebraicClosure K
  set S : Finset algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := Finset.univ.biUnion fun v => weierstrass_torsion_points_set (e v)
  set M := IntermediateField.adjoin K (S : Set algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := NumberField.of_module_finite K M
  have hlift : ∀ v, ∃ Q : ((weierstrass_curve_j0_t j₀ (0 : K)).baseChange M).toAffine.Point,
      Affine.Point.map (W' := weierstrass_curve_j0_t j₀ (0 : K)) M.val Q = e v := fun v =>
    intermediate_field_surj_onto _ M (e v) fun z hz =>
      IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hz⟩)
  choose lift hlift using hlift
  have mv_poly_map_injective := Affine.Point.map_injective (W' := weierstrass_curve_j0_t j₀ (0 : K)) M.val
  have h_lift_injective : Function.Injective lift := fun a b h => hinj (by rw [← hlift a, ← hlift b, h])
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).image lift
  have hs : s.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ h_lift_injective, Finset.card_univ]
    simp
  have h_scalar_annihilates : ∀ Q ∈ s, p • Q = 0 := by
    intro Q hQ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    apply mv_poly_map_injective
    rw [map_nsmul, hlift, ← map_nsmul, char_p_scalar_annihilates, map_zero, map_zero]
  obtain ⟨Q, h_q_maximal, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) w.asIdeal
  let w' : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, h_q_maximal.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hQ
  have complex_sign_to_zmod2 : ∀ x : K, w.valuation K x ^ w.asIdeal.ramificationIdx' w'.asIdeal =
      w'.valuation M (algebraMap K M x) := HeightOneSpectrum.valuation_liesOver M w w'
  have he : w.asIdeal.ramificationIdx' w'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot
  have hw' : w'.valuation M (6 * p : M) = 1 := by
    have reduction_coordinate_height_dichotomy := complex_sign_to_zmod2 (6 * p)
    rw [hw, one_pow] at reduction_coordinate_height_dichotomy
    simpa [map_ofNat] using reduction_coordinate_height_dichotomy.symm
  set P' := Affine.Point.map (W' := weierstrass_curve_j0_t j₀ (0 : K)) (Algebra.ofId K M)
    (show ((weierstrass_curve_j0_t j₀ (0 : K)).baseChange K).toAffine.Point from P)
  have h_term :=
    Affine.Point.map_injective (W' := weierstrass_curve_j0_t j₀ (0 : K)) (F := K) (Algebra.ofId K M)
  have p_ne_zero : P' ≠ 0 := fun h => kernel_nonzero (h_term (h.trans (map_zero _).symm))
  have h_p_annihilates : p • P' = 0 := by
    rw [← map_nsmul]
    exact (congrArg _ h_forall_b_y).trans (map_zero _)
  have hψ : ((weierstrass_curve_j0_t j₀ (0 : K)).baseChange M).preΨ p =
      ((weierstrass_curve_j0_t j₀ (0 : K)).preΨ p).map (algebraMap K M) := map_preΨ _ _ _
  have hsep := hS M w' j₀ p
  rw [← short_nf_base_change (R := K)] at hsep
  obtain ⟨-, h2, -⟩ := hsep (s := s) hj hp h5 hw' hs (by convert h_scalar_annihilates) P' P'
    (by convert h_p_annihilates) (by convert h_p_annihilates) p_ne_zero
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl kernel_nonzero
  have hx : P'.xRep 0 = algebraMap K M x := rfl
  rw [hx, hψ, derivative_map, eval_map, eval₂_at_apply, ← complex_sign_to_zmod2] at h2
  exact torsion_free_in_with_zero_int he h2

open Classical in
private theorem main_result_step (hB : p_torsion_product_number_field_valuation_height_bounds_5_3) (hR : division_polynomial_vanishing)
    (hS : valuation_separation_of_torsion) : derivative_nonvanishing_and_valuation := by
  intro K _ _ j₀ p P hj hp h5 hP
  exact ⟨derivative_nonzero_charZero hB hR hj hp h5 hP,
    fun _ w hw _ => derivative_valuation_one_for_squarefree hB hS hj hp h5 hP w hw⟩

open Classical in
theorem main_conclusion_valuation_height_bounds_5_4 : hypothesis_bundle_3 :=
  fun hB hR hS => main_result_step hB hR hS

end valuation_height_bounds_4
