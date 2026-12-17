module

public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve Polynomial

section subalgebra_extension_existence

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem short_nf (t : K) :
    weierstrass_curve_j0_t 1728 t = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t } := by
  simp [weierstrass_curve_j0_t]

omit [CharZero K] in
private theorem short_nf_j0 (t : K) :
    weierstrass_curve_j0_t 0 t = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 } := by
  simp [weierstrass_curve_j0_t]

private noncomputable def variable_change_to_short_nf (W : WeierstrassCurve K) (u : Kˣ) :
    VariableChange K :=
  letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  letI : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  ⟨u, 0, 0, 0⟩ * W.toShortNF

private theorem variable_change_short_nf_result (W : WeierstrassCurve K) (u : Kˣ) :
    variable_change_to_short_nf W u • W =
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -W.c₄ / (48 * (u : K) ^ 4),
        a₆ := -W.c₆ / (864 * (u : K) ^ 6) } := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : K) := invertibleOfNonzero three_ne_zero
  have hs : (W.toShortNF • W).IsShortNF := W.toShortNF_spec
  have hu : W.toShortNF.u = 1 := by
    simp [toShortNF, toCharNeTwoNF, VariableChange.mul_def]
  have h4 : (W.toShortNF • W).c₄ = W.c₄ := by
    rw [variableChange_c₄, hu]; simp
  have reduction_coordinate_height_dichotomy : (W.toShortNF • W).c₆ = W.c₆ := by
    rw [variableChange_c₆, hu]; simp
  have ha4 : (W.toShortNF • W).a₄ = -W.c₄ / 48 := by
    rw [← h4, c₄_of_isShortNF]; field_simp
  have a6_coefficient_formula : (W.toShortNF • W).a₆ = -W.c₆ / 864 := by
    rw [← reduction_coordinate_height_dichotomy, c₆_of_isShortNF]; field_simp
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  rw [variable_change_to_short_nf, mul_smul]
  ext
  · simp [variableChange_a₁]
  · simp [variableChange_a₂, a₂_of_isShortNF]
  · simp [variableChange_a₃]
  · simp only [variableChange_a₄, a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, ha4,
      Units.val_inv_eq_inv_val]
    field_simp
    ring
  · simp only [variableChange_a₆, a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, ha4, a6_coefficient_formula,
      Units.val_inv_eq_inv_val]
    field_simp
    ring

private theorem exists_change_to (W : WeierstrassCurve K) (v : K) (boolean_component_weight : v ^ 4 = W.c₄)
    (cons_le_sum_pairs : v ≠ 0) : ∃ C : VariableChange K, C • W = weierstrass_curve_j0_t 1728 (W.c₆ / v ^ 6) := by
  refine ⟨variable_change_to_short_nf W (Units.mk0 (v / 6) (by simpa using cons_le_sum_pairs)), ?_⟩
  rw [variable_change_short_nf_result, short_nf, ← boolean_component_weight]
  simp only [Units.val_mk0]
  congr 1 <;> field_simp <;> ring

private theorem exists_change_to_j0 (W : WeierstrassCurve K) (v : K) (boolean_component_weight : v ^ 6 = W.c₆)
    (cons_le_sum_pairs : v ≠ 0) : ∃ C : VariableChange K, C • W = weierstrass_curve_j0_t 0 (W.c₄ / v ^ 4) := by
  refine ⟨variable_change_to_short_nf W (Units.mk0 (v / 6) (by simpa using cons_le_sum_pairs)), ?_⟩
  rw [variable_change_short_nf_result, short_nf_j0, ← boolean_component_weight]
  simp only [Units.val_mk0]
  congr 1 <;> field_simp <;> ring

end subalgebra_extension_existence

section ramification_filtration

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_of_natural_le_one_valuation_height_bounds_5 (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) :
    w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

private theorem valuation_six_eq_one_implies_1728_eq_one (w : HeightOneSpectrum (𝓞 L)) (reduction_coordinate_height_dichotomy : w.valuation L 6 = 1) :
    w.valuation L 1728 = 1 := by
  have h_two_pow_bound := valuation_of_natural_le_one_valuation_height_bounds_5 w 2
  have h_val_bound_8 := valuation_of_natural_le_one_valuation_height_bounds_5 w 3
  have h23 : w.valuation L (2 : ℕ) * w.valuation L (3 : ℕ) = 1 := by
    rw [← map_mul, ← reduction_coordinate_height_dichotomy]; norm_num
  have h2 : w.valuation L (2 : ℕ) = 1 :=
    le_antisymm h_two_pow_bound (h23 ▸ mul_le_of_le_one_right' h_val_bound_8)
  have h3 : w.valuation L (3 : ℕ) = 1 := by rw [h2, one_mul] at h23; exact h23
  have : (1728 : L) = (2 : ℕ) ^ 6 * (3 : ℕ) ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, h2, h3, one_pow, one_pow, one_mul]

private theorem j_minus_1728_valuation_bound_valuation_height_bounds_5_3 (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (hΔ : W.Δ ≠ 0) (hc : W.c₄ ≠ 0) (reduction_coordinate_height_dichotomy : w.valuation L 6 = 1)
    (hj : w.valuation L (j_invariant_variant W - 1728) < 1) : w.valuation L (W.c₆ ^ 2 / W.c₄ ^ 3) < 1 := by
  have h_1728_ne_zero := valuation_six_eq_one_implies_1728_eq_one w reduction_coordinate_height_dichotomy
  have index_bound : w.valuation L (j_invariant_variant W) = 1 := by
    have : j_invariant_variant W = 1728 + (j_invariant_variant W - 1728) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (h_1728_ne_zero ▸ hj), h_1728_ne_zero]
  have hrel : W.c₆ ^ 2 / W.c₄ ^ 3 = (j_invariant_variant W - 1728) / j_invariant_variant W := by
    have hc3 : W.c₄ ^ 3 ≠ 0 := pow_ne_zero 3 hc
    have := W.c_relation
    simp only [j_invariant_variant]
    field_simp
    linear_combination this
  rw [hrel, map_div₀, index_bound, div_one]
  exact hj

private theorem j_valuation_bound (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (hΔ : W.Δ ≠ 0) (hc : W.c₆ ≠ 0) (reduction_coordinate_height_dichotomy : w.valuation L 6 = 1)
    (hj : w.valuation L (j_invariant_variant W) < 1) : w.valuation L (W.c₄ ^ 3 / W.c₆ ^ 2) < 1 := by
  have h_1728_ne_zero := valuation_six_eq_one_implies_1728_eq_one w reduction_coordinate_height_dichotomy
  have index_bound : w.valuation L (j_invariant_variant W - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (h_1728_ne_zero ▸ hj), h_1728_ne_zero]
  have hrel : W.c₄ ^ 3 / W.c₆ ^ 2 = j_invariant_variant W / (j_invariant_variant W - 1728) := by
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination this
    have kernel_nonzero : W.c₄ ^ 3 - 1728 * W.Δ ≠ 0 := h2 ▸ pow_ne_zero 2 hc
    have hne' : W.c₄ ^ 3 / W.Δ - 1728 ≠ 0 := by
      rw [div_sub' hΔ]
      exact div_ne_zero (by simpa [mul_comm] using kernel_nonzero) hΔ
    simp only [j_invariant_variant]
    rw [h2, eq_div_iff hne', div_mul_eq_mul_div, div_eq_iff kernel_nonzero]
    field_simp
  rw [hrel, map_div₀, index_bound, div_one]
  exact hj

private theorem pow_lt_one_implies_lt_one {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n < 1) : x < 1 := by
  have := hn
  by_contra hx
  exact (not_lt.2 (one_le_pow₀ (not_lt.1 hx))) h

end ramification_filtration

section Torsion

private theorem short_nf_base_change {K A : Type} [Field K] [Field A] [Algebra K A]
    (j₀ : ℤ) : (weierstrass_curve_j0_t j₀ (0 : K)).baseChange A = weierstrass_curve_j0_t j₀ (0 : A) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;> simp [WeierstrassCurve.baseChange, map_ofNat]

private theorem delta_nonzero_at_zero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (0 : K)).Δ ≠ 0 := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem exists_two_torsion_point {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (x : K) (hx : x ^ 3 + W.a₄ * x + W.a₆ = 0)
    (hd : 3 * x ^ 2 + W.a₄ ≠ 0) :
    ∃ P : W.toAffine.Point, P.xRep 0 = x ∧ P ≠ 0 ∧ 2 • P = 0 := by
  have h : W.toAffine.Nonsingular x 0 := by
    rw [Affine.nonsingular_iff', Affine.equation_iff']
    refine ⟨by rw [h1, h2, h3]; linear_combination -hx, Or.inl ?_⟩
    rw [h1, h2]
    exact fun h => hd (by linear_combination -h)
  refine ⟨.some x 0 h, by simp, Affine.Point.some_ne_zero h, ?_⟩
  rw [two_nsmul]
  exact Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, h1, h3])

open Classical in
private theorem two_torsion_points_short_weierstrass {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (x₁ x₂ x₃ : K)
    (hx : ∀ x ∈ [x₁, x₂, x₃], x ^ 3 + W.a₄ * x + W.a₆ = 0 ∧ 3 * x ^ 2 + W.a₄ ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ S : Finset W.toAffine.Point, S.card = 2 ^ 2 ∧ ∀ P ∈ S, 2 • P = 0 := by
  obtain ⟨P₁, e₁, n₁, t₁⟩ := exists_two_torsion_point W h1 h2 h3 x₁ (hx x₁ (by simp)).1
    (hx x₁ (by simp)).2
  obtain ⟨P₂, e₂, n₂, t₂⟩ := exists_two_torsion_point W h1 h2 h3 x₂ (hx x₂ (by simp)).1
    (hx x₂ (by simp)).2
  obtain ⟨P₃, e₃, n₃, t₃⟩ := exists_two_torsion_point W h1 h2 h3 x₃ (hx x₃ (by simp)).1
    (hx x₃ (by simp)).2
  have d : ∀ {P Q : W.toAffine.Point}, P.xRep 0 ≠ Q.xRep 0 → P ≠ Q := fun h e => h (e ▸ rfl)
  have measurable_pair_projections : P₁ ≠ P₂ := d (by rw [e₁, e₂]; exact h12)
  have h_measurable_proj : P₁ ≠ P₃ := d (by rw [e₁, e₃]; exact h13)
  have not_in_lattice : P₂ ≠ P₃ := d (by rw [e₂, e₃]; exact h23)
  have m1 : P₁ ∉ ({P₂, P₃} : Finset W.toAffine.Point) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    obtain h | h := hmem
    exacts [measurable_pair_projections h, h_measurable_proj h]
  have m0 : (0 : W.toAffine.Point) ∉ ({P₁, P₂, P₃} : Finset W.toAffine.Point) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    obtain h | h | h := hmem
    exacts [n₁ h.symm, n₂ h.symm, n₃ h.symm]
  refine ⟨{0, P₁, P₂, P₃}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem m0, Finset.card_insert_of_notMem m1, Finset.card_pair not_in_lattice]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro P (rfl | rfl | rfl | rfl)
    exacts [smul_zero 2, t₁, t₂, t₃]

open Classical in
private theorem p_torsion_points_existence_number_field (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3) {L : Type} [Field L]
    [NumberField L] (j₀ : ℤ) (p : ℕ) (hp : p.Prime) :
    ∃ S : Finset (weierstrass_points_algebraic_closure (weierstrass_curve_j0_t j₀ (0 : L))), S.card = p ^ 2 ∧
      ∀ P ∈ S, p • P = 0 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hW := short_nf_base_change (K := L) (A := AlgebraicClosure L) j₀
    set W := (weierstrass_curve_j0_t j₀ (0 : L)).baseChange (AlgebraicClosure L)
    have h1 : W.a₁ = 0 := by rw [hW]; unfold weierstrass_curve_j0_t; split_ifs <;> rfl
    have h2 : W.a₂ = 0 := by rw [hW]; unfold weierstrass_curve_j0_t; split_ifs <;> rfl
    have h3 : W.a₃ = 0 := by rw [hW]; unfold weierstrass_curve_j0_t; split_ifs <;> rfl
    by_cases hj : j₀ = 1728
    · have h4 : W.a₄ = -27 := by rw [hW]; simp [weierstrass_curve_j0_t, hj]
      have reduction_coordinate_height_dichotomy : W.a₆ = 0 := by rw [hW]; simp [weierstrass_curve_j0_t, hj]
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (27 : AlgebraicClosure L) two_pos
      have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
      refine two_torsion_points_short_weierstrass              W h1 h2 h3 0 r (-r) ?_ hr0.symm ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, h4, reduction_coordinate_height_dichotomy]
        rintro x (h | h | h) <;> rw [h]
        · norm_num
        · refine ⟨by linear_combination r * hr, ?_⟩
          rw [show 3 * r ^ 2 + -27 = (54 : AlgebraicClosure L) by linear_combination 3 * hr]
          norm_num
        · refine ⟨by linear_combination -r * hr, ?_⟩
          rw [show 3 * (-r) ^ 2 + -27 = (54 : AlgebraicClosure L) by linear_combination 3 * hr]
          norm_num
      · simpa using hr0
      · intro h
        exact hr0 (by linear_combination h / 2)
    · have h4 : W.a₄ = 0 := by rw [hW]; simp [weierstrass_curve_j0_t, hj]
      have reduction_coordinate_height_dichotomy : W.a₆ = -54 := by rw [hW]; simp [weierstrass_curve_j0_t, hj]
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (54 : AlgebraicClosure L) three_pos
      obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root
        (C 1 * X ^ 2 + C 1 * X + C 1 : (AlgebraicClosure L)[X])
        (by rw [degree_quadratic one_ne_zero]; simp)
      simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_mul] at hω
      have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
      have h_orthogonal_nilpotent : ω ≠ 0 := by rintro rfl; norm_num at hω
      have h_omega_cubed : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
      have omega_bound : ω ≠ 1 := by rintro rfl; norm_num at hω
      have omega2_eq : ω ^ 2 ≠ 1 := by
        intro h
        have : ω = -2 := by linear_combination hω - h
        rw [this] at h
        norm_num at h
      have h_cross_prod_sq : ω ≠ ω ^ 2 := by
        intro h
        have : ω = -1 / 2 := by linear_combination (hω + h) / 2
        rw [this] at h
        norm_num at h
      refine two_torsion_points_short_weierstrass            W h1 h2 h3 r (ω * r) (ω ^ 2 * r) ?_ ?_ ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, h4, reduction_coordinate_height_dichotomy, zero_mul, add_zero]
        rintro x (h | h | h) <;> rw [h]
        · exact ⟨by linear_combination hr, by simp [hr0]⟩
        · exact ⟨by linear_combination ω ^ 3 * hr + 54 * h_omega_cubed, by simp [hr0, h_orthogonal_nilpotent]⟩
        · exact ⟨by linear_combination ω ^ 6 * hr + 54 * (ω ^ 3 + 1) * h_omega_cubed,
            by simp [hr0, h_orthogonal_nilpotent]⟩
      · intro h
        exact omega_bound (mul_right_cancel₀ hr0 (by rw [one_mul]; exact h)).symm
      · intro h
        exact omega2_eq (mul_right_cancel₀ hr0 (by rw [one_mul]; exact h)).symm
      · intro h
        exact h_cross_prod_sq (mul_right_cancel₀ hr0 h)
  · have h3 : 3 ≤ p := by
      rcases hodd with ⟨k, rfl⟩
      have := hp.two_le
      omega
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨e, ⟨he, -⟩, -⟩ := h_equivariant_perm L (weierstrass_curve_j0_t j₀ (0 : L)) p (delta_nonzero_at_zero j₀) h3
    refine ⟨Finset.univ.image e, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ he, Finset.card_univ]
      simp [ZMod.card]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨a, rfl⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp

open Classical in
private noncomputable def weierstrass_torsion_points_set {K : Type} [Field K]
    {W : WeierstrassCurve K} : W.toAffine.Point → Finset K
  | 0 => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem torsion_points_descend_to_intermediate_field {L E : Type} [Field L] [Field E] [Algebra L E]
    (W : WeierstrassCurve L) (K : IntermediateField L E)
    (S : Finset (W.baseChange E).toAffine.Point) (p : ℕ) (hS : ∀ P ∈ S, p • P = 0)
    (hK : ∀ P ∈ S, ∀ x ∈ weierstrass_torsion_points_set P, x ∈ K) :
    ∃ s : Finset (W.baseChange K).toAffine.Point, s.card = S.card ∧ ∀ P ∈ s, p • P = 0 := by
  have hpre : ∀ P ∈ S, ∃ Q : (W.baseChange K).toAffine.Point,
      Affine.Point.map (W' := W) K.val Q = P := by
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · have hx := hK _ hP x (by simp [weierstrass_torsion_points_set])
      have hy := hK _ hP y (by simp [weierstrass_torsion_points_set])
      exact ⟨.some (⟨x, hx⟩ : K) ⟨y, hy⟩
        ((W.toAffine.baseChange_nonsingular K.val.injective _ _).mp h), rfl⟩
  choose! g hg using hpre
  refine ⟨S.image g, Finset.card_image_of_injOn fun P hP Q hQ h => ?_, ?_⟩
  · rw [← hg P hP, ← hg Q hQ]
    exact congrArg _ h
  · simp only [Finset.mem_image]
    rintro _ ⟨P, hP, rfl⟩
    apply Affine.Point.map_injective (W' := W) K.val
    rw [map_nsmul, hg P hP, hS P hP, map_zero]

end Torsion

section finsupp_weight_filtration

private theorem valuation_preserving_variable_change {L : Type} [Field L] [NumberField L] (W : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (hΔ : W.Δ ≠ 0) (sieve_bound : j₀ = 0 ∨ j₀ = 1728)
    (h4 : j₀ = 1728 → W.c₄ ≠ 0) (reduction_coordinate_height_dichotomy : j₀ = 0 → W.c₆ ≠ 0) (le_self_pow_six : w.valuation L 6 = 1)
    (j_eq_j_prime : w.valuation L (j_invariant_variant W - j₀) < 1) (L' : Type) [Field L'] [NumberField L']
    [Algebra L L'] (v : L') (h_four_le_v : j₀ = 1728 → v ^ 4 = algebraMap L L' W.c₄)
    (valuation_exp_log : j₀ = 0 → v ^ 6 = algebraMap L L' W.c₆) :
    ∃ (w' : HeightOneSpectrum (𝓞 L')) (e : ℕ) (t₀ : L') (C : VariableChange L'),
      0 < e ∧ (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) ∧
      w'.valuation L' t₀ < 1 ∧ C • W.baseChange L' = weierstrass_curve_j0_t j₀ t₀ := by
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L') w.asIdeal
  let w' : HeightOneSpectrum (𝓞 L') :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q.1⟩
  have : w'.asIdeal.LiesOver w.asIdeal := Q.2.2
  have he : 0 < w.asIdeal.ramificationIdx' w'.asIdeal :=
    Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  have complex_sign_to_zmod2 : ∀ x : L, w'.valuation L' (algebraMap L L' x) =
      w.valuation L x ^ w.asIdeal.ramificationIdx' w'.asIdeal :=
    fun x => (HeightOneSpectrum.valuation_liesOver L' w w' x).symm
  have h_c_sq_bound : (W.baseChange L').c₄ = algebraMap L L' W.c₄ := map_c₄ _ _
  have h_c6_eq : (W.baseChange L').c₆ = algebraMap L L' W.c₆ := map_c₆ _ _
  refine ⟨w', w.asIdeal.ramificationIdx' w'.asIdeal, ?_⟩
  rcases sieve_bound with rfl | rfl
  · have hc : W.c₆ ≠ 0 := reduction_coordinate_height_dichotomy rfl
    have boolean_component_weight := valuation_exp_log rfl
    have cons_le_sum_pairs : v ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, map_eq_zero] at boolean_component_weight
      exact hc boolean_component_weight
    obtain ⟨C, hC⟩ := exists_change_to_j0 (W.baseChange L') v (by rw [boolean_component_weight, h_c6_eq]) cons_le_sum_pairs
    refine ⟨_, C, he, complex_sign_to_zmod2, ?_, hC⟩
    apply pow_lt_one_implies_lt_one three_ne_zero
    rw [← map_pow, show ((W.baseChange L').c₄ / v ^ 4) ^ 3 =
      algebraMap L L' (W.c₄ ^ 3 / W.c₆ ^ 2) by rw [h_c_sq_bound, map_div₀, map_pow, map_pow, ← boolean_component_weight]; ring,
      complex_sign_to_zmod2]
    exact pow_lt_one₀ zero_le (j_valuation_bound W w hΔ hc le_self_pow_six (by simpa using j_eq_j_prime)) he.ne'
  · have hc : W.c₄ ≠ 0 := h4 rfl
    have boolean_component_weight := h_four_le_v rfl
    have cons_le_sum_pairs : v ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, map_eq_zero] at boolean_component_weight
      exact hc boolean_component_weight
    obtain ⟨C, hC⟩ := exists_change_to (W.baseChange L') v (by rw [boolean_component_weight, h_c_sq_bound]) cons_le_sum_pairs
    refine ⟨_, C, he, complex_sign_to_zmod2, ?_, hC⟩
    apply pow_lt_one_implies_lt_one two_ne_zero
    rw [← map_pow, show ((W.baseChange L').c₆ / v ^ 6) ^ 2 =
      algebraMap L L' (W.c₆ ^ 2 / W.c₄ ^ 3) by rw [h_c6_eq, map_div₀, map_pow, map_pow, ← boolean_component_weight]; ring,
      complex_sign_to_zmod2]
    exact pow_lt_one₀ zero_le (j_minus_1728_valuation_bound_valuation_height_bounds_5_3 W w hΔ hc le_self_pow_six (by simpa using j_eq_j_prime)) he.ne'

end finsupp_weight_filtration

open Classical in
theorem hypothesis_bundle_2_instance : p_torsion_implies_good_reduction := by
  intro h_equivariant_perm L _ _ W w j₀ p hΔ hp sieve_bound h4 reduction_coordinate_height_dichotomy le_self_pow_six _ j_eq_j_prime
  obtain ⟨S, h_encard_le_card, h_torsion_witness⟩ := p_torsion_points_existence_number_field h_equivariant_perm (L := L) j₀ p hp
  obtain ⟨v, boolean_component_weight⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap L (AlgebraicClosure L) (if j₀ = 1728 then W.c₄ else W.c₆))
    (n := if j₀ = 1728 then 4 else 6) (by split_ifs <;> norm_num)
  let K := IntermediateField.adjoin L
    ((insert v (S.biUnion weierstrass_torsion_points_set) : Finset (AlgebraicClosure L)) : Set (AlgebraicClosure L))
  have : FiniteDimensional L K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K := NumberField.of_module_finite L K
  have hdesc := torsion_points_descend_to_intermediate_field (weierstrass_curve_j0_t j₀ (0 : L)) K S p h_torsion_witness fun P hP x hx =>
    IntermediateField.subset_adjoin L _
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨P, hP, hx⟩)))
  rw [short_nf_base_change] at hdesc
  obtain ⟨s, hscard, h_scalar_annihilates⟩ := hdesc
  have nat_abs_bound : v ∈ K := IntermediateField.subset_adjoin L _ (by simp)
  have bounded_integral_power_and_root : ∀ n (c : L), v ^ n = algebraMap L (AlgebraicClosure L) c →
      (⟨v, nat_abs_bound⟩ : K) ^ n = algebraMap L K c := fun n c h => by
    apply Subtype.ext
    simpa using h
  obtain ⟨w', e, t₀, C, he, complex_sign_to_zmod2, ht, hC⟩ := valuation_preserving_variable_change W w j₀ hΔ sieve_bound h4 reduction_coordinate_height_dichotomy le_self_pow_six j_eq_j_prime K
    ⟨v, nat_abs_bound⟩ (fun h => bounded_integral_power_and_root 4 _ (by simpa [h] using boolean_component_weight))
    (fun h => bounded_integral_power_and_root 6 _ (by simpa [h] using boolean_component_weight))
  exact ⟨K, inferInstance, inferInstance, inferInstance, w', e, t₀, C, s, he, complex_sign_to_zmod2, ht, hC,
    hscard.trans h_encard_le_card, by convert h_scalar_annihilates⟩

end valuation_height_bounds_4
