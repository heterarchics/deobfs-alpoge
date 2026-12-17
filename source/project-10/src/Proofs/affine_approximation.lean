module
public import Proofs.formal_group_weierstrass

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds WeierstrassCurve Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {E : WeierstrassCurve (ZMod p)}

section Degrees

variable {k L : Type} [Field k] [Field L] [Algebra k L] {V : WeierstrassCurve k}

private lemma affine_point_nonzero_coords (Q : (V.baseChange L).toAffine.Point) :
    Q.xRep 0 ≠ 0 ∨ Q.xRep 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  exact Q.xRep_ne_zero (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])

private lemma approx_degree_uniqueness (h_last_hyp_3 : multiplicative_degree_identity) {ξ : L} (hξ : Transcendental k ξ)
    {Q : (V.baseChange L).toAffine.Point} {N D N' D' : Polynomial k}
    (h : coprime_rational_representation ξ Q N D) (h' : coprime_rational_representation ξ Q N' D') :
    max N.natDegree D.natDegree = max N'.natDegree D'.natDegree := by
  have := h_last_hyp_3 k L ξ ξ (Q.xRep 0) (Q.xRep 1) Polynomial.X 1 N' D' N D hξ isCoprime_one_right
    h'.1 h.1 (affine_point_nonzero_coords Q) (by simp) h'.2 h.2
  simpa using this

private lemma origin_approx_trivial (ξ : L) : coprime_rational_representation ξ (0 : (V.baseChange L).toAffine.Point) 1 0 :=
  ⟨isCoprime_one_left, by simp⟩

private lemma nonzero_point_has_some_rep {Q : (V.baseChange L).toAffine.Point} (hQ : Q ≠ 0) :
    ∃ x y h, Q = Affine.Point.some x y h := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => exact ⟨x, y, h, rfl⟩

private lemma approx_implies_transcendental_coordinate (h_last_hyp_3 : multiplicative_degree_identity) {ξ : L} (hξ : Transcendental k ξ)
    {Q : (V.baseChange L).toAffine.Point} {N D : Polynomial k} (h : coprime_rational_representation ξ Q N D)
    (hpos : 0 < max N.natDegree D.natDegree) :
    ∃ η y hh, Q = Affine.Point.some η y hh ∧ Transcendental k η := by
  by_cases hQ : Q = 0
  · subst hQ
    have := approx_degree_uniqueness h_last_hyp_3 hξ h (origin_approx_trivial ξ)
    simp at this
    omega
  obtain ⟨η, y, hh, rfl⟩ := nonzero_point_has_some_rep hQ
  refine ⟨η, y, hh, rfl, ?_⟩
  rintro ⟨m, hm0, hm⟩
  have h2 : η * Polynomial.aeval ξ D = Polynomial.aeval ξ N := by simpa using h.2
  have := h_last_hyp_3 k L ξ η 0 1 N D m 1 0 1 hξ h.1 isCoprime_one_right isCoprime_one_right
    (Or.inr one_ne_zero) h2 (by simp [hm]) (by simp)
  have hz : m.natDegree * max N.natDegree D.natDegree = 0 := by simpa [eq_comm] using this
  have hm' : m.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hz with h | h
    · exact h
    · omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hm'] at hm hm0
  simp at hm hm0
  exact hm0 hm

end Degrees

private lemma algebraic_closure_under_nonsingular {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hx : IsAlgebraic (ZMod p) x) : IsAlgebraic (ZMod p) y := by
  set L := algebraicClosure (ZMod p) K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  have hm : ∀ a : ZMod p, algebraMap (ZMod p) K a ∈ L := fun a => L.algebraMap_mem a
  let b : L := ⟨algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃,
    add_mem (mul_mem (hm _) hxL) (hm _)⟩
  let c : L := ⟨x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
    algebraMap (ZMod p) K E.a₆, add_mem (add_mem (add_mem (pow_mem hxL 3)
      (mul_mem (hm _) (pow_mem hxL 2))) (mul_mem (hm _) hxL)) (hm _)⟩
  have hq : (X ^ 2 + C b * X - C c : L[X]).Monic := by monicity!
  have hint : IsIntegral L y := by
    refine ⟨_, hq, ?_⟩
    have he := (Affine.equation_iff _ _).mp h.1
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, b, c]
    change y ^ 2 + (algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃) * y -
      (x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
        algebraMap (ZMod p) K E.a₆) = 0
    linear_combination he
  have : IsIntegral (ZMod p) y := isIntegral_trans y hint
  exact this.isAlgebraic

private lemma algebraic_point_in_map_range {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hx : IsAlgebraic (ZMod p) x) :
    Affine.Point.some x y h ∈ (Affine.Point.map (W' := E)
      (algebraicClosure (ZMod p) K).val).range := by
  set L := algebraicClosure (ZMod p) K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr hx
  have hyL : y ∈ L := mem_algebraicClosure_iff.mpr (algebraic_closure_under_nonsingular h hx)
  have h' : (E.baseChange L).toAffine.Nonsingular ⟨x, hxL⟩ ⟨y, hyL⟩ :=
    (Affine.baseChange_nonsingular E L.val.injective _ _).mp h
  exact ⟨Affine.Point.some _ _ h', by rw [Affine.Point.map_some]; rfl⟩

private lemma map_range_implies_algebraic {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hm : Affine.Point.some x y h ∈ (Affine.Point.map (W' := E)
      (algebraicClosure (ZMod p) K).val).range) : IsAlgebraic (ZMod p) x := by
  obtain ⟨Q, hQ⟩ := hm
  cases Q with
  | zero => exact absurd hQ (fun h' => by cases h')
  | some x' y' h' =>
    rw [Affine.Point.map_some, Affine.Point.some.injEq] at hQ
    rw [← hQ.1]
    exact mem_algebraicClosure_iff.mp x'.2

private lemma frobenius_vanishing_implies_algebraic (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p)
    (s : ℤˣ)
    {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y)
    (hT : frobenius_linear_combination E φ s 1 0 (.some x y h) = 0) : IsAlgebraic (ZMod p) x := by
  have hF : Affine.Point.map (W' := E) φ (.some x y h) =
      -((s : ℤ) • Affine.Point.some x y h) := by
    simp only [frobenius_linear_combination, one_smul, zero_smul, add_zero] at hT
    exact eq_neg_of_add_eq_zero_right hT
  have hx : x ^ p = x := by
    have := congrFun (congrArg Affine.Point.xRep hF) 0
    rw [Affine.Point.map_some, Affine.Point.xRep_some, hφ, Affine.Point.xRep_neg] at this
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using this
    · simpa using this
  refine ⟨X ^ p - X, FiniteField.X_pow_card_sub_X_ne_zero _ (Fact.out : p.Prime).one_lt, ?_⟩
  simp [hx]

private lemma construction_additive (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (Q R : (E.baseChange K).toAffine.Point) :
    frobenius_linear_combination E φ i j l (Q + R) =
      frobenius_linear_combination E φ i j l Q + frobenius_linear_combination E φ i j l R := by
  simp only [frobenius_linear_combination, map_add, smul_add]
  abel

private lemma frobenius_eval_negation (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    frobenius_linear_combination E φ i j l (-Q) = -frobenius_linear_combination E φ i j l Q := by
  simp only [frobenius_linear_combination, map_neg, smul_neg]
  abel

private lemma frobenius_eval_double (φ : K →ₐ[ZMod p] K) (s : ℤ) (Q : (E.baseChange K).toAffine.Point) :
    frobenius_linear_combination E φ (2 * s) 2 0 Q =
      frobenius_linear_combination E φ s 1 0 Q + frobenius_linear_combination E φ s 1 0 Q := by
  simp only [frobenius_linear_combination, zero_smul, add_zero, one_smul, two_mul, add_smul, two_zsmul]
  abel

private theorem frobenius_vanishing_card_bound [IsAlgClosed K] (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p)
    (s : ℤˣ)
    (N D : Polynomial (ZMod p)) (h_nonneg_product_9 : ∀ x y h, Transcendental (ZMod p) x →
      coprime_rational_representation x (frobenius_linear_combination E φ s 1 0 (.some x y h)) N D)
    {x y : K} (h : (E.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x)
    (hr : Transcendental (ZMod p) ((frobenius_linear_combination E φ s 1 0 (.some x y h)).xRep 0))
    (kernel_nonzero : frobenius_linear_combination E φ s 1 0 (.some x y h) ≠ 0)
    (h2 : frobenius_linear_combination E φ (2 * s) 2 0 (.some x y h) ≠ 0) :
    Nat.card {T // frobenius_linear_combination E φ s 1 0 T = 0} ≤ max N.natDegree D.natDegree := by
  have hcop : IsCoprime N D := (h_nonneg_product_9 x y h hx).1
  obtain ⟨r, r', hr', psi_not_in_p⟩ := nonzero_point_has_some_rep kernel_nonzero
  have monic_root_height_bound : Transcendental (ZMod p) r := by simpa [psi_not_in_p] using hr
  have key : ∀ T : {T // frobenius_linear_combination E φ s 1 0 T = 0}, ∃ ξ η hh,
      Affine.Point.some x y h + T.1 = Affine.Point.some ξ η hh ∧
        Transcendental (ZMod p) ξ := by
    intro T
    have h_measure_bound : Affine.Point.some x y h + T.1 ≠ 0 := by
      intro h0
      apply kernel_nonzero
      have hT : T.1 = -Affine.Point.some x y h := eq_neg_of_add_eq_zero_right h0
      have h1 := T.2
      rw [hT, frobenius_eval_negation] at h1
      exact neg_eq_zero.mp h1
    obtain ⟨ξ, η, hh, hq⟩ := nonzero_point_has_some_rep h_measure_bound
    refine ⟨ξ, η, hh, hq, fun halg => hx ?_⟩
    have hS1 : Affine.Point.some x y h + T.1 ∈ (Affine.Point.map (W' := E)
        (algebraicClosure (ZMod p) K).val).range := by
      rw [hq]; exact algebraic_point_in_map_range hh halg
    have hS2 : T.1 ∈ (Affine.Point.map (W' := E) (algebraicClosure (ZMod p) K).val).range := by
      obtain ⟨T', hT'⟩ := T
      cases T' with
      | zero => exact zero_mem _
      | some u v boolean_component_weight => exact algebraic_point_in_map_range boolean_component_weight (frobenius_vanishing_implies_algebraic φ hφ s boolean_component_weight hT')
    have hS := sub_mem hS1 hS2
    rw [add_sub_cancel_right] at hS
    exact map_range_implies_algebraic h hS
  choose ξ η hh wronskian_vanishing_membership hξ using key
  set f : K[X] := N.map (algebraMap (ZMod p) K) - C r * D.map (algebraMap (ZMod p) K) with hf_def
  have bounded_integral_power_and_root : ∀ T, f.eval (ξ T) = 0 := by
    intro T
    have h1 := (h_nonneg_product_9 _ _ (hh T) (hξ T)).2
    rw [← wronskian_vanishing_membership T, construction_additive, T.2, add_zero, psi_not_in_p, Affine.Point.xRep_some] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
    simp only [hf_def, eval_sub, eval_mul, eval_C, eval_map_algebraMap]
    rw [← h1, sub_self]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro hf
    have mem_adjoin_inverse_eval : N.map (algebraMap (ZMod p) K) = C r * D.map (algebraMap (ZMod p) K) :=
      sub_eq_zero.mp hf
    by_cases hD : D = 0
    · have hu : IsUnit N := isCoprime_zero_right.mp (hD ▸ hcop)
      rw [hD, Polynomial.map_zero, mul_zero] at mem_adjoin_inverse_eval
      exact hu.ne_zero ((Polynomial.map_eq_zero_iff (algebraMap (ZMod p) K).injective).mp mem_adjoin_inverse_eval)
    · have hc := congrArg (fun q => q.coeff D.natDegree) mem_adjoin_inverse_eval
      simp only [coeff_map, coeff_C_mul] at hc
      have hlc : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hD
      apply monic_root_height_bound
      have norm_inv_two_real_le_one : r = algebraMap (ZMod p) K (N.coeff D.natDegree / D.coeff D.natDegree) := by
        rw [map_div₀, hc, mul_div_assoc, div_self ((_root_.map_ne_zero _).mpr hlc), mul_one]
      rw [norm_inv_two_real_le_one]
      exact isAlgebraic_algebraMap _
  have hinj : Function.Injective ξ := by
    intro T T' hT
    have hx2 : (Affine.Point.some x y h + T.1).xRep = (Affine.Point.some x y h + T'.1).xRep := by
      rw [wronskian_vanishing_membership, wronskian_vanishing_membership, Affine.Point.xRep_some, Affine.Point.xRep_some, hT]
    rcases Affine.Point.xRep_eq_xRep_iff.mp hx2 with h1 | h1
    · exact Subtype.ext (add_left_cancel h1)
    · exfalso
      apply h2
      have h0 : Affine.Point.some x y h + T.1 + (Affine.Point.some x y h + T'.1) = 0 := by
        rw [h1]; exact neg_add_cancel _
      have h3 : Affine.Point.some x y h + Affine.Point.some x y h = -(T.1 + T'.1) :=
        eq_neg_of_add_eq_zero_left (by
          calc _ = Affine.Point.some x y h + T.1 + (Affine.Point.some x y h + T'.1) := by abel
            _ = 0 := h0)
      rw [frobenius_eval_double, ← construction_additive, h3, frobenius_eval_negation, construction_additive, T.2, T'.2, add_zero, neg_zero]
  have hmem : ∀ T, ξ T ∈ f.roots.toFinset := fun T =>
    Multiset.mem_toFinset.mpr ((mem_roots rational_in_zmultiples_implies_zero).mpr (bounded_integral_power_and_root T))
  have hfin : Nat.card {T // frobenius_linear_combination E φ s 1 0 T = 0} ≤ f.natDegree :=
    calc Nat.card {T // frobenius_linear_combination E φ s 1 0 T = 0} ≤ Nat.card f.roots.toFinset :=
          Nat.card_le_card_of_injective (fun T => ⟨ξ T, hmem T⟩)
            (fun T T' hT => hinj (congrArg Subtype.val hT))
      _ = f.roots.toFinset.card := Nat.card_eq_finsetCard _
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := card_roots' f
  have total_coeff_degree : f.natDegree ≤ max N.natDegree D.natDegree :=
    (natDegree_sub_le _ _).trans (max_le_max natDegree_map_le
      ((natDegree_C_mul_le _ _).trans natDegree_map_le))
  omega

section section_start_12

variable {G : Type} [AddCommGroup G] {f : G → ℤ}

private lemma dist_relation_zero (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : f 0 = 0 := by
  have := hf 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma parallelogram_law_implies_f_even (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : G) :
    f (-x) = f x := by
  have := hf 0 x
  simp only [zero_add, zero_sub] at this
  rw [dist_relation_zero hf] at this
  linarith

private lemma parallelogram_law_additive_split (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y)
    (x x' y : G) : f (x + x' + y) - f (x + x' - y) =
      (f (x + y) - f (x - y)) + (f (x' + y) - f (x' - y)) := by
  have j : ∀ a b : G, (f (a + b + y) - f (a + b - y)) + (f (a - b + y) - f (a - b - y)) =
      2 * (f (a + y) - f (a - y)) := by
    intro a b
    have h1 := hf (a + y) b
    have h2 := hf (a - y) b
    rw [show a + y + b = a + b + y by abel, show a + y - b = a - b + y by abel] at h1
    rw [show a - y + b = a + b - y by abel, show a - y - b = a - b - y by abel] at h2
    linarith
  have h1 := j x x'
  have h2 := j x' x
  have h3 : f (-(x - x') + y) - f (-(x - x') - y) = -(f (x - x' + y) - f (x - x' - y)) := by
    rw [show -(x - x') + y = -(x - x' - y) by abel, show -(x - x') - y = -(x - x' + y) by abel,
      parallelogram_law_implies_f_even hf, parallelogram_law_implies_f_even hf]
    ring
  rw [show x' - x = -(x - x') by abel, show x' + x = x + x' by abel] at h2
  linarith

private def parallelogram_law_add_monoid_hom (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : G) :
    G →+ ℤ :=
  AddMonoidHom.mk' (fun x => f (x + y) - f (x - y)) (fun x x' => parallelogram_law_additive_split hf x x' y)

private lemma parallelogram_law_expansion_z3 {F : ℤ × ℤ × ℤ → ℤ}
    (hf : ∀ x y, F (x + y) + F (x - y) = 2 * F x + 2 * F y) (i j l : ℤ) :
    4 * F (i, j, l) = 4 * i ^ 2 * F (1, 0, 0) + 4 * j ^ 2 * F (0, 1, 0) + 4 * l ^ 2 * F (0, 0, 1) +
      2 * i * j * (F (1, 1, 0) - F (1, -1, 0)) + 2 * i * l * (F (1, 0, 1) - F (1, 0, -1)) +
      2 * j * l * (F (0, 1, 1) - F (0, 1, -1)) := by
  set e₁ : ℤ × ℤ × ℤ := (1, 0, 0)
  set e₂ : ℤ × ℤ × ℤ := (0, 1, 0)
  set e₃ : ℤ × ℤ × ℤ := (0, 0, 1)
  set v : ℤ × ℤ × ℤ := (i, j, l)
  have boolean_component_weight : v = i • e₁ + j • e₂ + l • e₃ := by simp [v, e₁, e₂, e₃]
  have val : ∀ x y, parallelogram_law_add_monoid_hom hf y x = F (x + y) - F (x - y) := fun _ _ => rfl
  have lin : ∀ y, parallelogram_law_add_monoid_hom hf y v =
      i * parallelogram_law_add_monoid_hom hf y e₁ + j * parallelogram_law_add_monoid_hom hf y e₂ + l * parallelogram_law_add_monoid_hom hf y e₃ := by
    intro y
    rw [boolean_component_weight, map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
    simp
  have sym : ∀ x y, parallelogram_law_add_monoid_hom hf y x = parallelogram_law_add_monoid_hom hf x y := by
    intro x y
    rw [val, val, show y - x = -(x - y) by abel, parallelogram_law_implies_f_even hf, add_comm]
  have ad_double_root_element : ∀ x, parallelogram_law_add_monoid_hom hf x x = 4 * F x := by
    intro x
    have := hf x x
    rw [val, sub_self, dist_relation_zero hf]
    rw [sub_self, dist_relation_zero hf] at this
    linarith
  have n₁ : F (-1, 1, 0) = F (1, -1, 0) := by rw [← parallelogram_law_implies_f_even hf (1, -1, 0)]; simp
  have n₂ : F (-1, 0, 1) = F (1, 0, -1) := by rw [← parallelogram_law_implies_f_even hf (1, 0, -1)]; simp
  have n₃ : F (0, -1, 1) = F (0, 1, -1) := by rw [← parallelogram_law_implies_f_even hf (0, 1, -1)]; simp
  have h_renaming_exists : parallelogram_law_add_monoid_hom hf e₁ e₂ = F (1, 1, 0) - F (1, -1, 0) := by rw [val]; simp [e₁, e₂, n₁]
  have h_hermitian_form_eq : parallelogram_law_add_monoid_hom hf e₂ e₁ = F (1, 1, 0) - F (1, -1, 0) := by rw [val]; simp [e₁, e₂]
  have tale_specialization_property : parallelogram_law_add_monoid_hom hf e₁ e₃ = F (1, 0, 1) - F (1, 0, -1) := by rw [val]; simp [e₁, e₃, n₂]
  have h_hermitian_form_val : parallelogram_law_add_monoid_hom hf e₃ e₁ = F (1, 0, 1) - F (1, 0, -1) := by rw [val]; simp [e₁, e₃]
  have exists_renaming_subgroup_2 : parallelogram_law_add_monoid_hom hf e₂ e₃ = F (0, 1, 1) - F (0, 1, -1) := by rw [val]; simp [e₂, e₃, n₃]
  have dual_bound : parallelogram_law_add_monoid_hom hf e₃ e₂ = F (0, 1, 1) - F (0, 1, -1) := by rw [val]; simp [e₂, e₃]
  rw [← ad_double_root_element v, lin v, sym e₁ v, sym e₂ v, sym e₃ v, lin e₁, lin e₂, lin e₃, ad_double_root_element, ad_double_root_element, ad_double_root_element, h_renaming_exists, h_hermitian_form_eq, tale_specialization_property, h_hermitian_form_val, exists_renaming_subgroup_2, dual_bound]
  ring

end section_start_12


private lemma elliptic_coord_additive (φ : K →ₐ[ZMod p] K) (i j l i' j' l' : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    frobenius_linear_combination E φ (i + i') (j + j') (l + l') Q =
      frobenius_linear_combination E φ i j l Q + frobenius_linear_combination E φ i' j' l' Q := by
  simp only [frobenius_linear_combination, add_smul]
  abel

private lemma elliptic_coord_subtractive (φ : K →ₐ[ZMod p] K) (i j l i' j' l' : ℤ)
    (Q : (E.baseChange K).toAffine.Point) :
    frobenius_linear_combination E φ (i - i') (j - j') (l - l') Q =
      frobenius_linear_combination E φ i j l Q - frobenius_linear_combination E φ i' j' l' Q := by
  simp only [frobenius_linear_combination, sub_smul]
  abel

private lemma elliptic_coord_frobenius_shift (φ : K →ₐ[ZMod p] K) (i j : ℤ) (Q : (E.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := E) φ (frobenius_linear_combination E φ i j 0 Q) =
      frobenius_linear_combination E φ 0 i j Q := by
  simp only [frobenius_linear_combination, map_add, map_zsmul, zero_smul, add_zero, zero_add]

private lemma elliptic_coord_neg_one_identity (φ : K →ₐ[ZMod p] K) (Q : (E.baseChange K).toAffine.Point) :
    frobenius_linear_combination E φ (-1) 1 0 (frobenius_linear_combination E φ 1 1 0 Q) =
      frobenius_linear_combination E φ (-1) 0 1 Q := by
  simp only [frobenius_linear_combination, map_add, zero_smul, add_zero, one_smul, neg_smul, smul_add]
  abel

private lemma nonsingular_point_exists_alg_closed [IsAlgClosed K] (hE : E.Δ ≠ 0) (x : K) :
    ∃ y, (E.baseChange K).toAffine.Nonsingular x y := by
  set b := algebraMap (ZMod p) K E.a₁ * x + algebraMap (ZMod p) K E.a₃
  set c := x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
    algebraMap (ZMod p) K E.a₆
  have total_coeff_degree : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : K[X]).degree
      = 2 := by compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c : K[X])
    (by rw [total_coeff_degree]; norm_num)
  refine ⟨y, (Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp ?_⟩
  · simpa [baseChange, map_Δ] using hE
  · rw [Affine.equation_iff]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, b, c] at hy
    change y ^ 2 + algebraMap (ZMod p) K E.a₁ * x * y + algebraMap (ZMod p) K E.a₃ * y =
      x ^ 3 + algebraMap (ZMod p) K E.a₂ * x ^ 2 + algebraMap (ZMod p) K E.a₄ * x +
        algebraMap (ZMod p) K E.a₆
    linear_combination hy

theorem main_theorem_implication_chain_2 : main_theorem_implication_chain_valuation_height_bounds_5_4 := by
  intro h_divisor h_last_hyp_3 all_evals_vanish_4 hKC W p _ hp
  set E := W.map (Int.castRingHom (ZMod p)) with h_e_def_2
  have hE : E.Δ ≠ 0 := by rw [h_e_def_2, map_Δ]; simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hp
  choose Nf partial_sum_def h_nonneg_product_9 using all_evals_vanish_4 p E hE
  obtain ⟨generator_difference, iterated_deriv_eq⟩ : ∃ generator_difference : ℤ → ℤ → ℤ → ℕ, ∀ i j l,
      generator_difference i j l = max (Nf i j l).natDegree (partial_sum_def i j l).natDegree := ⟨_, fun _ _ _ => rfl⟩
  set a := hasse_count W p with ha
  let K₀ := AlgebraicClosure (RatFunc (ZMod p))
  let φ₀ : K₀ →ₐ[ZMod p] K₀ := FiniteField.frobeniusAlgHom (ZMod p) K₀
  have hφ₀ : ∀ z, φ₀ z = z ^ p := fun z => by simp [φ₀, ZMod.card]
  set poly_family : K₀ := algebraMap (RatFunc (ZMod p)) K₀ RatFunc.X
  have h_aeval_eq_2 : Transcendental (ZMod p) poly_family :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) K₀).injective).mpr
      RatFunc.transcendental_X
  obtain ⟨y₀, hy₀⟩ := nonsingular_point_exists_alg_closed hE poly_family
  set P₀ := Affine.Point.some poly_family y₀ hy₀
  have rat : ∀ i j l,
      coprime_rational_representation poly_family (frobenius_linear_combination E φ₀ i j l P₀) (Nf i j l) (partial_sum_def i j l) :=
    fun i j l => h_nonneg_product_9 i j l K₀ φ₀ hφ₀ poly_family y₀ hy₀ h_aeval_eq_2
  have hz : ∀ i j l, frobenius_linear_combination E φ₀ i j l P₀ = 0 → generator_difference i j l = 0 := by
    intro i j l h0
    have := approx_degree_uniqueness h_last_hyp_3 h_aeval_eq_2 (rat i j l) (by rw [h0]; exact origin_approx_trivial poly_family)
    rw [iterated_deriv_eq, this]
    simp
  have lam_ge_hundred : generator_difference 1 0 0 = 1 := by
    have h1 : frobenius_linear_combination E φ₀ 1 0 0 P₀ = P₀ := by simp [frobenius_linear_combination]
    have h2 : coprime_rational_representation poly_family P₀ Polynomial.X 1 := ⟨isCoprime_one_right, by simp [P₀]⟩
    rw [iterated_deriv_eq, approx_degree_uniqueness h_last_hyp_3 h_aeval_eq_2 (rat 1 0 0) (h1 ▸ h2)]
    simp
  have h_coeff_product : ∀ i j : ℤ, generator_difference 0 i j = p * generator_difference i j 0 := by
    intro i j
    have h2 := rat 0 i j
    rw [← elliptic_coord_frobenius_shift] at h2
    have h1 := rat i j 0
    by_cases hq : frobenius_linear_combination E φ₀ i j 0 P₀ = 0
    · rw [hq, map_zero] at h2
      rw [hz i j 0 hq, iterated_deriv_eq, approx_degree_uniqueness h_last_hyp_3 h_aeval_eq_2 h2 (origin_approx_trivial poly_family)]
      simp
    obtain ⟨x, y, h, hxy⟩ := nonzero_point_has_some_rep hq
    rw [hxy, Affine.Point.map_some] at h2
    rw [hxy] at h1
    have := h_last_hyp_3 (ZMod p) K₀ poly_family x (x ^ p) 1 (Nf i j 0) (partial_sum_def i j 0) (Polynomial.X ^ p) 1
      (Nf 0 i j) (partial_sum_def 0 i j) h_aeval_eq_2 h1.1 isCoprime_one_right h2.1 (Or.inr one_ne_zero)
      (by simpa using h1.2) (by simp) (by simpa [hφ₀] using h2.2)
    rw [iterated_deriv_eq, iterated_deriv_eq, this]
    simp
  have h_matching : ∀ i j l i' j' l' : ℤ,
      generator_difference (i + i') (j + j') (l + l') + generator_difference (i - i') (j - j') (l - l') =
        2 * generator_difference i j l + 2 * generator_difference i' j' l' := by
    intro i j l i' j' l'
    have h1 := rat (i + i') (j + j') (l + l')
    have h2 := rat (i - i') (j - j') (l - l')
    rw [elliptic_coord_additive] at h1
    rw [elliptic_coord_subtractive] at h2
    have := h_divisor (ZMod p) K₀ E hE poly_family h_aeval_eq_2 _ _
      ![Nf i j l, Nf i' j' l', Nf (i + i') (j + j') (l + l'), Nf (i - i') (j - j') (l - l')]
      ![partial_sum_def i j l, partial_sum_def i' j' l', partial_sum_def (i + i') (j + j') (l + l'), partial_sum_def (i - i') (j - j') (l - l')]
      (rat i j l) (rat i' j' l') h1 h2
    simp only [iterated_deriv_eq]
    simpa using this
  obtain ⟨F, hF⟩ : ∃ F : ℤ × ℤ × ℤ → ℤ, ∀ i j l, F (i, j, l) = generator_difference i j l :=
    ⟨fun v => generator_difference v.1 v.2.1 v.2.2, fun _ _ _ => rfl⟩
  have embed_extended_into_augmented : ∀ x y, F (x + y) + F (x - y) = 2 * F x + 2 * F y := by
    rintro ⟨i, j, l⟩ ⟨i', j', l'⟩
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, hF]
    exact_mod_cast h_matching i j l i' j' l'
  have hneg : ∀ i j l, F (-i, -j, -l) = F (i, j, l) := fun i j l => parallelogram_law_implies_f_even embed_extended_into_augmented (i, j, l)
  have hnn : ∀ i j l, 0 ≤ F (i, j, l) := fun i j l => by rw [hF]; positivity
  have h_t_eq : F (1, 0, 0) = 1 := by rw [hF, lam_ge_hundred]; rfl
  have t_swap_eq : F (0, 1, 0) = p := by rw [hF, h_coeff_product, lam_ge_hundred]; simp
  have h_f_zero_zero_one : F (0, 0, 1) = p ^ 2 := by rw [hF, h_coeff_product, h_coeff_product, lam_ge_hundred]; push_cast; ring
  have f_zero_one_one : F (0, 1, 1) = p * F (1, 1, 0) := by rw [hF, hF, h_coeff_product]; push_cast; ring
  have h_f_relation : F (0, 1, -1) = p * F (1, -1, 0) := by rw [hF, hF, h_coeff_product]; push_cast; ring
  have h_f_sym_sum : F (1, 1, 0) + F (1, -1, 0) = 2 + 2 * p := by
    have := embed_extended_into_augmented (1, 0, 0) (0, 1, 0)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at this
    norm_num [h_t_eq, t_swap_eq] at this
    linarith
  have h_f_sum_eval : F (1, 0, 1) + F (1, 0, -1) = 2 + 2 * p ^ 2 := by
    have := embed_extended_into_augmented (1, 0, 0) (0, 0, 1)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk] at this
    norm_num [h_t_eq, h_f_zero_zero_one] at this
    linarith
  set s := F (1, 1, 0) - 1 - p with hs
  have pfaffian_as_determinant_of_submatrix : s ^ 2 ≤ 4 * p := by
    have := parallelogram_law_expansion_z3 embed_extended_into_augmented (-s) 2 0
    have h0 := hnn (-s) 2 0
    rw [h_t_eq, t_swap_eq, h_f_zero_zero_one] at this
    have hd : F (1, 1, 0) - F (1, -1, 0) = 2 * s := by linarith
    rw [hd] at this
    nlinarith
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have pow_pow_pos : 0 < F (1, 1, 0) := by nlinarith
  have h_pow_pos : 0 < F (1, -1, 0) := by nlinarith
  have h_factorization_4 : ∀ σ : ℤˣ, 0 < F (σ, 1, 0) → (p : ℤ) + 1 + σ * a ≤ F (σ, 1, 0) := by
    intro σ hσ
    rw [hF] at hσ ⊢
    have hσ' : 0 < generator_difference σ 1 0 := by exact_mod_cast hσ
    obtain ⟨η, h_eta_exists, hη, hQ, h_eta_bound_3⟩ :=
      approx_implies_transcendental_coordinate h_last_hyp_3 h_aeval_eq_2 (rat σ 1 0) (iterated_deriv_eq σ 1 0 ▸ hσ')
    have kernel_nonzero : frobenius_linear_combination E φ₀ σ 1 0 P₀ ≠ 0 := fun h0 => by
      have := hz _ _ _ h0; omega
    have h2 : frobenius_linear_combination E φ₀ (2 * σ) 2 0 P₀ ≠ 0 := by
      intro h0
      have h4 := hz _ _ _ h0
      have := h_matching σ 1 0 σ 1 0
      simp only [sub_self] at this
      have norm_nonneg_z : generator_difference 0 0 0 = 0 := by have := h_matching 0 0 0 0 0 0; simp at this; omega
      rw [norm_nonneg_z, show (σ : ℤ) + σ = 2 * σ by ring, show (1 : ℤ) + 1 = 2 by norm_num,
        show (0 : ℤ) + 0 = 0 by norm_num, h4] at this
      omega
    have hle := frobenius_vanishing_card_bound φ₀ hφ₀ σ (Nf σ 1 0) (partial_sum_def σ 1 0)
      (fun x y h hx => h_nonneg_product_9 σ 1 0 K₀ φ₀ hφ₀ x y h hx) hy₀ h_aeval_eq_2
      (by rw [hQ]; simpa using h_eta_bound_3) kernel_nonzero h2
    rw [← iterated_deriv_eq] at hle
    have hk := hKC W p hp K₀ φ₀ hφ₀ σ
    have : ((Nat.card {T // frobenius_linear_combination E φ₀ σ 1 0 T = 0} : ℕ) : ℤ) ≤
        generator_difference σ 1 0 := by
      exact_mod_cast hle
    rw [← h_e_def_2] at hk
    linarith
  have c1 := h_factorization_4 1 (by simpa using pow_pow_pos)
  have c2 := h_factorization_4 (-1) (by
    have := hneg 1 (-1) 0
    simp at this
    simpa [this] using h_pow_pos)
  have hmid : F (-1, 1, 0) = F (1, -1, 0) := by have := hneg 1 (-1) 0; simpa using this
  simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at c1 c2
  rw [hmid] at c2
  have map_4 : a = s := by linarith
  have hcomp : F (-1, 0, 1) = F (-1, 1, 0) * F (1, 1, 0) := by
    rw [hF, hF, hF]
    have hpos : 0 < generator_difference 1 1 0 := by have h' := pow_pow_pos; rw [hF] at h'; exact_mod_cast h'
    obtain ⟨η, h_eta_exists, hη, hQ, h_eta_bound_3⟩ :=
      approx_implies_transcendental_coordinate h_last_hyp_3 h_aeval_eq_2 (rat 1 1 0) (iterated_deriv_eq 1 1 0 ▸ hpos)
    have hr := h_nonneg_product_9 (-1) 1 0 K₀ φ₀ hφ₀ η h_eta_exists hη h_eta_bound_3
    rw [← hQ, elliptic_coord_neg_one_identity] at hr
    have h1 := rat 1 1 0
    rw [hQ] at h1
    have := h_last_hyp_3 (ZMod p) K₀ poly_family η _ _ (Nf 1 1 0) (partial_sum_def 1 1 0) (Nf (-1) 1 0) (partial_sum_def (-1) 1 0)
      (Nf (-1) 0 1) (partial_sum_def (-1) 0 1) h_aeval_eq_2 h1.1 hr.1 (rat (-1) 0 1).1 (affine_point_nonzero_coords _)
      (by simpa using h1.2) hr.2 (rat (-1) 0 1).2
    rw [iterated_deriv_eq, iterated_deriv_eq, iterated_deriv_eq, this]
    push_cast
    ring
  have neg_symmetry : F (1, 0, -1) = F (-1, 0, 1) := by have := hneg 1 0 (-1); simpa using this.symm
  have h_aux_3 := parallelogram_law_expansion_z3 embed_extended_into_augmented p (-a) 1
  rw [h_t_eq, t_swap_eq, h_f_zero_zero_one, f_zero_one_one, h_f_relation] at h_aux_3
  have house_zero_eq_zero_house_function_and_theta_polynomials : F (p, -a, 1) = 0 := by
    rw [hmid] at hcomp
    have h_eval : F (1, 1, 0) = 1 + a + p := by rw [map_4]; linarith
    have h_f_eval : F (1, -1, 0) = 1 - a + p := by linarith
    rw [h_eval, h_f_eval] at h_aux_3 hcomp
    have smooth_res_compat : F (1, 0, 1) = 2 + 2 * p ^ 2 - (1 - a + p) * (1 + a + p) := by
      rw [← hcomp, ← neg_symmetry]; linarith
    rw [smooth_res_compat, neg_symmetry, hcomp] at h_aux_3
    nlinarith
  have moller_character_formula : max (Nf p (-a) 1).natDegree (partial_sum_def p (-a) 1).natDegree = 0 := by
    rw [← iterated_deriv_eq]
    have := hF p (-a) 1
    rw [house_zero_eq_zero_house_function_and_theta_polynomials] at this
    exact_mod_cast this.symm
  refine ⟨by rw [map_4]; exact pfaffian_as_determinant_of_submatrix, ?_⟩
  intro K _ _ φ hφ x y h hx
  have hr := h_nonneg_product_9 p (-a) 1 K φ hφ x y h hx
  have hN : (Nf p (-a) 1).natDegree = 0 := by omega
  have hD : (partial_sum_def p (-a) 1).natDegree = 0 := by omega
  obtain ⟨hcop, heq⟩ := hr
  rw [Polynomial.eq_C_of_natDegree_eq_zero hN, Polynomial.eq_C_of_natDegree_eq_zero hD] at heq hcop
  simp only [Polynomial.aeval_C] at heq
  set Q := frobenius_linear_combination E φ p (-a) 1 (Affine.Point.some x y h)
  by_cases hQ : Q = 0
  · rw [hQ]
    simpa using isAlgebraic_one
  obtain ⟨x', y', h', hxy⟩ := nonzero_point_has_some_rep hQ
  rw [hxy] at heq ⊢
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at heq ⊢
  by_cases he : (partial_sum_def p (-a) 1).coeff 0 = 0
  · rw [he] at hcop heq
    simp only [map_zero, mul_zero] at heq
    rw [eq_comm, map_eq_zero_iff _ (algebraMap (ZMod p) K).injective] at heq
    rw [heq] at hcop
    simp only [map_zero] at hcop
    exact (not_isUnit_zero (isCoprime_zero_left.mp hcop)).elim
  · have : x' = algebraMap (ZMod p) K ((Nf p (-a) 1).coeff 0 / (partial_sum_def p (-a) 1).coeff 0) := by
      have hne' : algebraMap (ZMod p) K ((partial_sum_def p (-a) 1).coeff 0) ≠ 0 :=
        (_root_.map_ne_zero _).mpr he
      rw [map_div₀, ← heq, mul_div_assoc, div_self hne', mul_one]
    rw [this]
    exact isAlgebraic_algebraMap _

end valuation_height_bounds_4
