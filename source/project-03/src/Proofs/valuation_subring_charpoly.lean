module
public import Proofs.frame_integral_closure
public import Proofs.bivariate_poly_eval
import Proofs.adjoin_integral_degree

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
structure valuation_subring_condition_Frame (W : ValuationSubring K) (y : K) (G : F[X][Y]) : Prop where
  half_module : transcendental_pair_structure η.T y G
  algebraMap_mem_V_iff_mem_O : ∀ c : F, l.valuation F c ≤ 1 → algebraMap F K c ∈ W
  algebra_map_preserves_filtration_weighted_degree_filtration_3_2 : η.T ∈ W
  member_y_in_module : y ∈ W
  valuation_subring_cond : ∀ A : F[X][Y], A.natDegree < η.intermediate_bound → aevalAeval η.T y A ∈ W →
    ∀ j, coeffs_bounded_by_valuation l (A.coeff j)
  inv_in_subring : (aevalAeval η.T y (derivative G))⁻¹ ∈ W

variable {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem valuation_subring_condition_Frame.valuation_le_subring (h : η.valuation_subring_condition_Frame l W y G) : η.frame_subring l ≤ W.toSubring := by
  refine Subring.closure_le.2 ?_
  rintro _ (⟨c, hc, rfl⟩ | rfl)
  · exact h.algebraMap_mem_V_iff_mem_O c hc
  · exact h.algebra_map_preserves_filtration_weighted_degree_filtration_3_2

theorem valuation_subring_condition_Frame.unit_in_subring (h : η.valuation_subring_condition_Frame l W y G) {u : K} (hu : u ∈ η.padic_integral_closure l) : u ∈ W := by
  obtain ⟨p, hm, hp⟩ := element_in_set_via_relation.1 hu
  have hW : IsIntegral W u :=
    ⟨p.map (Subring.inclusion h.valuation_le_subring), hm.map _, by rw [eval₂_map]; exact hp⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
  exact hw ▸ w.2

private theorem valuation_le_one_iff_adic (x : F) :
    l.valuation F x ≤ 1 ↔ NumberField.HeightOneSpectrum.adicAbv F l x ≤ 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

private theorem integral_iff_gauss_norm (Q : F[X]) :
    coeffs_bounded_by_valuation l Q ↔ Q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 ≤ 1 := by
  refine ⟨fun h => ?_, fun h i => (valuation_le_one_iff_adic _).2 ?_⟩
  · obtain ⟨i, hi⟩ := Q.exists_eq_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1
    rw [hi, one_pow, mul_one]
    exact (valuation_le_one_iff_adic _).1 (h i)
  · simpa using (Q.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i).trans h

private theorem monic_cancellation_integral_Frame {D q : F[X]} (hD : coeffs_bounded_by_valuation l D) {i : ℕ} (hi : D.coeff i = 1)
    (e : ℕ) (h : coeffs_bounded_by_valuation l (D ^ e * q)) : coeffs_bounded_by_valuation l q := by
  have hna := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F l
  have h1 : D.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 = 1 :=
    le_antisymm ((integral_iff_gauss_norm D).1 hD) (by simpa [hi] using D.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i)
  have key : ∀ e, (D ^ e * q).gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 =
      q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_assoc, gaussNorm_mul hna one_pos, h1, one_mul, ih]
  rw [integral_iff_gauss_norm] at h ⊢
  rwa [key] at h

private theorem scalar_charpoly_coeff {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L)
    (c : L) (j : ℕ) : (c • M).charpoly.coeff j = c ^ (Fintype.card ι - j) * M.charpoly.coeff j := by
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · have h_degree_bound_32 : (c • M).charpoly.reverse = M.charpoly.reverse.comp (C c * X) := by
      rw [Matrix.reverse_charpoly, Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.charpolyRev,
        ← coe_compRingHom_apply, RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b <;> simp [hab, sub_comp, mul_comp, C_mul] <;> ring
    have := congrArg (coeff · (Fintype.card ι - j)) h_degree_bound_32
    simp only [coeff_reverse, comp_C_mul_X_coeff, Matrix.charpoly_natDegree_eq_dim,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at this
    rw [this, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero] <;>
      rwa [Matrix.charpoly_natDegree_eq_dim]

private theorem charpoly_coeff_of_aeval_mul {D : F[X]} {u : K} (hu : η.is_integral_over_adjoin u) (boolean_component_weight : η.is_integral_over_adjoin (aeval η.T D * u))
    (j : ℕ) : (η.charpoly_monomial_sum (aeval η.T D * u)).coeff j = D ^ (η.intermediate_bound - j) * (η.charpoly_monomial_sum u).coeff j := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen F η.T) : F[X] →ₐ[F] F⟮η.T⟯) := by
    refine Function.Injective.of_comp (f := algebraMap F⟮η.T⟯ K) ?_
    convert transcendental_iff_injective.1 η.transcendental using 1
    ext p
    exact (aeval_algebraMap_apply K _ p).symm.trans (by rw [AdjoinSimple.algebraMap_gen])
  have e : ∀ {w : K}, η.is_integral_over_adjoin w → ∀ j, aeval (AdjoinSimple.gen F η.T) ((η.charpoly_monomial_sum w).coeff j) =
      (Algebra.lmul F⟮η.T⟯ K w).charpoly.coeff j := fun hw j => by
    rw [← hw.map_eq_charpoly, coeff_map]
    rfl
  have h_dual_deriv_2 : aeval η.T D * u = aeval (AdjoinSimple.gen F η.T) D • u := by
    rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  let b := Module.finBasis F⟮η.T⟯ K
  apply hinj
  rw [e boolean_component_weight, h_dual_deriv_2, map_smul, ← LinearMap.charpoly_toMatrix _ b, map_smul, scalar_charpoly_coeff, Fintype.card_fin,
    LinearMap.charpoly_toMatrix, map_mul, map_pow, e hu]
  rfl

omit [NumberField F] in
private theorem exists_integral_clearenominator (hp : transcendental_pair_structure η.T y G) (u : K) :
    ∃ D : F[X], aeval η.T D ≠ 0 ∧ ∃ A : F[X][Y], aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨pb, hgen, -⟩ := hp.power_basis_exists_linear_recurrence_and_polynomial_bounds
  have hu : u ∈ Algebra.adjoin F⟮η.T⟯ {y} := by rw [← hgen, pb.adjoin_gen_eq_top]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, by simp, Y, by simp⟩
  | algebraMap r =>
    obtain ⟨a, b, hr⟩ := (mem_adjoin_simple_iff _ _).1 r.2
    by_cases hb : aeval η.T b = 0
    · exact ⟨1, by simp, 0, by simp [IntermediateField.algebraMap_apply, hr, hb]⟩
    · exact ⟨b, hb, C a, by rw [aevalAeval_C, IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hb]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', C D' * A + C D * A', ?_⟩
    simp only [map_add, map_mul, aevalAeval_C]
    rw [← hA, ← hA']
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', A * A', ?_⟩
    rw [map_mul, map_mul, ← hA, ← hA']
    ring

private theorem exists_integral_monic_poly_representing (hp : transcendental_pair_structure η.T y G) (u : K) :
    ∃ D : F[X], coeffs_bounded_by_valuation l D ∧ (∃ i, D.coeff i = 1) ∧
      ∃ A : F[X][Y], A.natDegree < η.intermediate_bound ∧ aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨D, hD, A, hA⟩ := exists_integral_clearenominator hp u
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨i, hi, hmax⟩ := D.support.exists_max_image (fun i => l.valuation F (D.coeff i))
    (nonempty_support_iff.2 hD0)
  have hci : D.coeff i ≠ 0 := mem_support_iff.1 hi
  have infimum_related_value : ∀ B : F[X][Y], aevalAeval η.T y (B %ₘ G) = aevalAeval η.T y B := fun B => by
    conv_rhs => rw [← modByMonic_add_div B G]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]
  refine ⟨C (D.coeff i)⁻¹ * D, fun j => ?_, ⟨i, by simp [hci]⟩, (C (C (D.coeff i)⁻¹) * A) %ₘ G, ?_, ?_⟩
  · rw [coeff_C_mul, map_mul, map_inv₀, mul_comm, ← div_eq_mul_inv,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hci))]
    by_cases hj : j ∈ D.support
    · exact hmax j hj
    · rw [notMem_support_iff.1 hj, map_zero]
      exact zero_le
  · have wronskian_valuation_bounds_2 : G ≠ 1 := fun h1 => by simpa [h1] using hp.power_basis_setup_degree_positive
    exact (natDegree_modByMonic_lt _ hp.monic wronskian_valuation_bounds_2).trans_eq hp.natDegree_eq
  · rw [infimum_related_value, map_mul, map_mul, aevalAeval_C, aeval_C, mul_assoc, hA]

private theorem aeval_preserves_membership (hy : y ∈ η.padic_integral_closure l) {A : F[X][Y]}
    (hA : ∀ j, coeffs_bounded_by_valuation l (A.coeff j)) : aevalAeval η.T y A ∈ η.padic_integral_closure l := by
  rw [A.as_sum_range_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (aeval_of_integral_poly_in_integral_extension (hA j)) (Subring.pow_mem _ hy _)

private theorem valuation_subring_condition_Frame.relation_implies_membership_Frame (h : η.valuation_subring_condition_Frame l W y G) : y ∈ η.padic_integral_closure l := by
  have hG := h.half_module.monic
  refine mem_integral_extension_iff.2 ⟨G, hG, fun j => ?_, h.half_module.aeval_eq_zero⟩
  rcases eq_or_ne j G.natDegree with rfl | hj
  · intro i
    rw [hG.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have complex_sign_to_zmod2 : aevalAeval η.T y G.eraseLead = -(y ^ G.natDegree) := by
      have e := congrArg (aevalAeval η.T y) G.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [map_add, h.half_module.aeval_eq_zero, hG.leadingCoeff, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        aevalAeval_C, aevalAeval_Y, map_one, one_mul] at e
      linear_combination e
    have total_coeff_degree : G.eraseLead.natDegree < η.intermediate_bound := by
      refine lt_of_lt_of_eq ?_ h.half_module.natDegree_eq
      rcases G.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
      · exact hlt
      · rw [h0, natDegree_zero]
        exact h.half_module.power_basis_setup_degree_positive
    have := h.valuation_subring_cond _ total_coeff_degree (by rw [complex_sign_to_zmod2]; exact neg_mem (pow_mem h.member_y_in_module _)) j
    rwa [eraseLead_coeff_of_ne _ hj] at this

theorem valuation_subring_condition_Frame.element_in_set_via_relation (h : η.valuation_subring_condition_Frame l W y G) {u : K} (hu : η.is_integral_over_adjoin u) (hW : u ∈ W) :
    u ∈ η.padic_integral_closure l := by
  obtain ⟨D, hD, ⟨i, hi⟩, A, auxiliary_result, hA⟩ := exists_integral_monic_poly_representing (l := l) h.half_module u
  have h_bound_12 : aeval η.T D ∈ W := h.unit_in_subring (aeval_of_integral_poly_in_integral_extension hD)
  have h_chart_def := h.valuation_subring_cond A auxiliary_result (by rw [← hA]; exact mul_mem h_bound_12 hW)
  have boolean_component_weight : aeval η.T D * u ∈ η.padic_integral_closure l := hA ▸ aeval_preserves_membership h.relation_implies_membership_Frame h_chart_def
  refine mem_integral_extension_iff.2 ⟨η.charpoly_monomial_sum u, char_poly_monic_Frame u, fun j => ?_, hu.char_poly_annihilates⟩
  have := integral_extension_poly_coeff_integral boolean_component_weight j
  rw [charpoly_coeff_of_aeval_mul hu (integral_extension_element_satisfies_bounded_holomorphic boolean_component_weight)] at this
  exact monic_cancellation_integral_Frame hD hi _ this

theorem valuation_subring_condition_Frame.relation_implies_membership_dup (h : η.valuation_subring_condition_Frame l W y G) : y ∈ η.padic_integral_closure l :=
  h.element_in_set_via_relation (membership_iff_monic_bivariate_vanishing.2 ⟨G, h.half_module.monic, h.half_module.aeval_eq_zero⟩) h.member_y_in_module

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
