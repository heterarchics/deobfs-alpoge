module
public import Proofs.dual_height_implication
public import Proofs.valuation_subring_residue_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.modular_ring_type
open Dual IsLocalRing Polynomial valuation_residue_field
open scoped NNReal

abbrev residue_field_of_valuation_subring_valuation_subring_residue_field (s : ultrametric_data) : Type := ResidueField s.v.valuationSubring

theorem residue_field_is_algebraically_closed (s : ultrametric_data) : IsAlgClosed (residue_field_of_valuation_subring_valuation_subring_residue_field s) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, hPp, hPdeg, p_eq_maximal_ideal⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ residue_surjective p)) hp
  have hinj : Function.Injective (algebraMap s.v.valuationSubring dual_algebraic_closure_Q) := Subtype.val_injective
  have total_coeff_degree : (P.map (algebraMap s.v.valuationSubring dual_algebraic_closure_Q)).degree ≠ 0 := by
    refine (Polynomial.natDegree_pos_iff_degree_pos.1 ?_).ne'
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hPdeg]
    exact Irreducible.natDegree_pos hirr
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ total_coeff_degree
  have hint : IsIntegral s.v.valuationSubring r := ⟨P, p_eq_maximal_ideal, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue _ r', ?_⟩
  have h0 : P.eval r' = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hr
  rw [← hPp, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

theorem separable_from_nonzero_derivative {K Y : Type} [Field K] [Field Y] [Algebra K Y] (L : IntermediateField K Y)
    (p : Y[X]) (hp : ∀ i, p.coeff i ∈ L) {t : Y} (h0 : p.eval t = 0) (h1 : p.derivative.eval t ≠ 0) :
    IsSeparable L t := by
  obtain ⟨block_projection_clm, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L Y) p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩)
  have h_subalg_ne_zero : block_projection_clm ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at h1
    simp at h1
  have h_aeval_zero_15 : aeval t block_projection_clm = 0 := by rw [aeval_def, ← eval_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, h0]
  have hint : IsIntegral L t := (isAlgebraic_iff_isIntegral).1 ⟨block_projection_clm, h_subalg_ne_zero, h_aeval_zero_15⟩
  obtain ⟨r, hr⟩ := minpoly.dvd L t h_aeval_zero_15
  have hm0 : ((minpoly L t).map (algebraMap L Y)).eval t = 0 := by
    rw [eval_map, ← aeval_def, minpoly.aeval]
  have hd : ((minpoly L t).map (algebraMap L Y)).derivative.eval t ≠ 0 := by
    intro h
    apply h1
    rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hr, Polynomial.map_mul, Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, h, hm0,
      zero_mul, zero_mul, add_zero]
  have kernel_nonzero : (minpoly L t).derivative ≠ 0 := by
    intro h
    apply hd
    rw [Polynomial.derivative_map, h, Polynomial.map_zero, eval_zero]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 kernel_nonzero

section Valued
variable {X : Type} [Field X] [Algebra dual_algebraic_closure_Q X] (s : ultrametric_data) (v : Valuation X ℝ≥0)
  (hc : ∀ c, v (algebraMap dual_algebraic_closure_Q X c) = s.v c) {g : ℕ}

abbrev residue_field_map_algebra_instance : Algebra (residue_field_of_valuation_subring_valuation_subring_residue_field s) (ResidueField v.valuationSubring) :=
  (ResidueField.map (iterated_C_ring_hom s v hc)).toAlgebra

theorem multivariate_polynomial_valuation_bound_valuation_subring_residue_field (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    (h : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) ≤ 1) :
    letI := residue_field_map_algebra_instance s v hc
    residue v.valuationSubring ⟨_, h⟩ = MvPolynomial.aeval (residue_tuple v U hU) (P.map (residue _)) := by
  letI := residue_field_map_algebra_instance s v hc
  have he : (⟨_, h⟩ : v.valuationSubring) =
      MvPolynomial.eval₂ (iterated_C_ring_hom s v hc) (fun i => (⟨U i, hU i⟩ : v.valuationSubring)) P :=
    Subtype.ext (eval2_fin_coe_eq_aeval s v hc U hU P).symm
  rw [he, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1

theorem aeval_valuation_equals_one (U : Fin g → X) (hG : kahler_metric_condition s.v v U) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    {d} (hd : s.v (P.coeff d : dual_algebraic_closure_Q) = 1) : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) = 1 := by
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d' _ => ?_) (Finset.le_sup_of_le (b := d) ?_ ?_)
  · rw [MvPolynomial.coeff_map]; exact (P.coeff d').2
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show (P.coeff d : dual_algebraic_closure_Q) = s.v.valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact zero_ne_one hd
  · rw [MvPolynomial.coeff_map]; exact hd.ge

theorem coefficients_in_valuation_subring (U : Fin g → X) (hG : kahler_metric_condition s.v v U) (P : MvPolynomial (Fin g) dual_algebraic_closure_Q)
    (h : v (MvPolynomial.aeval U P) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, P = P'.map s.v.valuationSubring.subtype := by
  have hmem : P ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [hG] at h
    exact (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd).trans h
  obtain ⟨P', hP'⟩ := hmem
  exact ⟨P', hP'.symm⟩

theorem adjoin_element_valuation_bound_valuation_subring_residue_field (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : kahler_metric_condition s.v v U) {y : X}
    (hy : y ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range U)) (hy1 : v y ≤ 1) :
    letI := residue_field_map_algebra_instance s v hc
    residue v.valuationSubring ⟨y, hy1⟩ ∈
      IntermediateField.adjoin (residue_field_of_valuation_subring_valuation_subring_residue_field s) (Set.range (residue_tuple v U hU)) := by
  letI := residue_field_map_algebra_instance s v hc
  set L := IntermediateField.adjoin (residue_field_of_valuation_subring_valuation_subring_residue_field s) (Set.range (residue_tuple v U hU))
  have coefficients_realizable_as_mvpolynomials : ∀ (P : MvPolynomial (Fin g) s.v.valuationSubring) h,
      residue v.valuationSubring ⟨MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype), h⟩ ∈ L := by
    intro P h
    rw [multivariate_polynomial_valuation_bound_valuation_subring_residue_field s v hc U hU P h]
    refine IntermediateField.algebra_adjoin_le_adjoin _ _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  by_cases hQ : Q = 0
  · have : (⟨_, hy1⟩ : v.valuationSubring) = 0 := Subtype.ext (by simp [hQ])
    rw [this, map_zero]
    exact zero_mem L
  obtain ⟨c, Q', hc0, h_transpose_mul_inv, d, hd⟩ := valuation_subring_residue_2.content_scalable_factorization s.v Q hQ
  have h_q_plus_one_bound := aeval_valuation_equals_one s v U hG Q' hd
  have mat_vec_eq_delta : MvPolynomial.aeval U Q = algebraMap dual_algebraic_closure_Q X c * MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype) := by
    rw [h_transpose_mul_inv, map_mul, MvPolynomial.aeval_C]
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have h_q_exists_7 : v (MvPolynomial.aeval U Q) = s.v c := by rw [mat_vec_eq_delta, map_mul, h_q_plus_one_bound, mul_one, hc]
  have h_q_ne_bot : MvPolynomial.aeval U Q ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_q_exists_7; exact hvc.ne' h_q_exists_7.symm
  have hP1 : v (MvPolynomial.aeval U (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
    have hy' : v (MvPolynomial.aeval U P) ≤ s.v c := by
      have h2 : v (MvPolynomial.aeval U P / MvPolynomial.aeval U Q) ≤ 1 := hy1
      rw [map_div₀, h_q_exists_7, div_le_one hvc] at h2
      exact h2
    rw [map_mul, MvPolynomial.aeval_C, map_mul, hc, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 hy'
  obtain ⟨P', h_closed_ball_prop⟩ := coefficients_in_valuation_subring s v U hG _ hP1
  have next_witness : MvPolynomial.aeval U P = algebraMap dual_algebraic_closure_Q X c * MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype) := by
    rw [← h_closed_ball_prop, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have h_tensor_nonzero : algebraMap dual_algebraic_closure_Q X c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have h_matrix_identity : v (MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype)) ≤ 1 := by
    rw [← h_closed_ball_prop]; exact hP1
  have aeval_val_le_one : v (MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype)) ≤ 1 := h_q_plus_one_bound.le
  have hmul : (⟨_, hy1⟩ : v.valuationSubring) * ⟨_, aeval_val_le_one⟩ = ⟨_, h_matrix_identity⟩ := by
    apply Subtype.ext
    change MvPolynomial.aeval U P / MvPolynomial.aeval U Q * _ = _
    rw [next_witness, mat_vec_eq_delta, mul_div_mul_left _ _ h_tensor_nonzero, div_mul_cancel₀]
    intro h0
    rw [h0, map_zero] at h_q_plus_one_bound
    exact zero_ne_one h_q_plus_one_bound
  have hres := congrArg (residue v.valuationSubring) hmul
  rw [map_mul] at hres
  have kernel_nonzero : residue v.valuationSubring ⟨_, aeval_val_le_one⟩ ≠ 0 := by
    rw [Ne, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties]
    exact fun h => (lt_irrefl _ (h_q_plus_one_bound ▸ h))
  rw [← eq_div_iff kernel_nonzero] at hres
  rw [hres]
  exact div_mem (coefficients_realizable_as_mvpolynomials P' h_matrix_identity) (coefficients_realizable_as_mvpolynomials Q' aeval_val_le_one)

theorem separable_polynomial_valuation_criterion (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : kahler_metric_condition s.v v U) {x : X}
    (hx : v x ≤ 1) (q : X[X]) (hq : ∀ i, q.coeff i ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range U))
    (integral_valued_implies_bounded_denominator : ∀ i, v (q.coeff i) ≤ 1) (h0 : v (q.eval x) < 1) (h1 : v (q.derivative.eval x) = 1) :
    letI := residue_field_map_algebra_instance s v hc
    IsSeparable (IntermediateField.adjoin (residue_field_of_valuation_subring_valuation_subring_residue_field s) (Set.range (residue_tuple v U hU)))
      (residue v.valuationSubring ⟨x, hx⟩) := by
  letI := residue_field_map_algebra_instance s v hc
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap v.valuationSubring X) q).2
      fun n => ⟨⟨q.coeff n, integral_valued_implies_bounded_denominator n⟩, rfl⟩)
  have aeval_homogeneous_scaling_independence_valuation : ∀ (p : v.valuationSubring[X]) (z : v.valuationSubring),
      ((p.eval z : v.valuationSubring) : X) = (p.map (algebraMap v.valuationSubring X)).eval (z : X) := by
    intro p z
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (algebraMap v.valuationSubring X) z).symm
  refine separable_from_nonzero_derivative _ (q'.map (residue _)) (fun i => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    have h_deg : ((q'.coeff i : v.valuationSubring) : X) = q.coeff i := by
      rw [← hq', Polynomial.coeff_map]; rfl
    have : q'.coeff i = ⟨q.coeff i, integral_valued_implies_bounded_denominator i⟩ := Subtype.ext h_deg
    rw [this]
    exact adjoin_element_valuation_bound_valuation_subring_residue_field s v hc U hU hG (hq i) (integral_valued_implies_bounded_denominator i)
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, aeval_homogeneous_scaling_independence_valuation, hq']
    exact h0
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, Ne, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, aeval_homogeneous_scaling_independence_valuation,
      ← Polynomial.derivative_map, hq', h1]
    exact lt_irrefl _

end Valued

section Embedding
variable {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}

def valuation_subring_map : (w.comap f).valuationSubring →+* w.valuationSubring :=
  (f.comp (w.comap f).valuationSubring.subtype).codRestrict w.valuationSubring fun a => a.2

theorem valuation_subring_map_coeq (a : (w.comap f).valuationSubring) : ((valuation_subring_map w f a : w.valuationSubring) : Ω) = f a := rfl

instance : IsLocalHom (valuation_subring_map w f) :=
  ⟨fun a ha => (valuation_residue_field.is_unit_subring_iff (w.comap f) a).2 ((valuation_residue_field.is_unit_subring_iff w _).1 ha)⟩

abbrev residue_field_comap_algebra : Algebra (ResidueField (w.comap f).valuationSubring) (ResidueField w.valuationSubring) :=
  (ResidueField.map (valuation_subring_map w f)).toAlgebra

theorem comap_generating_set_valuation_preservation (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := f.toAlgebra; kahler_metric_condition (w.comap f) w t) :
    letI := residue_field_comap_algebra w f
    AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (residue_tuple w t ht) := by
  letI := residue_field_comap_algebra w f
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra kernel_nonzero
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 kernel_nonzero
  rw [MvPolynomial.coeff_map, Ne, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, not_lt] at hd
  have hcoe : ((MvPolynomial.eval₂ (valuation_subring_map w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P :
      w.valuationSubring) : Ω) =
        (letI := f.toAlgebra; MvPolynomial.aeval t (P.map (w.comap f).valuationSubring.subtype)) := by
    letI := f.toAlgebra
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (valuation_subring_map w f) _ P
  have hres : residue _ (MvPolynomial.eval₂ (valuation_subring_map w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P) =
      MvPolynomial.aeval (residue_tuple w t ht) (P.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  rw [← hres, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, hcoe] at hQ
  letI := f.toAlgebra
  rw [h] at hQ
  refine absurd hQ (not_lt.2 (le_trans hd (Finset.le_sup_of_le (b := d) ?_ ?_)))
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show ((P.coeff d : (w.comap f).valuationSubring) : E) =
      (w.comap f).valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact absurd hd (by simp)
  · rw [MvPolynomial.coeff_map]
    rfl

end Embedding

section Free
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q Ω]
  (s : ultrametric_data) (w : Valuation Ω ℝ≥0) (a : F →ₐ[dual_algebraic_closure_Q] Ω) (b : E →ₐ[dual_algebraic_closure_Q] Ω)

theorem algebra_map_valuation_compatibility_valuation_subring_residue_field (hW : valuation_extends_value_group s w) (c : dual_algebraic_closure_Q) : edge_point w a (algebraMap dual_algebraic_closure_Q F c) = s.v c := by
  show w (a (algebraMap dual_algebraic_closure_Q F c)) = _
  rw [a.commutes, hW.1]

theorem norm_one_of_val_eq_sup {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → dual_algebraic_closure_Q, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) (i : Fin n) :
    edge_point w a (x i) ≤ 1 := by
  have h := hx (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : dual_algebraic_closure_Q) : Fin n → dual_algebraic_closure_Q) j • x j = x i := by simp [Pi.single_apply]
  rw [hs] at h
  show w (a (x i)) ≤ 1
  rw [h]
  exact Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [hj]

theorem unit_norm_implies_linear_independent (hW : valuation_extends_value_group s w) {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → dual_algebraic_closure_Q, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i))
    (h1 : ∀ i, edge_point w a (x i) ≤ 1) :
    letI := residue_field_map_algebra_instance s (edge_point w a) (algebra_map_valuation_compatibility_valuation_subring_residue_field s w a hW)
    LinearIndependent (residue_field_of_valuation_subring_valuation_subring_residue_field s) (residue_tuple (edge_point w a) x h1) := by
  letI := residue_field_map_algebra_instance s (edge_point w a) (algebra_map_valuation_compatibility_valuation_subring_residue_field s w a hW)
  rw [Fintype.linearIndependent_iff]
  intro γ hγ i
  choose c hc using fun j => residue_surjective (γ j)
  have hsum : residue (edge_point w a).valuationSubring
      (∑ j, iterated_C_ring_hom s (edge_point w a) (algebra_map_valuation_compatibility_valuation_subring_residue_field s w a hW) (c j) * ⟨x j, h1 j⟩) = 0 := by
    rw [map_sum, ← hγ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Algebra.smul_def, ← hc j, RingHom.algebraMap_toAlgebra, ResidueField.map_residue]
  rw [valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties] at hsum
  have hcoe : ((∑ j, iterated_C_ring_hom s (edge_point w a) (algebra_map_valuation_compatibility_valuation_subring_residue_field s w a hW) (c j) * ⟨x j, h1 j⟩ :
      (edge_point w a).valuationSubring) : F) = ∑ j, (c j : dual_algebraic_closure_Q) • x j := by
    rw [AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  rw [hcoe] at hsum
  have hlt : Finset.univ.sup (fun j => s.v (c j : dual_algebraic_closure_Q)) < 1 := (hx fun j => (c j : dual_algebraic_closure_Q)) ▸ hsum
  rw [← hc i]
  exact (valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties s.v (c i)).2
    (lt_of_le_of_lt (Finset.le_sup (f := fun j => s.v (c j : dual_algebraic_closure_Q)) (Finset.mem_univ i)) hlt)

theorem valuation_of_sum_eq_sup (hW : valuation_extends_value_group s w) {n : ℕ} (x : Fin n → F) (h1 : ∀ i, w (a (x i)) ≤ 1)
    (H : letI := residue_field_comap_algebra w (b : E →+* Ω)
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (residue_tuple w (fun i => a (x i)) h1))
    (e : Fin n → E) : w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i)) := by
  letI := residue_field_comap_algebra w (b : E →+* Ω)
  set M := Finset.univ.sup fun i => w (b (e i)) with hM
  by_cases omega1_relation : M = 0
  · have he : ∀ i, b (e i) = 0 := fun i => by
      have h := Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i)
      simp only [← hM, omega1_relation, nonpos_iff_eq_zero, Valuation.zero_iff] at h
      exact h
    simp [he, omega1_relation]
  have kernel_nonzero : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact omega1_relation (by simp [hM, h])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero fun i => w (b (e i))
  obtain ⟨c, hc⟩ := hW.2 (b (e j))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, ← hj] at hc
    exact omega1_relation hc
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have combined_geometry_hyp : M = s.v c := hj.trans hc
  set e' : Fin n → E := fun i => algebraMap dual_algebraic_closure_Q E c⁻¹ * e i with coroot_commutes_with_other_e
  have h_b_e_scaling : ∀ i, b (e' i) = algebraMap dual_algebraic_closure_Q Ω c⁻¹ * b (e i) := fun i => by rw [coroot_commutes_with_other_e, map_mul, b.commutes]
  have h_coeff_eq_13 : ∀ i, w.comap (b : E →+* Ω) (e' i) ≤ 1 := fun i => by
    show w (b (e' i)) ≤ 1
    rw [h_b_e_scaling, map_mul, hW.1, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 (combined_geometry_hyp ▸ Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i))
  have hj1 : w (b (e' j)) = 1 := by rw [h_b_e_scaling, map_mul, hW.1, map_inv₀, hc, inv_mul_cancel₀ hvc.ne']
  have hle : w (∑ i, a (x i) * b (e' i)) ≤ 1 :=
    w.map_sum_le fun i _ => by rw [map_mul]; exact mul_le_one' (h1 i) (h_coeff_eq_13 i)
  have independent_on_Z : ¬ w (∑ i, a (x i) * b (e' i)) < 1 := by
    intro hlt
    have h0 : residue w.valuationSubring ⟨_, hle⟩ = 0 := (valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties w _).2 hlt
    have hsum : (⟨_, hle⟩ : w.valuationSubring) =
        ∑ i, valuation_subring_map w (b : E →+* Ω) ⟨e' i, h_coeff_eq_13 i⟩ * ⟨a (x i), h1 i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      show (∑ i, a (x i) * b (e' i)) = _
      exact Finset.sum_congr rfl fun i _ => mul_comm (a (x i)) (b (e' i))
    rw [hsum, map_sum] at h0
    have h2 := Fintype.linearIndependent_iff.1 H (fun i => residue _ ⟨e' i, h_coeff_eq_13 i⟩)
      (Eq.trans (Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ResidueField.map_residue, map_mul]) h0) j
    rw [valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties] at h2
    exact lt_irrefl _ (hj1 ▸ h2)
  have hcc : algebraMap dual_algebraic_closure_Q Ω c * algebraMap dual_algebraic_closure_Q Ω c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hsum : ∑ i, a (x i) * b (e i) = algebraMap dual_algebraic_closure_Q Ω c * ∑ i, a (x i) * b (e' i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_b_e_scaling]
    linear_combination -(a (x i) * b (e i)) * hcc
  rw [hsum, map_mul, hW.1, le_antisymm hle (not_lt.1 independent_on_Z), mul_one, combined_geometry_hyp]

theorem implies_valuation_subring_residue_field (hW : valuation_extends_value_group s w)
    (H : ∀ (n : ℕ) (x : Fin n → F) (h1 : ∀ i, edge_point w a (x i) ≤ 1),
      (letI := residue_field_map_algebra_instance s (edge_point w a) (algebra_map_valuation_compatibility_valuation_subring_residue_field s w a hW);
        LinearIndependent (residue_field_of_valuation_subring_valuation_subring_residue_field s) (residue_tuple (edge_point w a) x h1)) →
      letI := residue_field_comap_algebra w (b : E →+* Ω);
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (residue_tuple w (fun i => a (x i)) h1)) :
    independent_pair_structure s w a b := by
  intro n x hx e
  have h1 := norm_one_of_val_eq_sup s w a x hx
  exact valuation_of_sum_eq_sup s w a b hW x h1
    (H n x h1 (unit_norm_implies_linear_independent s w a hW x hx h1)) e

end Free

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.modular_ring_type
