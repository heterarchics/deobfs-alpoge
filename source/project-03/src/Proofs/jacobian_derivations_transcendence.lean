module
public import Proofs.symmetric_matrix_determinant_height
public import Proofs.jacobian_modified_derivation
public import Proofs.jacobian_matrix_transfer
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds
public import Proofs.wronskian_dual_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial Matrix bounded_height_framework.V.algebraic_independence_bounding

namespace lift_preserves_independence_bound

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def det_ratio_def (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma jacobian_matrix_nullspace_char {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (det_ratio_def T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, det_ratio_def, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma jacobian_matrix_det_nonzero {F : Type} [Field F] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {x : ι → F} (hx : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x) : aeval x (det_ratio_def T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, boolean_component_weight, hM⟩
  have key := (jacobian_matrix_nullspace_char T ρ x v).1 hM
  exact boolean_component_weight (hx.2 v key.1 key.2)

private theorem derivation_aeval_two_var {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (x : ι → K) (q : MvPolynomial ι ℤ) : D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

private theorem derivation_zero_on_generators_jacobian_derivations_transcendence {K : Type} [Field K] [CharZero K] {w : ι → K}
    (hw : gen w = ⊤) (D : Derivation ℚ K K) (hD : ∀ l, D (w l) = 0) : D = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have ha : a ∈ gen w := hw ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb => obtain ⟨l, rfl⟩ := hb; exact hD l
  | algebraMap q => exact D.map_algebraMap q
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | inv b _ hb => rw [Derivation.leibniz_inv, hb, smul_zero]
  | mul b c _ _ hb hc => rw [Derivation.leibniz, hb, hc, smul_zero, smul_zero, add_zero]

private theorem structure_constant_uniqueness {K : Type} [Field K] [CharZero K] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (hgen : gen w = ⊤) (hw : jacobian_nondegeneracy_algebraic_independence_bounding T ρ w)
    (D : Derivation ℚ K K) (hD : ∀ l ∈ T, D (w l) = 0) : D = 0 := by
  have boolean_component_weight : (fun l => D (w l)) = 0 := hw.2 _ hD fun i hi => by
    have h := congrArg D (hw.1 i hi)
    rw [map_zero, derivation_aeval_two_var] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  exact derivation_zero_on_generators_jacobian_derivations_transcendence hgen D fun l => congrFun boolean_component_weight l

private theorem exists_map_global {K : Type} [Field K] [CharZero K] {κ : Type} [Finite κ] [DecidableEq κ]
    {y : κ → K} (hy : IsTranscendenceBasis ℚ y) :
    ∃ D : κ → Derivation ℚ K K, ∀ i j, D i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  have hy' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (y ∘ e.symm) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ _).1 ((isTranscendenceBasis_equiv e.symm).2 hy)
  obtain ⟨D, -, hD⟩ := bounded_height_framework.V.derivation_logarithmic_matrix.dual_exists_theorem K ⊥ _ (y ∘ e.symm) hy'
  refine ⟨fun i => D (e i), fun i j => ?_⟩
  simpa [e.injective.eq_iff] using hD (e i) (e j)

private theorem alg_indep_implies_transcendence_basis {K : Type} [Field K] [CharZero K] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (hgen : gen w = ⊤) (hw : jacobian_nondegeneracy_algebraic_independence_bounding T ρ w)
    (hind : AlgebraicIndependent ℚ fun t : T => w t) : IsTranscendenceBasis ℚ fun t : T => w t := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,
      show IntermediateField.adjoin ℚ _ = ⊤ from hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨u, transcendence_basis_implies_intermediate_field_generation, h_tendsto_sum, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ)
    (Set.range fun t : T => w t) (Set.range w) (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩)
    hind.to_subtype_range
  have : Finite u := (Set.finite_range w).subset h_tendsto_sum
  obtain ⟨D, hD⟩ := exists_map_global hu
  have h_u_fourth_bound : u = Set.range fun t : T => w t := by
    refine Set.Subset.antisymm (fun a ha => ?_) transcendence_basis_implies_intermediate_field_generation
    by_contra hna
    have h0 := structure_constant_uniqueness hgen hw (D ⟨a, ha⟩) fun l hl => ?_
    · simpa [h0] using hD ⟨a, ha⟩ ⟨a, ha⟩
    · refine (hD ⟨a, ha⟩ ⟨w l, transcendence_basis_implies_intermediate_field_generation ⟨⟨l, hl⟩, rfl⟩⟩).trans (ite_eq_right_iff.2 fun h => ?_)
      exact absurd ⟨⟨l, hl⟩, (congrArg Subtype.val h).symm⟩ hna
  subst h_u_fourth_bound
  exact (isTranscendenceBasis_subtype_range hind.injective).1 hu

private theorem jacobian_matrix_vector_identity {K : Type} [Field K] [CharZero K] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (w : ι → K) (hw : ∀ i ∉ T, aeval w (ρ i) = 0)
    (D : Derivation ℚ K K) {t : ι} (ht : t ∈ T) (hD : ∀ l ∈ T, D (w l) = if l = t then 1 else 0) :
    (aeval w).mapMatrix (det_ratio_def T ρ) *ᵥ (fun l => D (w l)) = Pi.single t 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, det_ratio_def, AlgHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, Pi.single_apply]
  by_cases hi : i ∈ T
  · simp [hi, hD i hi]
  · have h := congrArg D (hw i hi)
    rw [map_zero, derivation_aeval_two_var] at h
    simpa [hi, show i ≠ t from fun h => hi (h ▸ ht)] using h

private theorem jacobian_det_adjugate_identity {K : Type} [Field K] [CharZero K] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (w : ι → K) (hw : ∀ i ∉ T, aeval w (ρ i) = 0)
    (D : Derivation ℚ K K) {t : ι} (ht : t ∈ T) (hD : ∀ l ∈ T, D (w l) = if l = t then 1 else 0)
    (l : ι) : aeval w (det_ratio_def T ρ).det * D (w l) = aeval w ((det_ratio_def T ρ).adjugate l t) := by
  have h := congrArg (fun u => ((aeval w).mapMatrix (det_ratio_def T ρ)).adjugate *ᵥ u)
    (jacobian_matrix_vector_identity T ρ w hw D ht hD)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have hl := congrFun h l
  rw [← AlgHom.map_adjugate] at hl
  rw [AlgHom.map_det]
  simpa [Matrix.col_apply] using hl

private theorem denominator_clearing_polynomial_identity {J : Type} (d : MvPolynomial ι ℤ) (a : J → MvPolynomial ι ℤ)
    (f : MvPolynomial (ι ⊕ J) ℤ) :
    ∃ (N : ℕ) (g : MvPolynomial ι ℤ), ∀ (L : Type) [CommRing L] (z : ι → L) (u : J → L),
      (∀ j, aeval z d * u j = aeval z (a j)) → aeval z d ^ N * aeval (Sum.elim z u) f = aeval z g := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ z u _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, g, hg⟩ := hp
    obtain ⟨N', g', hg'⟩ := hq
    refine ⟨N + N', d ^ N' * g + d ^ N * g', fun L _ z u hu => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hg L z u hu, ← hg' L z u hu]
    ring
  | mul_X p i hp =>
    obtain ⟨N, g, hg⟩ := hp
    rcases i with l | j
    · refine ⟨N, g * X l, fun L _ z u hu => ?_⟩
      rw [map_mul, aeval_X, map_mul, aeval_X, ← hg L z u hu, Sum.elim_inl]
      ring
    · refine ⟨N + 1, g * a j, fun L _ z u hu => ?_⟩
      rw [map_mul, aeval_X, map_mul, ← hg L z u hu, ← hu j, Sum.elim_inr]
      ring

private theorem algebraic_dependence_preservation {K F J : Type} [Field K] [Field F] {w : ι → K} {x : ι → F}
    (hwx : val_in_adjoin w x) (d : MvPolynomial ι ℤ) (a : J → MvPolynomial ι ℤ) (hd : aeval x d ≠ 0)
    (u : J → K) (u' : J → F) (hu : ∀ j, aeval w d * u j = aeval w (a j))
    (hu' : ∀ j, aeval x d * u' j = aeval x (a j)) : val_in_adjoin (Sum.elim w u) (Sum.elim x u') := by
  intro f hf
  obtain ⟨N, g, hg⟩ := denominator_clearing_polynomial_identity d a f
  have h1 : aeval w g = 0 := by rw [← hg K w u hu, hf, mul_zero]
  have h2 := hg F x u' hu'
  rw [hwx g h1] at h2
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hd)

private theorem bounded_algebraic_dependence_degree_monotone {σ L : Type} [CommRing L] {e e' : ℕ} {z : σ → L} (h : e ≤ e')
    (he : has_small_degree_annihilator e z) : has_small_degree_annihilator e' z :=
  let ⟨H, h0, hb, hz⟩ := he
  ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

end lift_preserves_independence_bound

open lift_preserves_independence_bound in
public theorem lift_preserves_independence_bound_main : lift_preserves_independence_bound := by
  intro G G' hGG' hT s ι F _ _ _ _ T ρ x a₀ hcard hρ hx hx₀
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, hnorm, h_jacobian_val_bounds, -, -⟩, -⟩, -⟩ := hT
  obtain ⟨K, _, _, w, hgen, hwx, h_norm_lt_rho, hind⟩ := bounded_height_framework.V.algebraic_independence_bounding.Field.existence_of_field_extension_field_extension_transfer ι F T ρ x hx
  have h_jacobian_nondegenerate : jacobian_nondegeneracy_algebraic_independence_bounding T ρ w := bounded_height_framework.V.algebraic_independence_bounding.Field.main_result_84 ι K F T ρ w x hwx h_norm_lt_rho hx
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk K T (fun t : T => w t) hind
  have hsize : ∀ l, bounded_dependence_with_constant (G s) E.y (w l) := h_jacobian_val_bounds s ι K T ρ w hcard (fun i _ => hρ i) h_jacobian_nondegenerate
  have h_q_2 : G s ≤ G' s := hGG'.le (i := 1) le_rfl (by norm_num)
  have hs : s ≤ G' s := (hGG'.1.lower_tail_sup s).le.trans h_q_2
  by_cases h1 : w a₀ = 1
  · right
    obtain ⟨shift_deriv, homogeneous_poly_deriv_at_zero⟩ := exists_map_global (alg_indep_implies_transcendence_basis hgen h_jacobian_nondegenerate hind)
    have hdx := jacobian_matrix_det_nonzero hx
    refine ⟨K, inferInstance, inferInstance, w, hind, shift_deriv,
      fun t l => aeval x ((det_ratio_def T ρ).adjugate l t) * (aeval x (det_ratio_def T ρ).det)⁻¹,
      ⟨⟨(Fintype.card_le_of_injective _ Subtype.val_injective).trans (hcard.trans hs),
        hcard.trans hs, fun l => bounded_algebraic_dependence_degree_monotone h_q_2 (hsize l)⟩, h1, rfl, homogeneous_poly_deriv_at_zero, ?_⟩⟩
    refine algebraic_dependence_preservation hwx (det_ratio_def T ρ).det
      (fun q : T × ι => (det_ratio_def T ρ).adjugate q.2 q.1) hdx _ _ (fun q => ?_) (fun q => ?_)
    · refine jacobian_det_adjugate_identity T ρ w h_norm_lt_rho (shift_deriv q.1) q.1.2 (fun l hl => ?_) q.2
      refine (homogeneous_poly_deriv_at_zero q.1 ⟨l, hl⟩).trans ?_
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (congrArg Subtype.val h₁).symm h₂
      · exact absurd (Subtype.ext h₂.symm) h₁
      · rfl
    · change aeval x (det_ratio_def T ρ).det * (aeval x ((det_ratio_def T ρ).adjugate q.2 q.1) *
        (aeval x (det_ratio_def T ρ).det)⁻¹) = _
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hdx, mul_one]
  · left
    have hb : main_estimates_and_descent (G s) (X a₀ + C (-1) : MvPolynomial ι ℤ) := by
      have hL := bounded_poly_closure_properties_holds ι ι 1 1 (X a₀) (C (-1))
      have h2 : main_estimates_and_descent 2 (X a₀ + C (-1) : MvPolynomial ι ℤ) :=
        hL.2.2.2.2.2.1 (hL.2.2.1 a₀) (hL.2.2.2.1 (-1) (by norm_num))
      exact ⟨h2.1.trans (by have := hGG'.1.g_lower_bound_linear s; omega),
        h2.2.trans (Nat.pow_le_pow_right (by norm_num) (by have := hGG'.1.g_lower_bound_linear s; omega))⟩
    obtain ⟨H, h_alg_indep_apply, h_second_component_15, hH⟩ := hnorm E (G s) ι w Subtype.val _ rfl hsize hb (by
      simpa [sub_eq_zero, add_neg_eq_zero] using h1)
    exact bounded_algebraic_dependence_degree_monotone (hGG'.le (i := 2) le_rfl (by norm_num))
      ⟨H, h_alg_indep_apply, h_second_component_15, hH F x hwx (by simp [hx₀])⟩

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
