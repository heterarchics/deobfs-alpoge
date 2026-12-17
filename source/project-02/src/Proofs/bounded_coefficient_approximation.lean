module
public import Proofs.germ_derivations_valuation
public import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_l1_norm_polynomial_l1_norm_height)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open Fintype (card)

namespace approximation_algebraic_properties

private theorem property_monotone_in_b {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (hb : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : height_bound_implications.algebraic_height_bounds_4.MainHypothesis X b P) : height_bound_implications.algebraic_height_bounds_4.MainHypothesis X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem rename_injective_height_transfer_and_size_bounds {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {X b : ℕ}
    {P : MvPolynomial σ ℤ} (hP : height_bound_implications.algebraic_height_bounds_4.MainHypothesis X b P) : height_bound_implications.algebraic_height_bounds_4.MainHypothesis X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  rw [h]
  exact hP.2

private theorem X_s {σ : Type} {B b : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (i : σ) :
    height_bound_implications.algebraic_height_bounds_4.MainHypothesis B b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  have h : mv_polynomial_l1_norm_polynomial_l1_norm_height (X i : MvPolynomial σ ℤ) = 1 := by
    rw [X, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]
    rfl
  rw [h]
  exact Nat.one_le_pow _ _ hB

private theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem size_succ_eq_sq (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

private theorem monotone_in_L {σ K : Type} [CommRing K] {y : σ → K} {f : K} {X L L' : ℕ} (hX : 1 ≤ X) (h : L ≤ L')
    (hf : field_extension_data X L y f) : field_extension_data X L' y f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  exact ⟨P, hP, property_monotone_in_b hX (size_monotone_inductive_step_arithmetic h) hs, h0⟩

private theorem approximation_injective_reindex {σ σ' K : Type} [CommRing K] {y : σ → K} {y' : σ' → K} {g : σ → σ'}
    (hg : Function.Injective g) (hy : ∀ i, y' (g i) = y i) {X L : ℕ} {f : K} (hf : field_extension_data X L y f) :
    field_extension_data X L y' f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  refine ⟨rename (Option.map g) P, fun h => hP (rename_injective _ (Option.map_injective hg)
    (h.trans (map_zero _).symm)), rename_injective_height_transfer_and_size_bounds (Option.map_injective hg) hs, ?_⟩
  have hc : (fun o : Option σ' => o.elim f y') ∘ Option.map g = fun o => o.elim f y := by
    funext o
    cases o <;> simp [hy]
  rw [aeval_rename, hc]
  exact h0


section Simple
variable {σ K : Type} [Field K] (y : σ → K)

private def mv_to_poly_equiv (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem eval_option_poly_eval_eq (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (mv_to_poly_equiv y P).eval x = aeval (fun o : Option σ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mv_to_poly_equiv]
  | add p q hp hq => simp_all [mv_to_poly_equiv]
  | mul_X p n hp => cases n <;> simp_all [mv_to_poly_equiv]

private theorem equiv_pderiv_inr_none (P : MvPolynomial (Option σ) ℤ) :
    mv_to_poly_equiv y (pderiv none P) = (mv_to_poly_equiv y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mv_to_poly_equiv]
  | add p q hp hq => simp_all [mv_to_poly_equiv]
  | mul_X p n hp => cases n <;> simp_all [mv_to_poly_equiv, Derivation.leibniz] <;> ring

private theorem iterated_derivative_degree_bound {τ : Type} (i : τ) {b : ℕ} {P : MvPolynomial τ ℤ} (hP : P.totalDegree ≤ b)
    (k : ℕ) : ((pderiv i)^[k] P).totalDegree ≤ b ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height ((pderiv i)^[k] P) ≤ b ^ k * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  induction k with
  | zero => exact ⟨hP, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.pderiv_total_degree_le_sub_one _ i).trans ih.1,
      (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_pderiv_le _ i).trans ?_⟩
    calc _ ≤ b * (b ^ k * mv_polynomial_l1_norm_polynomial_l1_norm_height P) := Nat.mul_le_mul ih.1 ih.2
      _ = b ^ (k + 1) * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by ring

private theorem power_inequality {X b k : ℕ} (hX : 2 ≤ X) (hk : k < b) : b ^ k * X ^ b ≤ X ^ (b * b) := by
  have hb : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  calc b ^ k * X ^ b ≤ (X ^ b) ^ (b - 1) * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hb k).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)))
    _ = X ^ (b * b) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring

private theorem iterated_partial_deriv_nonvanishing [CharZero K] (hy : AlgebraicIndependent ℚ y) {X L : ℕ} (hX : 2 ≤ X) {f : K}
    (hf : field_extension_data X L y f) : ∃ Q : MvPolynomial (Option σ) ℤ, height_bound_implications.algebraic_height_bounds_4.MainHypothesis X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim f y) Q = 0 ∧ aeval (fun o : Option σ => o.elim f y) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, h_alg_indep_apply, hHs, h_remaining_21⟩ := hf
  set q := mv_to_poly_equiv y H with hq
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have zero_character_bounded_denominator : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_alg_indep_apply)
  have bounded_integral_power_and_root : q.IsRoot f := by rw [Polynomial.IsRoot, hq, eval_option_poly_eval_eq]; exact h_remaining_21
  set m := q.rootMultiplicity f with h_m_def
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos zero_character_bounded_denominator).mpr bounded_integral_power_and_root
  have kernel_nonzero : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [h_m_def, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f zero_character_bounded_denominator)
  have hmb : m ≤ size L := by
    have total_coeff_degree : m ≤ q.natDegree := by
      by_contra h
      exact kernel_nonzero (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine total_coeff_degree.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hHs.1
  have tower_growth_result : ∀ k, mv_to_poly_equiv y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', equiv_pderiv_inr_none, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := iterated_derivative_degree_bound none hHs.1 (m - 1)
    rw [size_succ_eq_sq]
    refine ⟨h1.trans (Nat.le_mul_of_pos_right _ (by unfold size; positivity)), h2.trans ?_⟩
    exact (Nat.mul_le_mul_left _ hHs.2).trans (power_inequality hX (by omega))
  · rw [← eval_option_poly_eval_eq, tower_growth_result]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← eval_option_poly_eval_eq, tower_growth_result, Nat.succ_eq_add_one, hsucc]
    exact kernel_nonzero

end Simple

section Point

private theorem val_agrees_with_phi_height_bound_roth_theorem_2 {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {w : K} (hw : w ∈ z.A) :
    z.val w = z.φ ⟨w, hw⟩ := by
  simp [pointed_stalk_hom.val, hw]

private theorem val_respects_aeval {K F ι : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {y : ι → K} (hy : ∀ i, y i ∈ z.A)
    (P : MvPolynomial ι ℤ) : aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  set y_coord : ι → z.A := fun i => ⟨y i, hy i⟩
  have h1 : ∀ P : MvPolynomial ι ℤ, aeval y P = ((aeval y_coord P : z.A) : K) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, y_coord]
  have h2 : ∀ P : MvPolynomial ι ℤ, z.φ (aeval y_coord P) = aeval (z.val ∘ y) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, y_coord, val_agrees_with_phi_height_bound_roth_theorem_2 z (hy n)]
  rw [h1]
  exact ⟨(aeval y_coord P).2, by rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (aeval y_coord P).2]; exact h2 P⟩

private theorem sum_zero_on_subset {τ R : Type} [Fintype τ] [DecidableEq τ] [CommRing R] (U : Finset τ) (v B : τ → R)
    (frame_derivative_formula : ∀ l ∈ U, v l = 0) : ∑ l, v l * B l = ∑ l : {l // l ∉ U}, B l * v l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  rw [Finset.sum_eq_zero (fun l _ => by simp [frame_derivative_formula l l.2]), zero_add]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem lift_zero_from_valuation {K F τ : Type} [Field K] [Field F] [Fintype τ] (z : pointed_stalk_hom K F) (U : Finset τ)
    (A : τ → τ → K) (hA : ∀ i l, A i l ∈ z.A)
    (hF : ∀ v : τ → F, (∀ l ∈ U, v l = 0) → (∀ i ∉ U, ∑ l, v l * z.val (A i l) = 0) → v = 0)
    (w : τ → K) (hw : ∀ l ∈ U, w l = 0) (hs : ∀ i ∉ U, ∑ l, w l * A i l = 0) : w = 0 := by
  classical
  let canonical_measure_existence_and_properties : Matrix {l // l ∉ U} {l // l ∉ U} z.A := fun i l => ⟨A i l, hA i l⟩
  have det_bound_divisibility : canonical_measure_existence_and_properties.det ≠ 0 := by
    intro h0
    have hF0 : (z.φ.mapMatrix canonical_measure_existence_and_properties).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hF0
    set v : τ → F := fun l => if h : l ∈ U then 0 else u ⟨l, h⟩
    have cons_le_sum_pairs : ∀ l ∈ U, v l = 0 := fun l hl => by simp [v, hl]
    have frame_derivative_formula : v = 0 := by
      refine hF v cons_le_sum_pairs (fun i hi => ?_)
      rw [sum_zero_on_subset U v _ cons_le_sum_pairs]
      have height_bound_bilinear := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at height_bound_bilinear
      rw [← height_bound_bilinear]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, val_agrees_with_phi_height_bound_roth_theorem_2 z (hA i l), canonical_measure_existence_and_properties]
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun frame_derivative_formula l)
  have hK : ((z.A.subtype).mapMatrix canonical_measure_existence_and_properties).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    exact det_bound_divisibility (Subtype.ext (by simpa using h))
  have hw' : (fun l : {l // l ∉ U} => w l) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hK (funext fun i => ?_)
    have h := hs i i.2
    rw [sum_zero_on_subset U w _ hw] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact h
  funext l
  by_cases hl : l ∈ U
  · exact hw l hl
  · exact congrFun hw' ⟨l, hl⟩

end Point

private theorem pderiv_rename_injective_approximation_algebraic_properties {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem subst_aeval_eq {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem pderiv_subst_eq {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem approximation_implies_is_algebraic {σ K : Type} [Field K] [CharZero K] {y : σ → K} {X L : ℕ} {f : K}
    (hy : AlgebraicIndependent ℚ y) (hf : field_extension_data X L y f) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) f := by
  obtain ⟨H, hH, -, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := hf
  by_contra hna
  have pred_trace : Transcendental (Algebra.adjoin ℚ (Set.range y)) f := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy f).2 pred_trace
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact house_zero_eq_zero_house_function_and_theta_polynomials)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

private theorem is_algebraic_map_preservation {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {E : IntermediateField ℚ A} {E' : IntermediateField ℚ B} (h : ∀ y ∈ E, φ y ∈ E') {x : A}
    (hx : IsAlgebraic E x) : IsAlgebraic E' (φ x) := by
  obtain ⟨q, hq, q_pair⟩ := hx
  let ψ : E →+* E' :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hq, ?_⟩
  have hcomp : (algebraMap E' B).comp ψ = φ.comp (algebraMap E A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, q_pair,
    map_zero]

private def comap_to_intermediate_field {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end approximation_algebraic_properties

open approximation_algebraic_properties in
theorem chain_to_germ_specialization_extension_instance : approximation_algebraic_properties := by
  intro hr_applied hDE hDX h_intro_103 F₀ F _ _ _ _ 𝒢 a X L π τ _ _ p U ρ ω hsa h_a_le_l hX hcard hp hρ het
  classical
  let z₀ : pointed_stalk_hom 𝒢.K F := ⟨𝒢.z.A, (algebraMap F₀ F).comp 𝒢.z.φ⟩
  have hz₀ : ∀ x, z₀.val x = algebraMap F₀ F (𝒢.z.val x) := by
    intro x
    by_cases hx : x ∈ 𝒢.z.A
    · rw [val_agrees_with_phi_height_bound_roth_theorem_2 z₀ hx, val_agrees_with_phi_height_bound_roth_theorem_2 𝒢.z hx]
      rfl
    · simp [pointed_stalk_hom.val, hx, z₀]
  have h_lifted_bound : jacobian_nondegeneracy_algebraic_independence_bounding U (fun i => subst (z₀.val ∘ p) (ρ i)) ω := by
    have hc : z₀.val ∘ p = fun k => algebraMap F₀ F (𝒢.z.val (p k)) := funext fun k => hz₀ (p k)
    rw [hc]
    exact het
  obtain ⟨K', hK', hA', x', z', hloc, complex_sign_to_zmod2, hx', heq, hind, htop⟩ :=
    hr_applied 𝒢.K F π τ z₀ p U ρ ω (fun k => (hp k).1) 𝒢.fraction_ring_representation h_lifted_bound
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap 𝒢.K K').injective
  have hxA : ∀ t, x' t ∈ z'.A := fun t => (hx' t).1
  have h_44 : ∀ k, algebraMap 𝒢.K K' (p k) ∈ z'.A := fun k => (complex_sign_to_zmod2 _ (hp k).1).1
  let eq : Fin 𝒢.s ⊕ U ≃ Fin (𝒢.s + U.card) := (Equiv.sumCongr (Equiv.refl _) U.equivFin).trans finSumFinEquiv
  let y₀ : Fin 𝒢.s ⊕ U → K' := Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) fun u => x' u
  let T' : Fin (𝒢.s + U.card) → K' := fun k => y₀ (eq.symm k)
  have h_one_le_t_pow : ∀ w, T' (eq w) = y₀ w := fun w => by simp [T']
  have h_mem_4 : ∀ k, T' k ∈ z'.A := by
    intro k
    show y₀ (eq.symm k) ∈ z'.A
    generalize eq.symm k = w
    rcases w with i | u
    · exact (complex_sign_to_zmod2 _ (𝒢.mem i)).1
    · exact hxA u
  let A : τ → τ → K' := fun i l => aeval (Sum.elim (algebraMap 𝒢.K K' ∘ p) x') (pderiv (Sum.inr l) (ρ i))
  have hyA : ∀ l, Sum.elim (algebraMap 𝒢.K K' ∘ p) x' l ∈ z'.A := by
    rintro (k | t)
    · exact h_44 k
    · exact hxA t
  have hyV : z'.val ∘ Sum.elim (algebraMap 𝒢.K K' ∘ p) x' = Sum.elim (z₀.val ∘ p) ω := by
    funext l
    rcases l with k | t
    · exact (complex_sign_to_zmod2 _ (hp k).1).2
    · exact (hx' t).2
  have existence_of_differentiable_determinant_function : ∀ w : τ → K', (∀ l ∈ U, w l = 0) → (∀ i ∉ U, ∑ l, w l * A i l = 0) → w = 0 := by
    refine lift_zero_from_valuation z' U A (fun i l => (val_respects_aeval z' hyA _).1) fun v frame_derivative_formula hs => h_lifted_bound.2 v frame_derivative_formula fun i hi => ?_
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (hs i hi)
    show v l * aeval ω (pderiv l (subst (z₀.val ∘ p) (ρ i))) = v l * z'.val (A i l)
    rw [pderiv_subst_eq, subst_aeval_eq, (val_respects_aeval z' hyA _).2, hyV]
  have hQ : ∀ k, ∃ Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ, height_bound_implications.algebraic_height_bounds_4.MainHypothesis X (size (L + 1)) Q ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) Q = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) (pderiv none Q) ≠ 0 :=
    fun k => iterated_partial_deriv_nonvanishing 𝒢.T 𝒢.basis.1 hX (hp k).2
  choose Q hQs h_log_height_nonneg_2 h_q_plus_one_bound using hQ
  let T₀ : Finset (Fin 𝒢.s ⊕ (π ⊕ τ)) := (Finset.univ : Finset (Fin 𝒢.s)).disjSum ((∅ : Finset π).disjSum U)
  let monotone_in_g_independence_valuation : π → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ (π ⊕ τ) := fun k o => o.elim (Sum.inr (Sum.inl k)) Sum.inl
  have finrank_pos_6 : ∀ k, Function.Injective (monotone_in_g_independence_valuation k) := by
    intro k o o' h
    cases o <;> cases o' <;> simp_all [monotone_in_g_independence_valuation]
  let ρ' : Fin 𝒢.s ⊕ (π ⊕ τ) → MvPolynomial (Fin 𝒢.s ⊕ (π ⊕ τ)) ℤ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (monotone_in_g_independence_valuation k) (Q k)) fun t => rename Sum.inr (ρ t))
  let par_or_unit : Fin 𝒢.s ⊕ (π ⊕ τ) → K' :=
    Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) (Sum.elim (fun k => algebraMap 𝒢.K K' (p k)) x')
  have off_diag_param_eq : ∀ k, par_or_unit ∘ monotone_in_g_independence_valuation k = algebraMap 𝒢.K K' ∘ fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T := by
    intro k
    funext o
    cases o <;> rfl
  have h_off_diag_comp : par_or_unit ∘ Sum.inr = Sum.elim (algebraMap 𝒢.K K' ∘ p) x' := by
    funext l
    cases l <;> rfl
  have inl_mem_t0 : ∀ i, (Sum.inl i : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ := fun i => by simp [T₀]
  have inr_inl_not_mem : ∀ k, (Sum.inr (Sum.inl k) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∉ T₀ := fun k => by simp [T₀]
  have inr_inr_mem_iff : ∀ t, (Sum.inr (Sum.inr t) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ ↔ t ∈ U := fun t => by simp [T₀]
  have h_jacobian_val_bounds : jacobian_nondegeneracy_algebraic_independence_bounding T₀ ρ' par_or_unit := by
    refine ⟨?_, fun v frame_derivative_formula hs => ?_⟩
    · rintro (i | k | t) hi
      · exact absurd (inl_mem_t0 i) hi
      · show aeval par_or_unit (rename (monotone_in_g_independence_valuation k) (Q k)) = 0
        rw [aeval_rename, off_diag_param_eq, MvPolynomial.aeval_algebraMap_apply, h_log_height_nonneg_2, map_zero]
      · show aeval par_or_unit (rename Sum.inr (ρ t)) = 0
        rw [aeval_rename, h_off_diag_comp]
        exact heq t fun h => hi ((inr_inr_mem_iff t).2 h)
    · have hk : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
        intro k
        have h := hs _ (inr_inl_not_mem k)
        change ∑ l, v l * aeval par_or_unit (pderiv l (rename (monotone_in_g_independence_valuation k) (Q k))) = 0 at h
        rw [pderiv_rename_injective_approximation_algebraic_properties (finrank_pos_6 k), off_diag_param_eq, Fintype.sum_option] at h
        simp only [MvPolynomial.aeval_algebraMap_apply] at h
        rw [Finset.sum_eq_zero (fun i _ => by simp [monotone_in_g_independence_valuation, frame_derivative_formula _ (inl_mem_t0 i)]), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right ((map_ne_zero _).2 (h_q_plus_one_bound k))
      have ht : (fun t => v (Sum.inr (Sum.inr t))) = 0 := by
        refine existence_of_differentiable_determinant_function _ (fun l hl => frame_derivative_formula _ ((inr_inr_mem_iff l).2 hl)) fun i hi => ?_
        have h := hs _ fun h => hi ((inr_inr_mem_iff i).1 h)
        change ∑ l, v l * aeval par_or_unit (pderiv l (rename Sum.inr (ρ i))) = 0 at h
        rw [pderiv_rename_injective_approximation_algebraic_properties Sum.inr_injective, h_off_diag_comp, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun k _ => by simp [hk k]), zero_add] at h
        exact h
      funext l
      rcases l with i | k | t
      · exact frame_derivative_formula _ (inl_mem_t0 i)
      · exact hk k
      · exact congrFun ht t
  have h_antidiag_card_bound : card (Fin 𝒢.s ⊕ (π ⊕ τ)) ≤ 2 ^ (a + 2) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h1 := a.lt_two_pow_self
    rw [show 2 ^ (a + 2) = 4 * 2 ^ a by ring]
    generalize 2 ^ a = N at h1 hcard ⊢
    omega
  have h_j_bound_5 : ∀ i, height_bound_implications.algebraic_height_bounds_4.MainHypothesis X (size (L + 1)) (ρ' i) := by
    rintro (i | k | t)
    · exact ⟨by simp [ρ'], by simp [ρ', mv_polynomial_l1_norm_polynomial_l1_norm_height]⟩
    · exact rename_injective_height_transfer_and_size_bounds (finrank_pos_6 k) (hQs k)
    · exact rename_injective_height_transfer_and_size_bounds Sum.inr_injective (property_monotone_in_b (by omega) (size_monotone_inductive_step_arithmetic (by omega)) (hρ t))
  let φ : Fin 𝒢.s ⊕ U → T₀ :=
    Sum.elim (fun i => ⟨Sum.inl i, inl_mem_t0 i⟩) fun u => ⟨Sum.inr (Sum.inr u.1), (inr_inr_mem_iff u).2 u.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | u) (i' | u') h <;> simp [φ] at h ⊢
      · exact h
      · exact h
    · rintro ⟨i | k | t, hm⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact absurd hm (inr_inl_not_mem k)
      · exact ⟨Sum.inr ⟨t, (inr_inr_mem_iff t).1 hm⟩, rfl⟩
  let e₀ := Equiv.ofBijective φ hφ
  have hsize : ∀ t, field_extension_data X (L + threshold_power a 1) T' (x' t) := by
    intro t
    have h := h_intro_103 a X (L + 1) K' (Fin 𝒢.s ⊕ (π ⊕ τ)) T₀ ρ' (MvPolynomial.X (Sum.inr (Sum.inr t))) par_or_unit h_antidiag_card_bound
      (by omega) hX h_j_bound_5 (X_s (by omega) (by unfold size; exact Nat.one_le_two_pow) _) h_jacobian_val_bounds
    rw [aeval_X] at h
    refine monotone_in_L (by omega) (by simp only [threshold_power, pow_one]; omega)
      (approximation_injective_reindex (g := fun t => eq (e₀.symm t)) (fun t t' h => e₀.symm.injective (eq.injective h))
        (fun t => ?_) h)
    rw [h_one_le_t_pow]
    conv_rhs => rw [← e₀.apply_symm_apply t]
    generalize e₀.symm t = w
    rcases w with i | u <;> rfl
  have h_alg_independent : AlgebraicIndependent ℚ T' := by
    have hs := AlgebraicIndependent.sumElim_comp 𝒢.basis.1 hind
    convert hs.comp (fun k => (eq.symm k).swap) (fun k k' h => eq.symm.injective (by simpa using congrArg Sum.swap h))
      using 1
    funext k
    simp only [T', Function.comp_apply]
    generalize eq.symm k = w
    rcases w with i | u <;> rfl
  have hbasis : IsTranscendenceBasis ℚ T' := by
    refine h_alg_independent.isTranscendenceBasis_iff_isAlgebraic.2
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun f => ?_⟩)
    let M : Subfield K' := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T')) K').toSubfield
    have hK : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ M := by
      intro f
      have hf : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range 𝒢.T)) f :=
        (IntermediateField.isAlgebraic_adjoin_iff_top.mpr 𝒢.basis.isAlgebraic).isAlgebraic f
      refine mem_algebraicClosure_iff.2 (is_algebraic_map_preservation (algebraMap 𝒢.K K') (fun y hy => ?_) hf)
      have hle : IntermediateField.adjoin ℚ (Set.range 𝒢.T) ≤
          comap_to_intermediate_field (algebraMap 𝒢.K K') (IntermediateField.adjoin ℚ (Set.range T')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨eq (Sum.inl i), h_one_le_t_pow _⟩
      exact hle hy
    have hN : IntermediateField.adjoin 𝒢.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact mem_algebraicClosure_iff.2 (approximation_implies_is_algebraic h_alg_independent (hsize t))
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : f ∈ _))
  obtain ⟨D', -, hD'⟩ := hDE K' ⊥ (𝒢.s + U.card) T'
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K')).mp hbasis)
  have fraction_surj : Subfield.closure (z'.A : Set K') = ⊤ := by
    have k_subset_s : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ Subfield.closure (z'.A : Set K') := by
      have hle : Subfield.closure (𝒢.z.A : Set 𝒢.K) ≤
          (Subfield.closure (z'.A : Set K')).comap (algebraMap 𝒢.K K') := by
        rw [Subfield.closure_le]
        intro f hf
        exact Subfield.subset_closure (complex_sign_to_zmod2 f hf).1
      intro f
      have hf : f ∈ Subfield.closure (𝒢.z.A : Set 𝒢.K) := by rw [𝒢.fraction_ring_representation]; exact Subfield.mem_top f
      exact hle hf
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin 𝒢.K (Set.range x') := htop ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin 𝒢.K (Set.range x')).toSubfield ≤ Subfield.closure (z'.A : Set K') := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨g, rfl⟩ | ⟨t, rfl⟩)
      · exact k_subset_s g
      · exact Subfield.subset_closure (hxA t)
    exact hle hf
  let 𝒢' : Germ F :=
    { K := K', s := 𝒢.s + U.card, T := T', basis := hbasis, D := D', dual := hD', z := z', isLocal := hloc,
      fraction_ring_representation := fraction_surj, mem := h_mem_4 }
  have hderiv : ∀ (k : Fin (𝒢.s + U.card)) (δ : Derivation ℚ 𝒢.K 𝒢.K),
      (∀ l, D' k (T' (eq (Sum.inl l))) = algebraMap 𝒢.K K' (δ (𝒢.T l))) →
      ∀ x, D' k (algebraMap 𝒢.K K' x) = algebraMap 𝒢.K K' (δ x) := by
    intro k δ hT x
    let d : Derivation ℚ 𝒢.K K' := (D' k).compAlgebraMap 𝒢.K - (Algebra.linearMap 𝒢.K K').compDer δ
    have hd : d = 0 := hDX 𝒢.K ⊥ K' (Fin 𝒢.s) 𝒢.T
      ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis) d
      (fun y hy => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
        exact d.map_algebraMap q)
      (fun l => by
        have h := hT l
        simp only [h_one_le_t_pow, y₀, Sum.elim_inl] at h
        simp [d, h])
    have h := congrArg (fun d' : Derivation ℚ 𝒢.K K' => d' x) hd
    simp only [d, Derivation.zero_apply] at h
    simpa [sub_eq_zero] using h
  let ε : 𝒢.structure_embedding 𝒢' :=
    { j := algebraMap 𝒢.K K'
      e := ⟨fun i => eq (Sum.inl i), fun i i' h => Sum.inl_injective (eq.injective h)⟩
      coord := fun i => h_one_le_t_pow (Sum.inl i)
      val := fun x hx => ⟨(complex_sign_to_zmod2 x hx).1, (complex_sign_to_zmod2 x hx).2.trans (hz₀ x)⟩
      deriv := fun x => ⟨fun i => hderiv (eq (Sum.inl i)) (𝒢.D i) (fun l => by
          rw [hD', 𝒢.dual]
          by_cases h : i = l
          · subst h
            simp
          · have h' : eq (Sum.inl i) ≠ eq (Sum.inl l) := fun h' => h (Sum.inl_injective (eq.injective h'))
            simp [h, h']) x,
        fun k hk => by
          have h := hderiv k 0 (fun l => by
            have exists_compatible_beta : k ≠ eq (Sum.inl l) := fun h' => hk ⟨l, h'.symm⟩
            simp [hD', exists_compatible_beta]) x
          simpa using h⟩ }
  exact ⟨𝒢', ε, x', eq, fun t => ⟨⟨hxA t, hsize t⟩, (hx' t).2⟩, fun i => rfl, fun u => h_one_le_t_pow (Sum.inr u),
    fun t ht => heq t ht⟩

end bounded_height_framework.V.height_bound_roth_theorem
