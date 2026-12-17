module
public import Proofs.algebraic_independence_vanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace integral_degree_bound

theorem derivation_killing_implies_algebraic {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (c : C)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := E) (K := C) D' hE
  have h0 : v c = 0 := hD v fun l => by
    rw [boolean_component_weight]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (boolean_component_weight c).trans (hD1 ())
  rw [h0] at h1
  exact zero_ne_one h1

theorem linear_dependence_transfer_derivation_algebraic_dependence_transfer {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (h_poly_witness : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) → ∀ i, ∑ a, h_poly_witness i a * v a = 0) (w : Fin n → Ω)
    (hw : ∀ i, ∑ a, lam i a • w a = 0) (j : Fin p') : ∑ a, h_poly_witness j a • w a = 0 := by
  classical
  let L : Fin p → (Fin n → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let L' : (Fin n → E) →ₗ[E] E := ∑ a, h_poly_witness j a • LinearMap.proj a
  have hL : ∀ i v, L i v = ∑ a, lam i a * v a := fun i v => by simp [L]
  have hL' : ∀ v, L' v = ∑ a, h_poly_witness j a * v a := fun v => by simp [L']
  have hmem : L' ∈ Submodule.span E (Set.range L) := mem_span_of_iInf_ker_le_ker fun v boolean_component_weight => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at boolean_component_weight
    rw [LinearMap.mem_ker, hL']
    exact h v (fun i => (hL i v) ▸ boolean_component_weight i) j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hmem
  have h_deg : ∀ a, h_poly_witness j a = ∑ i, c i * lam i a := fun a => by
    have := congrArg (fun f : (Fin n → E) →ₗ[E] E => f (Pi.single a 1)) hc
    simp [hL, hL', Pi.single_apply] at this
    exact this.symm
  calc ∑ a, h_poly_witness j a • w a = ∑ a, ∑ i, (c i * lam i a) • w a := by simp_rw [h_deg, Finset.sum_smul]
    _ = ∑ i, c i • ∑ a, lam i a • w a := by
      rw [Finset.sum_comm]
      simp_rw [Finset.smul_sum, mul_smul]
    _ = 0 := by simp [hw]

end integral_degree_bound

open schur_vanishing_and_height_bounds.independence_via_derivations

theorem schanuel_like_polynomial_relation {G : ℕ → ℕ} (hG : size_bound_class.entropy_admissibility G) (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) {E C : Type} [Field E] [CharZero E]
    [Field C] [CharZero C] [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C)
    (hu : AlgebraicIndependent ℚ u) {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, bounded_dependence_with_constant g u (y l)) (c : C) (hc : bounded_dependence_with_constant g u c)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), poly_of_mv_poly_bounded_bounded_model_framework (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom c = 0 := by
  classical
  have is_algebraic_adjoin : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) c :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (integral_degree_bound.derivation_killing_implies_algebraic y c hD)
  obtain ⟨t, product_valuation_bound_relation_valuation_construction⟩ := (AlgebraicIndependent.matroid ℚ C).exists_isBasis (Set.range y)
  obtain ⟨hind, h_bound_72, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 product_valuation_bound_relation_valuation_construction
  have hct : IsAlgebraic (Algebra.adjoin ℚ t) c :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis product_valuation_bound_relation_valuation_construction).2 is_algebraic_adjoin
  have hti : AlgebraicIndependent ℚ (Subtype.val : t → C) := hind
  have : Fintype t := ((Set.finite_range y).subset h_bound_72).fintype
  choose e he using fun s : t => h_bound_72 s.2
  have e_injective : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim c Subtype.val
  let EB : alg_indep_data_algebraic_independence_bounding := ⟨C, Fin a, u, hu⟩
  have weighted_monomial_function : EB.good_tuple_structure_truncated_gauge_approximation g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e e_injective
      omega
    · rintro (_ | s)
      · exact hc
      · change bounded_dependence_with_constant g u (s : C)
        rw [← he s]
        exact hy _
  have not_indep_x : ¬ AlgebraicIndependent ℚ z := by
    rw [hti.option_iff_transcendental]
    intro pred_trace
    refine pred_trace ?_
    rw [Subtype.range_coe]
    exact hct
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := hG.2.2.1 EB g (Option t) z weighted_monomial_function not_indep_x
  have h_g_dominates : G g ≤ G (G g) := by
    refine h_bounded_3.1 ?_
    have h1 := h_bounded_3.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => h_alg_indep_apply ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := step_base_weak_bound.g_tightness_option_equiv h_second_component_16
  have h_y_decomp : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans h_g_dominates), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_12, -⟩ := bounded_poly_closure_properties_holds t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact h_aeval_eq_12 (step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding h_g_dominates (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      exact hP0 (Polynomial.ext fun k => by rw [cubic_diophantine_bound_for_helper_fn k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h_y_decomp]
    exact aeval_nonzero_transfer hti hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [h_y_decomp.symm]
    rw [hcomp, step_base_weak_bound.eval_optionEquivLeft_aeval]
    exact h_coeff_degree_3

theorem linear_dependence_iff_transfer {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (h_poly_witness : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) ↔ ∀ i, ∑ a, h_poly_witness i a * v a = 0) (w : Fin n → Ω) :
    (∀ i, ∑ a, lam i a • w a = 0) ↔ ∀ i, ∑ a, h_poly_witness i a • w a = 0 := by
  exact ⟨fun hw => integral_degree_bound.linear_dependence_transfer_derivation_algebraic_dependence_transfer lam h_poly_witness (fun v => (h v).1) w hw,
    fun hw => integral_degree_bound.linear_dependence_transfer_derivation_algebraic_dependence_transfer h_poly_witness lam (fun v => (h v).2) w hw⟩

end valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
