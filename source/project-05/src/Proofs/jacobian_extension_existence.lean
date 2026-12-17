module
public import Proofs.bounded_step_existence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

structure extension_structure (G w' : ℕ → ℕ) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T₀ : Finset ι) (ρ₀ : ι → MvPolynomial ι ℤ) (x : ι → F) (m₀ : ℕ) : Type 1 where
  T : Finset ι
  ρ : ι → MvPolynomial ι ℤ
  m : ℕ
  le : m ≤ (bound_via_function w')^[Fintype.card ι] m₀
  main_hypothesis_basic_bounds : m₀ ≤ m
  sub : T ⊆ T₀
  keep : ∀ i ∉ T₀, ρ i = ρ₀ i
  etale : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x
  bounded : ∀ i ∉ T, bounded_height_number_field_structure m (ρ i)
  not_bounded_dependence : ¬ bounded_algebraic_dependence (w' m) fun t : T => x t
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  w : ι → K
  gen_eq_top_2 : gen w = ⊤
  spec : structure_equivalence_under_substitution w x
  rel : ∀ i ∉ T, aeval w (ρ i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  D : Basis T K (Derivation ℚ K K)
  dual : ∀ s t : T, D s (w t) = if s = t then 1 else 0
  size : ∀ i, bounded_dependence_with_constant (G m) (fun t : T => w t) (w i)

attribute [instance] extension_structure.field extension_structure.charZero

private theorem jacobian_determinant_nonzero_extension_existence_and_growth_bounds {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : jacobian_nondegeneracy_algebraic_independence_bounding T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro det_bound_divisibility
  obtain ⟨v, boolean_component_weight, h_eval_property⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_eval_property ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply boolean_component_weight
  funext j
  simpa [V, j.2] using congrFun hV j.1

theorem extension_existence_extension_existence_and_growth_bounds {G : ℕ → ℕ} (w' : ℕ → ℕ)
    (hlift : Field.cramer_derivation_jacobian) (hgen : Field.jacobian_determinant_nonvanishing) (htan : Field.field_jacobian_criterion)
    (h_jacobian_val_bounds : size_bound_class.coordinate_complexity_bound G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (hx : jacobian_nondegeneracy_algebraic_independence_bounding T₀ ρ₀ x)
    (hρ : ∀ i ∉ T₀, bounded_height_number_field_structure m₀ (ρ₀ i)) (hcard : Fintype.card ι ≤ m₀) :
    Nonempty (extension_structure G w' T₀ ρ₀ x m₀) := by
  obtain ⟨j, T, ρ, hj, hT, h_prod_ne_zero_2, hb, h_weyl_norm, hex⟩ := bounded_step_from_initial hx hρ w'
  obtain ⟨K, _, _, w, aeval_in_gen, hspec, hrel, hind⟩ := hlift ι F T ρ x h_prod_ne_zero_2
  have hw : jacobian_nondegeneracy_algebraic_independence_bounding T ρ w := hgen ι K F T ρ w x hspec hrel h_prod_ne_zero_2
  have h_approx_bound_11 : id ≤ bound_via_function w' := fun _ => le_max_left _ _
  have hm₀ : m₀ ≤ (bound_via_function w')^[j] m₀ := Function.id_le_iterate_of_id_le h_approx_bound_11 j m₀
  have h_iterate_bound_10 : (bound_via_function w')^[j] m₀ ≤ (bound_via_function w')^[Fintype.card ι] m₀ :=
    Function.monotone_iterate_of_id_le h_approx_bound_11 (hj.trans (Finset.card_le_univ T₀)) m₀
  let e := Equiv.sumCompl fun l => l ∈ T
  let ρ' : {l // l ∉ T} → MvPolynomial (T ⊕ {l // l ∉ T}) ℤ := fun i => rename e.symm (ρ i)
  let x' : T ⊕ {l // l ∉ T} → K := w ∘ e
  have hcomp : x' ∘ e.symm = w := by funext l; simp [x']
  have complex_sign_to_zmod2 (p : MvPolynomial ι ℤ) : aeval x' (rename e.symm p) = aeval w p := by
    rw [aeval_rename, hcomp]
  have h_poly_property (l : T ⊕ {l // l ∉ T}) (p : MvPolynomial ι ℤ) :
      pderiv l (rename e.symm p) = rename e.symm (pderiv (e l) p) := by
    conv_lhs => rw [← e.symm_apply_apply l]
    exact pderiv_rename e.symm.injective _ _
  have h_ratio_well_def : gen x' = ⊤ := by
    change IntermediateField.adjoin ℚ (Set.range (w ∘ e)) = ⊤
    rw [EquivLike.range_comp]
    exact aeval_in_gen
  have h_alg_extension_eq (i : {l // l ∉ T}) : aeval x' (ρ' i) = 0 := by rw [complex_sign_to_zmod2]; exact hrel i i.2
  have det_bound_divisibility : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))).det ≠ 0 := by
    convert jacobian_determinant_nonzero_extension_existence_and_growth_bounds hw using 3
    ext i j
    simp only [ρ', h_poly_property, complex_sign_to_zmod2]
    simp [e]
  have aeval_injective : AlgebraicIndependent ℚ (x' ∘ Sum.inl) := hind
  obtain ⟨shift_deriv, shift_deriv_bound⟩ := htan T {l // l ∉ T} K ρ' x' h_ratio_well_def h_alg_extension_eq det_bound_divisibility aeval_injective
  exact ⟨⟨T, ρ, (bound_via_function w')^[j] m₀, h_iterate_bound_10, hm₀, hT, h_weyl_norm, h_prod_ne_zero_2, hb, hex, K, w, aeval_in_gen, hspec,
    hrel, hind, shift_deriv, shift_deriv_bound.2.2.1, fun l => h_jacobian_val_bounds _ ι K T ρ w (hcard.trans hm₀) hb hw l⟩⟩

end algebraic_independence_bounding

end valuation_height_bounds_4.derivations_and_power_series_independence
