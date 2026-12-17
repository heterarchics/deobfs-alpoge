module
public import Proofs.homogenize_polynomial_scaling
public import Proofs.singular_point_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace functor_with_localization_lift

def mv_polynomial_var_image (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) : Fin (card_minus_one r t + 1) :=
  (index r t).symm (b, l, ε)

@[simp] theorem fin_index_decoding (r t : ℕ) (b l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    index r t (mv_polynomial_var_image r t b l ε) = (b, l, ε) :=
  Equiv.apply_symm_apply _ _

theorem cochain_map_injective {r t : ℕ} {b l b' l' : Fin (r + 1)} {ε ε' : Option (Fin t × Bool)}
    (h : mv_polynomial_var_image r t b l ε = mv_polynomial_var_image r t b' l' ε') : b = b' ∧ l = l' ∧ ε = ε' := by
  have h' := congrArg (index r t) h
  simp only [fin_index_decoding, Prod.mk.injEq] at h'
  exact h'

variable {T : functor_structure ρ} {t : ℕ} {E : functor_with_localization_lift T t}

namespace auxiliary_structure_neighborhood_homogeneous_units
variable (D : E.auxiliary_structure_neighborhood_homogeneous_units)

@[simp] theorem eval_encoded_formula (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.pad_with_one b x u (mv_polynomial_var_image r t b'' l ε) = x l * aeval x (D.H b b'' ε) * eval_unit_option u ε := by
  simp [pad_with_one]

theorem H_nonvanishing (hT : ∀ j, T.good_parametrization_structure j) {L : Type} [Field L] [Algebra k L] {b₀ b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (hb : ξ b ≠ 0)
    (ε : Option (Fin t × Bool)) : aeval ξ (D.H b₀ b ε) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT b₀) h1 h0
  have hQ' : T.solution_point_data Q b ((ξ b)⁻¹ • ξ) := T.smul (hT b) hQ (inv_mul_cancel₀ hb)
  have hp : E.proj (D.sec b₀ L ⟨ξ, T.valuation_condition_equiv_invariance hQ⟩ - D.sec b L ⟨(ξ b)⁻¹ • ξ, T.valuation_condition_equiv_invariance hQ'⟩) = 0 := by
    rw [map_sub, T.ext (D.shift_le_proj b₀ L _) hQ, T.ext (D.shift_le_proj b L _) hQ', sub_self]
  obtain ⟨s, hs⟩ := (E.exact _).1 hp
  have h := D.h_valuation_property b₀ b L Q ξ _ hQ hQ' (Additive.toMul s) hs.symm b ε
  rw [h, D.shift_le_implies b L Q _ hQ' ε, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hb) (eval_unit_option_is_unit _ ε).ne_zero

theorem eval_nonvanishing_iff (hT : ∀ j, T.good_parametrization_structure j) {L : Type} [Field L] [Algebra k L] {b₀ : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (u : Fin t → Lˣ) (h1 : ξ b₀ = 1) (h0 : ∀ i, aeval ξ (ρ i) = 0) (b l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) : D.pad_with_one b₀ ξ u (mv_polynomial_var_image r t b l ε) ≠ 0 ↔ ξ b ≠ 0 ∧ ξ l ≠ 0 := by
  rw [eval_encoded_formula]
  constructor
  · intro h
    refine ⟨fun hb => h ?_, fun hl => h (by rw [hl, zero_mul, zero_mul])⟩
    obtain ⟨Q, hQ⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT b₀) h1 h0
    rw [D.shift_le_zero b₀ b L Q ξ hQ hb ε, mul_zero, zero_mul]
  · rintro ⟨hb, hl⟩
    exact mul_ne_zero (mul_ne_zero hl (D.H_nonvanishing hT h1 h0 hb ε)) (eval_unit_option_is_unit _ ε).ne_zero

variable {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (card_minus_one r t + 1)) k}

theorem exists_represents_zero_val (h_one_le_rho : abelian_function_data ρ') (hC : D.is_data_bundle ρ') {L : Type} [Field L] [Algebra k L]
    {x : Fin (card_minus_one r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (mv_polynomial_var_image r t b₀ b₀ none) ≠ 0) :
    ∃ (ξ : Fin (r + 1) → L) (u : Fin t → Lˣ), ξ b₀ = 1 ∧ (∀ i, aeval ξ (ρ i) = 0) ∧
      (x (mv_polynomial_var_image r t b₀ b₀ none))⁻¹ • x = D.pad_with_one b₀ ξ u := by
  refine hC L b₀ _ (show (x (mv_polynomial_var_image r t b₀ b₀ none))⁻¹ * x (mv_polynomial_var_image r t b₀ b₀ none) = 1 from inv_mul_cancel₀ hb₀)
    fun i => ?_
  obtain ⟨d, hd⟩ := h_one_le_rho i
  rw [main_implication_3.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hd, hx i, mul_zero]

end auxiliary_structure_neighborhood_homogeneous_units
end functor_with_localization_lift
end valuation_height_bounds_3.derivation_height_main
