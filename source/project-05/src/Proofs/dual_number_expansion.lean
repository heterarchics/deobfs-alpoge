module
public import Proofs.neighborhood_homogeneous_poly
public import Proofs.derivation_wronskian_identities

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace functor_with_localization_lift
variable {T : functor_structure ρ} {t : ℕ} {E : functor_with_localization_lift T t}

namespace auxiliary_structure_neighborhood_homogeneous_units
variable (D : E.auxiliary_structure_neighborhood_homogeneous_units) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (card_minus_one r t + 1)) k}

def dual_number_expansion_condition (c' : Fin (card_minus_one r t + 1) → Fin (card_minus_one r t + 1) → Fin (card_minus_one r t + 1) →
      MvPolynomial (Fin (card_minus_one r t + 1)) k) (a : Fin (card_minus_one r t + 1)) (l : Fin (r + 1))
    (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (ξ index_map_2 : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
    ξ l = 1 → index_map_2 l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (index_map_2 m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
    ∑ m, aeval (fun m => (D.pad_with_one l (fun m => inl (ξ m) + inr (index_map_2 m)) U m).fst)
        (c' a ((index r t).symm (l, l, none)) m) * (D.pad_with_one l (fun m => inl (ξ m) + inr (index_map_2 m)) U m).snd =
      ∑ m, aeval ξ (P m) * index_map_2 m +
        ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)

theorem nonvanishing_indexed_element (hT : ∀ j, T.chart_covering_bijection j) (h_one_le_rho : aeval_scaling_coefficients ρ') (hC : D.main_sieve_estimate ρ') {L : Type} [Field L]
    [Algebra k L] {x : Fin (card_minus_one r t + 1) → L} (hx : ∀ i, aeval x (ρ' i) = 0) {b₀ : Fin (r + 1)}
    (hb₀ : x (mv_polynomial_var_image r t b₀ b₀ none) ≠ 0) {c : Fin (card_minus_one r t + 1)} (hc : x c ≠ 0)
    (ε : Option (Fin t × Bool)) : x (mv_polynomial_var_image r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
  obtain ⟨ξ, u, h1, h_delta_bound_4, hxs⟩ := D.exists_represents_zero_val h_one_le_rho hC hx hb₀
  have key : ∀ m, x m ≠ 0 ↔ D.pad_with_one b₀ ξ u m ≠ 0 := fun m => by
    rw [← congrFun hxs m, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right (inv_ne_zero hb₀)]
  have hc' : x (mv_polynomial_var_image r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by
    rwa [show mv_polynomial_var_image r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c from
      (index r t).symm_apply_apply c]
  rw [key, D.eval_nonvanishing_iff hT u h1 h_delta_bound_4] at hc' ⊢
  exact ⟨hc'.2, hc'.2⟩

theorem homogeneous_coefficient_expansion (hT : ∀ j, T.chart_covering_bijection j) (h_one_le_rho : aeval_scaling_coefficients ρ') (hC : D.main_sieve_estimate ρ') {M : ℕ}
    {c' : Fin (card_minus_one r t + 1) → Fin (card_minus_one r t + 1) → Fin (card_minus_one r t + 1) →
      MvPolynomial (Fin (card_minus_one r t + 1)) k} (hhom : ∀ a b l, (c' a b l).IsHomogeneous M)
    (delta_bound_hypothesis : ∀ a b, ∑ l, c' a b l * X l = 0) {a : Fin (card_minus_one r t + 1)} {l : Fin (r + 1)}
    {P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} {κ : Fin t → k} (h_choose_witness_4 : D.dual_number_expansion_condition c' a l P κ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (card_minus_one r t + 1) → L} (hxy : bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ' x y)
    (hl : x (mv_polynomial_var_image r t l l none) ≠ 0) {b : Fin (r + 1)} {ε : Option (Fin t × Bool)} (hc : x (mv_polynomial_var_image r t b l ε) ≠ 0) :
    ratio_expression M (c' a (mv_polynomial_var_image r t l l none)) ∅ (mv_polynomial_var_image r t l l none) x y =
      ∑ m, aeval (fun m => x (mv_polynomial_var_image r t b m ε) / x (mv_polynomial_var_image r t b l ε)) (P m) *
          ((x (mv_polynomial_var_image r t b l ε) * y (mv_polynomial_var_image r t b m ε) - x (mv_polynomial_var_image r t b m ε) * y (mv_polynomial_var_image r t b l ε)) /
            x (mv_polynomial_var_image r t b l ε) ^ 2) +
        ∑ j, algebraMap k L (κ j) * (y (mv_polynomial_var_image r t l l (some (j, true))) / x (mv_polynomial_var_image r t l l (some (j, true))) -
          y (mv_polynomial_var_image r t l l none) / x (mv_polynomial_var_image r t l l none)) := by
  classical
  obtain ⟨-, h_eq_8⟩ := hxy
  let Z : Fin (card_minus_one r t + 1) → DualNumber L := fun n => inl (x n) + inr (y n)
  have morphism_evaluation_at_points : ∀ i, aeval Z (ρ' i) = 0 := fun i => by
    rw [main_implication_3.aeval_dual_number, (h_eq_8 i).1, (h_eq_8 i).2]
    simp
  let s : DualNumber L := inl (x (mv_polynomial_var_image r t l l none))⁻¹ + inr (-y (mv_polynomial_var_image r t l l none) / x (mv_polynomial_var_image r t l l none) ^ 2)
  let W : Fin (card_minus_one r t + 1) → DualNumber L := s • Z
  have hW : ∀ m, W m = inl ((x (mv_polynomial_var_image r t l l none))⁻¹ * x m) +
      inr ((y m * x (mv_polynomial_var_image r t l l none) - x m * y (mv_polynomial_var_image r t l l none)) / x (mv_polynomial_var_image r t l l none) ^ 2) := fun m => by
    ext
    · simp [W, s, Z]
    · simp only [W, s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul]
      field_simp
      ring
  have implies_sum_bounds : W (mv_polynomial_var_image r t l l none) = 1 := by
    rw [hW]
    ext
    · simp [hl]
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one]
      ring
  have squared_norm_bound_2 : ∀ i, aeval W (ρ' i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := h_one_le_rho i
    rw [main_implication_3.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hd, morphism_evaluation_at_points, mul_zero]
  obtain ⟨Ξ, U, dual_number_cover, h_dual_number, w_continuous_on⟩ := hC (DualNumber L) l W implies_sum_bounds squared_norm_bound_2
  have h_stabilizer_3 : Ξ = fun m => inl (Ξ m).fst + inr (Ξ m).snd := funext fun m => by ext <;> simp
  obtain ⟨Q, hQ⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT l) dual_number_cover h_dual_number
  have h_int_structure : ∀ m, W (mv_polynomial_var_image r t b m ε) = Ξ m * W (mv_polynomial_var_image r t b l ε) := fun m => by
    rw [w_continuous_on, eval_encoded_formula, eval_encoded_formula, dual_number_cover, one_mul]
    ring
  have h_j_eq_c4 : ∀ j, W (mv_polynomial_var_image r t l l (some (j, true))) = (U j : DualNumber L) := fun j => by
    rw [w_continuous_on, eval_encoded_formula, dual_number_cover, D.shift_le_implies l _ Q Ξ hQ, one_mul, one_mul]
    rfl
  have key := h_choose_witness_4 L (fun m => (Ξ m).fst) (fun m => (Ξ m).snd) U (by simp [dual_number_cover]) (by simp [dual_number_cover])
    (by rw [← h_stabilizer_3]; exact h_dual_number)
  beta_reduce at key
  rw [← h_stabilizer_3, ← w_continuous_on] at key
  simp only [hW, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at key
  rw [← main_implication_3.homogeneous_wronskian_formula (hhom a _) (delta_bound_hypothesis a _) hl]
  refine key.trans ?_
  have transcendence_basis_implies_intermediate_field_generation : IsUnit s := (Units.mkOfMulEqOne s (Z (mv_polynomial_var_image r t l l none)) (by simpa [W] using implies_sum_bounds)).isUnit
  have digit_weighted_surjective : ∀ m, Z (mv_polynomial_var_image r t b m ε) = Ξ m * Z (mv_polynomial_var_image r t b l ε) := fun m => transcendence_basis_implies_intermediate_field_generation.mul_left_cancel (by
    have h := h_int_structure m
    simp only [W, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring)
  have hf : ∀ m, x (mv_polynomial_var_image r t b m ε) = (Ξ m).fst * x (mv_polynomial_var_image r t b l ε) := fun m => by
    simpa [Z] using congrArg TrivSqZeroExt.fst (digit_weighted_surjective m)
  have hs : ∀ m, y (mv_polynomial_var_image r t b m ε) = (Ξ m).fst * y (mv_polynomial_var_image r t b l ε) + (Ξ m).snd * x (mv_polynomial_var_image r t b l ε) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (digit_weighted_surjective m)
    simp only [Z, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, smul_eq_mul,
      op_smul_eq_mul] at h
    rw [h]
  have hfst : ∀ m, (Ξ m).fst = x (mv_polynomial_var_image r t b m ε) / x (mv_polynomial_var_image r t b l ε) := fun m => by
    rw [eq_div_iff hc]
    linear_combination -(hf m)
  have hsnd : ∀ m, (Ξ m).snd = (x (mv_polynomial_var_image r t b l ε) * y (mv_polynomial_var_image r t b m ε) - x (mv_polynomial_var_image r t b m ε) * y (mv_polynomial_var_image r t b l ε)) / x (mv_polynomial_var_image r t b l ε) ^ 2 := fun m => by
    rw [eq_div_iff (pow_ne_zero 2 hc)]
    linear_combination (-x (mv_polynomial_var_image r t b l ε)) * hs m + y (mv_polynomial_var_image r t b l ε) * hf m
  have hU : ∀ j, (U j : DualNumber L).snd * (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst =
      y (mv_polynomial_var_image r t l l (some (j, true))) / x (mv_polynomial_var_image r t l l (some (j, true))) - y (mv_polynomial_var_image r t l l none) / x (mv_polynomial_var_image r t l l none) := fun j => by
    have h1 := congrArg TrivSqZeroExt.fst (U j).inv_mul
    rw [fst_mul, ← h_j_eq_c4 j, hW, fst_one] at h1
    simp only [fst_add, fst_inl, fst_inr, add_zero] at h1
    have hx : x (mv_polynomial_var_image r t l l (some (j, true))) ≠ 0 := by
      rintro h
      rw [h, mul_zero, mul_zero] at h1
      exact zero_ne_one h1
    have hinv : (((U j)⁻¹ : (DualNumber L)ˣ) : DualNumber L).fst = x (mv_polynomial_var_image r t l l none) / x (mv_polynomial_var_image r t l l (some (j, true))) := by
      rw [eq_div_iff hx]
      apply mul_left_cancel₀ (inv_ne_zero hl)
      first | linear_combination h1 | linear_combination -h1 | (field_simp at h1 ⊢; linear_combination h1)
    rw [hinv, ← h_j_eq_c4 j, hW]
    simp only [snd_add, snd_inl, snd_inr, zero_add]
    field_simp
  rw [show (fun m => (Ξ m).fst) = fun m => x (mv_polynomial_var_image r t b m ε) / x (mv_polynomial_var_image r t b l ε) from funext hfst]
  simp only [hsnd, hU]

end auxiliary_structure_neighborhood_homogeneous_units
end functor_with_localization_lift
end valuation_height_bounds_4.derivation_height_main
