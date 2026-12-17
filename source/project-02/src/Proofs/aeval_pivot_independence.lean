module
public import Proofs.derivation_wronskian_identities
public import Proofs.torus_quotient_separation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial TrivSqZeroExt addition_law_exists main_implication_3

namespace functor_structure
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}


theorem aeval_sum_independent_of_pivot (hρ : abelian_function_data ρ) (row_op_closed : T.dual_number_subtraction_condition o e c)
    {x y : Fin (r + 1) → L} (hxy : bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (hc : T.good_parametrization_structure b) (hc' : T.good_parametrization_structure b') (a : Fin (r + 1)) :
    ∑ l, aeval ((x b)⁻¹ • x) (c a b l) * ((y l * x b - x l * y b) / x b ^ 2) =
      ∑ l, aeval ((x b')⁻¹ • x) (c a b' l) * ((y l * x b' - x l * y b') / x b' ^ 2) := by
  obtain ⟨-, h_eq_9⟩ := hxy
  let Z : Fin (r + 1) → DualNumber L := fun l => inl (x l) + inr (y l)
  have morphism_evaluation_at_points : ∀ i, aeval Z (ρ i) = 0 := fun i => by
    rw [aeval_dual_number, (h_eq_9 i).1, (h_eq_9 i).2]
    simp
  let s : Fin (r + 1) → DualNumber L := fun j => inl (x j)⁻¹ + inr (-y j / x j ^ 2)
  have hs : ∀ j, x j ≠ 0 → s j * Z j = 1 := fun j hj => by
    ext
    · simp [s, Z, hj]
    · simp only [s, Z, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        snd_one]
      field_simp
      ring
  have evaluation_property : ∀ j, x j ≠ 0 →
      s j • Z = fun l => inl (((x j)⁻¹ • x) l) + inr ((y l * x j - x l * y j) / x j ^ 2) := fun j hj => by
    funext l
    ext
    · simp [s, Z]
    · simp only [s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul, snd_inl, snd_inr]
      field_simp
      ring
  have term_nqxpzj : ∀ j i, aeval (s j • Z) (ρ i) = 0 := fun j i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hd, morphism_evaluation_at_points, mul_zero]
  obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous (x := s b • Z) (hc) (by simpa using hs b hb) (term_nqxpzj b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.solution_point_data P b' (s b' • Z) := by
    have h := T.smul (hc') hP hw
    have e_x_times_x_minus_one : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [e_x_times_x_minus_one] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hd, (h_eq_9 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.existence_of_specialization_graded_lifts_homogeneous (x := (x b)⁻¹ • x) (hc) (by simp [hb]) hu
  have hQx : T.compatibility_condition_extension_data_boundedness Q x := by simpa [smul_smul, hb] using nonscalar_mult_preserves_span T (partial_derivative_implies_singular T hQ) hb
  have hQ' := subtraction_law_exists.normalize_nonzero_coordinate_torus_quotients_and_separation T hQx (hc') hb'
  have e1 := row_op_closed L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← evaluation_property b hb]; exact hP) (T.divisibility_condition_sigma_equiv _ hQ)
  have e2 := row_op_closed L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← evaluation_property b' hb']; exact hP') (T.divisibility_condition_sigma_equiv _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (taylor_coefficient_uniqueness_dual_number_tangent_space T e1 e2) a)


end functor_structure
end valuation_height_bounds_3.derivation_height_main
