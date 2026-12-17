module
public import Proofs.singular_point_properties
public import Proofs.dual_number_tangent_space

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial TrivSqZeroExt addition_law_exists

namespace main_implication_3
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}

theorem derivation_map_difference_expansion (row_op_closed : T.dual_number_subtraction_condition o e c) {P : T.tree_truncation_data L} {b : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hP : T.solution_point_data P b x) (D : Derivation k L L) :
    T.solution_point_data (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) :=
  row_op_closed L b x (fun l => D (x l)) _ _ (T.divisibility_condition_sigma_equiv _ hP) (T.divisibility_condition_sigma_equiv _ hP)

theorem derivation_map_sub (h0 : T.solution_point_data (0 : T.tree_truncation_data k) o e) (ht : T.dual_number_addition_condition o e) (row_op_closed : T.dual_number_subtraction_condition o e c)
    {P Q : T.tree_truncation_data L} {b₁ b₂ b₃ : Fin (r + 1)} {x y z : Fin (r + 1) → L} (hx : T.solution_point_data P b₁ x) (hy : T.solution_point_data Q b₂ y)
    (hz : T.solution_point_data (P - Q) b₃ z) (a : Fin (r + 1)) (D : Derivation k L L) :
    ∑ l, aeval z (c a b₃ l) * D (z l) =
      ∑ l, aeval x (c a b₁ l) * D (x l) - ∑ l, aeval y (c a b₂ l) * D (y l) := by
  have h1 := has_root_sub_dual_number T h0 ht (derivation_map_difference_expansion T row_op_closed hx D) (derivation_map_difference_expansion T row_op_closed hy D)
  have h2 := derivation_map_difference_expansion T row_op_closed hz D
  have h3 : T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) (P - Q) - T.map (inlAlgHom k L L) (P - Q) =
      T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P - T.map (inlAlgHom k L L) P - (T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) Q - T.map (inlAlgHom k L L) Q) := by
    rw [map_sub, map_sub]
    abel
  rw [h3] at h2
  simpa using congrArg TrivSqZeroExt.snd (congrFun (taylor_coefficient_uniqueness_dual_number_tangent_space T h2 h1) a)

theorem derivation_zero_on_pair (h0 : T.solution_point_data (0 : T.tree_truncation_data k) o e) (row_op_closed : T.dual_number_subtraction_condition o e c) {P : T.tree_truncation_data L}
    {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hP : T.solution_point_data P b x) (D : Derivation k L L)
    (hD : ∀ a, ∑ l, aeval x (c a b l) * D (x l) = 0) (l : Fin (r + 1)) : D (x l) = 0 := by
  have h1 := derivation_map_difference_expansion T row_op_closed hP D
  have h2 : T.map (derivation_to_dual_number_hom_dual_number_tangent_space D) P - T.map (inlAlgHom k L L) P = 0 :=
    unique_solution_of_truncated_system T h1 (taylor_coefficient_zero_polynomial_base_change T h0 (DualNumber L)) (by funext a; simp [hD, algebraMap_eq_inl'])
  rw [sub_eq_zero] at h2
  have h4 := T.divisibility_condition_sigma_equiv (inlAlgHom k L L) hP
  rw [← h2] at h4
  have h3 := taylor_coefficient_uniqueness_dual_number_tangent_space T (T.divisibility_condition_sigma_equiv (derivation_to_dual_number_hom_dual_number_tangent_space D) hP) h4
  simpa [derivation_dual_hom_apply] using congrArg TrivSqZeroExt.snd (congrFun h3 l)

theorem piSum_of_families (hρ : abelian_function_data ρ) (hT : ∀ j, T.good_parametrization_structure j) (row_op_closed : T.dual_number_subtraction_condition o e c)
    {x y : Fin (r + 1) → L} (hxy : bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (a : Fin (r + 1)) :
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
  obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous (x := s b • Z) (hT b) (by simpa using hs b hb) (term_nqxpzj b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.solution_point_data P b' (s b' • Z) := by
    have h := T.smul (hT b') hP hw
    have e_x_times_x_minus_one : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [e_x_times_x_minus_one] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hd, (h_eq_9 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.existence_of_specialization_graded_lifts_homogeneous (x := (x b)⁻¹ • x) (hT b) (by simp [hb]) hu
  have hQx : T.compatibility_condition_extension_data_boundedness Q x := by simpa [smul_smul, hb] using nonscalar_mult_preserves_span T (partial_derivative_implies_singular T hQ) hb
  have hQ' := subtraction_law_exists.normalize_nonzero_coordinate_torus_quotients_and_separation T hQx (hT b') hb'
  have e1 := row_op_closed L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← evaluation_property b hb]; exact hP) (T.divisibility_condition_sigma_equiv _ hQ)
  have e2 := row_op_closed L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← evaluation_property b' hb']; exact hP') (T.divisibility_condition_sigma_equiv _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (taylor_coefficient_uniqueness_dual_number_tangent_space T e1 e2) a)

theorem homogeneous_wronskian_formula {M : ℕ} {tuple_x : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (tuple_x l).IsHomogeneous M) (delta_bound_hypothesis : ∑ l, tuple_x l * X l = 0) {x y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hb : x b ≠ 0) :
    ∑ l, aeval ((x b)⁻¹ • x) (tuple_x l) * ((y l * x b - x l * y b) / x b ^ 2) = ratio_expression M tuple_x ∅ b x y := by
  have h1 : ∑ l, aeval x (tuple_x l) * x l = 0 := by simpa using congrArg (aeval x) delta_bound_hypothesis
  have h2 : ∀ l, aeval ((x b)⁻¹ • x) (tuple_x l) * ((y l * x b - x l * y b) / x b ^ 2) =
      aeval x (tuple_x l) * y l / x b ^ (M + 1) - y b / x b ^ (M + 2) * (aeval x (tuple_x l) * x l) := fun l => by
    rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (hc l), inv_pow]
    field_simp
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero, ← Finset.sum_div, ratio_expression]
  simp

end main_implication_3
end valuation_height_bounds_3.derivation_height_main
