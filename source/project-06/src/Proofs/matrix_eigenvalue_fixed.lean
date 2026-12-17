module

public import Mathlib

@[expose] public section

namespace valuation_height_bounds_3

open scoped LinearAlgebra.Projectivization Matrix

private lemma det_shift_formula_2x2 {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K) :
    (G - Matrix.scalar (Fin 2) c).det = c ^ 2 - G.trace * c + G.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma eigenvector_existence_from_char_poly {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    (hc : c ^ 2 - G.trace * c + G.det = 0) : ∃ v ≠ 0, G *ᵥ v = c • v := by
  obtain ⟨v, boolean_component_weight, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((det_shift_formula_2x2 G c).trans hc)
  refine ⟨v, boolean_component_weight, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  simpa [Matrix.scalar_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using h

private lemma eigenvalue_satisfies_char_poly {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K) (c : K)
    {v : Fin 2 → K} (boolean_component_weight : v ≠ 0) (h : G *ᵥ v = c • v) : c ^ 2 - G.trace * c + G.det = 0 := by
  rw [← det_shift_formula_2x2]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, boolean_component_weight, ?_⟩
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, h]

private lemma eigenvectors_proportional_when_discriminant_nonzero {K : Type*} [Field K] (G : Matrix (Fin 2) (Fin 2) K)
    (hdisc : G.trace ^ 2 - 4 * G.det ≠ 0) (c : K) {u v : Fin 2 → K} (hu : u ≠ 0)
    (h_unipotent_radical_subgroup : G *ᵥ u = c • u) (h_group : G *ᵥ v = c • v) : ∃ a : K, a • u = v := by
  have hu0 := congrFun h_unipotent_radical_subgroup 0
  have hu1 := congrFun h_unipotent_radical_subgroup 1
  have cons_le_sum_pairs := congrFun h_group 0
  have hv1 := congrFun h_group 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at hu0 hu1 cons_le_sum_pairs hv1
  have h_shift_degree_eq : u 0 * v 1 - u 1 * v 0 = 0 := by
    by_contra kernel_nonzero
    have h_val_bound_8 : G 0 0 = c := by
      have : (G 0 0 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu0 - u 1 * cons_le_sum_pairs
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right kernel_nonzero)
    have height_zero_one_bound : G 0 1 = 0 := by
      have : G 0 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * cons_le_sum_pairs - v 0 * hu0
      exact (mul_eq_zero.1 this).resolve_right kernel_nonzero
    have eval_sum_result : G 1 0 = 0 := by
      have : G 1 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination v 1 * hu1 - u 1 * hv1
      exact (mul_eq_zero.1 this).resolve_right kernel_nonzero
    have hd_one_one : G 1 1 = c := by
      have : (G 1 1 - c) * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * hv1 - v 0 * hu1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right kernel_nonzero)
    apply hdisc
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, h_val_bound_8, height_zero_one_bound, eval_sum_result, hd_one_one]
    ring
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨v 1 / u 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h_shift_degree_eq
    · simp [h1]
  · refine ⟨v 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h_shift_degree_eq

theorem fixed_points_ncard_two {K : Type*} [Field K] (g : GL (Fin 2) K)
    (bounded_integral_power_and_root : ∃ z : K, z ^ 2 - Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) * z +
      (g : Matrix (Fin 2) (Fin 2) K).det = 0)
    (hdisc : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ^ 2 -
      4 * (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0) :
    {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x}.ncard = 2 := by
  set G : Matrix (Fin 2) (Fin 2) K := (g : Matrix (Fin 2) (Fin 2) K)
  obtain ⟨z, hz⟩ := bounded_integral_power_and_root
  have hz' : (G.trace - z) ^ 2 - G.trace * (G.trace - z) + G.det = 0 := by
    linear_combination hz
  have kernel_nonzero : z ≠ G.trace - z := by
    intro h
    apply hdisc
    linear_combination (2 * z - G.trace) * h - 4 * hz
  have hfix (v : Fin 2 → K) (boolean_component_weight : v ≠ 0) :
      Matrix.GeneralLinearGroup.toLin g • Projectivization.mk K v boolean_component_weight = Projectivization.mk K v boolean_component_weight ↔
        ∃ c : K, G *ᵥ v = c • v := by
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact exists_congr fun c => eq_comm
  obtain ⟨u, hu, h_unipotent_radical_subgroup⟩ := eigenvector_existence_from_char_poly G z hz
  obtain ⟨w, hw, h_poly_weight_bounded⟩ := eigenvector_existence_from_char_poly G _ hz'
  have h_set_eq_singleton : {x : ℙ K (Fin 2 → K) | Matrix.GeneralLinearGroup.toLin g • x = x} =
      {Projectivization.mk K u hu, Projectivization.mk K w hw} := by
    ext x
    induction x using Projectivization.ind with
    | h v boolean_component_weight =>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hfix,
        Projectivization.mk_eq_mk_iff']
      constructor
      · rintro ⟨c, hc⟩
        have : (c - z) * (c - (G.trace - z)) = 0 := by
          linear_combination eigenvalue_satisfies_char_poly G c boolean_component_weight hc - hz
        rcases mul_eq_zero.1 this with h | h
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inl (eigenvectors_proportional_when_discriminant_nonzero G hdisc z hu h_unipotent_radical_subgroup hc)
        · rw [sub_eq_zero.1 h] at hc
          exact Or.inr (eigenvectors_proportional_when_discriminant_nonzero G hdisc _ hw h_poly_weight_bounded hc)
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · exact ⟨z, by rw [Matrix.mulVec_smul, h_unipotent_radical_subgroup, smul_comm]⟩
        · exact ⟨_, by rw [Matrix.mulVec_smul, h_poly_weight_bounded, smul_comm]⟩
  rw [h_set_eq_singleton, Set.ncard_pair]
  rw [Ne, Projectivization.mk_eq_mk_iff']
  rintro ⟨a, rfl⟩
  apply kernel_nonzero
  have h := h_unipotent_radical_subgroup
  rw [Matrix.mulVec_smul, h_poly_weight_bounded, smul_comm, ← sub_eq_zero, ← sub_smul] at h
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hu)).symm

end valuation_height_bounds_3
