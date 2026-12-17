module
public import Proofs.height_separation_lift

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

private def hyperbolic_cosine_transform (t : ℚ) : ℚ := (t ^ 2 - 1) / (2 * t)

private def unit_vector_family_fin20 (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  if i = 2 then !₂[0, 1] else !₂[(hyperbolic_cosine_transform ((i : ℕ) + 1) : ℝ), 0]

private theorem dist_points_on_x_axis (a b : ℚ) :
    dist (!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[(b : ℝ), 0] = ((|a - b| : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq, sq_abs]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private theorem dist_to_unit_point {t : ℚ} (ht : 0 < t) :
    dist (!₂[(hyperbolic_cosine_transform t : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] =
      (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by
  have hpos : (0 : ℝ) ≤ (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by exact_mod_cast by positivity
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq hpos]
  congr 1
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, hyperbolic_cosine_transform]
  push_cast
  field_simp
  ring

private theorem injective_on_positive_rationals {s t : ℚ} (hs : 0 < s) (ht : 0 < t)
    (h : hyperbolic_cosine_transform s = hyperbolic_cosine_transform t) : s = t := by
  rw [hyperbolic_cosine_transform, hyperbolic_cosine_transform, div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : (s - t) * (s * t + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.1 h' with h₀ | h₀
  · exact sub_eq_zero.1 h₀
  · nlinarith [mul_pos hs ht]

private theorem dist_is_rational (i j : Fin 20) :
    ∃ q : ℚ, dist (unit_vector_family_fin20 i) (unit_vector_family_fin20 j) = q := by
  have hpos : ∀ k : Fin 20, (0 : ℚ) < (k : ℕ) + 1 := fun k ↦ by positivity
  unfold unit_vector_family_fin20
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨_, by rw [dist_comm, dist_to_unit_point (hpos j)]⟩
  · exact ⟨_, dist_to_unit_point (hpos i)⟩
  · exact ⟨_, dist_points_on_x_axis _ _⟩

private theorem unit_vector_family_fin20_injective : Function.Injective unit_vector_family_fin20 := by
  intro i j h
  unfold unit_vector_family_fin20 at h
  split_ifs at h with hi hj hj
  · rw [hi, hj]
  · simpa using congrArg (· 1) h
  · simpa using congrArg (· 1) h
  · have h₀ : hyperbolic_cosine_transform ((i : ℕ) + 1) = hyperbolic_cosine_transform ((j : ℕ) + 1) := by
      exact_mod_cast by simpa using congrArg (· 0) h
    have := injective_on_positive_rationals (by positivity) (by positivity) h₀
    exact Fin.ext (by exact_mod_cast add_right_cancel this)

private theorem three_points_not_collinear :
    ¬ Collinear ℝ {unit_vector_family_fin20 0, unit_vector_family_fin20 1, unit_vector_family_fin20 2} := by
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, boolean_component_weight⟩
  obtain ⟨r, hr⟩ := boolean_component_weight _ (by simp : unit_vector_family_fin20 1 ∈ _)
  obtain ⟨s, hs⟩ := boolean_component_weight _ (by simp : unit_vector_family_fin20 2 ∈ _)
  have h₀ : r * v 0 = 3 / 4 := by
    have h := congrArg (· 0) hr
    norm_num [unit_vector_family_fin20, hyperbolic_cosine_transform] at h
    linarith
  have h₁ : r * v 1 = 0 := by simpa [unit_vector_family_fin20] using (congrArg (· 1) hr).symm
  have h₂ : s * v 1 = 1 := by simpa [unit_vector_family_fin20] using (congrArg (· 1) hs).symm
  rcases mul_eq_zero.1 h₁ with h | h
  · norm_num [h] at h₀
  · norm_num [h] at h₂

theorem exists_noncollinear_configuration : exists_noncollinear_g_config := by
  choose d hd using dist_is_rational
  have hle : ∀ (f : Fin 20 → Fin 20 → ℕ) i j, f i j ≤ ∑ i, ∑ j, f i j := fun f i j ↦
    (Finset.single_le_sum (f := f i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  refine ⟨∑ i, ∑ j, ((d i j).num.natAbs + (d i j).den), Set.range unit_vector_family_fin20, unit_vector_family_fin20,
    ?_, ⟨unit_vector_family_fin20_injective, fun i ↦ ⟨i, rfl⟩, fun i j ↦ ⟨d i j, ?_, hd i j⟩⟩,
    three_points_not_collinear⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d i j, hd i j⟩
  · have := hle (fun i j ↦ (d i j).num.natAbs + (d i j).den) i j
    exact ⟨(Nat.le_add_right _ _).trans this, (Nat.le_add_left _ _).trans this⟩

end valuation_height_bounds_4.algebraic_height_bounds
