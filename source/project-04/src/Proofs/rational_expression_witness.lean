module
public import Proofs.poly_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem pair_element_is_fraction (P : Pair) (y : P.K) :
    ∃ a b : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x b ≠ 0 ∧ aeval P.x b * y = aeval P.x a := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.adjoin_eq_top_3]; exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, C (r.den : ℤ), by simp, ?_⟩
    simp only [eq_intCast, eq_ratCast, map_intCast, map_natCast]
    rw [Rat.cast_def]
    field_simp
  | add z w _ _ hz hw =>
    obtain ⟨a, b, hb, he⟩ := hz
    obtain ⟨c, d, hd, hf⟩ := hw
    refine ⟨a * d + c * b, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
    simp only [map_add, map_mul]
    rw [← he, ← hf]
    ring
  | inv z _ hz =>
    obtain ⟨a, b, hb, he⟩ := hz
    by_cases h0 : z = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← he]; exact mul_ne_zero hb h0
      · rw [← he]; field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨a, b, hb, he⟩ := hz
    obtain ⟨c, d, hd, hf⟩ := hw
    refine ⟨a * c, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
    simp only [map_mul]
    rw [← he, ← hf]
    ring

theorem element_bounded_rational_expression_from_full_adjoin (P : Pair) (y : P.K) : ∃ g, bounded_rational_expression g P.x y := by
  obtain ⟨a, b, hb, he⟩ := pair_element_is_fraction P y
  obtain ⟨ga, ha⟩ := exists_degree_bound_for_mvPolynomial a
  obtain ⟨gb, hb'⟩ := exists_degree_bound_for_mvPolynomial b
  exact ⟨max ga gb, a, b, poly_degree_monotone_algebraic_independence_bounding (le_max_left _ _) ha,
    poly_degree_monotone_algebraic_independence_bounding (le_max_right _ _) hb', hb, he⟩

theorem pair_finite_family_witness (P : Pair) {ι : Type} [Finite ι] (y : ι → P.K) :
    ∃ g, ∀ i, bounded_rational_expression g P.x (y i) := by
  have := Fintype.ofFinite ι
  choose g hg using fun i => element_bounded_rational_expression_from_full_adjoin P (y i)
  exact ⟨∑ i, g i, fun i =>
    approx_monotone_in_bound_v2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hg i)⟩

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
