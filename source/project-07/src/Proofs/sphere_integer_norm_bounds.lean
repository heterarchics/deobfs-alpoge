module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

private def orthogonal_decomposition_set_orthogonal_decomposition (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    squared_norm (primitive_part y) ≤ squared_norm e ∧ squared_norm (primitive_part (z - y)) ≤ squared_norm e}

private theorem norm_nonneg_gowers_sphere_energy_bounds (x : Fin 4 → ℤ) : 0 ≤ squared_norm x := by
  unfold squared_norm dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem coordinate_bounded_by_norm (x : Fin 4 → ℤ) (i : Fin 4) : -squared_norm x ≤ x i ∧ x i ≤ squared_norm x := by
  have h : x i * x i ≤ squared_norm x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (x i)
  have h2 := Int.le_self_sq (-x i)
  constructor <;> nlinarith

private theorem parallelogram_law_gowers_sphere_energy_bounds_2 (x y : Fin 4 → ℤ) :
    squared_norm (x - y) + squared_norm (x + y) = 2 * squared_norm x + 2 * squared_norm y := by
  simp only [squared_norm, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_diff_bound_in_ball {n : ℕ} {x y : Fin 4 → ℤ} (hx : x ∈ sphere_integer_points 4 n)
    (hy : y ∈ sphere_integer_points 4 n) : squared_norm (x - y) ≤ 4 * n ∧ squared_norm (x + y) ≤ 4 * n := by
  have h := parallelogram_law_gowers_sphere_energy_bounds_2 x y
  rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at h
  have h1 := norm_nonneg_gowers_sphere_energy_bounds (x - y)
  have h2 := norm_nonneg_gowers_sphere_energy_bounds (x + y)
  constructor <;> linarith

private theorem orthogonal_decomposition_set_finite_orthogonal_decomposition (e z : Fin 4 → ℤ) : (orthogonal_decomposition_set_orthogonal_decomposition e z).Finite := by
  refine (Fintype.piFinset fun _ => Finset.Icc (-squared_norm z) (squared_norm z)).finite_toSet.subset ?_
  rintro y ⟨-, -, -, -, hy, -⟩
  have hw : squared_norm (fun i => 2 * y i - z i) = squared_norm z - 4 * (y ⬝ᵥ (z - y)) := by
    simp only [squared_norm, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hy, mul_zero, sub_zero] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 := coordinate_bounded_by_norm (fun i => 2 * y i - z i) i
  have h2 := coordinate_bounded_by_norm z i
  rw [hw] at h1
  rw [Finset.mem_Icc]
  constructor <;> omega

private theorem C_nonneg {C : ℝ → ℝ} (hP : diophantine_quadruple_condition C) (hL : gcd_primitive_decomposition) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ C ε := by
  have boolean_component_weight : (Pi.single 0 1 : Fin 4 → ℤ) ≠ 0 := by simp
  have hv1 : squared_norm (Pi.single 0 1 : Fin 4 → ℤ) = 1 := by
    simp [squared_norm, dotProduct, Fin.sum_univ_four]
  obtain ⟨-, -, hc, -, -, -, hle⟩ := hL 4 (Pi.single 0 1) 0
  have h := hP ε hε 1 (primitive_part (Pi.single 0 1)) 0 le_rfl (hc boolean_component_weight).2 (by rw [← hv1]; exact hle)
    (by simp [squared_norm])
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (Nat.cast_nonneg _).trans h

private theorem ncard_bound_from_nonempty {α : Type*} {S : Set α} {K : ℝ} (hK : 0 ≤ K)
    (h : S.Nonempty → (S.ncard : ℝ) ≤ K) : (S.ncard : ℝ) ≤ K := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, hK]
  · exact h hS

private theorem cardinality_bound_via_C {C : ℝ → ℝ} (hP : diophantine_quadruple_condition C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {α : Type*} {S : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f S) (e z : Fin 4 → ℤ)
    (he : vector_gcd e = 1) (transcendence_linear_dependence_from_unique_derivation : squared_norm e ≤ 4 * n) (hz : squared_norm z ≤ 4 * n)
    (hmaps : ∀ p ∈ S, f p ∈ orthogonal_decomposition_set_orthogonal_decomposition e z) :
    (S.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h1 : S.ncard ≤ (orthogonal_decomposition_set_orthogonal_decomposition e z).ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hf (orthogonal_decomposition_set_finite_orthogonal_decomposition e z)
  have h2 : ((orthogonal_decomposition_set_orthogonal_decomposition e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact transcendence_linear_dependence_from_unique_derivation) (by push_cast; exact hz)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc] at h2
  exact le_trans (by exact_mod_cast h1) h2

private theorem argument_swap (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : quadruple_sum_with_relation d n (fun p q r s => R p r s q) a = quadruple_sum_with_relation d n R a := by
  unfold quadruple_sum_with_relation
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private theorem sum_in_orthogonal_set_first (hO : orthogonality_from_equal_norm_sum_gowers_sphere_energy_bounds_2) (hL : gcd_primitive_decomposition) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ sphere_integer_points 4 n) (h₂ : x₂ ∈ sphere_integer_points 4 n) (h₃ : x₃ ∈ sphere_integer_points 4 n)
    (h₄ : x₄ ∈ sphere_integer_points 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : reduction_ordering (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ orthogonal_decomposition_set_orthogonal_decomposition (primitive_part (x₁ - x₄)) (x₁ + x₄) := by
  obtain ⟨hu, boolean_component_weight, hw, hvu, hwu⟩ := hl
  obtain ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hz : x₁ + x₄ - (x₁ + x₂) = x₁ - x₃ := by
    rw [eq_sub_of_add_eq h.symm]; abel
  have d2 := (hL 4 (x₁ - x₄) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₁ - x₄) (x₁ - x₃)).2.2.2.2.2.1
  rw [dotProduct_comm] at three_le_two_pow_I1 one_le_Co_choice_cardinality_bounds_2
  rw [orthogonal_decomposition_set_orthogonal_decomposition, Set.mem_ofPred_eq, hz]
  exact ⟨boolean_component_weight, hw, (d2.1 three_le_two_pow_I1).resolve_right hu, (d3.1 one_le_Co_choice_cardinality_bounds_2).resolve_right hu, one_le_I1, hvu, hwu⟩

private theorem sum_in_orthogonal_set_second (hO : orthogonality_from_equal_norm_sum_gowers_sphere_energy_bounds_2) (hL : gcd_primitive_decomposition) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ sphere_integer_points 4 n) (h₂ : x₂ ∈ sphere_integer_points 4 n) (h₃ : x₃ ∈ sphere_integer_points 4 n)
    (h₄ : x₄ ∈ sphere_integer_points 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : reduction_ordering (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ orthogonal_decomposition_set_orthogonal_decomposition (primitive_part (x₃ - x₂)) (x₂ + x₃) := by
  obtain ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hd : x₁ - x₄ = x₃ - x₂ := sub_eq_sub_iff_add_eq_add.2 h
  rw [hd] at hl three_le_two_pow_I1 one_le_Co_choice_cardinality_bounds_2
  obtain ⟨hu, boolean_component_weight, hw, hvu, hwu⟩ := hl
  have hz : x₂ + x₃ - (x₁ + x₂) = -(x₁ - x₃) := by abel
  have d2 := (hL 4 (x₃ - x₂) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₃ - x₂) (x₁ - x₃)).2.2.2.2.2.1
  have hneg := (hL 4 (x₁ - x₃) 0).2.2.2.2.1
  rw [dotProduct_comm] at three_le_two_pow_I1 one_le_Co_choice_cardinality_bounds_2
  rw [orthogonal_decomposition_set_orthogonal_decomposition, Set.mem_ofPred_eq, hz, dotProduct_neg, dotProduct_neg, neg_eq_zero, neg_eq_zero, hneg]
  exact ⟨boolean_component_weight, neg_ne_zero.2 hw, (d2.1 three_le_two_pow_I1).resolve_right hu, (d3.1 one_le_Co_choice_cardinality_bounds_2).resolve_right hu, one_le_I1, hvu, hwu⟩

theorem main_result_gowers_sphere_energy_bounds (hS : determinant_row_operations) (hO : orthogonality_from_equal_norm_sum_gowers_sphere_energy_bounds_2) (hL : gcd_primitive_decomposition) : epsilon_power_bound_case3 := by
  intro C hP ε hε n a hn
  have hK : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε :=
    mul_nonneg (mul_nonneg (C_nonneg hP hL hε) (by positivity)) (by positivity)
  rw [← argument_swap]
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    refine ncard_bound_from_nonempty hK fun ⟨_, _, _, _, h_last_bound⟩ => ?_
    refine cardinality_bound_via_C hP hε hn (fun int_to_zmod_reduction => p + int_to_zmod_reduction.1) ?_ (primitive_part (p - q)) (p + q)
      ((hL 4 (p - q) 0).2.2.1 h_last_bound.1).2
      (((hL 4 (p - q) 0).2.2.2.2.2.2).trans (sum_diff_bound_in_ball hp hq).1) (sum_diff_bound_in_ball hp hq).2 ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨exponential_size_bound, product_le_exponential⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = exponential_size_bound := add_left_cancel hab
      subst h1
      exact Prod.ext rfl (add_right_cancel (ha.symm.trans hb))
    · rintro ⟨x₂, x₃⟩ ⟨h₂, h₃, h, hl⟩
      exact sum_in_orthogonal_set_first hO hL hp h₂ h₃ hq h hl
  · intro r hr s hs
    refine ncard_bound_from_nonempty hK fun ⟨_, _, _, h0, h_last_bound⟩ => ?_
    have hsr : s - r ≠ 0 := by
      rw [← sub_eq_sub_iff_add_eq_add.2 h0]; exact h_last_bound.1
    refine cardinality_bound_via_C hP hε hn (fun scaled_rational_vector_pair => scaled_rational_vector_pair.1 + r) ?_ (primitive_part (s - r)) (r + s)
      ((hL 4 (s - r) 0).2.2.1 hsr).2
      (((hL 4 (s - r) 0).2.2.2.2.2.2).trans (sum_diff_bound_in_ball hs hr).1)
      (by rw [add_comm]; exact (sum_diff_bound_in_ball hs hr).2) ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨exponential_size_bound, product_le_exponential⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = exponential_size_bound := add_right_cancel hab
      subst h1
      exact Prod.ext rfl (add_left_cancel (ha.symm.trans hb))
    · rintro ⟨x₁, x₄⟩ ⟨h₁, h₄, h, hl⟩
      exact sum_in_orthogonal_set_second hO hL h₁ hr hs h₄ h hl

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
