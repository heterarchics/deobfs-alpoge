module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

private lemma squared_norm_nonneg_gowers_sphere_energy_bounds {d : ℕ} (x : Fin d → ℤ) : 0 ≤ squared_norm x := by
  unfold squared_norm dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma parallelogram_law_gowers_sphere_energy_bounds_3 {d : ℕ} (p q : Fin d → ℤ) :
    squared_norm (p + q) + squared_norm (p - q) = 2 * squared_norm p + 2 * squared_norm q := by
  simp only [squared_norm, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm q p]
  ring

private lemma norm_sum_diff_bound {n : ℕ} {p q : Fin 4 → ℤ} (hp : p ∈ sphere_integer_points 4 n)
    (hq : q ∈ sphere_integer_points 4 n) :
    squared_norm (p + q) ≤ ((4 * n : ℕ) : ℤ) ∧ squared_norm (p - q) ≤ ((4 * n : ℕ) : ℤ) := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have h := parallelogram_law_gowers_sphere_energy_bounds_3 p q
  have h1 := squared_norm_nonneg_gowers_sphere_energy_bounds (p + q)
  have h2 := squared_norm_nonneg_gowers_sphere_energy_bounds (p - q)
  push_cast
  constructor <;> linarith

private lemma orthogonal_set_finite (z : Fin 4 → ℤ) (S : Set (Fin 4 → ℤ)) (hS : ∀ y ∈ S, y ⬝ᵥ (z - y) = 0) :
    S.Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-squared_norm z) (squared_norm z)).finite_toSet.subset ?_
  intro y hy
  have h0 := hS y hy
  have hzy := squared_norm_nonneg_gowers_sphere_energy_bounds (z - y)
  have hle : squared_norm y ≤ squared_norm z := by
    simp only [squared_norm, sub_dotProduct, dotProduct_sub, dotProduct_comm z y] at hzy h0 ⊢
    linarith
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_Icc, Set.mem_Icc]
  intro i
  have hi : y i * y i ≤ squared_norm y := by
    unfold squared_norm dotProduct
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  constructor <;> nlinarith

private lemma cardinality_bound_orthogonal {α : Type*} {C : ℝ → ℝ} (hP : diophantine_quadruple_condition C) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} {e z : Fin 4 → ℤ} (hB : 1 ≤ B) (he : vector_gcd e = 1) (heB : squared_norm e ≤ B) (h_indexed_eq : squared_norm z ≤ B)
    {A : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (is_unit_preserved_under_ring_map : ∀ u ∈ A, f u ≠ 0 ∧ z - f u ≠ 0 ∧ e ⬝ᵥ f u = 0 ∧ e ⬝ᵥ (z - f u) = 0 ∧ f u ⬝ᵥ (z - f u) = 0 ∧
      squared_norm (primitive_part (f u)) ≤ squared_norm e ∧ squared_norm (primitive_part (z - f u)) ≤ squared_norm e) :
    (A.ncard : ℝ) ≤ C ε * (B : ℝ) ^ ε := by
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f is_unit_preserved_under_ring_map hf ?_)) (hP ε hε B e z hB he heB h_indexed_eq)
  exact orthogonal_set_finite z _ fun y hy => hy.2.2.2.2.1

private lemma nonneg_scaled_power {C : ℝ → ℝ} (hP : diophantine_quadruple_condition C) (hL : gcd_primitive_decomposition) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → ℤ} (hp : p ∈ sphere_integer_points 4 n) :
    0 ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
  have hp' : squared_norm p = n := (Finset.mem_filter.mp hp).2
  have kernel_nonzero : p ≠ 0 := by
    rintro rfl
    simp [squared_norm] at hp'
    omega
  have h1 := (hL 4 p p).2.2.1 kernel_nonzero
  have h2 := (hL 4 p p).2.2.2.2.2.2
  refine le_trans (Nat.cast_nonneg _) (hP ε hε (4 * n) (primitive_part p) 0 (by omega) h1.2 ?_ ?_)
  · push_cast; linarith
  · simp [squared_norm]

private lemma empty_set_ncard_zero {α : Type*} {A : Set α} (h : ∀ u ∈ A, False) : A.ncard = 0 := by
  rw [Set.eq_empty_of_forall_notMem h]
  exact Set.ncard_empty α

private lemma orthogonality_preserved_under_transform (hL : gcd_primitive_decomposition) {x y : Fin 4 → ℤ} (hx : x ≠ 0) (h : x ⬝ᵥ y = 0) :
    primitive_part x ⬝ᵥ y = 0 :=
  ((hL 4 x y).2.2.2.2.2.1.mp h).resolve_right hx

private lemma vector_sum_rearrangement_gowers_sphere_energy_bounds {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p + q - (p + r) = p - s := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

private lemma vector_diff_rearrangement {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p - q = s - r := by
  funext i
  have := congrFun h i
  simp only [Pi.sub_apply] at this ⊢
  simp only [Pi.add_apply] at this
  linarith

private lemma vector_neg_diff_identity (p r s : Fin 4 → ℤ) : r + s - (p + r) = -(p - s) := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem epsilon_power_bound_case2_under_diophantine_conditions (hS : determinant_row_operations) (hO : orthogonality_from_equal_norm_sum_gowers_sphere_energy_bounds_2) (hL : gcd_primitive_decomposition) (hQ : gowers_count_monotonicity_and_subadditivity) : epsilon_power_bound_case2 := by
  intro C hP ε hε n a hn
  have hK : C ε * 4 ^ ε * (n : ℝ) ^ ε = C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    ring
  have hB : 1 ≤ 4 * n := by omega
  rw [hK]
  refine le_trans (le_of_eq (hQ 4 n (fun p q r s => p + r = q + s ∧ reduction_ordering (p - q) (p + r) (p - s))
    (fun _ _ _ _ => True) a).2.2) ?_
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    by_cases hpq : p - q = 0
    · rw [empty_set_ncard_zero fun u hu => hu.2.2.2.1 hpq, Nat.cast_zero]
      exact nonneg_scaled_power hP hL hε hn hp
    have he := (hL 4 (p - q) 0).2.2.1 hpq
    have heB := le_trans (hL 4 (p - q) 0).2.2.2.2.2.2 (norm_sum_diff_bound hp hq).2
    refine cardinality_bound_orthogonal hP hε hB he.2 heB (norm_sum_diff_bound hp hq).1 (fun int_to_zmod_reduction => p + int_to_zmod_reduction.1) ?_ ?_
    · rintro ⟨r, s⟩ h1 ⟨r', s'⟩ h2 heq
      have hr : r = r' := add_left_cancel heq
      subst hr
      have hs : s = s' := add_left_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hs]
    · rintro ⟨r, s⟩ ⟨hr, hs, hsum, -, hy, hw, l_ne_one, linear_le_tower⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      rw [vector_sum_rearrangement_gowers_sphere_energy_bounds hsum]
      refine ⟨hy, hw, orthogonality_preserved_under_transform hL hpq (by rw [dotProduct_comm]; exact o.1),
        orthogonality_preserved_under_transform hL hpq o.2.2, o.2.1, l_ne_one, linear_le_tower⟩
  · intro r hr s hs
    by_cases hsr : s - r = 0
    · rw [empty_set_ncard_zero fun u hu => hu.2.2.2.1 (by rw [vector_diff_rearrangement hu.2.2.1]; exact hsr),
        Nat.cast_zero]
      exact nonneg_scaled_power hP hL hε hn hr
    have he := (hL 4 (s - r) 0).2.2.1 hsr
    have heB := le_trans (hL 4 (s - r) 0).2.2.2.2.2.2 (norm_sum_diff_bound hs hr).2
    refine cardinality_bound_orthogonal hP hε hB he.2 heB (norm_sum_diff_bound hr hs).1 (fun scaled_rational_vector_pair => scaled_rational_vector_pair.1 + r) ?_ ?_
    · rintro ⟨p, q⟩ h1 ⟨p', q'⟩ h2 heq
      have hp : p = p' := add_right_cancel heq
      subst hp
      have hq : q = q' := add_right_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hq]
    · rintro ⟨p, q⟩ ⟨hp, hq, hsum, -, hy, hw, l_ne_one, linear_le_tower⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      have hd := vector_diff_rearrangement hsum
      rw [hd] at o l_ne_one linear_le_tower
      rw [vector_neg_diff_identity, dotProduct_neg, dotProduct_neg, (hL 4 (p - s) 0).2.2.2.2.1]
      refine ⟨hy, neg_ne_zero.mpr hw, orthogonality_preserved_under_transform hL hsr (by rw [dotProduct_comm]; exact o.1),
        by rw [orthogonality_preserved_under_transform hL hsr o.2.2, neg_zero], by rw [o.2.1, neg_zero], l_ne_one, linear_le_tower⟩

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
