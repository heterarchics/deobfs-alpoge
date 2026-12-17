module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

namespace orthogonal_decomposition

def orthogonal_decomposition_set_orthogonal_decomposition (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    squared_norm (primitive_part y) ≤ squared_norm e ∧ squared_norm (primitive_part (z - y)) ≤ squared_norm e}

theorem int_leq_sq (a : ℤ) : a ≤ a * a := by
  rcases le_or_gt a 0 with h | h <;> nlinarith

theorem component_bound_from_orthogonality (y z : Fin 4 → ℤ) (h : y ⬝ᵥ (z - y) = 0) (i : Fin 4) :
    -squared_norm z ≤ y i ∧ y i ≤ squared_norm z := by
  simp only [squared_norm, dotProduct, Fin.sum_univ_four, Pi.sub_apply] at h ⊢
  have h₀ := int_leq_sq (y i)
  have h₁ := int_leq_sq (-y i)
  have hi : y i * y i ≤ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
      mul_self_nonneg (y 3)]
  constructor <;> nlinarith [mul_self_nonneg (z 0 - y 0), mul_self_nonneg (z 1 - y 1),
    mul_self_nonneg (z 2 - y 2), mul_self_nonneg (z 3 - y 3)]

theorem orthogonal_decomposition_set_finite_orthogonal_decomposition (e z : Fin 4 → ℤ) : (orthogonal_decomposition_set_orthogonal_decomposition e z).Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-squared_norm z) (squared_norm z)).finite_toSet.subset ?_
  intro y hy
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  exact component_bound_from_orthogonality y z hy.2.2.2.2.1

theorem cardinality_bound_orthogonal_decomposition {α : Type*} {C : ℝ → ℝ} (hP : diophantine_quadruple_condition C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {e z : Fin 4 → ℤ} (he : vector_gcd e = 1) (hle : squared_norm e ≤ 4 * n) (hz : squared_norm z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A) (hA : ∀ x ∈ A, f x ∈ orthogonal_decomposition_set_orthogonal_decomposition e z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h₁ : A.ncard ≤ (orthogonal_decomposition_set_orthogonal_decomposition e z).ncard := Set.ncard_le_ncard_of_injOn f hA hf (orthogonal_decomposition_set_finite_orthogonal_decomposition e z)
  have h₂ : ((orthogonal_decomposition_set_orthogonal_decomposition e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact hle) (by push_cast; exact hz)
  have h₃ : ((4 * n : ℕ) : ℝ) ^ ε = 4 ^ ε * (n : ℝ) ^ ε := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
  calc (A.ncard : ℝ) ≤ (orthogonal_decomposition_set_orthogonal_decomposition e z).ncard := by exact_mod_cast h₁
    _ ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := h₂
    _ = C ε * 4 ^ ε * (n : ℝ) ^ ε := by rw [h₃]; ring

theorem norm_of_sphere_element {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ sphere_integer_points 4 n) : squared_norm x = n :=
  (Finset.mem_filter.1 hx).2

theorem norm_sum_diff_bound {n : ℕ} {p q : Fin 4 → ℤ} (hp : squared_norm p = n) (hq : squared_norm q = n) :
    squared_norm (p + q) ≤ 4 * n ∧ squared_norm (p - q) ≤ 4 * n := by
  simp only [squared_norm, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply] at hp hq ⊢
  constructor <;> nlinarith [mul_self_nonneg (p 0 - q 0), mul_self_nonneg (p 1 - q 1),
    mul_self_nonneg (p 2 - q 2), mul_self_nonneg (p 3 - q 3), mul_self_nonneg (p 0 + q 0),
    mul_self_nonneg (p 1 + q 1), mul_self_nonneg (p 2 + q 2), mul_self_nonneg (p 3 + q 3)]

theorem normalize_nonzero_vector_orthogonal_decomposition (hL : gcd_primitive_decomposition) {x : Fin 4 → ℤ} (hx : x ≠ 0) :
    vector_gcd (primitive_part x) = 1 ∧ squared_norm (primitive_part x) ≤ squared_norm x :=
  ⟨((hL 4 x x).2.2.1 hx).2, (hL 4 x x).2.2.2.2.2.2⟩

theorem low_rank_decomp_key_ineq (hL : gcd_primitive_decomposition) {C : ℝ → ℝ} (hP : diophantine_quadruple_condition C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have hx : (![1, 0, 0, 0] : Fin 4 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨he, hle⟩ := normalize_nonzero_vector_orthogonal_decomposition hL hx
  have hx1 : squared_norm (![1, 0, 0, 0] : Fin 4 → ℤ) = 1 := by simp [squared_norm, dotProduct, Fin.sum_univ_four]
  have h := cardinality_bound_orthogonal_decomposition hP hε hn (z := 0) he (by omega) (by simp [squared_norm]) (∅ : Set (Fin 4 → ℤ)) id
    (Set.injOn_empty _) (by simp)
  simpa using h

theorem cardinality_bound_via_normalized {α : Type*} (hL : gcd_primitive_decomposition) {C : ℝ → ℝ} (hP : diophantine_quadruple_condition C) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) {x z : Fin 4 → ℤ} (hx : squared_norm x ≤ 4 * n) (hz : squared_norm z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (hA : ∀ a ∈ A, x ≠ 0 ∧ f a ∈ orthogonal_decomposition_set_orthogonal_decomposition (primitive_part x) z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  by_cases hx0 : x = 0
  · have h_poly_coeff_nonneg : A = ∅ := Set.eq_empty_of_forall_notMem fun a ha => (hA a ha).1 hx0
    rw [h_poly_coeff_nonneg, Set.ncard_empty, Nat.cast_zero]
    exact low_rank_decomp_key_ineq hL hP hε hn
  · obtain ⟨he, hle⟩ := normalize_nonzero_vector_orthogonal_decomposition hL hx0
    exact cardinality_bound_orthogonal_decomposition hP hε hn he (hle.trans hx) hz A f hf fun a ha => (hA a ha).2

theorem orthogonal_decomposition_membership (hL : gcd_primitive_decomposition) {x y w z : Fin 4 → ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hz : z - y = w) (h₁ : x ⬝ᵥ y = 0) (h₂ : x ⬝ᵥ w = 0) (h₃ : y ⬝ᵥ w = 0)
    (hensel_lift_result : squared_norm (primitive_part y) ≤ squared_norm (primitive_part x))
    (h_log_height_7 : squared_norm (primitive_part w) ≤ squared_norm (primitive_part x)) :
    x ≠ 0 ∧ y ∈ orthogonal_decomposition_set_orthogonal_decomposition (primitive_part x) z := by
  rw [orthogonal_decomposition_set_orthogonal_decomposition, Set.mem_ofPred_eq, hz]
  exact ⟨hx, hy, hw, ((hL 4 x y).2.2.2.2.2.1.1 h₁).resolve_right hx,
    ((hL 4 x w).2.2.2.2.2.1.1 h₂).resolve_right hx, h₃, hensel_lift_result, h_log_height_7⟩

end orthogonal_decomposition

open orthogonal_decomposition in
theorem epsilon_power_bound_case1_under_hypotheses (hS : determinant_row_operations) (hO : orthogonality_from_equal_norm_sum_gowers_sphere_energy_bounds_2) (hL : gcd_primitive_decomposition) : orthogonal_decomposition := by
  intro C hP ε hε n a hn
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    obtain ⟨hsum, hdiff⟩ := norm_sum_diff_bound (norm_of_sphere_element hp) (norm_of_sphere_element hq)
    refine cardinality_bound_via_normalized hL hP hε hn (x := p + q) (z := p - q) hsum hdiff _ (fun int_to_zmod_reduction => p - int_to_zmod_reduction.1) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_right_injective hxy
      exact Prod.ext h₁ (by linear_combination hy - hx - h₁)
    · rintro ⟨r, s⟩ ⟨hr, hs, he, hu, boolean_component_weight, hw, hlv, h_log_height_7⟩
      obtain ⟨o₁, o₂, tolerance_epsilon⟩ := hO 4 n p q r s (norm_of_sphere_element hp) (norm_of_sphere_element hq) (norm_of_sphere_element hr)
        (norm_of_sphere_element hs) he
      exact orthogonal_decomposition_membership hL hu boolean_component_weight hw (by linear_combination -he) o₁ o₂ tolerance_epsilon hlv h_log_height_7
  · intro r hr s hs
    obtain ⟨hsum, hdiff⟩ := norm_sum_diff_bound (norm_of_sphere_element hs) (norm_of_sphere_element hr)
    refine cardinality_bound_via_normalized hL hP hε hn (x := s + r) (z := s - r) hsum hdiff _ (fun scaled_rational_vector_pair => scaled_rational_vector_pair.1 - r) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_left_injective hxy
      exact Prod.ext h₁ (by linear_combination hx - hy - h₁)
    · rintro ⟨p, q⟩ ⟨hp, hq, he, hu, boolean_component_weight, hw, hlv, h_log_height_7⟩
      obtain ⟨o₁, o₂, tolerance_epsilon⟩ := hO 4 n p q r s (norm_of_sphere_element hp) (norm_of_sphere_element hq) (norm_of_sphere_element hr)
        (norm_of_sphere_element hs) he
      have coroot_commutes_with_other_e : p + q = s + r := by linear_combination he
      refine orthogonal_decomposition_membership hL (w := -(p - s)) (coroot_commutes_with_other_e ▸ hu) boolean_component_weight (neg_ne_zero.2 hw) (by ring) (coroot_commutes_with_other_e ▸ o₁)
        (by rw [← coroot_commutes_with_other_e, dotProduct_neg, o₂, neg_zero]) (by rw [dotProduct_neg, tolerance_epsilon, neg_zero]) (coroot_commutes_with_other_e ▸ hlv) ?_
      rw [(hL 4 (p - s) 0).2.2.2.2.1, ← coroot_commutes_with_other_e]
      exact h_log_height_7

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
