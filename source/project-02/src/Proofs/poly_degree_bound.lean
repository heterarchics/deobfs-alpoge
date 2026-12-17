module
public import Proofs.bivariate_poly_eval

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R S : Type} [CommRing R] [CommRing S] {d d' : ℕ} {q q' : R[X][Y]}

theorem degree_bound_coeff_iff : poly_degree_le d q ↔ ∀ j, q.coeff j = 0 ∨ (q.coeff j).natDegree + j ≤ d := by
  refine ⟨fun h j => or_iff_not_imp_left.2 fun hq => h _ _ (leadingCoeff_ne_zero.2 hq),
    fun h i j hij => ?_⟩
  rcases h j with h0 | h1
  · simp [h0] at hij
  · exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans h1

theorem poly_degree_le.mono (h : poly_degree_le d q) (hd : d ≤ d') : poly_degree_le d' q := by
  exact fun i j hij => (h i j hij).trans hd

theorem poly_degree_le.natDegree_bounded_by_family (h : poly_degree_le d q) : q.natDegree ≤ d := by
  rcases degree_bound_coeff_iff.1 h q.natDegree with h0 | h1
  · simp [leadingCoeff_eq_zero.1 h0]
  · omega

theorem poly_degree_le.coeff_natDegree_bound_linear_recurrence_and_polynomial_bounds (h : poly_degree_le d q) (j : ℕ) : (q.coeff j).natDegree ≤ d - j := by
  rcases degree_bound_coeff_iff.1 h j with h0 | h1
  · simp [h0]
  · omega

private theorem poly_degree_le.coeff_eq_zero_above_degree (h : poly_degree_le d q) {i j : ℕ} (hij : ¬i + j ≤ d) :
    (q.coeff j).coeff i = 0 :=
  not_imp_comm.1 (h i j) hij

theorem poly_degree_le.add (h : poly_degree_le d q) (h' : poly_degree_le d q') : poly_degree_le d (q + q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_add, coeff_add, h.coeff_eq_zero_above_degree hlt, h'.coeff_eq_zero_above_degree hlt, add_zero] at hij
  exact hij rfl

theorem poly_degree_le.sub_2 (h : poly_degree_le d q) (h' : poly_degree_le d q') : poly_degree_le d (q - q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_sub, coeff_sub, h.coeff_eq_zero_above_degree hlt, h'.coeff_eq_zero_above_degree hlt, sub_zero] at hij
  exact hij rfl

theorem poly_degree_le.mul (h : poly_degree_le d q) (h' : poly_degree_le d' q') : poly_degree_le (d + d') (q * q') := by
  intro i j hij
  rw [coeff_mul, finsetSum_coeff] at hij
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul] at hx0
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  have h1 := h _ _ (left_ne_zero_of_mul hy0)
  have h2 := h' _ _ (right_ne_zero_of_mul hy0)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
  omega

theorem poly_degree_le.pow (h : poly_degree_le d q) (m : ℕ) : poly_degree_le (m * d) (q ^ m) := by
  induction m with
  | zero =>
    intro i j hij
    rw [pow_zero, coeff_one] at hij
    split_ifs at hij with hj
    · rw [coeff_one] at hij
      split_ifs at hij with hi
      · omega
      · exact absurd rfl hij
    · exact absurd (coeff_zero i) hij
  | succ m ih => rw [pow_succ, add_one_mul]; exact ih.mul h

theorem poly_degree_le.growth_bound_finset_sum {ι : Type} (s : Finset ι) {f : ι → R[X][Y]} (h : ∀ i ∈ s, poly_degree_le d (f i)) :
    poly_degree_le d (∑ i ∈ s, f i) := by
  exact Finset.sum_induction _ (poly_degree_le d) (fun _ _ => poly_degree_le.add) (fun i j hij => by simp at hij) h

theorem C_degree_bound {p : R[X]} (hp : p.natDegree ≤ d) : poly_degree_le d (C p) := by
  intro i j hij
  rw [coeff_C] at hij
  split_ifs at hij with hj
  · have := le_natDegree_of_ne_zero hij
    omega
  · simp at hij

theorem Y_degree_one : poly_degree_le 1 (Y : R[X][Y]) := by
  intro i j hij
  rw [coeff_X] at hij
  split_ifs at hij with hj
  · rw [coeff_one] at hij
    split_ifs at hij with hi
    · omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem poly_degree_le.bounded_complexity_derivative (h : poly_degree_le d q) : poly_degree_le (d - 1) (derivative q) := by
  intro i j hij
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast] at hij
  have := h i (j + 1) (left_ne_zero_of_mul hij)
  omega

theorem poly_degree_le.map (h : poly_degree_le d q) (f : R →+* S) : poly_degree_le d (q.map (mapRingHom f)) := by
  intro i j hij
  rw [coeff_map, coe_mapRingHom, coeff_map] at hij
  exact h i j fun h0 => hij (by rw [h0, map_zero])

theorem poly_degree_le.map_of_injective_2 {f : R →+* S} (hf : Function.Injective f)
    (h : poly_degree_le d (q.map (mapRingHom f))) : poly_degree_le d q := by
  intro i j hij
  refine h i j ?_
  rw [coeff_map, coe_mapRingHom, coeff_map]
  exact fun h0 => hij (hf (by rw [h0, map_zero]))

private theorem poly_degree_le.aevalAeval_expand [Algebra R S] (h : poly_degree_le d q) (u v : S) :
    aevalAeval u v q = ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
      algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.natDegree_bounded_by_family)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h.coeff_natDegree_bound_linear_recurrence_and_polynomial_bounds j
  rw [Finset.mem_range] at hj
  rw [aeval_eq_sum_range' (n := d + 1 - j) (by omega), Finset.sum_mul]
  simp only [Algebra.smul_def]

theorem poly_degree_le.aevalAeval_factorization [Algebra R S] (h : poly_degree_le d q) (u v : S) :
    aevalAeval u v q = poly_homogeneous_eval d q 1 u v := by
  rw [h.aevalAeval_expand, poly_homogeneous_eval]
  simp only [one_pow, mul_one]

theorem homogeneous_scaling_linear_recurrence_and_polynomial_bounds [Algebra R S] (d : ℕ) (q : R[X][Y]) (t w u v : S) :
    poly_homogeneous_eval d q (t * w) (t * u) (t * v) = t ^ d * poly_homogeneous_eval d q w u v := by
  simp only [poly_homogeneous_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  obtain ⟨k, rfl⟩ : ∃ k, d = i + j + k := ⟨d - i - j, by omega⟩
  rw [show i + j + k - i - j = k by omega]
  ring

theorem poly_degree_le.homogeneous_to_aevalAeval {E : Type} [Field E] [Algebra R E] (h : poly_degree_le d q) {w : E}
    (hw : w ≠ 0) (u v : E) : poly_homogeneous_eval d q w u v = w ^ d * aevalAeval (u / w) (v / w) q := by
  rw [h.aevalAeval_factorization, ← homogeneous_scaling_linear_recurrence_and_polynomial_bounds, mul_one, mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw]

section differential_operator_structure

variable [Algebra R S] {io : Type} {e : io → S} {m m' : ℕ}

theorem mem_degree_m_iff_homogeneous_poly_eval {s : S} :
    s ∈ homogeneous_submodule_image R e m ↔ ∃ Φ : MvPolynomial io R, Φ.IsHomogeneous m ∧ MvPolynomial.aeval e Φ = s := by
  simp [homogeneous_submodule_image, Submodule.mem_map]

theorem degree_one_component_is_span : homogeneous_submodule_image R e 1 = Submodule.span R (Set.range e) := by
  rw [homogeneous_submodule_image, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

theorem degree_component_mul {s t : S} (hs : s ∈ homogeneous_submodule_image R e m) (ht : t ∈ homogeneous_submodule_image R e m') :
    s * t ∈ homogeneous_submodule_image R e (m + m') := by
  obtain ⟨Φ, hΦ, rfl⟩ := mem_degree_m_iff_homogeneous_poly_eval.1 hs
  obtain ⟨Ψ, hΨ, rfl⟩ := mem_degree_m_iff_homogeneous_poly_eval.1 ht
  exact mem_degree_m_iff_homogeneous_poly_eval.2 ⟨Φ * Ψ, hΦ.mul hΨ, map_mul _ _ _⟩

theorem degree_component_pow {s : S} (hs : s ∈ homogeneous_submodule_image R e m) (j : ℕ) :
    s ^ j ∈ homogeneous_submodule_image R e (j * m) := by
  obtain ⟨Φ, hΦ, rfl⟩ := mem_degree_m_iff_homogeneous_poly_eval.1 hs
  exact mem_degree_m_iff_homogeneous_poly_eval.2 ⟨Φ ^ j, by rw [mul_comm]; exact hΦ.pow j, map_pow _ _ _⟩

theorem evaluated_poly_in_degree_component {w u v : S} (hw : w ∈ homogeneous_submodule_image R e 1) (hu : u ∈ homogeneous_submodule_image R e 1)
    (frame_derivative_formula : v ∈ homogeneous_submodule_image R e 1) (d : ℕ) (q : R[X][Y]) : poly_homogeneous_eval d q w u v ∈ homogeneous_submodule_image R e d := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  convert degree_component_mul (degree_component_pow hu i)
    (degree_component_mul (degree_component_pow frame_derivative_formula j) (degree_component_pow hw (d - i - j))) using 2
  omega

end differential_operator_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
