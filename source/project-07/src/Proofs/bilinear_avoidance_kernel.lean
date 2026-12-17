import Proofs.linear_map_poly_degree

noncomputable section
namespace bounded_height_framework.valid_construction.sector_bijection_conjectures
open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting linear_map_algebra
open scoped Polynomial

namespace linear_transform_avoidance

theorem avoiding_finitely_many_polynomial_pairs (h_n_ne_zero_2 : finite_polynomials_avoided) (T : ℕ → ℕ → ℤ × ℤ) (r₁ r₂ r₃ r₄ : ℚ)
    (hT : ∀ x y : ℕ, r₁ * ((T x y).1 : ℚ) + r₂ * ((T x y).2 : ℚ) = x ∧
      r₃ * ((T x y).1 : ℚ) + r₄ * ((T x y).2 : ℚ) = y)
    (L : Finset (ℚ[X] × ℚ[X])) : ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
      (l.1.eval r, l.2.eval r) ≠ (((T x y).1 : ℚ), ((T x y).2 : ℚ)) := by
  classical
  obtain ⟨x, y, hxy⟩ := h_n_ne_zero_2 (L.image fun l =>
    (Polynomial.C r₁ * l.1 + Polynomial.C r₂ * l.2, Polynomial.C r₃ * l.1 + Polynomial.C r₄ * l.2))
  refine ⟨x, y, fun l hl r h => hxy _ (Finset.mem_image_of_mem _ hl) r ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [h1, h2]
  exact Prod.ext (hT x y).1 (hT x y).2

theorem scaled_point_in_set {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ rational_line_region α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

def transformed_pair (p : linear_sector_transform) (k x y : ℕ) : ℤ × ℤ := scaled_inverse_apply p ((x : ℤ) + k * y, (y : ℤ))

theorem transformed_pair_in_set {p : linear_sector_transform} {k : ℕ} (hk : 1 ≤ (k : ℝ) * p.α) (x y : ℕ) :
    (((transformed_pair p k x y).1 : ℚ), ((transformed_pair p k x y).2 : ℚ)) ∈ p.set :=
  scaled_inverse_preserves_set (scaled_point_in_set p.pos hk x y)

theorem transformed_pair_inverse_relations (p : linear_sector_transform) (k x y : ℕ) :
    ((p.a : ℚ) - k * p.c) * ((transformed_pair p k x y).1 : ℚ) + ((p.b : ℚ) - k * p.d) * ((transformed_pair p k x y).2 : ℚ) = x ∧
      (p.c : ℚ) * ((transformed_pair p k x y).1 : ℚ) + p.d * ((transformed_pair p k x y).2 : ℚ) = y := by
  obtain ⟨h1, h2⟩ := scaled_inverse_is_inverse p ((x : ℤ) + k * y, (y : ℤ))
  dsimp only at h1 h2
  have e1 : (p.a : ℚ) * ((transformed_pair p k x y).1 : ℚ) + p.b * ((transformed_pair p k x y).2 : ℚ) = x + k * y := by
    simp only [transformed_pair]
    exact_mod_cast h1
  have e2 : (p.c : ℚ) * ((transformed_pair p k x y).1 : ℚ) + p.d * ((transformed_pair p k x y).2 : ℚ) = y := by
    simp only [transformed_pair]
    exact_mod_cast h2
  exact ⟨by linear_combination e1 - (k : ℚ) * e2, e2⟩

theorem affine_evaluation_of_low_degree {f : lie_adjoint_and_bilinear_forms} (h : f.totalDegree ≤ 1) :
    ∃ c₀ c₁ c₂ : ℚ, ∀ z : ℤ × ℤ, val f z = c₀ + c₁ * z.1 + c₂ * z.2 := by
  refine ⟨∑ d ∈ f.support, f.coeff d * (1 - (d 0 : ℚ) - (d 1 : ℚ)),
    ∑ d ∈ f.support, f.coeff d * (d 0 : ℚ), ∑ d ∈ f.support, f.coeff d * (d 1 : ℚ), fun z => ?_⟩
  rw [val, ev, eval_eq', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hs := (le_totalDegree hd).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hs
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc : d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 := by omega
  rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> push_cast <;> ring

theorem nontrivial_kernel_of_linear_form (c₁ c₂ : ℚ) : ∃ u : ℤ × ℤ, u ≠ 0 ∧ c₁ * u.1 + c₂ * u.2 = 0 := by
  by_cases h2 : c₂ = 0
  · exact ⟨(0, 1), by simp, by simp [h2]⟩
  refine ⟨(c₂.num * c₁.den, -(c₁.num * c₂.den)), fun h => ?_, ?_⟩
  · have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    rcases mul_eq_zero.1 h1 with h' | h'
    · exact h2 (Rat.num_eq_zero.1 h')
    · exact c₁.den_nz (by exact_mod_cast h')
  · push_cast
    rw [← Rat.mul_den_eq_num c₁, ← Rat.mul_den_eq_num c₂]
    ring

theorem exists_adjacent_member_in_set {α : ℝ} (hα : 0 < α) (m : ℤ × ℤ) : ∃ W : ℤ × ℤ,
    ((W.1 : ℚ), (W.2 : ℚ)) ∈ rational_line_region α ∧ ((((W.1 + m.1 : ℤ) : ℚ)), (((W.2 + m.2 : ℤ) : ℚ))) ∈ rational_line_region α := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * |(m.2 : ℝ)|) / α + |(m.1 : ℝ)|)
  have hN' : 2 * |(m.2 : ℝ)| + α * |(m.1 : ℝ)| ≤ α * N := by
    have := mul_le_mul_of_nonneg_left hN hα.le
    rwa [mul_add, mul_div_cancel₀ _ hα.ne'] at this
  have a1 := abs_nonneg (m.2 : ℝ)
  have a2 := le_abs_self (m.2 : ℝ)
  have a3 := neg_abs_le (m.2 : ℝ)
  have a_le_t_minus_invR_times_J_with_Q := neg_abs_le (m.1 : ℝ)
  have ackermann_bound_by_A := abs_nonneg (m.1 : ℝ)
  refine ⟨((N : ℤ), |m.2|), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast
  · exact abs_nonneg _
  · nlinarith [mul_nonneg hα.le ackermann_bound_by_A]
  · have := neg_abs_le (m.2 : ℚ)
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left a_le_t_minus_invR_times_J_with_Q hα.le]

theorem total_degree_lower_bound {f : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} (hP : polynomial_bijection_on_set f S) (p : linear_sector_transform)
    (hp : p.set ⊆ S) : 2 ≤ f.totalDegree := by
  by_contra hlt
  obtain ⟨c₀, c₁, c₂, hf⟩ := affine_evaluation_of_low_degree (by omega : f.totalDegree ≤ 1)
  obtain ⟨u, hu0, hu⟩ := nontrivial_kernel_of_linear_form c₁ c₂
  obtain ⟨W, hW, hW'⟩ := exists_adjacent_member_in_set p.pos (p.a * u.1 + p.b * u.2, p.c * u.1 + p.d * u.2)
  have hz : (((scaled_inverse_apply p W).1 : ℚ), ((scaled_inverse_apply p W).2 : ℚ)) ∈ S := hp (scaled_inverse_preserves_set hW)
  have hz' : (((scaled_inverse_apply p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).1 : ℚ),
      ((scaled_inverse_apply p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).2 : ℚ)) ∈ S :=
    hp (scaled_inverse_preserves_set (w := (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) hW')
  have e : scaled_inverse_apply p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2)) =
      ((scaled_inverse_apply p W).1 + u.1, (scaled_inverse_apply p W).2 + u.2) :=
    Prod.ext (by simp only [scaled_inverse_apply]; linear_combination u.1 * determinant_squared_eq_one p)
      (by simp only [scaled_inverse_apply]; linear_combination u.2 * determinant_squared_eq_one p)
  have h1 : val f (scaled_inverse_apply p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) =
      val f (scaled_inverse_apply p W) := by
    rw [e, hf, hf]
    push_cast
    linear_combination hu
  have boolean_component_weight := hP.injOn hz' hz h1
  rw [e] at boolean_component_weight
  have a := congrArg Prod.fst boolean_component_weight
  have b := congrArg Prod.snd boolean_component_weight
  dsimp only at a b
  exact hu0 (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

end linear_transform_avoidance

open linear_transform_avoidance in
theorem conjecture_chain_to_degree_two_instance : conjecture_chain_to_degree_two := by
  intro h_n_ne_zero_2 hSp h_conditional_b f S hS hP
  obtain ⟨P, kernel_nonzero, h_weighted_homog_sum⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P kernel_nonzero
  have hp : p.set ⊆ S := fun z hz => (h_weighted_homog_sum z).2 ⟨p, hpP, hz⟩
  have h2 := total_degree_lower_bound hP p hp
  by_contra hne2
  have h3 : 3 ≤ f.totalDegree := by omega
  obtain ⟨L, n₀, hL⟩ := h_conditional_b f S hS hP (hSp f S hS hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have ly_eq_e_yz : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have hTS : ∀ x y, (((transformed_pair p k x y).1 : ℚ), ((transformed_pair p k x y).2 : ℚ)) ∈ S :=
    fun x y => hp (transformed_pair_in_set ly_eq_e_yz x y)
  choose g h_bound_instance coeff_eval_eq using fun m : ℕ => hP.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := avoiding_finitely_many_polynomial_pairs h_n_ne_zero_2 (transformed_pair p k) _ _ _ _ (transformed_pair_inverse_relations p k)
    (L ∪ (Finset.range n₀).image fun m => (Polynomial.C ((g m).1 : ℚ), Polynomial.C ((g m).2 : ℚ)))
  obtain ⟨n, hn⟩ := hP.mapsTo (hTS x y)
  by_cases hlt : n < n₀
  · have hg : g n = transformed_pair p k x y := hP.injOn (h_bound_instance n) (hTS x y) (by rw [coeff_eval_eq n, hn])
    exact hxy _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0
      (by simp [hg])
  · obtain ⟨l, hl, z, hz, complex_sign_to_zmod2, h_l_zero⟩ := hL n (not_lt.1 hlt)
    have h_z_pow_eq : z = transformed_pair p k x y := hP.injOn hz (hTS x y) (by rw [complex_sign_to_zmod2, hn])
    exact hxy l (Finset.mem_union_left _ hl) n (by rw [← h_z_pow_eq]; exact h_l_zero)

end bounded_height_framework.valid_construction.sector_bijection_conjectures
