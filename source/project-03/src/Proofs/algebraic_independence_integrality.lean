module
public import Proofs.bounded_integral_presentation
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype Matrix
open scoped Nat

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) := by
  simp [main_estimates_and_descent]

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hB hg, hz⟩

theorem generic_degree_monotone {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.good_tuple_structure_truncated_gauge_approximation g w) (hg : g ≤ g') :
    E.good_tuple_structure_truncated_gauge_approximation g' w :=
  ⟨h.1.trans hg, h.2.1.trans hg, fun l => approx_bound_monotone_degree (h.2.2 l) hg⟩

theorem aeval_in_gen_bounded_integral_presentation {ι K : Type} [Field K] [CharZero K] (w : ι → K) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ gen w := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ (Set.range w) ⟨i, rfl⟩)

theorem algebraic_indep_element_is_algebraic_int {ι K : Type} [Field K] [CharZero K] (w : ι → K) {z : K}
    (hz : z ∈ adjoin_range_bounded_integral_presentation w) : ∃ d : ℕ, 0 < d ∧ ∃ P : MvPolynomial ι ℤ, (d : K) * z = aeval w P := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_pos, X i, by simp⟩
  | algebraMap r =>
    refine ⟨r.den, r.den_pos, C r.num, ?_⟩
    have h : ((r.den : ℚ) * r : ℚ) = r.num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num r
    have h' := congrArg (fun q : ℚ => (q : K)) h
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h'
    simpa [Algebra.algebraMap_eq_smul_one, Rat.smul_def] using h'
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, P₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, C (d₂ : ℤ) * P₁ + C (d₁ : ℤ) * P₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
    linear_combination (d₂ : K) * e₁ + (d₁ : K) * e₂
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, P₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, P₁ * P₂, ?_⟩
    simp only [map_mul, Nat.cast_mul]
    linear_combination ((d₂ : K) * y) * e₁ + aeval w P₁ * e₂

private theorem clear_rational_denominators {ι κ K : Type} [Fintype κ] [Field K] [CharZero K] (w : ι → K)
    (a : κ → adjoin_range_bounded_integral_presentation w) : ∃ D : ℕ, 0 < D ∧ ∃ P : κ → MvPolynomial ι ℤ, ∀ j, (D : K) * a j = aeval w (P j) := by
  choose d hd P hP using fun j => algebraic_indep_element_is_algebraic_int w (a j).2
  classical
  refine ⟨∏ j, d j, Finset.prod_pos fun j _ => hd j, fun j => C (((∏ j, d j) / d j : ℕ) : ℤ) * P j, fun j => ?_⟩
  have hdvd : d j ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  have hcast : ((((∏ j, d j) / d j : ℕ)) : K) * (d j : K) = ((∏ j, d j : ℕ) : K) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  simp only [map_mul, map_natCast, ← hP j]
  rw [← hcast, mul_assoc]

theorem lift_preserves_bounded_linear_property_bounded_integral_presentation : lift_preserves_bounded_integral_presentation_4 := by
  intro G G' hL h_jacobian_comp polynomial_evaluation_main_result h_main_result_8
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have rational_integral_bound : rational_solvability_integral_bound G := h_jacobian_comp.2.2.1
  intro E g ι κ μ _ _ _ w v x hw boolean_component_weight hx hκ ⟨a, ha⟩
  classical
  let v' : Option κ × μ → E.K := fun p => p.1.elim (x p.2) fun j => v (j, p.2)
  have h_g_dominates : g < G g := hG.lower_tail_sup g
  have good_tuple_approx : E.good_tuple_structure_truncated_gauge_approximation (G g) v' := by
    refine ⟨hw.1.trans h_g_dominates.le, ?_, ?_⟩
    · have h1 : card (κ × μ) ≤ g := boolean_component_weight.2.1
      have h2 : card μ ≤ g := hx.2.1
      have h3 : g + g ≤ G g := by simpa using hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 0) (b := g) le_rfl le_rfl
      simp only [card_prod, card_option] at h1 ⊢
      nlinarith
    · rintro ⟨_ | j, s⟩
      · exact approx_bound_monotone_degree (hx.2.2 s) h_g_dominates.le
      · exact approx_bound_monotone_degree (boolean_component_weight.2.2 (j, s)) h_g_dominates.le
  obtain ⟨m, A, hA, hiff⟩ := h_main_result_8 E (G g) ι (Option κ) μ w v' (generic_degree_monotone hw h_g_dominates.le) good_tuple_approx
    (by simp only [card_option]; omega)
  obtain ⟨f, hf, hgen⟩ := polynomial_evaluation_main_result E (G g) ι w (generic_degree_monotone hw h_g_dominates.le)
  have height_bound_bilinear : ∀ i, ∑ j : κ, aeval w (A i (some j)) * (a j : E.K) = aeval w (A i none) := by
    have hmem : ∀ o : Option κ, (o.elim (-1) fun j => (a j : E.K)) ∈ gen w := by
      rintro (_ | j)
      · exact neg_mem (one_mem _)
      · exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ (a j).2
    have h_solution_exists := (hiff _ hmem).1 fun s => by simp [v', Fintype.sum_option, ha s]
    intro i
    have hi := h_solution_exists i
    simp only [Fintype.sum_option, Option.elim] at hi
    linear_combination hi
  obtain ⟨D, hD, P, hP⟩ := clear_rational_denominators w a
  let F : Fin m → MvPolynomial ι ℤ := fun i => ∑ j, A i (some j) * P j - (D : MvPolynomial ι ℤ) * A i none
  have eval_in_ideal : ∀ i, F i ∈ kernel_eval_hom w := by
    intro i
    rw [RingHom.mem_ker]
    simp only [F, map_sub, map_sum, map_mul, map_natCast, ← hP]
    rw [← height_bound_bilinear i, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose e he using fun i => hgen (F i) (eval_in_ideal i)
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 (he i)
  let M : Matrix (Fin m) (κ ⊕ Fin m × Fin (G (G g))) (MvPolynomial ι ℤ) :=
    Matrix.of fun i col => Sum.elim (fun j => A i (some j)) (fun p => if p.1 = i then f p.2 else 0) col
  let b : Fin m → MvPolynomial ι ℤ := fun i => A i none
  have hn2 : (G (G g) + 2) ^ 2 ≤ G (G (G g)) := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 (G (G g)))
  have h_j_bound_2 : choice_admissibility (G (G (G g))) M := by
    refine ⟨?_, ?_⟩
    · have h := hA.1
      simp only [card_sum, card_prod, card_fin, card_option] at h ⊢
      have hm : m ≤ (G (G g)) := by omega
      nlinarith [Nat.mul_le_mul_right (G (G g)) hm]
    · rintro i (j | ⟨i', k⟩)
      · exact poly_degree_monotone_algebraic_independence_bounding (hA.2 i (some j)) (hG.lower_tail_sup (G (G g))).le
      · simp only [M, Matrix.of_apply, Sum.elim_inr]
        split_ifs
        · exact poly_degree_monotone_algebraic_independence_bounding (hf k).2 (hG.lower_tail_sup (G (G g))).le
        · exact coeff_bound_zero_coefficient_bound_shift _
  have hb : ∀ i, main_estimates_and_descent (G (G (G g))) (b i) := fun i => poly_degree_monotone_algebraic_independence_bounding (hA.2 i none) (hG.lower_tail_sup (G (G g))).le
  have h_exists_solution : ∃ y, M.map (int_to_ring_map ℚ) *ᵥ y = int_to_ring_map ℚ ∘ b := by
    refine ⟨Sum.elim (fun j => C (1 / (D : ℚ)) * int_to_ring_map ℚ (P j))
      (fun p => -(C (1 / ((D : ℚ) * (((G (G g)) ! ^ e p.1 : ℕ) : ℚ))) * int_to_ring_map ℚ (c p.1 p.2))), ?_⟩
    funext i
    have hFi : int_to_ring_map ℚ (F i) = ∑ j, int_to_ring_map ℚ (A i (some j)) * int_to_ring_map ℚ (P j) -
        (D : MvPolynomial ι ℚ) * int_to_ring_map ℚ (A i none) := by
      simp only [F, map_sub, map_sum, map_mul, map_natCast]
    have hci : ∑ k, int_to_ring_map ℚ (c i k) * int_to_ring_map ℚ (f k) =
        (((G (G g)) ! ^ e i : ℕ) : MvPolynomial ι ℚ) * int_to_ring_map ℚ (F i) := by
      have h := congrArg (int_to_ring_map ℚ) (hc i)
      simp only [map_sum, map_mul, nsmul_eq_mul, map_natCast] at h
      exact h
    have hCD : C (1 / (D : ℚ)) * (D : MvPolynomial ι ℚ) = 1 := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← C_mul, one_div, inv_mul_cancel₀ (by positivity), C_1]
    have hE : C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * (((G (G g)) ! ^ e i : ℕ) : MvPolynomial ι ℚ) =
        C (1 / (D : ℚ)) := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← C_mul]
      congr 1
      have : (((G (G g)) ! ^ e i : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    simp only [mulVec, dotProduct, Matrix.map_apply, M, b, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_prod_type, Function.comp_apply, apply_ite (int_to_ring_map ℚ), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hFi] at hci
    have hX : ∑ j, int_to_ring_map ℚ (A i (some j)) * (C (1 / (D : ℚ)) * int_to_ring_map ℚ (P j)) =
        C (1 / (D : ℚ)) * ∑ j, int_to_ring_map ℚ (A i (some j)) * int_to_ring_map ℚ (P j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hY : ∑ k, int_to_ring_map ℚ (f k) * -(C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * int_to_ring_map ℚ (c i k)) =
        -C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * ∑ k, int_to_ring_map ℚ (c i k) * int_to_ring_map ℚ (f k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hX, hY, hci]
    linear_combination ((D : MvPolynomial ι ℚ) * int_to_ring_map ℚ (A i none) -
      ∑ j, int_to_ring_map ℚ (A i (some j)) * int_to_ring_map ℚ (P j)) * hE + int_to_ring_map ℚ (A i none) * hCD
  obtain ⟨N, y, hN, h_factorial_bound_3, h_choose_5, hy⟩ := rational_integral_bound (G (G (G g))) ι (Fin m) (κ ⊕ Fin m × Fin (G (G g))) M b h_j_bound_2 hb h_exists_solution
  have hle : ∀ t, t ≤ G (G (G (G g))) → t ≤ G' g := fun t ht => hL.le (i := 4) (b := g) ht (by norm_num)
  refine ⟨N, fun j => y (Sum.inl j), hN, hle N h_factorial_bound_3, fun j => poly_degree_monotone_algebraic_independence_bounding (h_choose_5 _) (hle _ le_rfl), ?_⟩
  have hz : ∀ i, ∑ j : κ, aeval w (A i (some j)) * aeval w (y (Sum.inl j)) = (N : E.K) * aeval w (A i none) := by
    intro i
    have h := congrArg (aeval w) (congrFun hy i)
    have h0 : ∀ p : Fin m × Fin (G (G g)), aeval w (M i (Sum.inr p)) = 0 := by
      rintro ⟨i', k⟩
      simp only [M, Matrix.of_apply, Sum.elim_inr]
      split_ifs
      · exact RingHom.mem_ker.1 (hf k).1
      · exact map_zero _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, map_add, map_sum, map_mul, h0, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.smul_apply, nsmul_eq_mul] at h
    simpa [M, b] using h
  have tau_maps_into_o : ∀ o : Option κ, (o.elim (-(N : E.K)) fun j => aeval w (y (Sum.inl j))) ∈ gen w := by
    rintro (_ | j)
    · exact neg_mem (natCast_mem _ N)
    · exact aeval_in_gen_bounded_integral_presentation w _
  have hs := (hiff _ tau_maps_into_o).2 fun i => by
    simp only [Fintype.sum_option, Option.elim]
    rw [hz i]
    ring
  intro s
  have h := hs s
  simp only [Fintype.sum_option, Option.elim, v'] at h
  linear_combination (-1 : E.K) * h

end bounded_height_framework.bounded_integral_presentation
