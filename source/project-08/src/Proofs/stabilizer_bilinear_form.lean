module
public import Proofs.theta_sum_energy_bound

@[expose] public section

namespace valuation_height_bounds_4

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace theta_energy_estimates

open height_bound_system

namespace stabilizer_bilinear_form_bound

variable {p : ℕ} [Fact p.Prime]


private theorem anti_diagonal_entries_nonzero {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) :
    J 1 0 ≠ 0 ∧ J 0 1 ≠ 0 := by
  obtain ⟨pred_trace, det_bound_divisibility⟩ := left_kernel_of_one_minus_eps
  rw [Matrix.trace_fin_two] at pred_trace
  constructor
  · intro h
    apply det_bound_divisibility (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * pred_trace
  · intro h
    apply det_bound_divisibility (J 0 0)
    rw [Matrix.det_fin_two, h]
    linear_combination (J 0 0) * pred_trace

private theorem bilinear_form_expansion_stabilizer_bilinear_form_bound (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    cross_product_with_matrix_action J v = v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1) := by
  simp [cross_product_with_matrix_action, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem bilinear_form_nondegenerate_stabilizer_bilinear_form_bound {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {v : Fin 2 → ZMod p}
    (h : cross_product_with_matrix_action J v = 0) : v = 0 := by
  have eval_sum_result := (anti_diagonal_entries_nonzero left_kernel_of_one_minus_eps).1
  obtain ⟨pred_trace, det_bound_divisibility⟩ := left_kernel_of_one_minus_eps
  rw [Matrix.trace_fin_two] at pred_trace
  rw [bilinear_form_expansion_stabilizer_bilinear_form_bound] at h
  by_cases hv1 : v 1 = 0
  · have cons_le_sum_pairs : v 0 = 0 := by
      have : J 1 0 * v 0 ^ 2 = 0 := by rw [hv1] at h; linear_combination h
      simpa [eval_sum_result] using this
    ext i; fin_cases i <;> simp [cons_le_sum_pairs, hv1]
  · exfalso
    apply det_bound_divisibility ((J 1 0 * v 0 - J 0 0 * v 1) / v 1)
    rw [Matrix.det_fin_two]
    field_simp
    linear_combination (J 1 0) * h + (J 0 0 * v 1 ^ 2 - J 1 0 * v 0 * v 1) * pred_trace

private theorem bilinear_form_eigenvalue_scaling {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε : ZMod p} (hε : ε * ε = 1)
    (hg : g * J = ε • (J * g)) (det_bound_divisibility : g.det = 1) (v : Fin 2 → ZMod p) :
    cross_product_with_matrix_action J (g *ᵥ v) = ε * cross_product_with_matrix_action J v := by
  have h_j_le_span : J * g = ε • (g * J) := by rw [hg, smul_smul, hε, one_smul]
  have key : J *ᵥ (g *ᵥ v) = ε • (g *ᵥ (J *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, h_j_le_span, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  simp only [cross_product_with_matrix_action, key]
  rw [Matrix.det_fin_two] at det_bound_divisibility
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination ε * (v 0 * (J 1 0 * v 0 + J 1 1 * v 1) - v 1 * (J 0 0 * v 0 + J 0 1 * v 1)) * det_bound_divisibility

private theorem intertwiner_killing_nonzero_vector_is_zero {J h : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {ε : ZMod p}
    (hh : h * J = ε • (J * h)) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) (h_log_height_eq_2 : h *ᵥ v = 0) : h = 0 := by
  have hu : h *ᵥ (J *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hh, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h_log_height_eq_2,
      Matrix.mulVec_zero, smul_zero]
  have hn : cross_product_with_matrix_action J v ≠ 0 := fun h0 => boolean_component_weight (bilinear_form_nondegenerate_stabilizer_bilinear_form_bound left_kernel_of_one_minus_eps h0)
  rw [bilinear_form_expansion_stabilizer_bilinear_form_bound] at hn
  have e1 := congrFun h_log_height_eq_2 0
  have e2 := congrFun h_log_height_eq_2 1
  have eval_rename_sum_inr_eq_aeval_map := congrFun hu 0
  have bounded_rational_projection_from_linear_map := congrFun hu 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
  set u0 := J 0 0 * v 0 + J 0 1 * v 1
  set u1 := J 1 0 * v 0 + J 1 1 * v 1
  have h_val_bound_9 : h 0 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e1 - v 1 * eval_rename_sum_inr_eq_aeval_map)).resolve_right hn
  have height_zero_one_bound : h 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * eval_rename_sum_inr_eq_aeval_map - u0 * e1)).resolve_right hn
  have eval_sum_result : h 1 0 = 0 := (mul_eq_zero.mp (by linear_combination u1 * e2 - v 1 * bounded_rational_projection_from_linear_map)).resolve_right hn
  have hd_one_one : h 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * bounded_rational_projection_from_linear_map - u0 * e2)).resolve_right hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_val_bound_9, height_zero_one_bound, eval_sum_result, hd_one_one]

theorem bilinear_form_up_to_sign {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)} (hg : g ∈ stabilizer_orbit_set J)
    (v : Fin 2 → ZMod p) : cross_product_with_matrix_action J (g.1 *ᵥ v) = cross_product_with_matrix_action J v ∨ cross_product_with_matrix_action J (g.1 *ᵥ v) = -cross_product_with_matrix_action J v := by
  have det_bound_divisibility : g.1.det = 1 := g.2
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · left
    simpa using bilinear_form_eigenvalue_scaling (ε := 1) (by norm_num) (by rw [one_smul]; exact h) det_bound_divisibility v
  · right
    simpa using bilinear_form_eigenvalue_scaling (ε := -1) (by norm_num) (by rw [neg_one_smul]; exact h) det_bound_divisibility v

theorem upper_triangular_stabilizer_square_is_neg_one {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) (eval_sum_result : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) : g 0 0 ^ 2 = -1 := by
  have h_j_pow_eq_u_pow := (anti_diagonal_entries_nonzero left_kernel_of_one_minus_eps).1
  have det_bound_divisibility : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.2
  rw [Matrix.det_fin_two, eval_sum_result] at det_bound_divisibility
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exfalso
    have block_matrix_product_first_entry := congrFun (congrFun h 0) 0
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eval_sum_result] at block_matrix_product_first_entry frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    have hd_one_one : g 1 1 = g 0 0 := by
      have : (g 1 1 - g 0 0) * J 1 0 = 0 := by linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h_j_pow_eq_u_pow)
    have height_zero_one_bound : g 0 1 = 0 := by
      have : g 0 1 * J 1 0 = 0 := by linear_combination block_matrix_product_first_entry
      exact (mul_eq_zero.mp this).resolve_right h_j_pow_eq_u_pow
    have hsq : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by rw [hd_one_one] at det_bound_divisibility; linear_combination det_bound_divisibility
    rcases mul_eq_zero.mp hsq with h0 | h0
    · apply h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [eval_sum_result, height_zero_one_bound, hd_one_one] <;> linear_combination h0
    · apply h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [eval_sum_result, height_zero_one_bound, hd_one_one] <;> linear_combination h0
  · have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eval_sum_result, Matrix.neg_apply] at frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
    have hd_one_one : g 1 1 = -g 0 0 := by
      have : (g 1 1 + g 0 0) * J 1 0 = 0 := by linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right h_j_pow_eq_u_pow)
    rw [hd_one_one] at det_bound_divisibility
    linear_combination -det_bound_divisibility

private theorem stabilizer_intertwining_up_to_sign {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) :
    g.1 * J = (1 : ZMod p) • (J * g.1) ∨ g.1 * J = (-1 : ZMod p) • (J * g.1) := by
  rcases (Finset.mem_filter.mp hg).2 with h | h
  · exact Or.inl (by rw [one_smul]; exact h)
  · exact Or.inr (by rw [neg_one_smul]; exact h)

private theorem stabilizer_action_on_vector_injective {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {ε : ZMod p}
    {a b : SL(2, ZMod p)} (ha : a.1 * J = ε • (J * a.1)) (hb : b.1 * J = ε • (J * b.1))
    {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) (hab : a.1 *ᵥ v = b.1 *ᵥ v) : a = b := by
  have h0 : (a.1 - b.1) * J = ε • (J * (a.1 - b.1)) := by rw [sub_mul, mul_sub, smul_sub, ha, hb]
  have := intertwiner_killing_nonzero_vector_is_zero left_kernel_of_one_minus_eps h0 boolean_component_weight (by rw [Matrix.sub_mulVec, hab, sub_self])
  exact Subtype.ext (sub_eq_zero.mp this)

theorem stabilizer_fiber_cardinality_bound_stabilizer_bilinear_form_bound {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J)
    {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) (w : Fin 2 → ZMod p) :
    ((stabilizer_orbit_set J).filter fun g => g.1 *ᵥ v = w).card ≤ 2 := by
  classical
  set s := (stabilizer_orbit_set J).filter fun g => g.1 *ᵥ v = w
  have key : ∀ ε : ZMod p, (s.filter fun g => g.1 * J = ε • (J * g.1)).card ≤ 1 := by
    intro ε
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [s, Finset.mem_filter] at ha hb
    exact stabilizer_action_on_vector_injective left_kernel_of_one_minus_eps ha.2 hb.2 boolean_component_weight (ha.1.2.trans hb.1.2.symm)
  calc s.card ≤ (s.filter (fun g => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
        s.filter (fun g => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rcases stabilizer_intertwining_up_to_sign (Finset.mem_filter.mp hg).1 with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, h⟩))
    _ ≤ 1 + 1 := (Finset.card_union_le _ _).trans (add_le_add (key 1) (key (-1)))

private theorem quadratic_roots_bound {a b k : ZMod p} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => a * x ^ 2 + b * x + k = 0).card ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C k
  have total_coeff_degree : P.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have kernel_nonzero : P ≠ 0 := by intro h; rw [h] at total_coeff_degree; simp at total_coeff_degree
  calc _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots kernel_nonzero]
        simpa [P] using (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := total_coeff_degree ▸ Polynomial.card_roots' P

private theorem intertwiner_set_cardinality_bound {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {ε : ZMod p}
    (hε : ε * ε = 1) :
    (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = ε • (J * g.1)
  have h_j_pow_eq_u_pow := (anti_diagonal_entries_nonzero left_kernel_of_one_minus_eps).1
  have he : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hcol : ∀ g : SL(2, ZMod p), g.1 *ᵥ ![1, 0] = ![g 0 0, g 1 0] := by
    intro g; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have fiber : ∀ c : ZMod p, (S.filter fun g => g 1 0 = c).card ≤ 2 := by
    intro c
    calc _ ≤ ((S.filter fun g => g 1 0 = c).image fun g => g 0 0).card := by
          rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          simp only [S, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          refine stabilizer_action_on_vector_injective left_kernel_of_one_minus_eps ha.1 hb.1 he ?_
          rw [hcol, hcol]
          simp only at hab
          rw [hab, ha.2, hb.2]
      _ ≤ (Finset.univ.filter fun x : ZMod p =>
            J 1 0 * x ^ 2 + ((J 1 1 - J 0 0) * c) * x + (-(J 0 1 * c ^ 2) - ε * cross_product_with_matrix_action J ![1, 0]) = 0).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have := bilinear_form_eigenvalue_scaling hε hg.1 g.2 ![1, 0]
          rw [hcol, bilinear_form_expansion_stabilizer_bilinear_form_bound, hg.2] at this
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
          linear_combination this
      _ ≤ 2 := quadratic_roots_bound h_j_pow_eq_u_pow
  calc S.card = ∑ c : ZMod p, (S.filter fun g => g 1 0 = c).card :=
        Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ _)
    _ ≤ ∑ _c : ZMod p, 2 := Finset.sum_le_sum fun c _ => fiber c
    _ = 2 * p := by simp [ZMod.card, mul_comm]

theorem matrix_set_card_le_p4 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) :
    (stabilizer_orbit_set J).card ≤ 4 * p := by
  classical
  calc (stabilizer_orbit_set J).card ≤
        ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (1 : ZMod p) • (J * g.1)) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = (-1 : ZMod p) • (J * g.1))).card := by
        apply Finset.card_le_card
        intro g hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases stabilizer_intertwining_up_to_sign hg with h | h
        · exact Or.inl ⟨Finset.mem_univ _, h⟩
        · exact Or.inr ⟨Finset.mem_univ _, h⟩
    _ ≤ 2 * p + 2 * p := (Finset.card_union_le _ _).trans
        (add_le_add (intertwiner_set_cardinality_bound left_kernel_of_one_minus_eps (by norm_num)) (intertwiner_set_cardinality_bound left_kernel_of_one_minus_eps (by norm_num)))
    _ = 4 * p := by ring

noncomputable def quadratic_form_from_matrix_theta_function_inner_product (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : QuadraticForm (ZMod p) (Fin 2 → ZMod p) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ (ZMod p) (fun x y : Fin 2 → ZMod p =>
      (2⁻¹ * x 1) * (J 1 0 * (2⁻¹ * y 1) + J 1 1 * (48 * y 0)) -
        (48 * x 0) * (J 0 0 * (2⁻¹ * y 1) + J 0 1 * (48 * y 0)))
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring) (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring))

theorem quadratic_form_eval_swap (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : ZMod p) :
    quadratic_form_from_matrix_theta_function_inner_product J ![a, b] = cross_product_with_matrix_action J ![2⁻¹ * b, 48 * a] := by
  simp [quadratic_form_from_matrix_theta_function_inner_product, cross_product_with_matrix_action, LinearMap.BilinMap.toQuadraticMap_apply, mulVec, dotProduct, Fin.sum_univ_two]

theorem box_count_bound (hE : quadratic_form_counting_bound_valuation_height_bounds_5_2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (A B : ℕ)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : 4 * B < p) (hA' : 48 * A < p) :
    ((∑ g ∈ stabilizer_orbit_set J, ((quadratic_residue_pairs p A B).filter fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p A B).card : ℕ) : ℝ) ≤
      4 * p + 4 * (10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + Real.log A) ^ 2) := by
  classical
  have h_four_le_b_pow : (48 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 48 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  set Z := Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B with morphism_evaluation_at_points
  set embed_residue_class : ℤ × ℤ → Fin 2 → ZMod p := fun z => ![(2 : ZMod p)⁻¹ * (z.2 : ZMod p), 48 * (z.1 : ZMod p)] with h_val_bound_5
  set N := stabilizer_orbit_set J with hN
  set Q := quadratic_form_from_matrix_theta_function_inner_product J with q_zero_eq
  have height_product_bound_height_invariance_and_dependence : quadratic_residue_pairs p A B = Z.image embed_residue_class := rfl
  have norm_nonneg_z : ∀ z ∈ Z, embed_residue_class z = 0 → z = 0 := by
    intro z hz h
    simp only [morphism_evaluation_at_points, Finset.mem_product, Finset.mem_Icc] at hz
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp [h_val_bound_5, h_four_le_b_pow, h2] at e0 e1
    have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e1
    have d2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e0
    have a1 : z.1 = 0 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have a2 : z.2 = 0 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext a1 a2
  have h_q_exists_4 : ∀ z : ℤ × ℤ, Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = cross_product_with_matrix_action J (embed_residue_class z) := fun z =>
    quadratic_form_eval_swap J _ _
  have hQ : Q.Anisotropic := by
    intro x hx
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx', q_zero_eq, quadratic_form_eval_swap] at hx
    have h0 := bilinear_form_nondegenerate_stabilizer_bilinear_form_bound left_kernel_of_one_minus_eps hx
    have c0 := congrFun h0 0
    have c1 := congrFun h0 1
    simp [h_four_le_b_pow, h2] at c0 c1
    ext i; fin_cases i <;> simp [c0, c1]
  have mixed_sub : ∀ g : SL(2, ZMod p), ((quadratic_residue_pairs p A B).filter fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p A B).card ≤
      ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ embed_residue_class z = embed_residue_class z' then 1 else 0 := by
    intro g
    rw [height_product_bound_height_invariance_and_dependence, Finset.filter_image]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with h
    · obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h
      refine le_trans ?_ (Finset.single_le_sum (f := fun z' => if g.1 *ᵥ embed_residue_class z = embed_residue_class z' then 1 else 0)
        (fun _ _ => Nat.zero_le _) hz')
      simp [e]
    · exact Nat.zero_le _
  set E : ℤˣ → ℕ := fun s => ((Z ×ˢ Z).filter fun w => Q ![(w.1.1 : ZMod p), (w.1.2 : ZMod p)] =
    ((s : ℤ) : ZMod p) * Q ![(w.2.1 : ZMod p), (w.2.2 : ZMod p)]).card with h_e_def_2
  have step3 : ∀ z ∈ Z, ∀ z' ∈ Z, (N.filter fun g => g.1 *ᵥ embed_residue_class z = embed_residue_class z').card ≤
      (if z = 0 ∧ z' = 0 then N.card else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) +
      2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] = (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)]
        then 1 else 0) := by
    intro z hz z' hz'
    by_cases h0 : z = 0
    · have cons_le_sum_pairs : embed_residue_class z = 0 := by subst h0; ext i; fin_cases i <;> simp [h_val_bound_5]
      by_cases k_nonneg : z' = 0
      · subst h0 k_nonneg
        have : (N.filter fun g =>         g.1 *ᵥ embed_residue_class 0 = embed_residue_class 0).card ≤ N.card := Finset.card_filter_le _ _
        simp only [and_self, ↓reduceIte]
        omega
      · have hv' : embed_residue_class z' ≠ 0 := fun  h => k_nonneg (norm_nonneg_z z' hz' h)
        have : (N.filter fun g =>         g.1 *ᵥ embed_residue_class z = embed_residue_class z') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro g _
          rw [cons_le_sum_pairs, mulVec_zero]
          exact fun h => hv' h.symm
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    · have boolean_component_weight : embed_residue_class z ≠ 0 := fun h => h0 (norm_nonneg_z z hz h)
      by_cases kernel_nonzero : (N.filter fun g => g.1 *ᵥ embed_residue_class z = embed_residue_class z').Nonempty
      · obtain ⟨g, hg⟩ := kernel_nonzero
        rw [Finset.mem_filter] at hg
        have key := bilinear_form_up_to_sign hg.1 (embed_residue_class z)
        rw [hg.2] at key
        have hc : (N.filter fun g => g.1 *ᵥ embed_residue_class z = embed_residue_class z').card ≤ 2 := stabilizer_fiber_cardinality_bound_stabilizer_bilinear_form_bound left_kernel_of_one_minus_eps boolean_component_weight (embed_residue_class z')
        rcases key with k | k
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [h_q_exists_4, h_q_exists_4, k]; simp
          simp only [this, ↓reduceIte]
          omega
        · have : Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
              (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] := by
            rw [h_q_exists_4, h_q_exists_4, k]; simp
          simp only [this, ↓reduceIte]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 kernel_nonzero, Finset.card_empty]
        exact Nat.zero_le _
  have house_zero_eq_zero_house_function_and_theta_polynomials : (0 : ℤ × ℤ) ∈ Z := by simp [morphism_evaluation_at_points]
  have hsum : (∑ g ∈ N, ((quadratic_residue_pairs p A B).filter fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p A B).card) ≤
      N.card + 2 * E 1 + 2 * E (-1) := by
    calc (∑ g ∈ N, ((quadratic_residue_pairs p A B).filter fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p A B).card)
        ≤ ∑ g ∈ N, ∑ z ∈ Z, ∑ z' ∈ Z, if g.1 *ᵥ embed_residue_class z = embed_residue_class z' then 1 else 0 :=
          Finset.sum_le_sum fun g _ => mixed_sub g
      _ = ∑ z ∈ Z, ∑ z' ∈ Z, (N.filter fun g => g.1 *ᵥ embed_residue_class z = embed_residue_class z').card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z, ((if z = 0 ∧ z' = 0 then N.card else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0) +
          2 * (if Q ![(z.1 : ZMod p), (z.2 : ZMod p)] =
            (((-1 : ℤˣ) : ℤ) : ZMod p) * Q ![(z'.1 : ZMod p), (z'.2 : ZMod p)] then 1 else 0)) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun z' hz' => step3 z hz z' hz'
      _ = N.card + 2 * E 1 + 2 * E (-1) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h_e_def_2, Finset.card_filter,
            Finset.sum_product]
          congr 2
          simp [ite_and, Finset.sum_ite_eq', house_zero_eq_zero_house_function_and_theta_polynomials]
  have e1 := hE p Q A B 1 hQ hA hAB hB
  have e2 := hE p Q A B (-1) hQ hA hAB hB
  have h_n_ne_zero : (N.card : ℝ) ≤ 4 * p := by exact_mod_cast matrix_set_card_le_p4 left_kernel_of_one_minus_eps
  have hcast : ((∑ g ∈ N, ((quadratic_residue_pairs p A B).filter fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p A B).card : ℕ) : ℝ) ≤
      (N.card : ℝ) + 2 * (E 1 : ℝ) + 2 * (E (-1) : ℝ) := by exact_mod_cast hsum
  simp only [h_e_def_2] at hcast
  linarith


private theorem cusp_function_norm_bound (φ : ZMod p → ℂ) (a b : ZMod p) : ‖bilinear_sum_over_zmod_p φ a b‖ ≤ squared_norm_sum_theta_sum_energy_bound φ := by
  unfold bilinear_sum_over_zmod_p squared_norm_sum_theta_sum_energy_bound
  calc ‖∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * scaled_additive_character (-(2 * x + a) * b)‖
      ≤ ∑ x, ‖φ (x + a) * (starRingEnd ℂ) (φ x) * scaled_additive_character (-(2 * x + a) * b)‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖φ (x + a)‖ ^ 2 + ‖φ x‖ ^ 2) / 2 := by
        gcongr with x
        rw [norm_mul, norm_mul, Complex.norm_conj, scaled_additive_character, AddChar.norm_apply, mul_one]
        nlinarith [sq_nonneg (‖φ (x + a)‖ - ‖φ x‖)]
    _ = ∑ x, ‖φ x‖ ^ 2 := by
        have hshift := Equiv.sum_comp (Equiv.addRight a) (fun x => ‖φ x‖ ^ 2)
        simp only [Equiv.coe_addRight] at hshift
        rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
        ring

private theorem mem_box_from_integer_lift {v : Fin 2 → ZMod p} {α β : ℝ} {a' b' : ℤ}
    (h1 : v 1 = 48 * (a' : ZMod p)) (h0 : 2 * v 0 = (b' : ZMod p)) (ha : |(a' : ℝ)| ≤ α)
    (hb : |(b' : ℝ)| ≤ β) (hp2 : (2 : ZMod p) ≠ 0) : v ∈ quadratic_residue_pairs p ⌊α⌋₊ ⌊β⌋₊ := by
  have key : ∀ (z : ℤ) (r : ℝ), |(z : ℝ)| ≤ r → z ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) ⌊r⌋₊ := by
    intro z r hz
    have hle : z.natAbs ≤ ⌊r⌋₊ := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hz)
    have habs : |z| ≤ (⌊r⌋₊ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hle
    exact Finset.mem_Icc.2 (abs_le.1 habs)
  unfold quadratic_residue_pairs
  rw [Finset.mem_image]
  refine ⟨(a', b'), Finset.mem_product.2 ⟨key _ _ ha, key _ _ hb⟩, ?_⟩
  funext i
  fin_cases i
  · simp [← h0, hp2]
  · simp [h1]

private def pow_two_stabilizer_bilinear_form_bound (m : ℕ) : ℕ := 2 ^ m

private theorem pow_two_ge_five (m : ℕ) (h : 3 ≤ m) : 5 ≤ pow_two_stabilizer_bilinear_form_bound m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem threshold_implies_p_at_least_five {p : ℕ} (hp : security_parameter_bound ≤ p) : 5 ≤ p :=
  (pow_two_ge_five (2 ^ 160) (by norm_num)).trans hp

theorem cusp_form_inner_product_bound (hW : spectral_norm_inequality) (hU : theta_sum_and_bilinear_bound) (hp : security_parameter_bound ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (d d' : ZMod 48) (g : SL(2, ZMod p)) :
    p * ‖star (fun x : ZMod p => theta_series_component d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component d τ x)‖ ^ 2 ≤
      squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x) *
        (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 + ((quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) := by
  set t : ZMod p → ℂ := fun x => theta_series_component d τ x with ht
  set t' : ZMod p → ℂ := fun x => theta_series_component d' τ x with ht'
  set bounded_function_finset := quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊ with hbx
  have hprime : p.Prime := Fact.out
  have p_ge_five : 5 ≤ p := threshold_implies_p_at_least_five hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
    omega
  have hP : (1 : ℝ) ≤ (p : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hprime.one_lt.le)
  have hw_applied := hW p ρ p_ge_five hρ g t t'
  have pairwise_disjoint_x := (hU p d τ hp hτ).2 hy
  have h_apply_second := (hU p d' τ hp hτ).2 hy
  refine hw_applied.trans ?_
  have hs : 0 ≤ squared_norm_sum_theta_sum_energy_bound t := Finset.sum_nonneg fun _ _ => by positivity
  have hs' : 0 ≤ squared_norm_sum_theta_sum_energy_bound t' := Finset.sum_nonneg fun _ _ => by positivity
  have hss : 0 ≤ squared_norm_sum_theta_sum_energy_bound t * squared_norm_sum_theta_sum_energy_bound t' := mul_nonneg hs hs'
  have hinv : 0 ≤ 1 / (p : ℝ) ^ 9 := by positivity
  have term : ∀ v : Fin 2 → ZMod p, ‖bilinear_sum_over_zmod_p t (v 1) (v 0)‖ * ‖bilinear_sum_over_zmod_p t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
      squared_norm_sum_theta_sum_energy_bound t * squared_norm_sum_theta_sum_energy_bound t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ bounded_function_finset.filter (fun v => g.1 *ᵥ v ∈ bounded_function_finset) then 1 else 0) := by
    intro v
    have h_log_height_nonneg_2 : 0 ≤ ‖bilinear_sum_over_zmod_p t (v 1) (v 0)‖ := norm_nonneg _
    have log_height_nonneg_2 : 0 ≤ ‖bilinear_sum_over_zmod_p t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ := norm_nonneg _
    have hXs := cusp_function_norm_bound t (v 1) (v 0)
    have h_im_symm := cusp_function_norm_bound t' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have hi : (0 : ℝ) ≤ if v ∈ bounded_function_finset.filter (fun v => g.1 *ᵥ v ∈ bounded_function_finset) then 1 else 0 := by
      split_ifs <;> norm_num
    have small : squared_norm_sum_theta_sum_energy_bound t * squared_norm_sum_theta_sum_energy_bound t' * (1 / (p : ℝ) ^ 9) ≤
        squared_norm_sum_theta_sum_energy_bound t * squared_norm_sum_theta_sum_energy_bound t' * (2 * (1 / (p : ℝ) ^ 9) + if v ∈ bounded_function_finset.filter (fun v => g.1 *ᵥ v ∈ bounded_function_finset) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hss
    rcases pairwise_disjoint_x (v 1) (v 0) with hX | ⟨a', b', h1, h0, ha, hb⟩
    · refine le_trans ?_ small
      calc _ ≤ squared_norm_sum_theta_sum_energy_bound t / (p : ℝ) ^ 9 * squared_norm_sum_theta_sum_energy_bound t' := mul_le_mul hX h_im_symm log_height_nonneg_2 (by positivity)
        _ = _ := by ring
    rcases h_apply_second ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) with hY | ⟨a'', b'', h_coeff_eq_4, k_nonneg, ha', hb'⟩
    · refine le_trans ?_ small
      calc _ ≤ squared_norm_sum_theta_sum_energy_bound t * (squared_norm_sum_theta_sum_energy_bound t' / (p : ℝ) ^ 9) := mul_le_mul hXs hY log_height_nonneg_2 hs
        _ = _ := by ring
    have boolean_component_weight : v ∈ bounded_function_finset := mem_box_from_integer_lift h1 h0 ha hb hp2
    have coeff_eval_eq : g.1 *ᵥ v ∈ bounded_function_finset := mem_box_from_integer_lift h_coeff_eq_4 k_nonneg ha' hb' hp2
    simp only [Finset.mem_filter, boolean_component_weight, coeff_eval_eq, and_self, ↓reduceIte]
    calc _ ≤ squared_norm_sum_theta_sum_energy_bound t * squared_norm_sum_theta_sum_energy_bound t' := mul_le_mul hXs h_im_symm log_height_nonneg_2 hs
      _ ≤ _ := le_mul_of_one_le_right hss (by linarith)
  calc _ ≤ ∑ v : Fin 2 → ZMod p, squared_norm_sum_theta_sum_energy_bound t * squared_norm_sum_theta_sum_energy_bound t' *
        (2 * (1 / (p : ℝ) ^ 9) + if v ∈ bounded_function_finset.filter (fun v => g.1 *ᵥ v ∈ bounded_function_finset) then 1 else 0) :=
        Finset.sum_le_sum fun v _ => term v
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, Finset.sum_boole]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring


end stabilizer_bilinear_form_bound

end theta_energy_estimates

end valuation_height_bounds_4
