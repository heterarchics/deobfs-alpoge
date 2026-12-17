module
public import Proofs.field_adjoin_transcendence
public import Proofs.lattice_map_fundamentals
public import Proofs.polynomial_lifting_pointwise
public import Proofs.approximation_recurrence_bounds
public import Proofs.localized_ring_evaluation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] [∀ o, Field (K o)]
  [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ} {x y : ∀ o, K o} {κ : Type} {n m : ℕ} {L : hilbert_iancu_data κ (bounded_subring_linear_recurrence_and_polynomial_bounds F J)}
  {η : ∀ o, Frame (F o) (K o)}

open bounded_subring_linear_recurrence_and_polynomial_bounds


private theorem trace_invariant_under_field_eq_linear_recurrence_and_polynomial_bounds {k K : Type} [Field k] [Field K] [Algebra k K]
    {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

private theorem aeval_linear_substitution_linear_recurrence_and_polynomial_bounds {k K : Type} [Field k] [Field K] [Algebra k K] {L' : hilbert_iancu_data κ k}
    (hL : L'.good_pair_condition_lattice_auxiliary_polynomial n m) (x₀ : K) : aeval x₀ L'.π = aeval (L'.mv_polynomial_var_image x₀) (C L'.ρ * X + C L'.b) := by
  have h : L'.mv_polynomial_var_image x₀ = algebraMap k K L'.ring_component * (aeval x₀ L'.π - algebraMap k K L'.b) := by
    rw [hilbert_iancu_data.mv_polynomial_var_image, hilbert_iancu_data.shifted_branch_polynomial, map_mul, map_sub, aeval_C, aeval_C]
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h, ← mul_assoc, ← map_mul, hL.unit, map_one, one_mul,
    sub_add_cancel]

private theorem trace_eq_aeval_transformed_poly {k K : Type} [Field k] [Field K] [Algebra k K] {L' : hilbert_iancu_data κ k}
    {x₀ y₀ : K} (hL : L'.good_pair_condition_lattice_auxiliary_polynomial n m) (hn : 0 < n) (hm : 0 < m) (h : transcendental_pair_structure x₀ y₀ L'.G) (P : k[X][Y])
    {T : K} (hT : T = L'.mv_polynomial_var_image x₀) :
    Algebra.trace k⟮T⟯ K (aevalAeval x₀ y₀ P) =
      aeval (AdjoinSimple.gen k T) ((iterated_coeff_sum n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b)) := by
  apply (algebraMap k⟮T⟯ K).injective
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_comp]
  subst hT
  rw [← aeval_linear_substitution_linear_recurrence_and_polynomial_bounds hL x₀, ← h.trace_composed_adjoin_formula hL.coeff_one_degree_le hn hm hL.coeff_one_degree_le_2]
  exact trace_invariant_under_field_eq_linear_recurrence_and_polynomial_bounds (hL.adjoin_generates_field x₀) _

private theorem frame_map_eq_transformed_poly {k K : Type} [Field k] [Field K] [Algebra k K] {L' : hilbert_iancu_data κ k}
    {x₀ y₀ : K} (hL : L'.good_pair_condition_lattice_auxiliary_polynomial n m) (hn : 0 < n) (hm : 0 < m) (h : transcendental_pair_structure x₀ y₀ L'.G) (P : k[X][Y])
    {ζ : Frame k K} (hζ : ζ.T = L'.mv_polynomial_var_image x₀) :
    ζ.trace_polynomial (aevalAeval x₀ y₀ P) = (iterated_coeff_sum n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b) :=
  Frame.trace_determines_poly (trace_eq_aeval_transformed_poly hL hn hm h P hζ)

private theorem trace_eq_frame_map {k K : Type} [Field k] [Field K] [Algebra k K] {ζ : Frame k K} {T : K}
    (hζ : ζ.T = T) {w : K} (hw : ζ.is_integral_over_adjoin w) :
    Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) (ζ.trace_polynomial w) := by
  subst hζ
  exact hw.trace_equals_aeval

private theorem aevalAeval_commutes_with_map (o : Ω) (p : (bounded_subring_linear_recurrence_and_polynomial_bounds F J)[X]) :
    aevalAeval (x o) (y o) ((C (p.comp L.shifted_branch_polynomial)).map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) =
      aeval ((L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).mv_polynomial_var_image (x o)) (p.map (gen_element_of_index_schanuel_main_existence o)) := by
  rw [map_C, coe_mapRingHom, aevalAeval_C, Polynomial.map_comp, aeval_comp, ← hilbert_iancu_data.lattice_map_discriminant]
  rfl

private theorem exists_global_poly_for_frame_map (hn : 0 < n) (hm : 0 < m) (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m)
    (hxy : ∀ o, transcendental_pair_structure (x o) (y o) (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).G)
    (hη : ∀ o, (η o).T = (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).mv_polynomial_var_image (x o)) {u : ∀ o, K o} (hu : u ∈ localized_ring_of_ratios F J x y)
    (hreg : ∀ o, (η o).is_integral_over_adjoin (u o)) :
    ∃ q : (bounded_subring_linear_recurrence_and_polynomial_bounds F J)[X], ∀ o, q.map (gen_element_of_index_schanuel_main_existence o) = (η o).trace_polynomial (u o) := by
  obtain ⟨P, Q, hPQ⟩ := hu
  obtain ⟨U, D, hD, W, hW⟩ := exists_divisibility_factorization hn hm (G := L.G) hL.coeff_one_degree_le hxy hL.coeff_one_degree_le_2 (b := L.b) hL.unit Q
    fun o => (hPQ o).1
  refine local_representation_via_evaluation D ((iterated_coeff_sum n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) hD _ fun o => ?_
  have hG : aevalAeval (x o) (y o) (L.G.map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) = 0 := (hxy o).aeval_eq_zero
  have h_n_pow_four_le_q := congrArg (fun p => aevalAeval (x o) (y o) (p.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)))) hW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, hG, zero_mul] at h_n_pow_four_le_q
  rw [show C L.ring_component * (L.π - C L.b) = L.shifted_branch_polynomial from rfl, aevalAeval_commutes_with_map, sub_eq_zero] at h_n_pow_four_le_q
  have hmul : aeval ((η o).T) (D.map (gen_element_of_index_schanuel_main_existence o)) * u o =
      aevalAeval (x o) (y o) ((P * U).map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) := by
    have h2 := (hPQ o).2
    rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds] at h2
    rw [hη o, ← h_n_pow_four_le_q, Polynomial.map_mul, map_mul, ← h2]
    ring
  have pred_trace := Frame.poly_map_mul_polynomial (hreg o) (D.map (gen_element_of_index_schanuel_main_existence o))
  rw [hmul, frame_map_eq_transformed_poly (hL.map (gen_element_of_index_schanuel_main_existence o)) hn hm (hxy o) _ (hη o)] at pred_trace
  rw [mul_comm, ← pred_trace, Polynomial.map_comp, ← iterated_coeff_sum_commutes_with_ring_hom (gen_element_of_index_schanuel_main_existence o) hm hL.coeff_one_degree_le.pad_with_N hL.coeff_one_degree_le_2]
  simp [hilbert_iancu_data.pair_data_map]

theorem coeff_of_frame_map_is_integral (hn : 0 < n) (hm : 0 < m) (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m)
    (hxy : ∀ o, transcendental_pair_structure (x o) (y o) (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).G)
    (hη : ∀ o, (η o).T = (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).mv_polynomial_var_image (x o)) {u : ∀ o, K o} (hu : u ∈ localized_ring_of_ratios F J x y)
    (hreg : ∀ o, (η o).is_integral_over_adjoin (u o)) (i : ℕ) :
    (fun o => ((η o).trace_polynomial (u o)).coeff i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F J := by
  obtain ⟨q, hq⟩ := exists_global_poly_for_frame_map hn hm hL hxy hη hu hreg
  simp_rw [← hq, coeff_map, eval_at_apply]
  exact (q.coeff i).2

private theorem frame_degree_eq_nm (hn : 0 < n) (hm : 0 < m) (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m)
    (hxy : ∀ o, transcendental_pair_structure (x o) (y o) (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).G)
    (hη : ∀ o, (η o).T = (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).mv_polynomial_var_image (x o)) (o : Ω) : (η o).frame_degree = n * m := by
  rw [Frame.frame_degree, hη o]
  exact (hL.map (gen_element_of_index_schanuel_main_existence o)).finrank_adjoin_simple_gen_eq_nm hn hm (hxy o)

theorem exists_global_bivariate_poly_for_frame (hn : 0 < n) (hm : 0 < m) (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m)
    (hxy : ∀ o, transcendental_pair_structure (x o) (y o) (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).G)
    (hη : ∀ o, (η o).T = (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).mv_polynomial_var_image (x o)) {u : ∀ o, K o} (hu : u ∈ localized_ring_of_ratios F J x y)
    {D : ℕ} (hreg : ∀ o, (η o).frame_condition_D D (u o)) :
    ∃ χ : (bounded_subring_linear_recurrence_and_polynomial_bounds F J)[X][Y], ∀ o, χ.map (mapRingHom (gen_element_of_index_schanuel_main_existence o)) = (η o).charpoly_monomial_sum (u o) := by
  have total_coeff_degree := frame_degree_eq_nm hn hm hL hxy hη
  have hc := Frame.frame_coefficient_membership η total_coeff_degree (fun o => (hreg o).1) fun j _ i =>
    coeff_of_frame_map_is_integral hn hm hL hxy hη (pow_mem hu (j + 1)) (fun o => (hreg o).1.pow _) i
  obtain ⟨χ, -, -, hχ⟩ := lift_bivariate_polynomial_coefficientwise (fun o => (η o).charpoly_monomial_sum (u o)) (n * m * (D + 1))
    (fun o => by
      rw [Frame.natDegree_eq_2, total_coeff_degree o]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos D))
    (fun o j => ((hreg o).char_poly_coeff_degree_bound j).trans (by
      rw [total_coeff_degree o]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ D)))
    fun i j => hc i j
  exact ⟨χ, hχ⟩

private theorem scaled_element_in_ring (c : κ) :
    (fun o => (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c) ∈ localized_ring_of_ratios F J x y := by
  have h : (fun o => (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c) = fun o =>
      eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o (L.num c) / eval_ring_hom_linear_recurrence_and_polynomial_bounds x y o (C (L.D.comp L.shifted_branch_polynomial)) ^ L.wt c := by
    funext o
    rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, aevalAeval_commutes_with_map]
    rfl
  rw [h]
  exact localized_ring_of_ratios.division_in_ring (localized_ring_of_ratios.eval_poly_in_ring _) (pow_mem (localized_ring_of_ratios.eval_poly_in_ring _) _)

theorem exists_tower_with_frame_data [Fintype κ] (N : ℕ) (hn : 0 < n) (hm : 0 < m) (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m)
    (hxy : ∀ o, transcendental_pair_structure (x o) (y o) (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).G) (hD : ∀ o, (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).D ≠ 0)
    (hη : ∀ o, (η o).T = (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).mv_polynomial_var_image (x o)) {D : ℕ}
    (hreg : ∀ o c, (η o).frame_condition_D D ((L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c)) :
    ∃ t : hilbert_iancu_auxiliary_data κ N (bounded_subring_linear_recurrence_and_polynomial_bounds F J), ∀ o, (t.pair_data_map (gen_element_of_index_schanuel_main_existence o)).triple_lattice_condition (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)) n m ∧
      (∀ c, (t.pair_data_map (gen_element_of_index_schanuel_main_existence o)).χ c = (η o).charpoly_monomial_sum ((L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c)) ∧
      ∀ γ, (t.pair_data_map (gen_element_of_index_schanuel_main_existence o)).τ γ =
        (η o).trace_polynomial (∏ c, (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c ^ (γ c : ℕ)) := by
  choose χ hχ using fun c => exists_global_bivariate_poly_for_frame hn hm hL hxy hη (scaled_element_in_ring c) fun o => hreg o c
  have hmem : ∀ γ : κ → Fin N, (fun o => ∏ c, (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c ^ (γ c : ℕ)) ∈
      localized_ring_of_ratios F J x y := fun γ => by
    have h : (∏ c, (fun o => (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c) ^ (γ c : ℕ)) ∈
        localized_ring_of_ratios F J x y := prod_mem fun c _ => pow_mem (scaled_element_in_ring c) _
    convert h using 1
    funext o
    simp [Finset.prod_apply]
  have H_product_rule : ∀ (γ : κ → Fin N) o,
      (η o).is_integral_over_adjoin (∏ c, (L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c ^ (γ c : ℕ)) := fun γ o =>
    IsIntegral.prod _ fun c _ => ((hreg o c).1).pow _
  choose τ hτ using fun γ : κ → Fin N => exists_global_poly_for_frame_map hn hm hL hxy hη (hmem γ) (H_product_rule γ)
  have total_coeff_degree := frame_degree_eq_nm hn hm hL hxy hη
  refine ⟨⟨χ, τ⟩, fun o => ⟨?_, fun c => hχ c o, fun γ => hτ γ o⟩⟩
  have h_nat_degree_bound_3 : ∀ c, coeff_one_and_degree_le (n * m) ((η o).charpoly_monomial_sum ((L.pair_data_map (gen_element_of_index_schanuel_main_existence o)).gen_element_of_index_schanuel_main_existence (x o) (y o) c)) := fun c =>
    monic_degree_eq_implies_coeff_one (Frame.char_poly_monic_Frame _) (by rw [Frame.natDegree_eq_2, total_coeff_degree o])
  refine (hilbert_iancu_auxiliary_data.t_property_iff_degree_and_vanishing (hL.map (gen_element_of_index_schanuel_main_existence o)) hn hm (hxy o) (hD o)).2
    ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · show coeff_one_and_degree_le _ ((χ c).map (mapRingHom (gen_element_of_index_schanuel_main_existence o)))
    rw [hχ c o]
    exact h_nat_degree_bound_3 c
  · show aevalAeval _ _ ((χ c).map (mapRingHom (gen_element_of_index_schanuel_main_existence o))) = 0
    rw [hχ c o, ← hη o]
    exact (hreg o c).1.char_poly_annihilates
  · show _ = aeval _ ((τ γ).map (gen_element_of_index_schanuel_main_existence o))
    rw [hτ γ o]
    exact trace_eq_frame_map (hη o) (H_product_rule γ o)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
