module
public import Proofs.bounded_subring_height
public import Proofs.diophantine_approx_polynomials
public import Proofs.global_covering_bounds
public import Proofs.charpoly_iterated_composition
public import Proofs.valuation_transcendental_degree
public import Proofs.resultant_degree_bezout
public import Proofs.monic_coeff_predicate

@[expose] public section

noncomputable section

open NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace bounded_subring_linear_recurrence_and_polynomial_bounds

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem rational_in_val_ring (q : ℚ) : (fun o => (q : F o)) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  have h1 := intCast_mem (bounded_subring_linear_recurrence_and_polynomial_bounds F H) q.num
  have h2 := inverse_in_R (_root_.natCast_mem (bounded_subring_linear_recurrence_and_polynomial_bounds F H) q.den)
  convert (bounded_subring_linear_recurrence_and_polynomial_bounds F H).mul_mem h1 h2 using 1
  funext o
  simp [Rat.cast_def, div_eq_mul_inv]

theorem mv_polynomial_aeval_in_family {ι : Type} (b : ι → ∀ o, F o) (hb : ∀ i, b i ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) (p : MvPolynomial ι ℚ) :
    (fun o => MvPolynomial.aeval (fun i => b i o) p) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    convert rational_in_val_ring (F := F) (H := H) q using 1
    funext o
    simp
  | add p q hp hq =>
    convert (bounded_subring_linear_recurrence_and_polynomial_bounds F H).add_mem hp hq using 1
    funext o
    simp
  | mul_X p i hp =>
    convert (bounded_subring_linear_recurrence_and_polynomial_bounds F H).mul_mem hp (hb i) using 1
    funext o
    simp

theorem polynomial_coeff_in_family (D : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]) (N i : ℕ) :
    (fun o => (reversed_polynomial N (D.map (gen_element_of_index_schanuel_main_existence o))).coeff i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  refine select_bounded (α := Fin (D.natDegree + 1) × Fin (D.natDegree + 1))
    (fun index_map_fin2_to_fin7 => ⟨fun o => (D.coeff index_map_fin2_to_fin7.1).1 o * ((D.coeff index_map_fin2_to_fin7.2).1 o)⁻¹,
      (bounded_subring_linear_recurrence_and_polynomial_bounds F H).mul_mem (D.coeff index_map_fin2_to_fin7.1).2 (inverse_in_R (D.coeff index_map_fin2_to_fin7.2).2)⟩) fun o => ?_
  rw [reversed_polynomial, coeff_X_pow_mul', coeff_mul_C]
  split_ifs with h
  · by_cases hk : i - (N - (D.map (gen_element_of_index_schanuel_main_existence o)).natDegree) ≤ D.natDegree
    · refine Or.inr ⟨(⟨_, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (gen_element_of_index_schanuel_main_existence o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, coeff_map]
      rfl
    · refine Or.inl ?_
      rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (not_le.1 hk)), zero_mul]
  · exact Or.inl rfl

theorem monic_poly_recur_in_family {r : ℕ} (B : ∀ o, (F o)[X]) (hB : ∀ o, (B o).Monic) (hr : ∀ o, (B o).natDegree = r)
    (hc : ∀ i, (fun o => (B o).coeff i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    (∀ j, (fun o => (iterated_composition r (B o)).coeff j) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H) ∧
      ∀ i, (fun o => iterated_eval_sequence r (B o) i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := by
  obtain ⟨p, a, hpa⟩ := universal_polynomial_expressions r
  refine ⟨fun j => ?_, fun i => ?_⟩
  · convert mv_polynomial_aeval_in_family (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (p j) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).1 j
  · convert mv_polynomial_aeval_in_family (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (a i) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).2 i

end bounded_subring_linear_recurrence_and_polynomial_bounds

theorem equivalence_class_representatives {N : ℕ} (p : Fin N → Fin N → Prop) :
    ∃ (r : ℕ) (first : Fin r → Fin N), ∀ (K : Type) (v : Fin N → K), (∀ i j, p i j ↔ v i = v j) →
      Function.Injective (fun k => v (first k)) ∧ ∀ i, ∃ k, v (first k) = v i := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter fun i => ∀ j, p j i → i ≤ j
  refine ⟨T.card, fun k => (T.equivFin.symm k).1, fun K v frame_derivative_formula => ⟨fun k k' degree_le_2 => ?_, fun i => ?_⟩⟩
  · have h1 := (Finset.mem_filter.1 (T.equivFin.symm k).2).2
    have h2 := (Finset.mem_filter.1 (T.equivFin.symm k').2).2
    have hle := h2 _ ((frame_derivative_formula _ _).2 degree_le_2)
    have independent_on_Z := h1 _ ((frame_derivative_formula _ _).2 degree_le_2.symm)
    exact T.equivFin.symm.injective (Subtype.ext (le_antisymm independent_on_Z hle))
  · have kernel_nonzero : (Finset.univ.filter fun j => p j i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (frame_derivative_formula i i).2 rfl⟩⟩
    set j := (Finset.univ.filter fun j => p j i).min' kernel_nonzero
    have hj : p j i := (Finset.mem_filter.1 (Finset.min'_mem _ kernel_nonzero)).2
    have h_j_not_mem_t : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j' hj' => Finset.min'_le (Finset.univ.filter fun j => p j i) j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (frame_derivative_formula _ _).2 (((frame_derivative_formula _ _).1 hj').trans ((frame_derivative_formula _ _).1 hj))⟩)⟩
    refine ⟨T.equivFin ⟨j, h_j_not_mem_t⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (frame_derivative_formula _ _).1 hj

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d c : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {α : Type} [Fintype α] {e : α → X.K} {la : Fin 3 → α → Fin (c + 1)}
  {G : X.F[X][Y]}

theorem good_polynomial_condition_diophantine_approximation_bounds_5.monic_degree_of_transformed_poly (hg : 2 ≤ g) (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) :
    (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) G)).Monic ∧
      (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) G)).natDegree = 2 * (8 * g - 8) ^ 2 := by
  have hc : full_triple_polynomial_structure _ _ _ := h
  obtain ⟨-, b_le_approximation, h_l1_norm_height, -⟩ := hc.half_module.auxiliary_polynomial_construction_linear_recurrence_and_polynomial_bounds_3 (h.nat_degree_equals_A_degree hg) (h.good_polynomial_divisibility hg) rfl
  exact ⟨b_le_approximation, h_l1_norm_height⟩

theorem good_polynomial_condition_diophantine_approximation_bounds_5.diophantine_approximation_bound_diophantine_approximation_bounds_5 (hg : 2 ≤ g) (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) {ι : Type} {a : ι → X.F}
    (ha : ∀ i, ∃ k, a k = iterated_eval_sequence (2 * (8 * g - 8) ^ 2)
      (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) G)) i) :
    coeff_one_and_degree_le (2 * (8 * g - 8) ^ 2).factorial
        (iterated_composition (2 * (8 * g - 8) ^ 2) (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) G))) ∧
      ∀ t : X.L, t = algebraMap X.K X.L (aeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))
        (iterated_composition (2 * (8 * g - 8) ^ 2) (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) G)))) →
      ∀ P : place_type_measure_minkowski_constructions X.convex_closure X.L, P.1 (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) ≤ 1 →
        (∀ i, P.ev t ≠ algebraMap X.F X.convex_closure (a i)) → P.to_fin_conversion (t - algebraMap X.convex_closure X.L (P.ev t)) = 1 := by
  have hc : full_triple_polynomial_structure _ _ _ := h
  have hp := hc.half_module
  rw [show ratio_first_second (fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i)) = algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))
      from (map_div₀ _ _ _).symm,
    show ratio_first_third (fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i)) = algebraMap X.K X.L (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))
      from (map_div₀ _ _ _).symm] at hp
  obtain ⟨-, -, -, p_eq_maximal_ideal, h_divides, hspec⟩ := hp.auxiliary_polynomial_construction_linear_recurrence_and_polynomial_bounds_3 (h.nat_degree_equals_A_degree hg) (h.good_polynomial_divisibility hg) rfl
  refine ⟨monic_degree_eq_implies_coeff_one p_eq_maximal_ideal h_divides, fun t ht P hx ha' => ?_⟩
  have h_gap_strict : (G.map (mapRingHom (algebraMap X.F X.convex_closure))).natDegree = 8 * g - 8 := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_closure).injective), h.nat_degree_equals_A_degree hg]
  have hae : aeval (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)))
      ((iterated_composition (2 * (8 * g - 8) ^ 2) (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) G))).map
        (algebraMap X.F X.convex_closure)) = t := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, ht]
  have key := hp.root_separation_and_derivative_bound (a := fun i => algebraMap X.F X.convex_closure
    (iterated_eval_sequence (2 * (8 * g - 8) ^ 2) (reversed_polynomial (2 * (8 * g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * g - 8) G)) i))
    (fun b hb => hspec b (by rwa [h_gap_strict] at hb)) hx (fun i => by
      obtain ⟨k, hk⟩ := ha i
      rw [hae, ← hk]
      exact ha' k)
  rw [hae] at key
  exact key.2.2

end geometric_setup_linear_recurrence_and_polynomial_bounds

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.main_covering_construction {s : graph_data_with_weight_condition} {d : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
    {e : Fin (basis_count_formula s.σ.g d) → X.K} (γ : s.σ.Γ → bounded_by_Q s.σ.g d) (eventually_near_zero_2 : ∀ c, ∃ G, X.good_polynomial_condition_diophantine_approximation_bounds_5 e (γ c) G)
    {G₀ G₁ : X.F[X][Y]} (h₀ : X.good_polynomial_condition_diophantine_approximation_bounds_5 e (γ s.σ.base_point_of_sigma) G₀) (h₁ : X.good_polynomial_condition_diophantine_approximation_bounds_5 e (γ (s.σ.base 1)) G₁)
    (hcov : X.ratio_set_condition e (γ (s.σ.base 0)) (γ (s.σ.base 1)) G₀ G₁)
    (h_valuation_prop_3 : ∀ P : place_type_measure_minkowski_constructions X.convex_closure X.L,
      P.to_fin_conversion (algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (γ s.σ.base_point_of_sigma) 0)) + X.scaled_generator_x P ≤ 1)
    (hd : s.β.d = (2 * (8 * s.σ.g - 8) ^ 2).factorial) (hr : 2 ≤ s.β.r) {a : Fin s.β.r → X.F}
    (ha : Function.Injective a)
    (complex_sign_to_zmod2 : ∀ i, ∃ k, a k = iterated_eval_sequence (2 * (8 * s.σ.g - 8) ^ 2)
      (reversed_polynomial (2 * (8 * s.σ.g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * s.σ.g - 8) G₀)) i)
    (h_move_eq_2 : ∀ l (hl : l ∉ X.S), ∃ c c' : s.σ.Γ, X.local_covering_condition_linear_recurrence_and_polynomial_bounds e (X.place l hl) (γ c) (γ c')) :
    ∃ C : global_covering_structure γ X e, C.π = iterated_composition (2 * (8 * s.σ.g - 8) ^ 2)
      (reversed_polynomial (2 * (8 * s.σ.g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * s.σ.g - 8) G₀)) ∧ C.a = a := by
  classical
  choose G hG using eventually_near_zero_2
  have hG₀ : G (s.σ.base 0) = G₀ := (hG _).poly_c_g_satisfies_condition.unique_2 h₀.poly_c_g_satisfies_condition
  have hG₁ : G (s.σ.base 1) = G₁ := (hG _).poly_c_g_satisfies_condition.unique_2 h₁.poly_c_g_satisfies_condition
  obtain ⟨h_nat_degree_bound_3, commutator_in_r⟩ := h₀.diophantine_approximation_bound_diophantine_approximation_bounds_5 s.σ.two_le complex_sign_to_zmod2
  refine ⟨⟨G, iterated_composition (2 * (8 * s.σ.g - 8) ^ 2)
      (reversed_polynomial (2 * (8 * s.σ.g - 8) ^ 2) (discriminant_resultant_linear_recurrence_and_polynomial_bounds (8 * s.σ.g - 8) G₀)), a,
    fun l => if hl : l ∈ X.S then (s.σ.base_point_of_sigma, s.σ.base_point_of_sigma) else
      ((h_move_eq_2 l hl).choose, (h_move_eq_2 l hl).choose_spec.choose), hG, ?_, h_valuation_prop_3, ?_, hr, ha, commutator_in_r, fun l hl => ?_⟩,
    rfl, rfl⟩
  · rw [hG₀, hG₁]
    exact hcov
  · rw [hd]
    exact h_nat_degree_bound_3
  · simp only [hl, ↓reduceDIte]
    exact (h_move_eq_2 l hl).choose_spec.choose_spec

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
