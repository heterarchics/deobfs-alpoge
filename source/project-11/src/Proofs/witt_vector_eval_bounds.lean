import Proofs.witt_vector_ideal_map

section
noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
section valuation_linear_combination_transcendence
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem evaluation_preserves_norm_bound {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : witt_vector_family p ι (computable_with_exp_bound K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : computable_with_exp_bound K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (graded_ideal_generator p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ witt_filtration_valuation_bound.elementary_sym_monotone (fun c' => witt_filtration_valuation_bound.constants_in_filtration_zero_witt_filtration_valuation_bound c')
      (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (c : ℤ) * (weight_exponent_function p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (weight_exponent_function p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [weight_exponent_function]
      rw [hw]
      exact h
    · have h1 := weight_finsupp_identity (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
        le_rfl) Finset.univ a
      simp only [witt_filtration_valuation_bound.weight_univ_eq_one] at h1
      have h2 : field_extension_degree p 1 a ≤ γ := mem_closed_sublevel_iff.1 hQ a ha
      have h3 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have reduction_coordinate_height_dichotomy : Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (c : ℤ) * (weight_exponent_function p (m + 1)
          Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [reduction_coordinate_height_dichotomy]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine polynomial_filtration_bound hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p :
         ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end valuation_linear_combination_transcendence

section section_name_13
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_map_evaluation_identity {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin
    N → ℕ)
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (z : witt_vector_family p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : computable_with_exp_bound K (fun _ : Fin (N + 1) => m +
            1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_vector p K m N e) :
              computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1))
            (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2 j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (galois_orbit_finiteness_2 j k) * (z 0 ^ e k * z
          k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1)
          →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_vector p K m N e) :
            computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1))
          (teichm_ller_lift p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z
              k.succ) := by
    intro k
    rw [map_truncate_commute _ (truncate_map_evaluate (m + 1) (monomial_witt_vector p K m N e) k)]
    simp only [monomial_witt_vector, map_mul, map_pow, truncate_map_evaluate]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : computable_with_exp_bound K (fun _ : Fin (N + 1) =>
      m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_vector p K m N e) :
            computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1))
          (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2 j)) =
      ∑ k, WittVector.map (algebraMap K S) (galois_orbit_finiteness_2 j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1)
            →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_vector p K m N e) :
              computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1))
            (teichm_ller_lift p (fun _ : Fin N => m + 1) K k)) := by
    simp only [matrix_witt_vector_eval, map_sum, map_mul, map_ev_commutes, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem mapped_witt_vector_coefficient_bound {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (witt_vector_family.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_vector p K m N e) :
          computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1)) (matrix_witt_vector_eval p K m N
                                      galois_orbit_finiteness_2) l) := by
  show valuation_weight_filtration.coeff_in_filter_scaled _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun k _ => ?_
  rw [map_mul, map_ev_commutes, MvPolynomial.algebraMap_eq]
  refine (valuation_weight_filtration.coeff_in_filter_scaled.mul (teichmuller_map_preserves_filtration_single _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) m (galois_orbit_finiteness_2 l k)) ?_).approx_eq_gamma (zero_add _)
  refine ideal_preserved_under_map _ (monomial_witt_vector p K m N e) k ?_
  have h := ((ghost_component_generator_in_filtration_one (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (ghost_component_generator_in_filtration_one (p :=
      p) (K := K) m k.succ)
  refine (h.mono witt_filtration_valuation_bound.elementary_sym_monotone ?_)
  have := he k
  push_cast
  omega
end section_name_13

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem composed_evaluation_norm_bound {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ squared_growth_rate_bound N t)
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : computable_with_exp_bound K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (monomial_witt_vector p K m N e) (ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_eval p K
        m N galois_orbit_finiteness_2) Q) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin (N + 1) => m + 1) K 1 ((squared_growth_rate_bound N t + 1) * γ) := by
  rw [ev_map_commute (ev K (fun _ : Fin N => m + 1) (monomial_witt_vector p K m N e)) (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2) Q]
  have h := evaluation_preserves_norm_bound _ (squared_growth_rate_bound N t + 1) (mapped_witt_vector_coefficient_bound (squared_growth_rate_bound N t) e he galois_orbit_finiteness_2) hQ
  push_cast at h
  exact h

private theorem mapped_matrix_det_is_unit (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin
        d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (det_bound_divisibility i f)

theorem mapped_determinant_constant_term_nonzero (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin
        d) (f : Fin q) :
    (mapped_matrix_inverse p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (mapped_matrix_det_is_unit p N q d σ B det_bound_divisibility i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold mapped_matrix_inverse at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem witt_vector_coefficient_divisibility (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (k : Fin (N + 1)) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (power_of_four_bound N q t + 1)
      Finset.univ) 1 (power_of_four_bound N q t) (witt_vector_matrix_entry_n_plus_one p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [witt_vector_matrix_entry_n_plus_one, Fin.cases_zero]
    exact ghost_component_generator_in_filtration_one _ _
  · simp only [witt_vector_matrix_entry_n_plus_one, Fin.cases_succ]
    exact ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun b => ghost_component_generator_in_filtration_one _ _

theorem witt_vector_coeff_norm_bound (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < power_of_four_bound N q
        t + 1) :
    (witt_vector_matrix_entry_n_plus_one p N q d t M i g a k).coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound
        N q t + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1)) := by
  have h := coeff_bound_from_filtration (c := 1) (witt_vector_coefficient_divisibility p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem witt_vector_entry_coeff_norm_bound (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin
    N) {l : ℕ}
    (hl : l < power_of_four_bound N q t + 1) :
    (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1)) := by
  have h := coeff_bound_from_filtration (c := 1)
    (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b => ghost_component_generator_in_filtration_one (p := p) (K :=
        probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin d) _ (case_sum_type.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem combined_witt_vector_coeff_bound (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ} (hl : l < power_of_four_bound N q t + 1) :
    (witt_vector_matrix_entry_alt_index p N q d t σ B M i g a j).coeff l ∈
      weight_eq_submodule p (fun _ : variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1)) :=
  witt_vector_coeff_p_adic_bound
    (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b => ghost_component_generator_in_filtration_one (p := p) (K :=
          probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d) _ _)
    (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b => negative_teck_in_ideal (p := p) (K :=
          probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d) _ _) hl

theorem scaled_witt_vector_coeff_bound (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ} (hl : l < power_of_four_bound N q t + 1) :
    (witt_vector_matrix_entry_n p N q d t σ B M i g a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((squared_growth_rate_bound N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : tree_node_tree_pullback_submodule fun _ : Fin N => power_of_four_bound N q t + 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^
                                                            (power_of_four_bound N q t + 1)) := by
    have h := valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => power_of_four_bound N q t + 1) => (weight_exponent_function p (power_of_four_bound N q t + 1) Finset.univ v :
          ℤ)) ⟨(j, l), hl⟩
    have hw : (weight_exponent_function (dep := fun _ : Fin N => power_of_four_bound N q t + 1) p (power_of_four_bound N q t + 1) Finset.univ ⟨(j, l),
        hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [weight_exponent_function]
    rw [hw] at h
    exact polynomial_filtration_bound (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := composed_evaluation_norm_bound p N t (power_of_four_bound N q t) (fun k => (g.2 k : ℕ)) (fun k =>
      Nat.lt_succ_iff.mp (g.2 k).2)
    (mapped_matrix_inverse p N q d σ B i g.1) hX
  have h2 := evaluation_preserves_norm_bound _ 1 (witt_vector_coefficient_divisibility p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (witt_vector_matrix_entry_n p N q d t σ B M i g a j).coeff l =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) (witt_vector_matrix_entry_n_plus_one p N q d t M i g a)
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
          (monomial_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N fun k => (g.2 k : ℕ))
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
            (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (mapped_matrix_inverse p N q d σ B i g.1)) (X ⟨(j, l),
                hl⟩))) := by
    have hx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
        (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (mapped_matrix_inverse p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (mapped_matrix_inverse p N q d σ B i g.1) j).coeff l := ev_witt_X_is_coeff _ _
    rw [hx]
    simp only [witt_vector_matrix_entry_n, witt_vector_family.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem matrix_inverse_sum_decomposition_witt_vector_filtration_2 {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin
    N → A)
    (mem_span_singleton_iff_dvd complex_matrix_analytic_diophantine_approximation u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n →
                                A) (j : Fin N)
    (hm : mem_span_singleton_iff_dvd * complex_matrix_analytic_diophantine_approximation = 1) (h_conjugation_transfer : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) +
      ∑ k, c k * mem_span_singleton_iff_dvd * ∑ b, a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) +
      c k * mem_span_singleton_iff_dvd * ∑ b, a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (mem_span_singleton_iff_dvd * a b * y' k b)) +
        c k * mem_span_singleton_iff_dvd * (a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l *
            y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) = ∑ b, c k * (u ^ e k * (mem_span_singleton_iff_dvd * a b * y' k
        b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * mem_span_singleton_iff_dvd * ∑ b, a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * mem_span_singleton_iff_dvd * (a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, h_conjugation_transfer l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem teichmuller_expansion_coefficient (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) (k : Fin N) (b : Fin (N - 1)) :
    witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1) (sum_type_injection_right_right_right_left N q d t g k b, i) =
      (M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
          1)) ^ squared_growth_rate_bound N t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) *
            teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
                             p) (case_sum_type.y b l, i) -
        teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g,
                         i) ^ (g.2 k : ℕ) *
          teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y'
                           g k b, i) := by
  simp only [witt_poly_eval_construction, multivariable_poly_construction, multivariate_polynomial_system_def, sum_type_injection_right_right_right_left, matrix_row_poly, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C,
      eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_expansion_polynomial_system_degree_bounds_2 (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (power_of_four_bound N q t + 1) (witt_vector_matrix_entry_n p N q d t σ B M i g a j) =
      WittVector.truncate (power_of_four_bound N q t + 1) (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q
              d σ B i g.1 j k) *
        (teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_ring_inverse_power p N t M) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
                  →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
                      t) × Fin d => power_of_four_bound N q t + 1) (a b) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) ×
                          Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i))) := by
  have h := truncate_map_evaluation_identity p (power_of_four_bound N q t) N (fun k => (g.2 k : ℕ)) (mapped_matrix_inverse p N q d σ B i
      g.1)
    (witt_vector_matrix_entry_n_plus_one p N q d t M i g a) j
  have e1 : witt_vector_matrix_entry_n p N q d t σ B M i g a j =
      WittVector.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) (witt_vector_matrix_entry_n_plus_one p N q
          d t M i g a) :
          computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
              p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
        (WittVector.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
            (monomial_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N fun k => (g.2 k : ℕ)) :
            computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ :
                Fin (N + 1) => power_of_four_bound N q t + 1))
          (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (mapped_matrix_inverse p N q d σ B i g.1) j)) := by
    simp only [witt_vector_matrix_entry_n, witt_vector_family.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q
      d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) (mapped_matrix_inverse p N q d σ B i g.1 j k) *
      (witt_vector_matrix_entry_n_plus_one p N q d t M i g a 0 ^ (g.2 k : ℕ) * witt_vector_matrix_entry_n_plus_one p N q d t M i g a
          k.succ) = ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N
              q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q d σ B i g.1 j k) *
        (teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_ring_inverse_power p N t M) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
                  →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
                      t) × Fin d => power_of_four_bound N q t + 1) (a b) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) ×
                          Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i)) := by
    simp only [witt_vector_matrix_entry_n_plus_one, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem truncate_expansion_polynomial_system_degree_bounds_3 (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (power_of_four_bound N q t + 1) (witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) =
      WittVector.truncate (power_of_four_bound N q t + 1) (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q
              d σ B i g.1 j k) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                  case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_ring_inverse_power p N t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
            t) × Fin d => power_of_four_bound N q t + 1) (a b) * ((M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N
                  t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i) -
            teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
                             p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d =>
                                 power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i))) := by
  have eigenvalue_ratio : WittVector.truncate (power_of_four_bound N q t + 1) (witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) =
      WittVector.truncate (power_of_four_bound N q t + 1)
        (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
            t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q d σ B i g.1 j k * witt_vector_ring_inverse_power p N t M) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (a b) * witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N
                  q t + 1) (sum_type_injection_right_right_right_left N q d t g k b, i)) := by
    simp only [witt_vector_matrix_entry_composed, witt_vector_matrix_entry_alt_index, witt_vector_family.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, map_ev_commutes,
      MvPolynomial.algebraMap_eq, truncate_map_evaluate]
  have eval_rename_sum_inr_eq_aeval_map : (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d
      (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q d σ B i g.1 j k * witt_vector_ring_inverse_power p N t M) *
      ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t)
          × Fin d => power_of_four_bound N q t + 1) (a b) * witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t +
              1) (sum_type_injection_right_right_right_left N q d t g k b, i)) = ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound
                  (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
                      t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q d σ B i g.1 j
                          k) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                              case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_ring_inverse_power p N t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
            t) × Fin d => power_of_four_bound N q t + 1) (a b) * ((M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N
                  t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i) -
            teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
                             p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d =>
                                 power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i)) := by
    simp only [map_mul, teichmuller_expansion_coefficient]
  rw [eigenvalue_ratio, eval_rename_sum_inr_eq_aeval_map]

theorem decompose_polynomial_system_degree_bounds (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : index_type_q_r N q
        (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (power_of_four_bound N q t + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i a j) =
      WittVector.truncate (power_of_four_bound N q t + 1)
        ((witt_vector_matrix_entry_n p N q d t σ B M i g a + witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) j) := by
  have omega1_relation : (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 = (M : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p M).1 h0)
  have hm : WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
      t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_ring_inverse_power p N t M) * (M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _
          : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t = 1 := by
    have h1 : witt_vector_ring_inverse_power p N t M * (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ squared_growth_rate_bound N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ omega1_relation).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _
        : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h_conjugation_transfer : ∀ l, ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q
      d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q d σ B i g.1 j k) * WittVector.map (C :
          probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
              t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : mapped_matrix_inverse p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (mapped_matrix_det_is_unit p N q d σ B det_bound_divisibility i g.1)
    have h := congrArg (fun A => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
        case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i a j = (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
      →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N
          q d σ B i g.1 j k) *
        (teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u
            g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_ring_inverse_power p N t M) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
                  →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
                      t) × Fin d => power_of_four_bound N q t + 1) (a b) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) ×
                          Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i))) + (∑ k,
                              WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                                  case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q d
                                      σ B i g.1 j k) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound
                                          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
                                              t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_ring_inverse_power p N t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N
            t) × Fin d => power_of_four_bound N q t + 1) (a b) * ((M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N
                  t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i) -
            teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
                             p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d =>
                                 power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i))) := by
    simp only [witt_vector_linear_combination_polynomial_system_degree_bounds_3]
    exact matrix_inverse_sum_decomposition_witt_vector_filtration_2 (fun k => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _
        : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (mapped_matrix_inverse p N q d σ B i g.1 j k)) (fun k
            l => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d
                (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) ×
          Fin d => power_of_four_bound N q t + 1) (witt_vector_ring_inverse_power p N t M)) ((M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
              case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t) (teichm_ller_lift p (fun _ : case_sum_type N
                  q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i)) (fun k
                      => (g.2 k : ℕ))
      (fun b => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound
          N t) × Fin d => power_of_four_bound N q t + 1) (a b)) (fun b l => teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) ×
              Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i)) (fun k b => teichm_ller_lift p (fun _ :
                  case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b,
                      i)) j hm h_conjugation_transfer
  rw [key, Pi.add_apply, map_add, map_add, truncate_expansion_polynomial_system_degree_bounds_2, truncate_expansion_polynomial_system_degree_bounds_3]

private theorem map_sum_commute_witt {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι →
    ℕ) (h_dep : ι' → ℕ)
    (z : witt_vector_family p ι (computable_with_exp_bound K h_dep)) (c : κ → WittVector p K) (w : κ → WittVector p (computable_with_exp_bound K dep)) :
    WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* computable_with_exp_bound K h_dep) (∑ b, WittVector.map (C : K →+* computable_with_exp_bound K dep) (c
        b) * w b) =
      ∑ b, WittVector.map (C : K →+* computable_with_exp_bound K h_dep) (c b) * WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* computable_with_exp_bound
          K h_dep) (w b) := by
  simp only [map_sum, map_mul, map_ev_commutes, MvPolynomial.algebraMap_eq]

private theorem divisibility_bound_polynomial_system_degree_bounds (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) (k : Fin N) (b : Fin (N - 1)) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (power_of_four_bound N q t + 1)
      Finset.univ) ((squared_growth_rate_bound N t + 1 : ℕ) : ℤ) (power_of_four_bound N q t)
      (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1) (sum_type_injection_right_right_right_left N q d t g k b, i)) := by
  rw [teichmuller_expansion_coefficient, sub_eq_add_neg]
  have hM' : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (power_of_four_bound N q t + 1) Finset.univ) 0 (power_of_four_bound N q t)
      (M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
          1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) M]
    exact teichmuller_map_preserves_filtration_single _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _
  have h1 := (hM'.pow (squared_growth_rate_bound N t)).mul (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => ghost_component_generator_in_filtration_one (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N
        q d (squared_growth_rate_bound N t) × Fin d) (power_of_four_bound N q t) (case_sum_type.y b l, i))
  have h2 := ((ghost_component_generator_in_filtration_one (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin d)
      (power_of_four_bound N q t) (case_sum_type.u g, i)).pow (g.2 k : ℕ)).mul
    (ghost_component_generator_in_filtration_one (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin d) (power_of_four_bound N q t)
        (case_sum_type.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ squared_growth_rate_bound N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono witt_filtration_valuation_bound.elementary_sym_monotone ?_).add (h2.mono witt_filtration_valuation_bound.elementary_sym_monotone ?_).tag_negate
  · push_cast
    omega
  · push_cast
    omega

theorem coeff_p_adic_bound (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l :
        ℕ}
    (hl : l < power_of_four_bound N q t + 1) :
    (witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((squared_growth_rate_bound N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1))) := by
  have hz : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (power_of_four_bound N q t + 1) Finset.univ) ((squared_growth_rate_bound N t + 1 : ℕ) : ℤ) (power_of_four_bound N q t)
      (witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) := by
    simp only [witt_vector_matrix_entry_composed, witt_vector_matrix_entry_alt_index, witt_vector_family.map, AlgHom.toRingHom_eq_coe, map_sum_commute_witt]
    exact ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b =>
        ideal_preserved_under_map _ _ _ (divisibility_bound_polynomial_system_degree_bounds p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g k b)
  have h := coeff_bound_from_filtration hz hl
  push_cast at h
  exact h
end H1

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
