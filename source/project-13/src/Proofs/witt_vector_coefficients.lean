import Proofs.witt_vector_ghost_frobenius
import Proofs.witt_vector_filtration_14
import Proofs.witt_vector_filtration_10
import Proofs.iterated_map_product_bound

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

private def witt_vector_denominator : WittVector p (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) :=
  witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (teichm_ller_lift p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) D.den

private theorem norm_monotonicity {Q : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α} {γ γ' : ℝ}
    (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hle

private theorem pow_succ_decomposition : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.n_positive]

private theorem power_ratio_identity (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n =
    (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.pow_succ_decomposition, pow_succ, mul_div_mul_right _ _ hp]

private theorem coeff_j_in_ball {j : ℕ} (hj : j < D.n) :
    D.witt_vector_denominator.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.scaled_filter_monotone p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (ι := α) 1 hu
  have hK := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.algebra_map_in_scaled_filter_zero p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (ι := α) 1
      (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, valuation_weight_filtration.coeff_in_filter_scaled (bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.scaled_filter_def p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n 1
      (1 * p / (p : ℝ) ^ D.n)) 1 j
      (teichm_ller_lift p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a) :=
    fun a => bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.bounded_tau_implies_condition p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (fun _ => le_rfl) a hj
  have hD := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.valuation_poly_eval_mul_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hm hK zero_le_one huni D.den_total_degree_le_n
  have h : D.witt_vector_denominator.coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
                                                            hD j le_rfl
  refine D.norm_monotonicity h (le_of_eq ?_)
  push_cast
  ring

private theorem coeff_zero_in_lattice :
    D.witt_vector_denominator.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.norm_monotonicity (D.coeff_j_in_ball D.n_positive) (le_of_eq ?_)
  rw [mul_div_assoc, D.power_ratio_identity 0, pow_zero, mul_one_div]

private theorem witt_vector_map_eq :
    witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away D.den = WittVector.map (algebraMap _ D.Field) D.witt_vector_denominator := by
  have is_unit_preserved_under_ring_map : (WittVector.map (algebraMap (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) D.Field)).comp
      (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (teichm_ller_lift p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) = witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away := by
    rw [witt_vector_eval_hom, comp_eval₂Hom, witt_vector_eval_hom]
    congr 1
  rw [← is_unit_preserved_under_ring_map]
  rfl

private theorem coeff_zero_ne_zero_x : D.witt_vector_denominator.coeff 0 ≠ 0 := by
  intro h
  apply D.denominator_constant_term_nonzero
  have existence_special_eigenvector : (D.lift_to_away_den ∘ Sum.inl : α → WittVector p D.Field) = D.numerator_witt_in_away := rfl
  rw [existence_special_eigenvector, D.witt_vector_map_eq, WittVector.map_coeff, h, map_zero]

private theorem coeff_zero_power_times_coeff_j_in_ball {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.witt_vector_denominator.coeff 0 ^ (D.n * p ^ j)) * D.inverse_denominator_witt.coeff j =
          algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.witt_vector_denominator * D.inverse_denominator_witt = 1 := by
    rw [← D.witt_vector_map_eq]
    exact D.denominator_inverse_relation
  exact weight_filtration_main_theorem p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n D.N D.witt_vector_denominator D.n_positive D.coeff_zero_ne_zero_x
      (fun j hj => D.coeff_j_in_ball hj)
    D.inverse_denominator_witt hE j hj

private def submodule_e (e : ℕ) : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field where
  carrier := {y | ∃ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
      ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.witt_vector_denominator.coeff 0) ^ (D.n * e) * y}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
  smul_mem' := by
    rintro c y ⟨Q, hQ, hy⟩
    refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
    simp only [Algebra.smul_def]
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
    ring

private theorem filtration_submodule_iff {e : ℕ} {y : D.Field} : y ∈ D.submodule_e e ↔
    ∃ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.witt_vector_denominator.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem submodule_e_monotone {e e' : ℕ} (h : e ≤ e') : D.submodule_e e ≤ D.submodule_e e' := by
  intro y hy
  obtain ⟨Q, hQ, q_in_witt_ideal⟩ := D.filtration_submodule_iff.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.filtration_submodule_iff.2 ⟨Q * D.witt_vector_denominator.coeff 0 ^ (D.n * k),
    D.norm_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 D.coeff_zero_in_lattice _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) *
        (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, q_in_witt_ideal, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem submodule_mul {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.submodule_e e) (hz : z ∈ D.submodule_e e') :
    y * z ∈ D.submodule_e (e + e') := by
  obtain ⟨Q, hQ, q_in_witt_ideal⟩ := D.filtration_submodule_iff.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.filtration_submodule_iff.1 hz
  refine D.filtration_submodule_iff.2 ⟨Q * Q', D.norm_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, q_in_witt_ideal, hQz, mul_add, pow_add]
    ring

private theorem filtration_one_witt_vector_filtration_main : (1 : D.Field) ∈ D.submodule_e 0 := by
  have h := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.C_mem p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : α => D.n) 1 (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  rw [C_1] at h
  exact D.filtration_submodule_iff.2 ⟨1, D.norm_monotonicity h (le_of_eq (by simp)), by simp⟩

private theorem submodule_pow {e : ℕ} {y : D.Field} (hy : y ∈ D.submodule_e e) (k : ℕ) :
    y ^ k ∈ D.submodule_e (k * e) := by
  induction k with
  | zero => simpa using D.filtration_one_witt_vector_filtration_main
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.submodule_mul ih hy

private theorem teichmuller_coeff_in_submodule (a : α) {j : ℕ} (hj : j < D.n) :
    (D.numerator_witt_in_away a).coeff j ∈ D.submodule_e (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (teichm_ller_lift p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) *
                                                            (1 * p / (p : ℝ) ^ D.n)) :=
    bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.bounded_tau_implies_condition p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (τ := 1) (t₀ := 1)
        (fun _ => le_rfl) a hj j le_rfl
  refine D.filtration_submodule_iff.2 ⟨(teichm_ller_lift p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a).coeff j * D.witt_vector_denominator.coeff 0 ^ (D.n * p ^ j),
    D.norm_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hX (pow_mem_valuation_set_graded_ideal_witt_constructions_2 D.coeff_zero_in_lattice _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) =
        (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.power_ratio_identity j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem frobenius_coeff_filtration_witt_vector_filtration_main {j : ℕ} (hj : j < D.n) : D.inverse_denominator_witt.coeff j ∈ D.submodule_e (p ^ j) := by
  obtain ⟨B, hB, h_sup_le_sup⟩ := D.coeff_zero_power_times_coeff_j_in_ball hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.filtration_submodule_iff.2 ⟨B, D.norm_monotonicity hB ?_, by rw [← h_sup_le_sup, map_pow]⟩
  rw [mul_div_assoc, D.power_ratio_identity j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem option_elim_coeff_in_submodule (v : tree_node_tree_pullback_submodule fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) v.1.1).coeff v.1.2 ∈ D.submodule_e
        (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.frobenius_coeff_filtration_witt_vector_filtration_main hj
  | some a => exact D.teichmuller_coeff_in_submodule a hj

private theorem monomial_eval_filtration (m : grid_index_type fun _ : Option α => D.n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) (monomial m (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈
      D.submodule_e (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.filtration_one_witt_vector_filtration_main
  · intro f g hf hg
    rw [← mul_one (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.submodule_mul hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) (X v) =
        ((fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.submodule_pow (D.option_elim_coeff_in_submodule v) k

private theorem norm_of_multi_index_formula (m : grid_index_type fun _ : Option α => D.n) :
    degree_2 p 1 m = (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) /
             (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [degree_2]
  · intro f g hf hg
    rw [degree_2, map_add, ← degree_2, ← degree_2, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [degree_2, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, monomial_weight,
      Nat.cast_mul, Nat.cast_pow, D.power_ratio_identity v.1.2]
    ring

theorem submodule_b_characterization {b : ℕ} {y : D.Field} (hy : y ∈ D.matrix_image b) :
    ∃ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeff_zero_power ^ (D.n * b) * y := by
  obtain ⟨F, hF, pair_weight_measure_pos⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at pair_weight_measure_pos
  subst pair_weight_measure_pos
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) F ∈ D.submodule_e
      (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m
        (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.submodule_e_monotone ?_ (D.monomial_eval_filtration m))
    have h1 := mem_closed_sublevel_iff.1 hF m hm
    rw [D.norm_of_multi_index_formula m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, q_in_witt_ideal⟩ := D.filtration_submodule_iff.1 hmem
  refine ⟨Q, D.norm_monotonicity hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [q_in_witt_ideal, show D.coeff_zero_power = D.witt_vector_denominator.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

private abbrev def_dense_subspace_set : Option α → WittVector p D.Field := fun o => o.elim D.inverse_denominator_witt D.numerator_witt_in_away

private theorem unfold_witt_vector_filtration_main (b : ℝ) : D.matrix_image b = witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (def_dense_subspace_set D) b := rfl

theorem matrix_span_monotone {a b : ℝ} (h : a ≤ b) : D.matrix_image a ≤ D.matrix_image b :=
  (D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Option α) D.Field (def_dense_subspace_set D)).1 h

theorem one_in_zero : (1 : D.Field) ∈ D.matrix_image 0 :=
  (D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Option α) D.Field (def_dense_subspace_set D)).2.1

theorem submodule_product_inequality_witt_vector_filtration_main (a b : ℝ) : D.matrix_image a * D.matrix_image b ≤ D.matrix_image (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Option α) D.Field (def_dense_subspace_set D)).2.2.1 a
      b y z hy hz

section coeff_bound_witt_vector_valuation_filtration_2
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (coeff_bound_witt_vector_valuation_filtration_2)
variable {η S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] {x : η → WittVector p S}

private theorem predicate_monotone_in_radius_witt_vector_filtration_main {c c' : ℝ} {a : WittVector p S} (h : coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n x c a)
    (hc : c ≤ c') :
    coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n x c' a := fun j hj =>
  (D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n η S x).1 (by gcongr) (h j hj)

private theorem witt_vector_map_divisibility_base (w : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n x 0 (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n η S x).2.1

private theorem predicate_product {σ : Type} (y : σ → WittVector p S)
    (hy : ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem valuation_filter_mv_poly_eval {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (witt_vector_over_Zp p))
    (hP : P.totalDegree ≤ M) :
    coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n x M (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y P) := by
  have L := D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n η S x
  rw [witt_vector_eval_hom, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n x M)
      (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (predicate_monotone_in_radius_witt_vector_filtration_main D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have total_coeff_degree : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast witt_vector_map_divisibility_base D (P.coeff d))
      (predicate_product D y hy d Finset.univ)
  exact predicate_monotone_in_radius_witt_vector_filtration_main D this (by exact_mod_cast (zero_add _).le.trans total_coeff_degree)

end coeff_bound_witt_vector_valuation_filtration_2

open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (coeff_bound_witt_vector_valuation_filtration_2) in
theorem ideal_power_membership_bound_witt_vector_filtration_main {b : ℕ} {A : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β)} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 b) :
    D.evaluation_hom_ext A ∈ D.matrix_image ((D.N + 1) * b : ℕ) := by
  have L := D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Option α) D.Field (def_dense_subspace_set D)
  have h_generic : ∀ a, coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (def_dense_subspace_set D) 1 (D.numerator_witt_in_away a) := fun a => L.2.2.2.1 (some a)
  have existence_special_eigenvector : ∀ l, coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (def_dense_subspace_set D) (D.N + 1 : ℕ) (D.lift_to_away_den l) := by
    rintro (a | l)
    · exact predicate_monotone_in_radius_witt_vector_filtration_main D (h_generic a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (valuation_filter_mv_poly_eval D D.numerator_witt_in_away h_generic (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.lift_to_away_den (D.N + 1) b existence_special_eigenvector (Submodule.mem_map_of_mem hA)
  rw [unfold_witt_vector_filtration_main, Nat.cast_mul]
  exact h

open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (coeff_bound_witt_vector_valuation_filtration_2) in
theorem filtration_subgroup_inequality : D.kernel_eval_map ≤ D.matrix_image (D.N * D.k : ℕ) := by
  have L := D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (Option α) D.Field (def_dense_subspace_set D)
  have hr : ∀ i, coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (def_dense_subspace_set D) D.N (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away (D.ρ i)) :=
      fun i =>
    valuation_filter_mv_poly_eval D D.numerator_witt_in_away (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.h_degree_bound_15 i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [unfold_witt_vector_filtration_main]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem ev_map_commute {ι S S' : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CommRing S']
    [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S']
    (f : S →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S') (z : tree_lift_data p ι S) (Q : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ι) :
    f (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z Q) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem witt_poly_map_commute {σ S S' : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CommRing S']
    [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S']
    (f : S →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (witt_vector_over_Zp p)) :
    WittVector.map f.toRingHom (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z P) =
      witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold witt_vector_eval_hom
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (coeff_bound_witt_vector_valuation_filtration_2) in
theorem existence_of_lifting_in_filtration {y : D.Field} (hy : y ∈ D.kernel_eval_map) (hk : D.k ≤ D.k') :
    ∃ Z : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α, Z ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.algebra_map_alpha_to_triple Z ∈ D.target_submodule_def := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : tree_lift_data p κ (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) := fun i => witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (teichm_ller_lift p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (D.ρ i) with hr
  refine ⟨ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ r G, ?_, ?_, ?_⟩
  · have L := D.witt_structural_valuation_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) (teichm_ller_lift p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    have opaque_X_property_from_group_data : ∀ i, coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (teichm_ller_lift p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) D.N (r i) := fun i =>
      valuation_filter_mv_poly_eval D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.h_degree_bound_15 i)
    obtain ⟨Z, morphism_evaluation_at_points, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k opaque_X_property_from_group_data (Submodule.mem_map_of_mem hG.2)
    have coroot_commutes_with_other_e : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ r G = Z := by simpa [ev_teichmuller_id] using he.symm
    rw [coroot_commutes_with_other_e, Nat.cast_mul]
    exact morphism_evaluation_at_points
  · have h := ev_map_commute D (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ _ G = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.numerator_witt_in_away (D.ρ i)) G
    congr 2
    funext i
    exact witt_poly_map_commute _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) :=
        fun a b h => by
      simpa using h
    have coeff_zero_injective : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) :=
        fun a b h => by
      simpa using h
    have q_exists : ∀ i, bounded_height_framework.height_bound_implications.Core.witt_vector_truncation_agreement_core_diophantine_approximation D.n (WittVector.map
        (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.eval_map_composite (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, eval_map_composite, extended_polynomial_system, witt_vector_eval_hom, coe_eval₂Hom, eval₂_rename,
          MvPolynomial.algebraMap_eq]
      exact bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.pull_map_eval2_ghost D.n _ id (D.ρ i)
    have h := (D.main_theorem_statement_3 _ hinj).2.2.2.2 _ r D.eval_map_composite D.k coeff_zero_injective q_exists
    exact bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.witt_poly_trunc_monotone_in_level hk _
        (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end
