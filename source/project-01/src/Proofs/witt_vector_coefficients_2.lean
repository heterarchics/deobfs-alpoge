import Proofs.fractional_ideal_weight
import Proofs.witt_vector_evaluation_5
import Proofs.witt_vector_filter_bounds_2

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

private def canonical_witt_vector : WittVector p (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) := witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (teichm_ller_lift p (fun _ : α => D.n) (alg_closure p)) D.den

private theorem valuation_le_monotone {Q : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α} {γ γ' : ℝ} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hle

private theorem pow_succ_decomposition : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.n_positive]

private theorem ratio_shift_identity (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.pow_succ_decomposition, pow_succ, mul_div_mul_right _ _ hp]

private theorem coeff_bounded_by_scaled_power {j : ℕ} (hj : j < D.n) :
    D.canonical_witt_vector.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.scaled_filter_monotone p (alg_closure p) D.n (ι := α) 1 hu
  have hK := bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.algebra_map_in_scaled_filter_zero p (alg_closure p) D.n (ι := α) 1 (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, valuation_weight_filtration.coeff_in_filter_scaled (bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.scaled_filter_def p (alg_closure p) D.n 1 (1 * p / (p : ℝ) ^ D.n)) 1 j
      (teichm_ller_lift p (fun _ : α => D.n) (alg_closure p) a) :=
    fun a => bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.witt_vector_coefficient_bound_witt_vector_filtration_and_weighted_graded p (alg_closure p) D.n (fun _ => le_rfl) a hj
  have hD := bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.filter_preserves_polynomial_evaluation p (alg_closure p) hm hK zero_le_one huni D.den_total_degree_le_n
  have h : D.canonical_witt_vector.coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) := hD j le_rfl
  refine D.valuation_le_monotone h (le_of_eq ?_)
  push_cast
  ring

private theorem coeff_zero_in_lattice :
    D.canonical_witt_vector.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.valuation_le_monotone (D.coeff_bounded_by_scaled_power D.n_positive) (le_of_eq ?_)
  rw [mul_div_assoc, D.ratio_shift_identity 0, pow_zero, mul_one_div]

private theorem witt_vector_map_eq :
    witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away D.den = WittVector.map (algebraMap _ D.Field) D.canonical_witt_vector := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (WittVector.map (algebraMap (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) D.Field)).comp
      (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (teichm_ller_lift p (fun _ : α => D.n) (alg_closure p))) = witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away := by
    rw [witt_eval_hom_witt_vector_polynomial_idioms, comp_eval₂Hom, witt_eval_hom_witt_vector_polynomial_idioms]
    congr 1
  rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  rfl

private theorem coeff_zero_ne_zero_2 : D.canonical_witt_vector.coeff 0 ≠ 0 := by
  intro h
  apply D.denominator_constant_term_nonzero
  have existence_special_eigenvector : (D.evaluation_2 ∘ Sum.inl : α → WittVector p D.Field) = D.numerator_witt_in_away := rfl
  rw [existence_special_eigenvector, D.witt_vector_map_eq, WittVector.map_coeff, h, map_zero]

private theorem coeff_j_lattice_bound {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.canonical_witt_vector.coeff 0 ^ (D.n * p ^ j)) * D.inverse_denominator_witt.coeff j = algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.canonical_witt_vector * D.inverse_denominator_witt = 1 := by
    rw [← D.witt_vector_map_eq]
    exact D.denominator_inverse_relation
  exact weight_filtration_main_theorem p (alg_closure p) D.n D.N D.canonical_witt_vector D.n_positive D.coeff_zero_ne_zero_2 (fun j hj => D.coeff_bounded_by_scaled_power hj)
    D.inverse_denominator_witt hE j hj

private def local_height (e : ℕ) : Submodule (alg_closure p) D.Field where
  carrier := {y | ∃ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.canonical_witt_vector.coeff 0) ^ (D.n * e) * y}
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

private theorem filtration_submodule_iff {e : ℕ} {y : D.Field} : y ∈ D.local_height e ↔
    ∃ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.canonical_witt_vector.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem filtration_monotone_witt_vector_filtration_main {e e' : ℕ} (h : e ≤ e') : D.local_height e ≤ D.local_height e' := by
  intro y hy
  obtain ⟨Q, hQ, q_in_witt_ideal⟩ := D.filtration_submodule_iff.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.filtration_submodule_iff.2 ⟨Q * D.canonical_witt_vector.coeff 0 ^ (D.n * k),
    D.valuation_le_monotone (norm_set_mul hQ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 D.coeff_zero_in_lattice _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) * (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, q_in_witt_ideal, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem filtration_mul_witt_vector_filtration_main {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.local_height e) (hz : z ∈ D.local_height e') : y * z ∈ D.local_height (e + e') := by
  obtain ⟨Q, hQ, q_in_witt_ideal⟩ := D.filtration_submodule_iff.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.filtration_submodule_iff.1 hz
  refine D.filtration_submodule_iff.2 ⟨Q * Q', D.valuation_le_monotone (norm_set_mul hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, q_in_witt_ideal, hQz, mul_add, pow_add]
    ring

private theorem filtration_one_witt_vector_filtration_main : (1 : D.Field) ∈ D.local_height 0 := by
  have h := bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.C_c_mem_one_zero p (alg_closure p) (dep := fun _ : α => D.n) 1 (1 : alg_closure p)
  rw [C_1] at h
  exact D.filtration_submodule_iff.2 ⟨1, D.valuation_le_monotone h (le_of_eq (by simp)), by simp⟩

private theorem filtration_pow_witt_vector_filtration_main {e : ℕ} {y : D.Field} (hy : y ∈ D.local_height e) (k : ℕ) : y ^ k ∈ D.local_height (k * e) := by
  induction k with
  | zero => simpa using D.filtration_one_witt_vector_filtration_main
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.filtration_mul_witt_vector_filtration_main ih hy

private theorem ghost_coeff_filtration (a : α) {j : ℕ} (hj : j < D.n) : (D.numerator_witt_in_away a).coeff j ∈ D.local_height (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (teichm_ller_lift p (fun _ : α => D.n) (alg_closure p) a).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
    bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.witt_vector_coefficient_bound_witt_vector_filtration_and_weighted_graded p (alg_closure p) D.n (τ := 1) (t₀ := 1) (fun _ => le_rfl) a hj j le_rfl
  refine D.filtration_submodule_iff.2 ⟨(teichm_ller_lift p (fun _ : α => D.n) (alg_closure p) a).coeff j * D.canonical_witt_vector.coeff 0 ^ (D.n * p ^ j),
    D.valuation_le_monotone (norm_set_mul hX (pow_mem_valuation_set_graded_ideal_witt_constructions_2 D.coeff_zero_in_lattice _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) = (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.ratio_shift_identity j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem frobenius_coeff_filtration_witt_vector_filtration_main {j : ℕ} (hj : j < D.n) : D.inverse_denominator_witt.coeff j ∈ D.local_height (p ^ j) := by
  obtain ⟨B, hB, h_sup_le_sup⟩ := D.coeff_j_lattice_bound hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.filtration_submodule_iff.2 ⟨B, D.valuation_le_monotone hB ?_, by rw [← h_sup_le_sup, map_pow]⟩
  rw [mul_div_assoc, D.ratio_shift_identity j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem option_elim_coeff_filtration (v : tree_node_tree_pullback_submodule fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) v.1.1).coeff v.1.2 ∈ D.local_height (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.frobenius_coeff_filtration_witt_vector_filtration_main hj
  | some a => exact D.ghost_coeff_filtration a hj

private theorem monomial_eval_filtration (m : spanning_communicator_condition fun _ : Option α => D.n) :
    ev (alg_closure p) _ (fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) (monomial m (1 : alg_closure p)) ∈
      D.local_height (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.filtration_one_witt_vector_filtration_main
  · intro f g hf hg
    rw [← mul_one (1 : alg_closure p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.filtration_mul_witt_vector_filtration_main hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (alg_closure p) _ (fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) (X v) =
        ((fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.filtration_pow_witt_vector_filtration_main (D.option_elim_coeff_filtration v) k

private theorem weight_bound_formula (m : spanning_communicator_condition fun _ : Option α => D.n) :
    degree_2 p 1 m = (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) / (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [degree_2]
  · intro f g hf hg
    rw [degree_2, map_add, ← degree_2, ← degree_2, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [degree_2, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, adjugate_times_eval,
      Nat.cast_mul, Nat.cast_pow, D.ratio_shift_identity v.1.2]
    ring

theorem lattice_bound {b : ℕ} {y : D.Field} (hy : y ∈ D.matrix_image b) :
    ∃ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeff_zero_power ^ (D.n * b) * y := by
  obtain ⟨F, hF, pair_weight_measure_pos⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at pair_weight_measure_pos
  subst pair_weight_measure_pos
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (alg_closure p) _ (fun o : Option α => o.elim D.inverse_denominator_witt D.numerator_witt_in_away) F ∈ D.local_height (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m (1 : alg_closure p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.filtration_monotone_witt_vector_filtration_main ?_ (D.monomial_eval_filtration m))
    have h1 := mem_closed_sublevel_iff.1 hF m hm
    rw [D.weight_bound_formula m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, q_in_witt_ideal⟩ := D.filtration_submodule_iff.1 hmem
  refine ⟨Q, D.valuation_le_monotone hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [q_in_witt_ideal, show D.coeff_zero_power = D.canonical_witt_vector.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
