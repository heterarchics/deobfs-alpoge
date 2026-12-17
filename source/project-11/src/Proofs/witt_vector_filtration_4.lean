import Proofs.witt_vector_matrix
import Proofs.witt_vector_valuation_rename
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_variables
import Auxiliary.witt_teichmuller_twist

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section valuation_linear_combination_transcendence
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_map_evaluate {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : witt_vector_family p ι S)
    (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : computable_with_exp_bound K (fun _ : ι => n) →+* S)
      (teichm_ller_lift p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((teichm_ller_lift p (fun _ : ι => n) K l).coeff j) = _
  rw [show (teichm_ller_lift p (fun _ : ι => n) K l).coeff j =
      X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) from dif_pos hj]
  exact ev_witt_X_is_coeff z _

private theorem map_ev_commutes {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : witt_vector_family p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* S) (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem teichmuller_map_preserves_filtration_single {ι : Type} {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem ideal_closed_under_sum_map {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K)
    (w : κ → WittVector p (computable_with_exp_bound K dep))
    (hw : ∀ b, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (w b)) : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m
        (∑ b, WittVector.map (C : K →+* computable_with_exp_bound K dep) (c b) * w b) :=
  valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun b _ => ((teichmuller_map_preserves_filtration_single Φ hΦ m (c b)).mul (hw b)).approx_eq_gamma (zero_add γ)

private theorem ideal_preserved_under_map {ι ι' : Type} {h_dep : ι' → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K h_dep))
    {γ : ℤ} {m : ℕ}
    (z : witt_vector_family p ι (computable_with_exp_bound K h_dep)) (l : ι) (h : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (z l)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z :
        computable_with_exp_bound K (fun _ : ι => m + 1) →+* computable_with_exp_bound K h_dep)
      (teichm_ller_lift p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (truncate_map_evaluate (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem ghost_component_generator_in_filtration_one (m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (teichm_ller_lift p (fun _ : ι => m + 1) K l) :=
  (graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).approx_eq_gamma (by simp)

private theorem negative_teck_in_ideal (m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
        -(weight_exponent_function p (m + 1) Finset.univ v : ℤ)) (-1) m
      (teichm_ller_lift p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff j =
      X (⟨(l, j), hj'⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) from dif_pos hj']
  have h := valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
      -(weight_exponent_function p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(weight_exponent_function (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) =
      -1 * (p : ℤ) ^ j := by
    simp [weight_exponent_function]
  rwa [hw] at h

private theorem polynomial_filtration_bound {m : ℕ} {P : computable_with_exp_bound K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 γ := by
  have h := witt_filtration_valuation_bound.mem_weighted_set_from_filtration (p := p) (fun _ => le_rfl) hP
  simp only [witt_filtration_valuation_bound.weight_univ_eq_one] at h
  exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hx

private theorem coeff_bound_from_filtration {m : ℕ} {z : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)} {c : ℕ}
    (hz : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ}
    (hl : l < m + 1) :
    z.coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  polynomial_filtration_bound (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem witt_vector_coeff_p_adic_bound {m : ℕ} {z : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)}
    (hu : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) =>
        -(weight_exponent_function p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weight_eq_submodule p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h_coeff_eq_3 := valuation_weight_filtration.weight_filtration_nat_iff_le.1 h1
  have h2' := valuation_weight_filtration.weight_filtration_neg_iff.1 h2
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  have hw : Finsupp.weight (weight_exponent_function p (m + 1) Finset.univ) a = p ^ l :=
      le_antisymm (h_coeff_eq_3 a ha) (h2' a ha)
  have h3 := weight_finsupp_identity (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [witt_filtration_valuation_bound.weight_univ_eq_one, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end valuation_linear_combination_transcendence

section Points
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

private theorem mapped_matrix_det_is_unit (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (det_bound_divisibility i f)

theorem mapped_matrix_det_coeff_zero_nonzero (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    (inverse_matrix_witt_map p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (mapped_matrix_det_is_unit p N q d σ B det_bound_divisibility i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold inverse_matrix_witt_map at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem witt_vector_construction_in_filtration_one (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (k : Fin N) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1)
      Finset.univ) 1 (squared_base_times_linear_param N q t) (matrix_entry_definition p N q d t M i g a k) :=
  ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun b => ghost_component_generator_in_filtration_one _ _

theorem witt_vector_construction_coeff_bound (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (k : Fin N) {l : ℕ} (hl : l < squared_base_times_linear_param N q t + 1) :
    (matrix_entry_definition p N q d t M i g a k).coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1)) := by
  have h := coeff_bound_from_filtration (c := 1) (witt_vector_construction_in_filtration_one p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem matrix_witt_vector_coeff_bound {K : Type} [Field K] {m : ℕ}
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (k : Fin N) {l : ℕ}
    (hl : l < m + 1) :
    (matrix_witt_vector_eval p K m N galois_orbit_finiteness_2 k).coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have h := coeff_bound_from_filtration (c := 1)
    (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) (galois_orbit_finiteness_2 k) _ fun b =>
        ghost_component_generator_in_filtration_one (p := p) (K := K) m b) hl
  rwa [Nat.cast_one, one_mul] at h

theorem witt_vector_entry_coeff_bound (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (j : Fin N) {l : ℕ}
    (hl : l < squared_base_times_linear_param N q t + 1) :
    (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1)) := by
  have h := coeff_bound_from_filtration (c := 1)
    (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b =>
        ghost_component_generator_in_filtration_one (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d) _ (index_type_injections.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem mapped_entry_coeff_bound (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ} (hl : l < squared_base_times_linear_param N q t + 1) :
    (alternative_matrix_entry p N q d t σ B M i g a j).coeff l ∈
      weight_eq_submodule p (fun _ : variable_type_height_and_lattice_definitions N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1)) :=
  witt_vector_coeff_p_adic_bound
    (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b =>
          ghost_component_generator_in_filtration_one (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := variable_type_height_and_lattice_definitions N q d × Fin d) _ _)
    (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b =>
          negative_teck_in_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := variable_type_height_and_lattice_definitions N q d × Fin d) _ _) hl

private theorem map_sum_commute_witt {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ)
    (h_dep : ι' → ℕ)
    (z : witt_vector_family p ι (computable_with_exp_bound K h_dep)) (c : κ → WittVector p K) (w : κ → WittVector p (computable_with_exp_bound K dep)) :
    WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* computable_with_exp_bound K h_dep)
        (∑ b, WittVector.map (C : K →+* computable_with_exp_bound K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* computable_with_exp_bound K h_dep) (c b) * WittVector.map
          (ev K dep z : computable_with_exp_bound K dep →+* computable_with_exp_bound K h_dep) (w b) := by
  simp only [map_sum, map_mul, map_ev_commutes, MvPolynomial.algebraMap_eq]

theorem coeff_l_bound_for_witt_vector_expression (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ} (hl : l < squared_base_times_linear_param N q t + 1) :
    (mapped_matrix_construction p N q d t σ B M i g a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((linear_in_derived_param N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1))) := by
  have hz : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (squared_base_times_linear_param N q t + 1) Finset.univ)
      ((linear_in_derived_param N q t + 1 : ℕ) : ℤ) (squared_base_times_linear_param N q t) (mapped_matrix_construction p N q d t σ B M i g a j) := by
    simp only [mapped_matrix_construction, matrix_witt_vector_eval, witt_vector_family.map, AlgHom.toRingHom_eq_coe, map_sum_commute_witt]
    exact ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k => ideal_preserved_under_map _ _ _
      ((((ghost_component_generator_in_filtration_one _ _).pow _).mul (witt_vector_construction_in_filtration_one p N q d t M i g a k)).approx_eq_gamma
          (by push_cast; ring))
  have h := coeff_bound_from_filtration hz hl
  push_cast at h
  exact h

private theorem matrix_inverse_sum_decomposition_witt_vector_filtration_2 {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A)
    (β : Fin N → Fin N → A)
    (mem_span_singleton_iff_dvd complex_matrix_analytic_diophantine_approximation : A) (u : Fin N → A) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A)
    (j : Fin N)
    (hm : mem_span_singleton_iff_dvd * complex_matrix_analytic_diophantine_approximation = 1) (h_conjugation_transfer : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) +
      ∑ k, c k * mem_span_singleton_iff_dvd * ∑ b, a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u k * y' k b) := by
  have h1 : ∀ k, c k * (u k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) +
      c k * mem_span_singleton_iff_dvd * ∑ b, a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u k * (mem_span_singleton_iff_dvd * a b * y' k b)) +
        c k * mem_span_singleton_iff_dvd * (a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u k * y' k b)) = a b * ∑ l,
            c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) = ∑ b, c k * (u k * (mem_span_singleton_iff_dvd * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * mem_span_singleton_iff_dvd * ∑ b, a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u k * y' k b) =
        ∑ b, c k * mem_span_singleton_iff_dvd * (a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u k * y' k b)) := by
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

private theorem witt_vector_entry_expansion_witt_vector_filtration_2 (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1) (index_injection_right_right_right_left N q d g k b, i) =
      (M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) ^ linear_in_derived_param N q t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (σ i (B g k l)) *
            teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y b l, i) -
        teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                         (index_type_injections.u g k, i) ^ linear_in_derived_param N q t *
          teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y' g k b, i) := by
  simp only [eval_witt_vector_polynomial_map, define_auxiliary_polynomial_witt_vector_filtration_2, constraint_polynomial_system_witt_vector_filtration_2, index_injection_right_right_right_left, constant_one_embedding, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncated_witt_vector_sum_formula (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (squared_base_times_linear_param N q t + 1) (mapped_matrix_construction p N q d t σ B M i g a j) =
      WittVector.truncate (squared_base_times_linear_param N q t + 1) (∑ k,
          WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
              squared_base_times_linear_param N q t + 1) (inverse_matrix_witt_map p N q d σ B i g j k) *
        (teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (index_type_injections.u g k, i) ^ linear_in_derived_param N q t *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
              index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (witt_vector_power_inverse p N q t M) * WittVector.map
                                    (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
                                        squared_base_times_linear_param N q t + 1) (a b) * teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                                            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y' g k b, i))) := by
  simp only [mapped_matrix_construction, matrix_witt_vector_eval, witt_vector_family.map, AlgHom.toRingHom_eq_coe, map_sum_commute_witt]
  simp only [map_sum (WittVector.truncate _), map_mul (WittVector.truncate _), truncate_map_evaluate,
      matrix_entry_definition,
    map_mul (WittVector.map _)]

private theorem truncated_witt_vector_second_formula (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (squared_base_times_linear_param N q t + 1) (evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) =
      WittVector.truncate (squared_base_times_linear_param N q t + 1) (∑ k,
          WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
              squared_base_times_linear_param N q t + 1) (inverse_matrix_witt_map p N q d σ B i g j k) * WittVector.map
                  (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
                      squared_base_times_linear_param N q t + 1) (witt_vector_power_inverse p N q t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
            squared_base_times_linear_param N q t + 1) (a b) * ((M : WittVector p
                (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) ^ linear_in_derived_param N q t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
              index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (σ i (B g k l)) * teichm_ller_lift p
                                    (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y b l, i) -
            teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                             (index_type_injections.u g k, i) ^ linear_in_derived_param N q t * teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                                 (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y' g k b, i))) := by
  have eigenvalue_ratio : WittVector.truncate (squared_base_times_linear_param N q t + 1) (evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) =
      WittVector.truncate (squared_base_times_linear_param N q t + 1)
        (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
            squared_base_times_linear_param N q t + 1) (inverse_matrix_witt_map p N q d σ B i g j k * witt_vector_power_inverse p N q t M) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
              index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (a b) * eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂
                                    (squared_base_times_linear_param N q t + 1) (index_injection_right_right_right_left N q d g k b, i)) := by
    simp only [evaluation_mapped_construction, alternative_matrix_entry, witt_vector_family.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, map_ev_commutes,
      MvPolynomial.algebraMap_eq, truncate_map_evaluate]
  have eval_rename_sum_inr_eq_aeval_map : (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
      index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (inverse_matrix_witt_map p N q d σ B i g j k * witt_vector_power_inverse p N q t M) *
      ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
          squared_base_times_linear_param N q t + 1) (a b) * eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)
              (index_injection_right_right_right_left N q d g k b, i)) = ∑ k,
                  WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                      index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                                            (inverse_matrix_witt_map p N q d σ B i g j k) * WittVector.map
                                            (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
                                                squared_base_times_linear_param N q t + 1) (witt_vector_power_inverse p N q t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
            squared_base_times_linear_param N q t + 1) (a b) * ((M : WittVector p
                (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) ^ linear_in_derived_param N q t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
              index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (σ i (B g k l)) * teichm_ller_lift p
                                    (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y b l, i) -
            teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                             (index_type_injections.u g k, i) ^ linear_in_derived_param N q t * teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                                 (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y' g k b, i)) := by
    simp only [map_mul, witt_vector_entry_expansion_witt_vector_filtration_2]
  rw [eigenvalue_ratio, eval_rename_sum_inr_eq_aeval_map]

theorem truncated_witt_vector_additivity (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (squared_base_times_linear_param N q t + 1) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a j) =
      WittVector.truncate (squared_base_times_linear_param N q t + 1)
        ((mapped_matrix_construction p N q d t σ B M i g a + evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) j) := by
  have omega1_relation : (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 = (M : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p M).1 h0)
  have hm : WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
      squared_base_times_linear_param N q t + 1) (witt_vector_power_inverse p N q t M) * (M : WittVector p
          (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) ^ linear_in_derived_param N q t = 1 := by
    have h1 : witt_vector_power_inverse p N q t M * (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ linear_in_derived_param N q t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ omega1_relation).pow _)
    have h2 := congrArg (WittVector.map (p := p)
        (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h_conjugation_transfer : ∀ l, ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
      index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (inverse_matrix_witt_map p N q d σ B i g j k) * WittVector.map
                            (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                                (σ i (B g k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : inverse_matrix_witt_map p N q d σ B i g * (B g).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (mapped_matrix_det_is_unit p N q d σ B det_bound_divisibility i g)
    have h := congrArg (fun A => WittVector.map
        (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
            (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a j =
      (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
          squared_base_times_linear_param N q t + 1) (inverse_matrix_witt_map p N q d σ B i g j k) *
        (teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (index_type_injections.u g k, i) ^ linear_in_derived_param N q t *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
              index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (witt_vector_power_inverse p N q t M) * WittVector.map
                                    (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
                                        squared_base_times_linear_param N q t + 1) (a b) * teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                                            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y' g k b, i))) +
                                                (∑ k, WittVector.map
                                                    (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                                                        index_type_injections N q d × Fin d =>
                                                                              squared_base_times_linear_param N q t + 1)
                                                                                  (inverse_matrix_witt_map p N q d σ B i g j k) * WittVector.map
                                                                                  (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                                                                                      index_type_injections N q d × Fin d =>
                                                                                                            squared_base_times_linear_param N q t + 1) (witt_vector_power_inverse p N q t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
            squared_base_times_linear_param N q t + 1) (a b) * ((M : WittVector p
                (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) ^ linear_in_derived_param N q t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
              index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (σ i (B g k l)) * teichm_ller_lift p
                                    (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y b l, i) -
            teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                             (index_type_injections.u g k, i) ^ linear_in_derived_param N q t * teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                                 (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y' g k b, i))) := by
    simp only [witt_vector_linear_combination_witt_vector_filtration_2]
    exact matrix_inverse_sum_decomposition_witt_vector_filtration_2 (fun k => WittVector.map
        (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
            (inverse_matrix_witt_map p N q d σ B i g j k)) (fun k l =>
                WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
                    index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (σ i (B g k l)))
      (WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
          squared_base_times_linear_param N q t + 1) (witt_vector_power_inverse p N q t M)) ((M :
              WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) ^ linear_in_derived_param N q
                  t) (fun k => teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                      (index_type_injections.u g k, i) ^ linear_in_derived_param N q t)
      (fun b => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
          index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (a b))
                                (fun b l => teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                                    (index_type_injections.y b l, i)) (fun k b =>
                                        teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                                                         (index_type_injections.y' g k b, i)) j hm h_conjugation_transfer
  rw [key, Pi.add_apply, map_add, map_add, truncated_witt_vector_sum_formula, truncated_witt_vector_second_formula]

private theorem witt_vector_divisibility_property (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1)
      Finset.univ) ((linear_in_derived_param N q t + 1 : ℕ) : ℤ) (squared_base_times_linear_param N q t)
      (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1) (index_injection_right_right_right_left N q d g k b, i)) := by
  rw [witt_vector_entry_expansion_witt_vector_filtration_2, sub_eq_add_neg]
  have hM' : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (squared_base_times_linear_param N q t + 1) Finset.univ) 0 (squared_base_times_linear_param N q t)
      (M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)) M]
    exact teichmuller_map_preserves_filtration_single _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _
  have h1 := (hM'.pow (linear_in_derived_param N q t)).mul (ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c)
    (fun l => σ i (B g k l)) _ fun l => ghost_component_generator_in_filtration_one (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t) (index_type_injections.y b l, i))
  have h2 := ((ghost_component_generator_in_filtration_one (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t)
      (index_type_injections.u g k, i)).pow (linear_in_derived_param N q t)).mul
    (ghost_component_generator_in_filtration_one (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t)
        (index_type_injections.y' g k b, i))
  refine (h1.mono witt_filtration_valuation_bound.elementary_sym_monotone ?_).add (h2.mono witt_filtration_valuation_bound.elementary_sym_monotone ?_).tag_negate
  · push_cast
    omega
  · push_cast
    omega

theorem coeff_l_bound_second_expression (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ}
    (hl : l < squared_base_times_linear_param N q t + 1) :
    (evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((linear_in_derived_param N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (squared_base_times_linear_param N q t + 1))) := by
  have hz : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (squared_base_times_linear_param N q t + 1) Finset.univ) ((linear_in_derived_param N q t + 1 : ℕ) : ℤ) (squared_base_times_linear_param N q t)
      (evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) := by
    simp only [evaluation_mapped_construction, alternative_matrix_entry, witt_vector_family.map, AlgHom.toRingHom_eq_coe, map_sum_commute_witt]
    exact ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_closed_under_sum_map _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b =>
        ideal_preserved_under_map _ _ _ (witt_vector_divisibility_property p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g k b)
  have h := coeff_bound_from_filtration hz hl
  push_cast at h
  exact h
end Points

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
