module
public import Proofs.witt_vector_evaluation_3
public import Proofs.witt_vector_valuation_rename
public import Proofs.witt_vector_evaluation
public import Proofs.witt_vector_variables
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section valuation_linear_combination_transcendence
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_map_commutes {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [variable_filtration_witt_coefficient.witt_truncate_eq_iff] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

private theorem truncate_ev_verschieben_eq_coeff {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : tree_truncation_data p ι S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : computable_with_exp_bound K (fun _ : ι => n) →+* S)
      (teichm_ller_lift p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((teichm_ller_lift p (fun _ : ι => n) K l).coeff j) = _
  rw [show (teichm_ller_lift p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) from dif_pos hj]
  exact ev_coeff_at_X z _

private theorem map_C_via_evaluation {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : tree_truncation_data p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* S) (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem ideal_contains_C_image {ι : Type} {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem ideal_predicate_sum_mul {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (computable_with_exp_bound K dep))
    (hw : ∀ b, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (w b)) : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (∑ b, WittVector.map (C : K →+* computable_with_exp_bound K dep) (c b) * w b) :=
  valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun b _ => ((ideal_contains_C_image Φ hΦ m (c b)).mul (hw b)).approx_eq_gamma (zero_add γ)

private theorem ideal_predicate_ev_verschieben {ι ι' : Type} {h_dep : ι' → ℕ} (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K h_dep)) {γ : ℤ} {m : ℕ}
    (z : tree_truncation_data p ι (computable_with_exp_bound K h_dep)) (l : ι) (h : valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (z l)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : computable_with_exp_bound K (fun _ : ι => m + 1) →+* computable_with_exp_bound K h_dep)
      (teichm_ller_lift p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (truncate_ev_verschieben_eq_coeff (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem verschieben_satisfies_ideal (m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (teichm_ller_lift p (fun _ : ι => m + 1) K l) :=
  (graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).approx_eq_gamma (by simp)

private theorem negated_coeff_degree_bound (m : ℕ) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => -(indicator_nonneg_real p (m + 1) Finset.univ v : ℤ)) (-1) m
      (teichm_ller_lift p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) from dif_pos hj']
  have h := valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => -(indicator_nonneg_real p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(indicator_nonneg_real (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p : ℤ) ^ j := by
    simp [indicator_nonneg_real]
  rwa [hw] at h

private theorem coeff_bound_from_ideal {m : ℕ} {P : computable_with_exp_bound K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 γ := by
  have h := witt_filtration_valuation_bound.mem_weighted_set_from_filtration (p := p) (fun _ => le_rfl) hP
  simp only [witt_filtration_valuation_bound.weight_univ_eq_one] at h
  exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hx

private theorem coeff_bound_from_ideal_predicate {m : ℕ} {z : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)} {c : ℕ}
    (hz : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  coeff_bound_from_ideal (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem coeff_bound_both_predicates {m : ℕ} {z : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)}
    (hu : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => -(indicator_nonneg_real p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weight_eq_submodule p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h_coeff_eq_9 := valuation_weight_filtration.weight_filtration_nat_iff_le.1 h1
  have h2' := valuation_weight_filtration.weight_filtration_neg_iff.1 h2
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  have hw : Finsupp.weight (indicator_nonneg_real p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h_coeff_eq_9 a ha) (h2' a ha)
  have h3 := weight_finsupp_identity (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
  simp only [witt_filtration_valuation_bound.weight_univ_eq_one, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

private theorem ev_preserves_ball_membership {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : tree_truncation_data p ι (computable_with_exp_bound K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : computable_with_exp_bound K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (graded_ideal_generator p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_mvpolynomial_bound_by_coeff_sum _ witt_filtration_valuation_bound.elementary_sym_monotone (fun c' => witt_filtration_valuation_bound.constants_in_filtration_zero_witt_filtration_valuation_bound c')
      (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (c : ℤ) * (indicator_nonneg_real p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (indicator_nonneg_real p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real]
      rw [hw]
      exact h
    · have h1 := weight_finsupp_identity (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
      simp only [witt_filtration_valuation_bound.weight_univ_eq_one] at h1
      have h2 : field_extension_degree p 1 a ≤ γ := mem_closed_sublevel_iff.1 hQ a ha
      have h3 : (Finsupp.weight (indicator_nonneg_real p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (indicator_nonneg_real p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (indicator_nonneg_real p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have reduction_coordinate_height_dichotomy : Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (c : ℤ) * (indicator_nonneg_real p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (indicator_nonneg_real p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [reduction_coordinate_height_dichotomy]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine coeff_bound_from_ideal hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end valuation_linear_combination_transcendence

section section_name_14
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem truncate_ev_matrix_formula {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin N → ℕ)
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (z : tree_truncation_data p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e) :
              computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1))
            (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2 j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (galois_orbit_finiteness_2 j k) * (z 0 ^ e k * z k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e) :
            computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1))
          (teichm_ller_lift p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z k.succ) := by
    intro k
    rw [truncate_map_commutes _ (truncate_ev_verschieben_eq_coeff (m + 1) (monomial_witt_polynomial p K m N e) k)]
    simp only [monomial_witt_polynomial, map_mul, map_pow, truncate_ev_verschieben_eq_coeff]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e) :
            computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1))
          (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2 j)) =
      ∑ k, WittVector.map (algebraMap K S) (galois_orbit_finiteness_2 j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e) :
              computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1))
            (teichm_ller_lift p (fun _ : Fin N => m + 1) K k)) := by
    simp only [matrix_witt_vector_evaluation, map_sum, map_mul, map_C_via_evaluation, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem matrix_witt_ideal_predicate {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (tree_truncation_data.map (ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e) :
          computable_with_exp_bound K (fun _ : Fin N => m + 1) →+* computable_with_exp_bound K (fun _ : Fin (N + 1) => m + 1)) (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) l) := by
  show valuation_weight_filtration.coeff_in_filter_scaled _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun k _ => ?_
  rw [map_mul, map_C_via_evaluation, MvPolynomial.algebraMap_eq]
  refine (valuation_weight_filtration.coeff_in_filter_scaled.mul (ideal_contains_C_image _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) m (galois_orbit_finiteness_2 l k)) ?_).approx_eq_gamma (zero_add _)
  refine ideal_predicate_ev_verschieben _ (monomial_witt_polynomial p K m N e) k ?_
  have h := ((verschieben_satisfies_ideal (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (verschieben_satisfies_ideal (p := p) (K := K) m k.succ)
  refine (h.mono witt_filtration_valuation_bound.elementary_sym_monotone ?_)
  have := he k
  push_cast
  omega
end section_name_14

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem ev_matrix_preserves_ball {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ squared_growth_rate_bound N t)
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : computable_with_exp_bound K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e) (ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) Q) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin (N + 1) => m + 1) K 1 ((squared_growth_rate_bound N t + 1) * γ) := by
  rw [ev_map_commute (ev K (fun _ : Fin N => m + 1) (monomial_witt_polynomial p K m N e)) (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) Q]
  have h := ev_preserves_ball_membership _ (squared_growth_rate_bound N t + 1) (matrix_witt_ideal_predicate (squared_growth_rate_bound N t) e he galois_orbit_finiteness_2) hQ
  push_cast at h
  exact h

private theorem mapped_det_is_unit (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (det_bound_divisibility i f)

theorem mapped_det_coeff_zero_nonzero (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    (inverse_mapped_matrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (mapped_det_is_unit p N q d σ B det_bound_divisibility i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold inverse_mapped_matrix at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem witt_vector_integrality_height_and_lattice_definitions (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (k : Fin (N + 1)) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1)
      Finset.univ) 1 (power_of_four_bound N q t) (extended_witt_vector_construction p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [extended_witt_vector_construction, Fin.cases_zero]
    exact verschieben_satisfies_ideal _ _
  · simp only [extended_witt_vector_construction, Fin.cases_succ]
    exact ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun b => verschieben_satisfies_ideal _ _

theorem coeff_l_p_adic_bound (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < power_of_four_bound N q t + 1) :
    (extended_witt_vector_construction p N q d t M i g a k).coeff l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1)) := by
  have h := coeff_bound_from_ideal_predicate (c := 1) (witt_vector_integrality_height_and_lattice_definitions p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_l_p_adic_bound_simplified (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ}
    (hl : l < power_of_four_bound N q t + 1) :
    (witt_vector_sum_construction p N q d t (power_of_four_bound N q t + 1) i a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1)) := by
  have h := coeff_bound_from_ideal_predicate (c := 1)
    (ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b => verschieben_satisfies_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin d) _ (case_sum_type.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_l_general_p_adic_bound (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ} (hl : l < power_of_four_bound N q t + 1) :
    (alternative_witt_vector_construction p N q d t σ B M i g a j).coeff l ∈
      weight_eq_submodule p (fun _ : variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1)) :=
  coeff_bound_both_predicates
    (ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b => verschieben_satisfies_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d) _ _)
    (ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b => negated_coeff_degree_bound (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d) _ _) hl

theorem coeff_l_scaled_p_adic_bound (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ} (hl : l < power_of_four_bound N q t + 1) :
    (composed_evaluation_map p N q d t σ B M i g a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((squared_growth_rate_bound N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : tree_node_tree_pullback_submodule fun _ : Fin N => power_of_four_bound N q t + 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1)) := by
    have h := valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => power_of_four_bound N q t + 1) => (indicator_nonneg_real p (power_of_four_bound N q t + 1) Finset.univ v : ℤ)) ⟨(j, l), hl⟩
    have hw : (indicator_nonneg_real (dep := fun _ : Fin N => power_of_four_bound N q t + 1) p (power_of_four_bound N q t + 1) Finset.univ ⟨(j, l), hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [indicator_nonneg_real]
    rw [hw] at h
    exact coeff_bound_from_ideal (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := ev_matrix_preserves_ball p N t (power_of_four_bound N q t) (fun k => (g.2 k : ℕ)) (fun k => Nat.lt_succ_iff.mp (g.2 k).2)
    (inverse_mapped_matrix p N q d σ B i g.1) hX
  have h2 := ev_preserves_ball_membership _ 1 (witt_vector_integrality_height_and_lattice_definitions p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (composed_evaluation_map p N q d t σ B M i g a j).coeff l =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) (extended_witt_vector_construction p N q d t M i g a)
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
          (monomial_witt_polynomial p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N fun k => (g.2 k : ℕ))
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
            (matrix_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (inverse_mapped_matrix p N q d σ B i g.1)) (X ⟨(j, l), hl⟩))) := by
    have hx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
        (matrix_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (inverse_mapped_matrix p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (matrix_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (inverse_mapped_matrix p N q d σ B i g.1) j).coeff l := ev_coeff_at_X _ _
    rw [hx]
    simp only [composed_evaluation_map, tree_truncation_data.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem matrix_inverse_sum_decomposition_height_and_lattice_definitions {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin N → A)
    (mem_span_singleton_iff_dvd complex_matrix_analytic_diophantine_approximation u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : mem_span_singleton_iff_dvd * complex_matrix_analytic_diophantine_approximation = 1) (h_conjugation_transfer : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) +
      ∑ k, c k * mem_span_singleton_iff_dvd * ∑ b, a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) +
      c k * mem_span_singleton_iff_dvd * ∑ b, a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (mem_span_singleton_iff_dvd * a b * y' k b)) +
        c k * mem_span_singleton_iff_dvd * (a b * (complex_matrix_analytic_diophantine_approximation * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, mem_span_singleton_iff_dvd * a b * y' k b) = ∑ b, c k * (u ^ e k * (mem_span_singleton_iff_dvd * a b * y' k b)) := by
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

private theorem witt_vector_entry_expansion_height_and_lattice_definitions (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) (k : Fin N) (b : Fin (N - 1)) :
    eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1) (sum_type_injection_right_right_right_left N q d t g k b, i) =
      (M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) *
            teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i) -
        teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) *
          teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i) := by
  simp only [eval_matrix_witt_vector, parametrized_polynomial_family, define_hilbert_inequality_polynomials, sum_type_injection_right_right_right_left, matrix_row_poly, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_witt_vector_identity (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (power_of_four_bound N q t + 1) (composed_evaluation_map p N q d t σ B M i g a j) =
      WittVector.truncate (power_of_four_bound N q t + 1) (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k) *
        (teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (ring_inverse_power p N t M) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i))) := by
  have h := truncate_ev_matrix_formula p (power_of_four_bound N q t) N (fun k => (g.2 k : ℕ)) (inverse_mapped_matrix p N q d σ B i g.1)
    (extended_witt_vector_construction p N q d t M i g a) j
  have e1 : composed_evaluation_map p N q d t σ B M i g a j =
      WittVector.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) (extended_witt_vector_construction p N q d t M i g a) :
          computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
        (WittVector.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
            (monomial_witt_polynomial p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N fun k => (g.2 k : ℕ)) :
            computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1))
          (matrix_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (inverse_mapped_matrix p N q d σ B i g.1) j)) := by
    simp only [composed_evaluation_map, tree_truncation_data.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) (inverse_mapped_matrix p N q d σ B i g.1 j k) *
      (extended_witt_vector_construction p N q d t M i g a 0 ^ (g.2 k : ℕ) * extended_witt_vector_construction p N q d t M i g a k.succ) = ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k) *
        (teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (ring_inverse_power p N t M) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i)) := by
    simp only [extended_witt_vector_construction, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem truncate_witt_vector_identity_variant (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (power_of_four_bound N q t + 1) (evaluated_composed_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) =
      WittVector.truncate (power_of_four_bound N q t + 1) (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (ring_inverse_power p N t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b) * ((M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i) -
            teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i))) := by
  have eigenvalue_ratio : WittVector.truncate (power_of_four_bound N q t + 1) (evaluated_composed_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) =
      WittVector.truncate (power_of_four_bound N q t + 1)
        (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k * ring_inverse_power p N t M) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b) * eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1) (sum_type_injection_right_right_right_left N q d t g k b, i)) := by
    simp only [evaluated_composed_witt_vector, alternative_witt_vector_construction, tree_truncation_data.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, map_C_via_evaluation,
      MvPolynomial.algebraMap_eq, truncate_ev_verschieben_eq_coeff]
  have eval_rename_sum_inr_eq_aeval_map : (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k * ring_inverse_power p N t M) *
      ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b) * eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1) (sum_type_injection_right_right_right_left N q d t g k b, i)) = ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (ring_inverse_power p N t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b) * ((M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i) -
            teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i)) := by
    simp only [map_mul, witt_vector_entry_expansion_height_and_lattice_definitions]
  rw [eigenvalue_ratio, eval_rename_sum_inr_eq_aeval_map]

theorem truncate_sum_decomposition (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) :
    WittVector.truncate (power_of_four_bound N q t + 1) (witt_vector_sum_construction p N q d t (power_of_four_bound N q t + 1) i a j) =
      WittVector.truncate (power_of_four_bound N q t + 1)
        ((composed_evaluation_map p N q d t σ B M i g a + evaluated_composed_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) j) := by
  have omega1_relation : (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 = (M : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p M).1 h0)
  have hm : WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (ring_inverse_power p N t M) * (M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t = 1 := by
    have h1 : ring_inverse_power p N t M * (M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ squared_growth_rate_bound N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ omega1_relation).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h_conjugation_transfer : ∀ l, ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : inverse_mapped_matrix p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (mapped_det_is_unit p N q d σ B det_bound_divisibility i g.1)
    have h := congrArg (fun A => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : witt_vector_sum_construction p N q d t (power_of_four_bound N q t + 1) i a j = (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k) *
        (teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (ring_inverse_power p N t M) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i))) + (∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k) * WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (ring_inverse_power p N t M) *
        ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b) * ((M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t *
          ∑ l, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i) -
            teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i) ^ (g.2 k : ℕ) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i))) := by
    simp only [witt_vector_sum_construction]
    exact matrix_inverse_sum_decomposition_height_and_lattice_definitions (fun k => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (inverse_mapped_matrix p N q d σ B i g.1 j k)) (fun k l => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (ring_inverse_power p N t M)) ((M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) ^ squared_growth_rate_bound N t) (teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i)) (fun k => (g.2 k : ℕ))
      (fun b => WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (a b)) (fun b l => teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b l, i)) (fun k b => teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i)) j hm h_conjugation_transfer
  rw [key, Pi.add_apply, map_add, map_add, truncate_witt_vector_identity, truncate_witt_vector_identity_variant]

private theorem map_commutes_with_sum {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ) (h_dep : ι' → ℕ)
    (z : tree_truncation_data p ι (computable_with_exp_bound K h_dep)) (c : κ → WittVector p K) (w : κ → WittVector p (computable_with_exp_bound K dep)) :
    WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* computable_with_exp_bound K h_dep) (∑ b, WittVector.map (C : K →+* computable_with_exp_bound K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* computable_with_exp_bound K h_dep) (c b) * WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* computable_with_exp_bound K h_dep) (w b) := by
  simp only [map_sum, map_mul, map_C_via_evaluation, MvPolynomial.algebraMap_eq]

private theorem integrality_of_mapped_entry (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) (k : Fin N) (b : Fin (N - 1)) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1)
      Finset.univ) ((squared_growth_rate_bound N t + 1 : ℕ) : ℤ) (power_of_four_bound N q t)
      (eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1) (sum_type_injection_right_right_right_left N q d t g k b, i)) := by
  rw [witt_vector_entry_expansion_height_and_lattice_definitions, sub_eq_add_neg]
  have hM' : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (power_of_four_bound N q t + 1) Finset.univ) 0 (power_of_four_bound N q t)
      (M : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)) M]
    exact ideal_contains_C_image _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _
  have h1 := (hM'.pow (squared_growth_rate_bound N t)).mul (ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => verschieben_satisfies_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin d) (power_of_four_bound N q t) (case_sum_type.y b l, i))
  have h2 := ((verschieben_satisfies_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin d) (power_of_four_bound N q t) (case_sum_type.u g, i)).pow (g.2 k : ℕ)).mul
    (verschieben_satisfies_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin d) (power_of_four_bound N q t) (case_sum_type.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ squared_growth_rate_bound N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono witt_filtration_valuation_bound.elementary_sym_monotone ?_).add (h2.mono witt_filtration_valuation_bound.elementary_sym_monotone ?_).int_neg_primrec
  · push_cast
    omega
  · push_cast
    omega

theorem coeff_l_scaled_bound_variant (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (j : Fin N) {l : ℕ}
    (hl : l < power_of_four_bound N q t + 1) :
    (evaluated_composed_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j).coeff l ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((squared_growth_rate_bound N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (power_of_four_bound N q t + 1))) := by
  have hz : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (power_of_four_bound N q t + 1) Finset.univ) ((squared_growth_rate_bound N t + 1 : ℕ) : ℤ) (power_of_four_bound N q t)
      (evaluated_composed_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j) := by
    simp only [evaluated_composed_witt_vector, alternative_witt_vector_construction, tree_truncation_data.map, AlgHom.toRingHom_eq_coe, map_commutes_with_sum]
    exact ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) _ _ fun k =>
      ideal_predicate_sum_mul _ (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) a _ fun b =>
        ideal_predicate_ev_verschieben _ _ _ (integrality_of_mapped_entry p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g k b)
  have h := coeff_bound_from_ideal_predicate hz hl
  push_cast at h
  exact h
end H1

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
