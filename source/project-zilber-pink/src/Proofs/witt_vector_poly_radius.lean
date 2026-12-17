import Proofs.witt_vector_decomposition

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (lagrange_basis_polynomial_height_bound_framework_4)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (graded_subgroup_construction witt_vector_coefficient_valuation_bounds weighted_homogeneous_ideal_bound restricted_evaluation_sum twisted_gl_map)

namespace poly_radius_norm_bounds

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def coeff_in_hull_condition (ω : move_type r → ℝ) (lam : ℝ) (x : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω (lam * p ^ j / p ^ m)

theorem valuation_set_monotone_valuation_set_filtration_properties {ω : move_type r → ℝ} {γ γ' : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hγ

theorem coeff_in_hull_condition.mono {ω : move_type r → ℝ} {lam h_poly_witness : ℝ} {x : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))}
    (h : coeff_in_hull_condition p K r m ω lam x) (hle : lam ≤ h_poly_witness) : coeff_in_hull_condition p K r m ω h_poly_witness x := fun j hj =>
  valuation_set_monotone_valuation_set_filtration_properties (h j hj) (by gcongr)

variable {ω : move_type r → ℝ}

theorem coeff_in_hull_condition.mul (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))}
    (is_homogeneous_2 : 0 ≤ lam) (h_mu_bound_2 : 0 ≤ mu) (hx : coeff_in_hull_condition p K r m ω lam x) (hy : coeff_in_hull_condition p K r m ω mu y) :
    coeff_in_hull_condition p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (ring_dim r m) m ω hω).1 x y lam mu is_homogeneous_2 h_mu_bound_2 hx hy j hj).1

theorem coeff_in_hull_condition.add (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))}
    (is_homogeneous_2 : 0 ≤ lam) (h_mu_bound_2 : 0 ≤ mu) (hx : coeff_in_hull_condition p K r m ω lam x) (hy : coeff_in_hull_condition p K r m ω mu y) :
    coeff_in_hull_condition p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (ring_dim r m) m ω hω).1 x y lam mu is_homogeneous_2 h_mu_bound_2 hx hy j hj).2.1

theorem coeff_in_hull_condition.sub_2 (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))}
    (is_homogeneous_2 : 0 ≤ lam) (h_mu_bound_2 : 0 ≤ mu) (hx : coeff_in_hull_condition p K r m ω lam x) (hy : coeff_in_hull_condition p K r m ω mu y) :
    coeff_in_hull_condition p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (ring_dim r m) m ω hω).1 x y lam mu is_homogeneous_2 h_mu_bound_2 hx hy j hj).2.2

theorem coeff_in_hull_condition.const (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    coeff_in_hull_condition p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (ring_dim r m) m ω hω).2.2.1 c j

theorem coeff_in_hull_condition.teichm_ller_lift (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) (l : move_type r) :
    coeff_in_hull_condition p K r m ω (ω l) (teichm_ller_lift p (ring_dim r m) K l) :=
  (hW p K (ring_dim r m) m ω hω).2.2.2 l rfl

theorem coeff_in_hull_condition.teichmuller_valuation (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam) {c : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)}
    (hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω (lam / p ^ m)) : coeff_in_hull_condition p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (ring_dim r m) m ω hω).2.1 c lam is_homogeneous_2 hc

omit [Fact p.Prime] in
theorem coeff_in_hull_condition.poly_radius_coeff_zero {lam : ℝ} {x : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} (h : coeff_in_hull_condition p K r m ω lam x) :
    x.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem coeff_in_hull_condition.pow (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam)
    {x : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} (hx : coeff_in_hull_condition p K r m ω lam x) (n : ℕ) :
    coeff_in_hull_condition p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := coeff_in_hull_condition.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) is_homogeneous_2 hx

theorem coeff_in_hull_condition.height_prod_le (hW : witt_vector_coefficient_valuation_bounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (is_homogeneous_2 : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (hf : ∀ i ∈ s, coeff_in_hull_condition p K r m ω lam (f i)) :
    coeff_in_hull_condition p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := coeff_in_hull_condition.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω is_homogeneous_2 (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
abbrev excluded_valuation_at_beta : tree_node_tree_pullback_submodule (ring_dim r m) := ⟨(move_type.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def witt_subring_no_beta : Subring (WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) :=
  (WittVector.map (supported K {v : tree_node_tree_pullback_submodule (ring_dim r m) | v ≠ excluded_valuation_at_beta r m}).val.toRingHom).range

theorem mem_witt_subring_iff {x : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} :
    x ∈ witt_subring_no_beta p K r m ↔ ∀ j, x.coeff j ∈ supported K {v : tree_node_tree_pullback_submodule (ring_dim r m) | v ≠ excluded_valuation_at_beta r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem coeff_vars_avoid_excluded {x : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} (hx : x ∈ witt_subring_no_beta p K r m) (j : ℕ) :
    excluded_valuation_at_beta r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (mem_witt_subring_iff.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem const_mem_witt_subring (c : WittVector p K) : WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) c ∈ witt_subring_no_beta p K r m :=
  mem_witt_subring_iff.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem teichmuller_mem_witt_subring {l : move_type r} (hl : l ≠ move_type.beta) : teichm_ller_lift p (ring_dim r m) K l ∈ witt_subring_no_beta p K r m :=
  mem_witt_subring_iff.2 fun j => by
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (congrArg (fun v : tree_node_tree_pullback_submodule (ring_dim r m) => v.1.1) he)
    · exact zero_mem _

theorem teichmuller_of_supported_in_radius {c : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)}
    (hc : c ∈ supported K {v : tree_node_tree_pullback_submodule (ring_dim r m) | v ≠ excluded_valuation_at_beta r m}) :
    WittVector.teichmuller p c ∈ witt_subring_no_beta p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem hyperfilter_limit_nonempty [CharP K p] (hInv : graded_subgroup_construction) (y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) :
    ∃ w : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : move_type r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → coeff_in_hull_condition p K r m ω lam y →
        coeff_in_hull_condition p K r m ω (m * lam) w) ∧
      (y ∈ witt_subring_no_beta p K r m → w ∈ witt_subring_no_beta p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (ring_dim r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1) (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam is_homogeneous_2 hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam is_homogeneous_2 hω hy j hj
  · intro hy
    refine mem_witt_subring_iff.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v boolean_component_weight => ?_
      rintro rfl
      exact h3 (excluded_valuation_at_beta r m) (fun i _ => coeff_vars_avoid_excluded hy i) j hj boolean_component_weight
    · exact zero_mem _

theorem witt_vector_polynomial_factorization {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 -
        WittVector.map C (θ u) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) := by
  simp [eval2_witt_map_weighted_homogeneous_ideal_bound, base_pair, eval₂_prod]

theorem coefficient_zero_of {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    evaluate_polynomials p K r m (polynomial_from_product p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        teichm_ller_lift p (ring_dim r m) K move_type.beta ^ r * teichm_ller_lift p (ring_dim r m) K move_type.index_type_constructor := by
  rw [witt_vector_polynomial_factorization]
  simp [evaluate_polynomials, polynomial_from_product, constraint_system_algebraic_number_theory_minkowski, eval₂_prod]

theorem aeval_coeff_zero_power_p [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    conjugate_tau p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3]
                  (lagrange_basis_polynomial_height_bound_framework_4 (twisted_gl_map p K m g₀) (fun w => twisted_gl_map p K m (θ w)) v)) =
      (interpolation_product p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, interpolation_product, map_mul, map_prod]
  simp [lagrange_basis_polynomial_height_bound_framework_4, twisted_gl_map, iterateFrobenius_def, conjugate_tau, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : move_type r → ℝ}

theorem nonneg_poly_radius_norm_bounds_3 (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ height_bound_max_expression q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem tau_one_leq : τ move_type.index_zero_index_type_constructors_3 ≤ height_bound_max_expression q r τ := le_max_left _ _

theorem tau_two_leq : τ move_type.index_one_index_type_constructors_3 ≤ height_bound_max_expression q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem beta_bound (hq : 1 ≤ q) :
    r * τ move_type.beta + τ move_type.index_type_constructor ≤ q * height_bound_max_expression q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ move_type.beta + τ move_type.index_type_constructor) / q ≤ height_bound_max_expression q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem norm_bound_linear_factor (hW : witt_vector_coefficient_valuation_bounds) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    coeff_in_hull_condition p K r m τ (height_bound_max_expression q r τ) (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 -
      WittVector.map C θ * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) := by
  have h := (coeff_in_hull_condition.teichm_ller_lift (p := p) (K := K) (m := m) hW hτ move_type.index_one_index_type_constructors_3).sub_2 hW hτ (hτ _)
    (by simpa using hτ move_type.index_zero_index_type_constructors_3) ((coeff_in_hull_condition.const hW hτ θ).mul hW hτ le_rfl (hτ _) (coeff_in_hull_condition.teichm_ller_lift hW hτ move_type.index_zero_index_type_constructors_3))
  refine h.mono (max_le tau_two_leq ?_)
  simpa using tau_one_leq

theorem norm_bound_poly_radius_norm_bounds_3_2 (hW : witt_vector_coefficient_valuation_bounds) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    coeff_in_hull_condition p K r m τ (((q : ℝ) - 1) * height_bound_max_expression q r τ) (interpolation_product p K r m g₀ θ v) := by
  have hχ := nonneg_poly_radius_norm_bounds_3 (q := q) hτ
  have h := (coeff_in_hull_condition.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (coeff_in_hull_condition.height_prod_le hW hτ hχ (Finset.univ.erase v) _ fun u _ => norm_bound_linear_factor hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem norm_bound_polynomial_product (hW : witt_vector_coefficient_valuation_bounds) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    coeff_in_hull_condition p K r m τ (q * height_bound_max_expression q r τ) (eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := nonneg_poly_radius_norm_bounds_3 (q := q) hτ
  have h := (coeff_in_hull_condition.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (coeff_in_hull_condition.height_prod_le hW hτ hχ Finset.univ _ fun u _ => norm_bound_linear_factor hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [witt_vector_polynomial_factorization]
  exact h

theorem norm_bound_beta_power_times (hW : witt_vector_coefficient_valuation_bounds) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    coeff_in_hull_condition p K r m τ (q * height_bound_max_expression q r τ)
      (WittVector.map C c * teichm_ller_lift p (ring_dim r m) K move_type.beta ^ r * teichm_ller_lift p (ring_dim r m) K move_type.index_type_constructor) := by
  have hb : 0 ≤ (r : ℝ) * τ move_type.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((coeff_in_hull_condition.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((coeff_in_hull_condition.teichm_ller_lift hW hτ move_type.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (coeff_in_hull_condition.teichm_ller_lift hW hτ move_type.index_type_constructor)
  exact h.mono (by linarith [beta_bound (τ := τ) hq])

theorem norm_bound_construction (hW : witt_vector_coefficient_valuation_bounds) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ) (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    coeff_in_hull_condition p K r m τ (q * height_bound_max_expression q r τ)
      (WittVector.map C c * evaluate_polynomials p K r m (polynomial_from_product p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * height_bound_max_expression q r τ := mul_nonneg (Nat.cast_nonneg _) (nonneg_poly_radius_norm_bounds_3 hτ)
  have hb : 0 ≤ (r : ℝ) * τ move_type.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [coefficient_zero_of, ← map_pow]
  have h1 := (coeff_in_hull_condition.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (norm_bound_polynomial_product hW hτ g₀ θ)
  have h2 := ((coeff_in_hull_condition.teichm_ller_lift (p := p) (K := K) (m := m) hW hτ move_type.beta).pow hW hτ (hτ _) r).mul hW hτ
    hb (hτ _) (coeff_in_hull_condition.teichm_ller_lift hW hτ move_type.index_type_constructor)
  have h3 := h1.sub_2 hW hτ (by linarith) (by linarith [hτ move_type.index_type_constructor]) h2
  have h4 := (coeff_in_hull_condition.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (beta_bound hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : move_type r → ℝ}

theorem combined_norm_bounds_teichmuller (hW : witt_vector_coefficient_valuation_bounds) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} (θ : WittVector p K)
    (hy : coeff_in_hull_condition p K r m τ (((q : ℝ) - 1) * height_bound_max_expression q r τ) y)
    (hw : coeff_in_hull_condition p K r m τ (m * (((q : ℝ) - 1) * height_bound_max_expression q r τ)) w)
    (hY : coeff_in_hull_condition p K r m τ (q * height_bound_max_expression q r τ) Y) (one_point_weighted_sum_probabilistic_independence_bounds : coeff_in_hull_condition p K r m τ (q * height_bound_max_expression q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ ((m + 1) * (((q : ℝ) - 1) * height_bound_max_expression q r τ) / p ^ m) ∧
    coeff_in_hull_condition p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) ∧
    coeff_in_hull_condition p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) +
        Y * w) ∧
    coeff_in_hull_condition p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r τ) (Z * w) := by
  have hχ : 0 ≤ height_bound_max_expression q r τ := nonneg_poly_radius_norm_bounds_3 hτ
  have integral_valued_implies_bounded_denominator : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * height_bound_max_expression q r τ := mul_nonneg integral_valued_implies_bounded_denominator hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * height_bound_max_expression q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * height_bound_max_expression q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * height_bound_max_expression q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ ((m + 1) * (((q : ℝ) - 1) * height_bound_max_expression q r τ) / p ^ m) := by
    have := mem_set_mul_pow_grade hy.poly_radius_coeff_zero (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (coeff_in_hull_condition.teichmuller_valuation hW hτ h1 hc).mul hW hτ h1 (hτ _) (coeff_in_hull_condition.teichm_ller_lift hW hτ move_type.index_zero_index_type_constructors_3)
  have hL' : coeff_in_hull_condition p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) :=
    hL.mono (by nlinarith [tau_one_leq (q := q) (τ := τ)])
  have h_chain_a_bound := hY.mul hW hτ h3 h2 hw
  have h_morphism_eval_2 := one_point_weighted_sum_probabilistic_independence_bounds.mul hW hτ h3 h2 hw
  have coeff_mul_hull := (coeff_in_hull_condition.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, h_morphism_eval_2.mono (le_of_eq (by ring))⟩
  refine (coeff_mul_hull.add hW hτ (by linarith) (by linarith) h_chain_a_bound).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

theorem polynomial_combination_norm_bound (hW : witt_vector_coefficient_valuation_bounds) (h_eval_bound_2 : weighted_homogeneous_ideal_bound) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} (θ : WittVector p K)
    (hy : coeff_in_hull_condition p K r m τ (((q : ℝ) - 1) * height_bound_max_expression q r τ) y)
    (hw : coeff_in_hull_condition p K r m τ (m * (((q : ℝ) - 1) * height_bound_max_expression q r τ)) w)
    (hY : coeff_in_hull_condition p K r m τ (q * height_bound_max_expression q r τ) Y) (one_point_weighted_sum_probabilistic_independence_bounds : coeff_in_hull_condition p K r m τ (q * height_bound_max_expression q r τ) Z)
    (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((N₀ : ℝ) / p ^ m)) (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        restricted_evaluation_sum p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) +
              Y * w]
          ![0, Z * w] ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * height_bound_max_expression q r τ) := by
  obtain ⟨hc, hL, hx1, h_morphism_eval_2⟩ := combined_norm_bounds_teichmuller hW hτ hq θ hy hw hY one_point_weighted_sum_probabilistic_independence_bounds
  have hχ : 0 ≤ height_bound_max_expression q r τ := nonneg_poly_radius_norm_bounds_3 hτ
  have integral_valued_implies_bounded_denominator : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r τ := mul_nonneg (by nlinarith) hχ
  have diag_conjugator_low_eigenvalue := h_eval_bound_2 p K (ring_dim r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine valuation_set_monotone_valuation_set_filtration_properties (mem_set_mul_add_grade (mem_set_mul_pow_grade hc (p ^ m * D - N₀)) diag_conjugator_low_eigenvalue) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * height_bound_max_expression q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * height_bound_max_expression q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * height_bound_max_expression q r τ * (N₀ / p ^ m)) =
        height_bound_max_expression q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, h_morphism_eval_2 j hj⟩

end Root

end poly_radius_norm_bounds
end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
