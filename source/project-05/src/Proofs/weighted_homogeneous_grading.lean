module
public import Proofs.matrix_witt_evaluation_bound
public import Proofs.witt_vector_matrix_action
public import Auxiliary.finsupp_poly_embedding
public import Auxiliary.adjusted_weight_filtration
public import Auxiliary.witt_teichmuller_twist
public import Proofs.diophantine_approx_condition
public import Proofs.witt_vector_variables

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open MvPolynomial valuation_weight_filtration valuation_weight_filtration.finsupp_weight_embedding in
private theorem existence_of_special_polynomial_height_and_lattice_definitions {n q c m l : ℕ} (h : bounded_height_framework.diophantine_approximation_bounds_2.diophantine_approximation_condition_diophantine_approximation_bounds_3 n (q + 1) c m l) (p : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, bounded_pole_structure B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, mv_polynomial_weight_lower_bound (weight_value_at p i) (l * T) (valuation_weight_filtration.ev k (base_tag_true (B' b) (valuation_weight_filtration.teichm_ller_lift p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_finitely_supported_orthogonal (A := valuation_weight_filtration.grid_index_type n m) (C := Option (Fin q) × weight_partition p n m l c T)
    (k := k) (fun a => a.wt (weight_times_exponent p)) (fun cc => tag_of p n m l c T cc.2) hx0 hx1
    (by rw [tsum_weight_partition_identity]; simpa [top_val] using hx)
    (fun cc a' => evaluation_coefficient p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => case_weight_le_element_weight _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * evaluation_coefficient p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * evaluation_coefficient p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨lift_finsupp_to_mvpolynomial u, ⟨to_add_monoid_algebra_ne_zero hu0, to_add_monoid_algebra_support_bound u, ?_, fun b i => high_weight_vanishing (hsome b) i,
    fun b e i0 i => degree_transfer_between_generators (B' b) e i0 i (low_weight_vanishing (hsome b) i),
    fun b e i0 => mixed_weight_vanishing (hsome b) e i0⟩, fun b i => low_weight_vanishing (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := poly_support_bounded_surjective (to_add_monoid_algebra_support_bound u) hd
  have bound_monotone_exponent : ∀ i, a.wt (weight_value_at p i) ≤ (l + c) * T := fun i => by
    have := high_weight_vanishing hnone i (pair_shift a) (by rwa [mulVec_one_x, ev_teichmuller_id])
    rwa [finsupp_weight_eq_poly_weight] at this
  rw [finsupp_weight_eq_poly_weight, wt_decomposition_finsupp_weight_embedding]
  calc ∑ i, a.wt (weight_value_at p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => bound_monotone_exponent i
    _ = n * ((l + c) * T) := by simp

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem aeval_preserves_weighted_homogeneity_height_and_lattice_definitions {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem aeval_commutes_with_weighted_homogeneous_component {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := aeval_preserves_weighted_homogeneity_height_and_lattice_definitions hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem weighted_homogeneous_component_support_subset_height_and_lattice_definitions (w : σ → M) (n : M) (R : MvPolynomial σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def weighted_homogeneous_grading (w : σ → ℤ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_weighted_homogeneous_grading_iff {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (weighted_homogeneous_grading K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def p_power_weight_height_and_lattice_definitions (p : ℕ) {ι : Type} {dep : ι → ℕ} : tree_node_tree_pullback_submodule dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def p_power_weight_zero_excluded (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : tree_node_tree_pullback_submodule dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem witt_vector_polynomial_coefficient_identity (m N : ℕ) (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2 = valuation_weight_filtration.base_tag_true galois_orbit_finiteness_2 (teichm_ller_lift p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [matrix_witt_vector_evaluation, valuation_weight_filtration.base_tag_true, Matrix.mulVec, dotProduct, Matrix.map_apply, valuation_weight_filtration.card_le_pow_self, algebraMap_eq]

private theorem witt_vector_generator_weighted_homogeneous (m N : ℕ) (l : Fin N) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_grading K (p_power_weight_height_and_lattice_definitions p (dep := fun _ : Fin N => m + 1))) 1 m (teichm_ller_lift p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_weighted_homogeneous_grading_iff, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem witt_coeff_is_weighted_homogeneous (m N : ℕ) (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) :
    ((matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2 v.1.1).coeff v.1.2).IsWeightedHomogeneous (p_power_weight_height_and_lattice_definitions p) (p_power_weight_height_and_lattice_definitions p v) := by
  have h := valuation_weight_filtration.coeff_in_filter_scaled.base_tag_true (Φ := weighted_homogeneous_grading K (p_power_weight_height_and_lattice_definitions p)) (k := K) (fun c => isWeightedHomogeneous_C _ c) galois_orbit_finiteness_2
    (fun l => witt_vector_generator_weighted_homogeneous m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_weighted_homogeneous_grading_iff, one_mul] at h
  rw [witt_vector_polynomial_coefficient_identity]
  exact h

private theorem zero_index_generator_weighted_homogeneous (m N : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_grading K (p_power_weight_zero_excluded p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_weighted_homogeneous_grading_iff, zero_mul]
  have h := isWeightedHomogeneous_X K (p_power_weight_zero_excluded p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [p_power_weight_zero_excluded] using h

private theorem succ_index_generator_weighted_homogeneous (m N : ℕ) (i : Fin N) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_grading K (p_power_weight_zero_excluded p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_weighted_homogeneous_grading_iff, one_mul]
  have h := isWeightedHomogeneous_X K (p_power_weight_zero_excluded p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [p_power_weight_zero_excluded, Fin.succ_ne_zero] using h

private theorem general_coeff_is_weighted_homogeneous (m N : ℕ) (e : Fin N → ℕ) (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) :
    ((monomial_witt_polynomial p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (p_power_weight_zero_excluded p) (p_power_weight_height_and_lattice_definitions p v) := by
  have h := ((zero_index_generator_weighted_homogeneous (K := K) (p := p) m N).pow (e v.1.1)).mul (succ_index_generator_weighted_homogeneous m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_weighted_homogeneous_grading_iff, mul_zero, zero_add, one_mul] at h
  exact h

private theorem ev_commutes_with_weighted_component_witt (m N : ℕ) (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (n : ℤ)
    (R : computable_with_exp_bound K fun _ : Fin N => m + 1) :
    ev K _ (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) (weightedHomogeneousComponent (p_power_weight_height_and_lattice_definitions p) n R) =
      weightedHomogeneousComponent (p_power_weight_height_and_lattice_definitions p) n (ev K _ (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) R) :=
  aeval_commutes_with_weighted_homogeneous_component (witt_coeff_is_weighted_homogeneous m N galois_orbit_finiteness_2) n R

private theorem ev_commutes_with_weighted_component_general (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : computable_with_exp_bound K fun _ : Fin N => m + 1) :
    ev K _ (monomial_witt_polynomial p K m N e) (weightedHomogeneousComponent (p_power_weight_height_and_lattice_definitions p) n R) =
      weightedHomogeneousComponent (p_power_weight_zero_excluded p) n (ev K _ (monomial_witt_polynomial p K m N e) R) :=
  aeval_commutes_with_weighted_homogeneous_component (general_coeff_is_weighted_homogeneous m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem eval_witt_matrix_commutes_with_alg_hom {S : Type} [CommRing S] [Algebra K S] (φ : (computable_with_exp_bound K fun _ : Fin N => m + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (galois_orbit_finiteness_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : computable_with_exp_bound K fun _ : Fin N => m + 1) :
    φ (ev K _ (matrix_witt_vector_evaluation p K m N galois_orbit_finiteness_2) Q) =
      valuation_weight_filtration.ev K (valuation_weight_filtration.base_tag_true galois_orbit_finiteness_2 z) (rename (fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [ev_map_commute, matrix_witt_frobenius_action.ev_rename_eq]
  refine DFunLike.congr_fun (ev_congruent_mod_eq fun l => ?_) Q
  rw [witt_vector_polynomial_coefficient_identity]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (computable_with_exp_bound K fun _ : Fin N => m + 1) →+* S)
    (valuation_weight_filtration.base_tag_true galois_orbit_finiteness_2 (teichm_ller_lift p (fun _ : Fin N => m + 1) K) l)) = _
  rw [valuation_weight_filtration.matrix_apply_map_commute φ galois_orbit_finiteness_2 (teichm_ller_lift p (fun _ : Fin N => m + 1) K) l]
  refine valuation_weight_filtration.matrix_apply_truncate_congruence galois_orbit_finiteness_2 (fun i => variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem divisibility_bound_for_witt_polynomial_eval [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (valuation_weight_filtration.V N) K}
    (hP : valuation_weight_filtration.bounded_pole_structure B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      valuation_weight_filtration.ev K (valuation_weight_filtration.base_tag_true (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, coefficients_realizable_as_mvpolynomials, hunit, hdvd⟩ := valuation_weight_filtration.exists_loc_at_point (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact coefficients_realizable_as_mvpolynomials _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have w_continuous_on : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h_weight_bounded_2 : ∀ a, valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (W a) := fun a j _ => by rw [w_continuous_on, zero_mul]; exact coefficients_realizable_as_mvpolynomials _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := valuation_weight_filtration.adjusted_weight_evaluation.def_reindex_slice (Z := W u) (S := fun i => W (y i)) (η := fun _ => 0) hΦ hk hP b he hE (h_weight_bounded_2 u)
    (by rw [w_continuous_on, hu]) (fun i => h_weight_bounded_2 _) (fun i => hunit _ (hy i)) (fun _ => valuation_weight_filtration.coeff_in_filter_scaled.zero_2) hM
  have existence_special_eigenvector : (fun i => W (valuation_weight_filtration.base_tag_true (B' b) (fun i => u ^ e i * y i) i)) =
      valuation_weight_filtration.base_tag_true (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k))) i) := by
    funext i
    rw [hW, valuation_weight_filtration.matrix_apply_map_commute]
    congr 2
    funext i
    simp
  rw [← existence_special_eigenvector, ← valuation_weight_filtration.ev_map_commute φ] at key
  exact key

variable (m N) in
private def zero_index_pair_height_and_lattice_definitions : tree_node_tree_pullback_submodule fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def distinguished_variable_alg_hom : (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = zero_index_pair_height_and_lattice_definitions m N then Polynomial.X else Polynomial.C (X v)

private theorem eval_distinguished_var_recovers_original (Q : computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) : (distinguished_variable_alg_hom K m N Q).eval (X (zero_index_pair_height_and_lattice_definitions m N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [distinguished_variable_alg_hom]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, distinguished_variable_alg_hom, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem divisibility_implies_degree_bound_at_distinguished_var {Q : computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h : Polynomial.X ^ M ∣ distinguished_variable_alg_hom K m N Q)
    {a : grid_index_type fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (zero_index_pair_height_and_lattice_definitions m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (zero_index_pair_height_and_lattice_definitions m N) ^ M * R.eval (X (zero_index_pair_height_and_lattice_definitions m N)) := by
    rw [← eval_distinguished_var_recovers_original Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (zero_index_pair_height_and_lattice_definitions m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev fraction_ring_of_mvp : Type := FractionRing (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def distinguished_var_alg_hom_to_fraction_ring : (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (fraction_ring_of_mvp K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) (fraction_ring_of_mvp K m N))).comp
    (distinguished_variable_alg_hom K m N)

private theorem distinguished_var_map_factors_through_fraction_ring (Q : computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) :
    distinguished_var_alg_hom_to_fraction_ring K m N Q = (distinguished_variable_alg_hom K m N Q).map (algebraMap _ (fraction_ring_of_mvp K m N)) := rfl

private theorem divisibility_bound_in_fraction_ring {Q : computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ distinguished_var_alg_hom_to_fraction_ring K m N Q) {a : grid_index_type fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) :
    M ≤ a (zero_index_pair_height_and_lattice_definitions m N) := by
  refine divisibility_implies_degree_bound_at_distinguished_var ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (fraction_ring_of_mvp K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem distinguished_var_maps_to_polynomial_X : distinguished_var_alg_hom_to_fraction_ring K m N (X (zero_index_pair_height_and_lattice_definitions m N)) = Polynomial.X := by
  rw [distinguished_var_map_factors_through_fraction_ring, distinguished_variable_alg_hom, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem non_distinguished_var_maps_to_nonzero_constant {v : tree_node_tree_pullback_submodule fun _ : Fin (N + 1) => m + 1} (boolean_component_weight : v ≠ zero_index_pair_height_and_lattice_definitions m N) :
    (distinguished_var_alg_hom_to_fraction_ring K m N (X v)).eval 0 ≠ 0 := by
  rw [distinguished_var_map_factors_through_fraction_ring, distinguished_variable_alg_hom, aeval_X, ite_eq_right boolean_component_weight, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem witt_vector_map_coeff_zero_of_teichmuller {S : Type} [CommRing S] (φ : (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (teichm_ller_lift p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem support_bound_for_composed_witt_evaluation [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)}
    {Q : computable_with_exp_bound K fun _ : Fin N => m + 1}
    (hP : valuation_weight_filtration.bounded_pole_structure B' m μ₁ μ₂ T (rename (fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : grid_index_type fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (monomial_witt_polynomial p K m N e) (ev K _ (matrix_witt_vector_evaluation p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (zero_index_pair_height_and_lattice_definitions m N) := by
  refine divisibility_bound_in_fraction_ring ?_ ha
  have h1 := eval_witt_matrix_commutes_with_alg_hom ((distinguished_var_alg_hom_to_fraction_ring K m N).comp (ev K _ (monomial_witt_polynomial p K m N e)))
    (fun i => WittVector.map (distinguished_var_alg_hom_to_fraction_ring K m N : (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) →+* (fraction_ring_of_mvp K m N)[X]) (monomial_witt_polynomial p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, ev_X_eq_coeff]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (distinguished_var_alg_hom_to_fraction_ring K m N : (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) →+* (fraction_ring_of_mvp K m N)[X]) (monomial_witt_polynomial p K m N e i)) =
      fun i => WittVector.map (distinguished_var_alg_hom_to_fraction_ring K m N : (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) →+* (fraction_ring_of_mvp K m N)[X]) (teichm_ller_lift p _ K 0) ^ e i *
        WittVector.map (distinguished_var_alg_hom_to_fraction_ring K m N : (computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1) →+* (fraction_ring_of_mvp K m N)[X]) (teichm_ller_lift p _ K i.succ) := by
    funext i
    simp only [monomial_witt_polynomial, map_mul, map_pow]
  rw [h1, h2]
  refine divisibility_bound_for_witt_polynomial_eval hP b he ?_ fun i => ?_
  · rw [witt_vector_map_coeff_zero_of_teichmuller]; exact distinguished_var_maps_to_polynomial_X
  · rw [witt_vector_map_coeff_zero_of_teichmuller]
    exact non_distinguished_var_maps_to_nonzero_constant fun h => Fin.succ_ne_zero i (congrArg (fun w : tree_node_tree_pullback_submodule (fun _ : Fin (N + 1) => m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

private theorem finsupp_weight_eq_padic_weight (a : grid_index_type fun _ : Fin N => m + 1) :
    Finsupp.weight (p_power_weight_height_and_lattice_definitions p) a = (matrix_witt_frobenius_action.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, p_power_weight_height_and_lattice_definitions, matrix_witt_frobenius_action.wt, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem normalized_witt_weight_as_real (a : grid_index_type fun _ : Fin N => m + 1) :
    dual_vector_sum_formula p 1 a = (Finsupp.weight (p_power_weight_height_and_lattice_definitions p) a : ℝ) / (p : ℝ) ^ m := by
  rw [matrix_witt_frobenius_action.valuation_weight_formula, finsupp_weight_eq_padic_weight, Int.cast_natCast]

private theorem finsupp_weight_map_domain_eq_height_and_lattice_definitions (a : grid_index_type fun _ : Fin N => m + 1) :
    Finsupp.weight (valuation_weight_filtration.weight_value p) (a.mapDomain fun v => v.1) = matrix_witt_frobenius_action.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [matrix_witt_frobenius_action.wt, Finsupp.weight_apply, valuation_weight_filtration.weight_value]

private theorem support_map_domain_rename {K : Type} [Field K] {R : computable_with_exp_bound K fun _ : Fin N => m + 1}
    {a : grid_index_type fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) => v.1) R).support := by
  have hinj : Function.Injective fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem main_existence_statement_proof : main_existence_statement_height_and_lattice_definitions_3 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T galois_orbit_finiteness_2 _ hr hb hc' hm hT
  have hA := bounded_height_framework.diophantine_approximation_bounds_2.diophantine_condition_from_bounds N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := existence_of_special_polynomial_height_and_lattice_definitions hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K galois_orbit_finiteness_2
  obtain ⟨Q, rfl⟩ := matrix_witt_frobenius_action.renaming_preserves hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (p_power_weight_height_and_lattice_definitions p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (p_power_weight_height_and_lattice_definitions p) n₀ Q, dual_vector_sum_formula p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (p_power_weight_height_and_lattice_definitions p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [normalized_witt_weight_as_real, normalized_witt_weight_as_real, ha.2]
  · have h := hP.deg _ (support_map_domain_rename ha₀)
    rw [finsupp_weight_map_domain_eq_height_and_lattice_definitions] at h
    rw [matrix_witt_frobenius_action.valuation_weight_formula, div_le_iff₀ hq]
    calc (matrix_witt_frobenius_action.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) : ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [ev_commutes_with_weighted_component_witt]
    refine mem_closed_superlevel_iff.2 fun a ha => ?_
    have hmem := support_map_domain_rename (weighted_homogeneous_component_support_subset_height_and_lattice_definitions _ _ _ ha)
    rw [eval_witt_matrix_commutes_with_alg_hom (rename fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) => v.1) (valuation_weight_filtration.teichm_ller_lift p K)
      (fun i j hj => by simp only [valuation_weight_filtration.teichm_ller_lift, WittVector.coeff_mk]; exact rename_X _ _) (galois_orbit_finiteness_2 f) Q] at hmem
    have h := hlo f i _ hmem
    rw [matrix_witt_frobenius_action.singleton_weight_formula_matrix_witt_frobenius_action, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he positive_definite_lattice_reduction_holds
    rw [ev_commutes_with_weighted_component_witt, ev_commutes_with_weighted_component_general, support_restriction_submodule, mem_restrictSupport_iff]
    intro a ha
    have ha' := weighted_homogeneous_component_support_subset_height_and_lattice_definitions _ _ _ ha
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero kernel_preservation_bounded_height_polynomials_and_eigenform_exi) ((positive_definite_lattice_reduction_holds i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (support_bound_for_composed_witt_evaluation hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (zero_index_pair_height_and_lattice_definitions m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
