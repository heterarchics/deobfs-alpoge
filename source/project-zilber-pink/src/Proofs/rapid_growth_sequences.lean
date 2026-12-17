import Proofs.matrix_congruence_bounds
import Proofs.denominator_bound_matrix
import Proofs.bordered_det_interpolation
import Proofs.symplectic_growth_bounds
import Proofs.exp_local_factorization
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.smoothness_elimination_density.T
open Matrix almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q almost_complex_lattice_automorphic.smoothness_elimination_density.K
open W (integrality_conditions_main over_morphism_component_properties theta_functoriality irreducibility_and_nonzero structure_ambient_group_axioms bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar paired_relation_structure embedding_data_automorphic_transfer_framework is_zariski_dense_subset multiplicative_submultiplicative root_system_parameters denominators_bounded_by commutant_of_lie_element transfer_structure_linear_algebra_transfer)
open matrix_determinant_diophantine_approximation (morphism_data_spectral_diophantine_framework Span admissible_automorphism)
open descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity (denominator_bound_monotone den_cocycle_identity approximation_level_monotone)
open W.algebraic_closure_elimination (algebraic_closure_main_theorem)

def neighborhood_structure (C : ℕ) (s : ℕ → ℕ) : Prop := ∀ i j, i < j → (6 * s i + 2) ^ (C + 6) ≤ s j
def rapid_growth_sequence (C Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | k + 1 => (6 * rapid_growth_sequence C Y k + 2) ^ (C + 6)
section
variable {C C' Y a c : ℕ} {s s' : ℕ → ℕ}
theorem neighborhood_structure.p (q : neighborhood_structure C s) (i j : ℕ) (ha : a ≤ 6 * s i + 2) (hc : c ≤ C + 6 := by omega) (h : i < j := by omega) : a ^ c ≤ s j :=
  ((Nat.pow_le_pow_left ha c).trans (Nat.pow_le_pow_right (by omega) hc)).trans (q i j h)
theorem neighborhood_structure.b_matrix_equality_from_gamma (q : neighborhood_structure C s) (i j : ℕ) (h : i < j := by omega) : 6 * s i + 2 ≤ s j := (pow_one _).symm.trans_le (q.p i j le_rfl)
theorem neighborhood_structure.m (q : neighborhood_structure C s) (i j : ℕ) {b : ℕ} (ha : a ≤ 6 * s i + 2) (hb : b ≤ 6 * s i + 2) (h : i < j := by omega) : a * b ≤ s j :=
  ((Nat.mul_le_mul ha hb).trans_eq (sq _).symm).trans (q.p i j le_rfl)
theorem neighborhood_structure.bounded_of_succ (q : neighborhood_structure C s) (h : C' ≤ C := by omega) : neighborhood_structure C' s := fun i j _ => q.p i j le_rfl
theorem neighborhood_structure.coprimality_of_Z_up (q : neighborhood_structure C s) (a : ℕ) : neighborhood_structure C fun k => s (a + k) := fun _ _ h => q _ _ (by omega)
theorem neighborhood_structure.convex_combination_probabilistic_independence_bounds_3 (q : neighborhood_structure C s) (q' : neighborhood_structure C s') (l : ∀ k, s k ≤ s' k) (a b : ℕ) (h : a ≤ b := by omega) :
    neighborhood_structure C fun k => if k < 6 then s (a + k) else s' (b + k) := fun i j m => by
  beta_reduce
  split_ifs
  exacts [q _ _ (by omega), (q _ _ (by omega)).trans (l _), by omega, q' _ _ (by omega)]
theorem canonical_sequence_satisfies_P : neighborhood_structure C (rapid_growth_sequence C Y) := fun _ _ h => monotone_nat_of_le_succ (f := rapid_growth_sequence C Y) (fun k =>
  le_trans (by omega) (Nat.le_self_pow (n := C + 6) (by omega) (6 * rapid_growth_sequence C Y k + 2))) (Nat.succ_le_of_lt h)
theorem neighborhood_structure.upper_tail_sup (q : neighborhood_structure C s) (h : Y ≤ s 0) : ∀ k, rapid_growth_sequence C Y k ≤ s k
  | 0 => h
  | k + 1 => q.p k (k + 1) (by have := q.upper_tail_sup h k; omega) le_rfl
theorem canonical_sequence_polynomial_bound (C a k : ℕ) : ∃ c : ℕ, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (rapid_growth_sequence C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, fun X L l => le_trans (by
      rw [rapid_growth_sequence]; push_cast; linarith [Nat.ceil_lt_add_one l]) (pow_le_pow_bound (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (nat_plus_one_le_pow_of_two_le t 7) (zero_le_one.trans u)
    rw [rapid_growth_sequence, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end

section
variable {A κ κ' type_var : Type} [Fintype κ] [Fintype κ'] [Fintype type_var] {X : Set A} {B B' : ℝ} {d d' : ℂ} {w w' v v' : ℕ}
  {a : A → κ → ℂ} {b : A → κ' → ℂ} {c : A → type_var → ℂ}
theorem house_bound_mul_house_bound_integral_matrix {f : A → ℂ} (h : structure_ambient_group_axioms X B w f b) (z : bounded_integral_element_conjecture_hypothesis_coercions B' d) : structure_ambient_group_axioms X (B + B') w (fun x => d * f x) b :=
  (algebraic_closure_main_theorem _ _ κ' _ _ B' _ 1 _ _ 0 one_pos h).2.2.2.1 d z
theorem multiply_bounds_add_parameters (h : paired_relation_structure X B d w w' a b) (z : bounded_integral_element_conjecture_hypothesis_coercions B' d') {B'' : ℝ} (l : B + B' ≤ B'') : paired_relation_structure X B'' (d' * d) w w' a b :=
  ⟨fun i => monotonicity_in_bound (house_bound_mul_house_bound_integral_matrix (h.1 i) z) l fun _ _ => mul_assoc _ _ _, fun i => monotonicity_in_bound (house_bound_mul_house_bound_integral_matrix (h.2 i) z) l fun _ _ => mul_assoc _ _ _⟩
theorem bound_monotone_in_B_transfer_approximation (h : paired_relation_structure X B d w w' a b) (l : B ≤ B') : paired_relation_structure X B' d w w' a b :=
  ⟨fun i => monotonicity_in_bound (h.1 i) l fun _ _ => rfl, fun i => monotonicity_in_bound (h.2 i) l fun _ _ => rfl⟩
theorem is_pow_two_of_pow (h : paired_relation_structure X B d w w' a b) (v0 : 0 < v) : paired_relation_structure X (v * B) (d ^ v) (w * v) (w' * v) a b :=
  ⟨fun i => monotonicity_in_bound (algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.1 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul],
    fun i => monotonicity_in_bound (algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.2 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul]⟩
theorem bound_with_complex_scalar_family (h : paired_relation_structure X B d w w' a b) {σ τ : A → ℂ} (e : ∀ x, σ x ^ w = τ x ^ w') :
    paired_relation_structure X B d w w' (fun x => σ x • a x) fun x => τ x • b x :=
  ⟨fun i => monotonicity_in_bound ((algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.1 i)).2.2.2.2 τ) le_rfl fun x _ => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm], fun i => monotonicity_in_bound
    ((algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.2 i)).2.2.2.2 σ) le_rfl fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm]⟩
theorem unit_factor_two {f : A → ℂ} (h : structure_ambient_group_axioms X B w' (fun x => d * f x ^ w) b) (h' : ∀ i, structure_ambient_group_axioms X B v' (fun x => d' * b x i ^ v) c) (z : bounded_integral_element_conjecture_hypothesis_coercions B d)
    (z' : bounded_integral_element_conjecture_hypothesis_coercions B d') (v0 : 0 < v) (v1 : 0 < v') : structure_ambient_group_axioms X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (w' * v')
      (fun x => d ^ (v + v') * d' ^ (w + w') * f x ^ (w * v)) c :=
  monotonicity_in_bound (house_bound_mul_house_bound_integral_matrix (product_of_vanishing_sequences (ρ := 1) (d := d') h (fun i => monotonicity_in_bound (h' i) le_rfl fun _ _ => by simp only [one_smul]) v0 v1)
    (W.matrix_determinant_and_nullspace.mul (W.matrix_determinant_and_nullspace.pow z v') (W.matrix_determinant_and_nullspace.pow z' w))) (le_of_eq (by push_cast; ring)) fun _ _ => by ring
theorem chain_analytic_bounds (h : paired_relation_structure X B d w w' a b) (h' : paired_relation_structure X B d' v v' b c) (z : bounded_integral_element_conjecture_hypothesis_coercions B d) (z' : bounded_integral_element_conjecture_hypothesis_coercions B d') (w_is_grade_zero : 0 < w) (w_of_EE_identity : 0 < w')
    (v0 : 0 < v) (v1 : 0 < v') :
    paired_relation_structure X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (d ^ (v + v') * d' ^ (w + w')) (w * v) (w' * v') a c :=
  ⟨fun i => unit_factor_two (h.1 i) h'.1 z z' v0 v1, fun i => mul_comm v w ▸ monotonicity_in_bound (unit_factor_two (h'.2 i) h.2 z' z w_of_EE_identity w_is_grade_zero)
    (le_of_eq (by push_cast; ring)) fun _ _ => by ring⟩
theorem bound_implies_pointwise_estimate (h : paired_relation_structure X B d w w' a b) (d0 : d ≠ 0) (w_is_grade_zero : 0 < w) (e_base_sequence : 0 ≤ B + w' * B') {x : A} (m : x ∈ X) (p : nonvanishing_up_to_scalar B' (b x)) :
    nonvanishing_up_to_scalar (B + w' * B') (a x) := by
  obtain ⟨n, s, s0, p⟩ := p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * d) w_is_grade_zero
  refine ⟨fun o => ?_, t, ne_zero_pow w_is_grade_zero.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) d0)), fun i => root_bound w_is_grade_zero e_base_sequence (by
    rw [mul_pow, e, mul_assoc]; exact le_implies_bound_relation (le_pointwise_from_family (h.1 i) m) p)⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have := (le_pointwise_from_family (h.2 i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : κ → ℂ) = 0 from rfl, norm_zero, zero_pow w_is_grade_zero.ne', mul_zero] at this
  exact mul_ne_zero d0 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
omit [Fintype κ]
theorem bounded_under_scalar_mul {z : κ → ℂ} (h : nonvanishing_up_to_scalar B (d • z)) : nonvanishing_up_to_scalar B z := let ⟨n, s, s0, p⟩ := h
  ⟨right_ne_zero_of_smul n, s * d, mul_ne_zero s0 (left_ne_zero_of_smul n), fun i => by rw [mul_assoc]; exact p i⟩
theorem bounded_under_scalar_mul_of_ne_zero {z : κ → ℂ} (h : nonvanishing_up_to_scalar B z) (d0 : d ≠ 0) : nonvanishing_up_to_scalar B (d • z) := bounded_under_scalar_mul (d := d⁻¹) (by rwa [inv_smul_smul₀ d0])
end

variable {D₀ D E : data_bundle_almost_complex_lattice_automorphic} {t : Fin 2 → sq_matrix D.n ℚ} {M M' B B' K K' N N' X X' w r : ℕ} {P P' : vec_2 D.n ℝ → Prop} {z : vec_2 D.n ℝ → Fin r → ℂ}
theorem composition_preserves_height_bound {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p : Matrix (Fin E.n) (Fin D.n) ℚ} (s : irreducibility_and_nonzero D) (a : theta_functoriality D₀ D ι N X)
    (b : theta_functoriality D E p N' X') : theta_functoriality D₀ E (p * ι) (N' * N) X' := by
  refine ⟨den_cocycle_identity b.1 a.1, ((rank_mul_le_right _ _).trans_eq a.2.1).antisymm ?_, fun x => by
    rw [Matrix.mul_assoc, a.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => matrix_product_composition_filtered_ring_approximation p ι y ▸ b.2.2.2.1 _ (a.2.2.2.1 y m), b.2.2.2.2.1, fun v _ => descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.gen b (fun ω o x =>
      (Submodule.mem_comap (f := ω.mulVecLin ∘ₗ p.mulVecLin)).1 (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.gen a (fun ω' o' x => Submodule.mem_comap.2 ?_) x)) v⟩
  · have := p.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range p.mulVecLin) = D.n from b.2.1, Module.finrank_fin_fun, add_eq_left,
      Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at this
    refine a.2.1.symm.trans_le ?_
    rw [rank, rank, mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ this _).finrank_eq.le
  · obtain ⟨ω₁, o₁, e⟩ := descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.exists_omega_conjugation s b o'
    refine Submodule.subset_span ⟨ω * ω₁, x, fun u => by rw [mul_assoc, o₁ u, ← mul_assoc, o u, mul_assoc], ?_⟩
    show ω *ᵥ p *ᵥ ω' *ᵥ ι *ᵥ x = _
    rw [mulVec_mulVec _ p, e]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
theorem det_bound_implies_height_bound {α : sq_matrix D.n ℚ} (h : D.matroid_isomorphism D α) (d : denominators_bounded_by N α) (k : |(transpose_relation D.L ℤ).det| ≤ X) : theta_functoriality D D α N X :=
  let ⟨_, p, _, e⟩ := d; ⟨d, h.1, h.2.2.1, h.2.2.2, k, (denominator_divisibility_gives h p e).2.2.2.2.2⟩
theorem bottom_product_avoidance {a b c : ℕ} {α : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ} (p : 0 < N) (p' : 0 < N')
    (h : ∀ i j, (α i j).den ∣ N) (h' : ∀ i j, (β i j).den ∣ N') (i j) : ((α * β) i j).den ∣ N * N' := (integer_matrix_iff_scalar_multiple (mul_pos p p')).2 (by
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (N : ℚ) _ _ _ ▸ mul_mem ((integer_matrix_iff_scalar_multiple p).1 (h i l)) ((integer_matrix_iff_scalar_multiple p').1 (h' l j)))
theorem isolated_zero_extension_conclusion {η : Matrix (Fin D.n) (Fin E.n) ℚ} {a : sq_matrix E.n ℚ} (h : E.matroid_isomorphism D η) (i : E.matroid_isomorphism E a) : E.matroid_isomorphism D (η * a) :=
  ⟨(rank_mul_eq_left_of_isUnit_det a η (Z.OpSubgroupStructure.det_unit_of i)).trans h.1, h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => (congrArg (· ∈ D.X) (matrix_product_composition_filtered_ring_approximation η a y)).mpr (h.2.2.2 _ (i.2.2.2 y m))⟩

def is_pull_family (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℚ) (B : ℕ) (y : vec_2 D.n ℝ) : Prop := ∃ l, morphism_data_spectral_diophantine_framework D B (t 0) l ∧ integrality_conditions_main l y = y ∧ multiplicative_submultiplicative D B y
theorem is_pull_family.mono {y} (h : is_pull_family D t B y) (l : B ≤ B') : is_pull_family D t B' y :=
  h.imp fun _ a => ⟨a.1.imp fun _ b => ⟨⟨b.1.1, b.1.2.1, denominator_bound_monotone b.1.2.2 l⟩, b.2⟩, a.2.1, approximation_level_monotone a.2.2 l⟩
theorem is_pull_family.map_submodule_by_linear {y a} (h : is_pull_family D t B y) (i : admissible_automorphism D N a) (k : |(transpose_relation D.L ℤ).det| ≤ X) (l : N * B ≤ B') (l' : B * (X * N) ^ 2 * N ≤ B') :
    is_pull_family D t B' (integrality_conditions_main a y) := by
  obtain ⟨f, ⟨α, b, e⟩, e', s⟩ := h
  have u := Z.OpSubgroupStructure.det_unit_of i.1
  exact ⟨a * f * a⁻¹, ⟨a * α, ⟨descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.unit_mul_closed i.1 b.1, (congrArg (· ∈ W.height_growth_structure D) (show over_morphism_component_properties (a * α) = over_morphism_component_properties a * over_morphism_component_properties α from
    Matrix.map_mul (f := Rat.castHom ℝ))).mpr (((matrix_determinant_diophantine_approximation.A.beta_characterization_via_ring_hom D).2.2.1 _ i.2.1).2.2 _ b.2.1), denominator_bound_monotone (den_cocycle_identity i.2.2 b.2.2) l⟩, by
      rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, e, mul_assoc]⟩, by
    rw [← matrix_product_composition_filtered_ring_approximation, nonsing_inv_mul_cancel_right _ _ u, matrix_product_composition_filtered_ring_approximation, e'],
    approximation_level_monotone (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.scaled_by_alpha_centralizer_extension_3 i.1 i.2.2 (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.inv_bound_composition i.1 k i.2.2) s) l'⟩
def spectral_gap_data (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℚ) (M B K : ℕ) (P : vec_2 D.n ℝ → Prop) : Prop :=
  ∃ k ≤ K, ∃ v, D.symplectic_change_of_basis M k v ∧ (∃ y ∈ D.X, v y ≠ 0) ∧ ∀ y, is_pull_family D t B y → v y ≠ 0 → P y
theorem spectral_gap_data.compose_bounded_search_witness (h : spectral_gap_data D t M B K P) (d : M ∣ M') (l : B' ≤ B) (l' : K ≤ K') (i : ∀ y ∈ D.X, P y → P' y) : spectral_gap_data D t M' B' K' P' :=
  let ⟨k, a, v, b⟩ := h
  ⟨k, a.trans l', v, bound_monotone_in_modulus b.1 d, b.2.1, fun y o n => i y o.choose_spec.2.2.1.1 (b.2.2 y (o.mono l) n)⟩
theorem minimal_primes_degree_bound (commutator_x : m_def_5) {f g : vec_2 D.n ℝ → ℂ} (h : D.smooth_decay_condition f) (h' : D.smooth_decay_condition g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, f y * g y = 0) :
    ∀ y ∈ D.X, f y = 0 := let ⟨_, b⟩ := (commutator_x D).1; let ⟨_, c⟩ := ex commutator_x b; let ⟨y, m, n⟩ := n
  (c.minimal_primes_degree_bound h h' e).resolve_right fun o => n (o y m)
theorem spectral_gap_data.tower_le_prod (commutator_x : m_def_5) (h : spectral_gap_data D t M B K P) (h' : spectral_gap_data D t M B K' P') : spectral_gap_data D t M B (K + K') fun y => P y ∧ P' y := by
  obtain ⟨k, l, v, f, ⟨y, m, n⟩, p⟩ := h
  obtain ⟨k', l', v', f', n', p'⟩ := h'
  refine ⟨_, add_le_add l l', _, bounded_fn_mul f f', ?_, fun y o n => ⟨p y o (left_ne_zero_of_mul n), p' y o (right_ne_zero_of_mul n)⟩⟩
  by_contra! o
  exact n (minimal_primes_degree_bound commutator_x f.1.1 f'.1.1 n' o y m)
def analytic_set_structure (D : data_bundle_almost_complex_lattice_automorphic) (M w : ℕ) {r : ℕ} (z : vec_2 D.n ℝ → Fin r → ℂ) : Prop :=
  LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.symplectic_change_of_basis M w) z
theorem analytic_set_structure.iff (h : analytic_set_structure D M w z) (f) : D.symplectic_change_of_basis M w f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y :=
  ⟨h.2.2 f, fun ⟨a, e⟩ => bounded_fn_congr (bounded_fn_sum Finset.univ fun i _ => bounded_fn_smul (a i) (h.2.1 i)) e⟩
theorem condition_monotone_in_K_transfer_approximation {S} (h : is_zariski_dense_subset D M K S) (l : K' ≤ K) : is_zariski_dense_subset D M K' S := ⟨h.1, fun k q => h.2 k (q.trans l)⟩
theorem relation_monotone_in_K_H {β lam} {H H' : ℝ} (h : transfer_structure_linear_algebra_transfer D M w z β lam K H) (l : K' ≤ K) (l' : H ≤ H') : transfer_structure_linear_algebra_transfer D M w z β lam K' H' :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ a => ⟨condition_monotone_in_K_transfer_approximation a.1 l, fun y m => (a.2 y m).imp fun _ b =>
    ⟨b.1, fun i => W.matrix_determinant_and_nullspace.mono (b.2.1 i) l', fun J => W.matrix_determinant_and_nullspace.mono (b.2.2 J) l'⟩⟩⟩
open MvPolynomial W in
theorem preservation_of_property_under_linear_combination {β cd} (c : local_chart_structure_nonvanishing_interpolation D β cd) {s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ} (h : ∀ j, D.smooth_decay_condition (s · j)) : D.smooth_decay_condition (taylor_determinant D β s) := by
  have : taylor_determinant D β s = ∑ τ : Equiv.Perm (Fin (derivation_as_end D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => prime_span_is_prime D (β a) (s · (τ i)) : Fin (derivation_as_end D + 1) → _ → ℂ) i := funext fun y => by
    rw [taylor_determinant, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (theta_submodule D).sum_mem fun τ _ => (theta_submodule D).mul_mem (intCast_mem _ _) ((theta_submodule D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.analytic_shift_preserves_analyticity (h _) _]
open MvPolynomial W in
theorem nonvanishing_implies_nonzero_eval {β cd y} (c : local_chart_structure_nonvanishing_interpolation D β cd) {s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ} (h : ∀ j, D.smooth_decay_condition (s · j)) (hy : y ∈ D.X) (h0 : taylor_determinant D β s y ≠ 0) : is_good_basis D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.minimal_primes_degree_bound (preservation_of_property_under_linear_combination c h) (mvPoly_eval_analytic (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.directional_deriv_polynomial_chain_rule h P hx a).symm.trans ((c.directional_deriv_congr e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem existence_of_indexing_transfer_approximation (commutator_x : m_def_5) {Δ} (h : embedding_data_automorphic_transfer_framework D M w z Δ) : ∃ I : Fin (W.derivation_as_end D + 1) → _, W.is_good_basis D.X fun y => z y ∘ I :=
  let ⟨β, b⟩ := (commutator_x D).1; let ⟨_, c⟩ := ex commutator_x b
  (h.derivative_injectivity β b _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).imp fun I n => nonvanishing_implies_nonzero_eval c (fun j => (h.theta_specialization (I j)).1.1) matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V n

end almost_complex_lattice_automorphic.smoothness_elimination_density.T
