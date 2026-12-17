import Proofs.lie_sl2_triple_existence
import Proofs.bounded_pseudoinverse
import Proofs.fast_growing_bounds_algebraic
import Proofs.ackermann_growth_bounds_2
import Proofs.root_integrality_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.algebraic_structure_lift
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix
variable {K : Type} [Field K] [CharZero K]
section
variable {n : ℕ} {A E F H H' : sq_matrix n K} {u v : vec_2 n K} {l : ℤ}

def almost_finite_zeros (H : sq_matrix n K) (v : vec_2 n K) : Prop := H *ᵥ H *ᵥ H *ᵥ H *ᵥ H *ᵥ v = (5 : K) • H *ᵥ H *ᵥ H *ᵥ v - (4 : K) • H *ᵥ v
def has_transition (H : sq_matrix n K) (c : ℤ) (v w : vec_2 n K) : vec_2 n K := H *ᵥ w + (c : K) • v
def linear_map_lift (H : sq_matrix n K) (l : ℤ) (v : vec_2 n K) : vec_2 n K :=
  (24 : K)⁻¹ • has_transition H (l ^ 4 - 5 * l ^ 2 + 4) v (has_transition H (l ^ 3 - 5 * l) v (has_transition H (l ^ 2 - 5) v (has_transition H l v v)))
theorem eigenvector_action_on_W (p : almost_finite_zeros H v) (b : |l| ≤ 2) : H *ᵥ linear_map_lift H l v = (l : K) • linear_map_lift H l v := by
  simp only [linear_map_lift, has_transition, mulVec_add, mulVec_smul]
  rw [p]
  obtain ⟨b, c⟩ := abs_le.1 b
  interval_cases l <;> (push_cast; module)
theorem hecke_eigenvec_span_submodule (H : sq_matrix n K) {W : Submodule K (vec_2 n K)} (h : ∀ l : ℤ, |l| ≤ 2 → linear_map_lift H l v ∈ W) : v ∈ W := by
  have : v = linear_map_lift H (-2) v + (-4 : K) • linear_map_lift H (-1) v + (6 : K) • linear_map_lift H 0 v + (-4 : K) • linear_map_lift H 1 v + linear_map_lift H 2 v := by
    simp only [linear_map_lift, has_transition, mulVec_add, mulVec_smul]; push_cast; module
  rw [this]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (h _ (by decide)) (W.smul_mem _ (h _ (by decide))))
    (W.smul_mem _ (h _ (by decide)))) (W.smul_mem _ (h _ (by decide)))) (h _ (by decide))
theorem hecke_eigenvec_commute {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v) (w : A *ᵥ v = μ • v) : A *ᵥ linear_map_lift H l v = μ • linear_map_lift H l v := by
  simp only [linear_map_lift, has_transition, mulVec_add, mulVec_smul, c, w]; module
theorem hecke_eigenvec_l_minus_two {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v - μ • A *ᵥ v) (w : A *ᵥ v = u) (q : H *ᵥ u = (μ - 2) • u) :
    A *ᵥ linear_map_lift H (-2) v = u := by
  simp only [linear_map_lift, has_transition, mulVec_add, mulVec_sub, mulVec_smul, c, w, q]; push_cast; module
theorem bound_witness (p : almost_finite_zeros H v) (w : H *ᵥ v = (l : K) • v) (b : 2 < |l|) : v = 0 := by
  have z : (((l + 2) * (l + 1) * l * (l - 1) * (l - 2) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by
    simp only [ne_eq, mul_eq_zero, not_or]; rcases lt_abs.1 b with b | b <;> omega)
  simp only [almost_finite_zeros, w, mulVec_smul] at p
  refine (smul_eq_zero.1 ?_).resolve_left z
  push_cast
  linear_combination (norm := module) p

variable (g_inverse_lipschitz : ∀ v, E *ᵥ E *ᵥ E *ᵥ v = 0) (eval_shifted : ∀ v, E *ᵥ F *ᵥ v = F *ᵥ E *ᵥ v + H *ᵥ v)
  (he : ∀ v, H *ᵥ E *ᵥ v = E *ᵥ H *ᵥ v + (2 : K) • E *ᵥ v)
include g_inverse_lipschitz eval_shifted he
theorem a_le_t_minus_invR_times_J_t_eq_one (v) : E *ᵥ E *ᵥ H *ᵥ v = (-2 : K) • E *ᵥ E *ᵥ v := by
  have := g_inverse_lipschitz (F *ᵥ v)
  simp only [eval_shifted, he, mulVec_add, mulVec_smul] at this
  rw [g_inverse_lipschitz, mulVec_zero] at this
  linear_combination (norm := module) (3 : K)⁻¹ • this
theorem hecke_H2E_identity (z : E *ᵥ E *ᵥ v = 0) : H *ᵥ H *ᵥ E *ᵥ v = (3 : K) • H *ᵥ E *ᵥ v - (2 : K) • E *ᵥ v := by
  have : H *ᵥ E *ᵥ E *ᵥ F *ᵥ v = (2 : K) • E *ᵥ E *ᵥ F *ᵥ v := by
    generalize F *ᵥ v = w
    simp only [he, mulVec_add, mulVec_smul, a_le_t_minus_invR_times_J_t_eq_one g_inverse_lipschitz eval_shifted he]; module
  simp only [eval_shifted, he, mulVec_add, mulVec_smul, z, mulVec_zero] at this ⊢
  linear_combination (norm := module) (2 : K)⁻¹ • this
theorem hecke_H3_identity_ker_E (z : E *ᵥ v = 0) : H *ᵥ H *ᵥ H *ᵥ v = (3 : K) • H *ᵥ H *ᵥ v - (2 : K) • H *ᵥ v := by
  have e : E *ᵥ F *ᵥ v = H *ᵥ v := by rw [eval_shifted, z, mulVec_zero, zero_add]
  refine e ▸ hecke_H2E_identity g_inverse_lipschitz eval_shifted he ?_
  simpa only [e, z, mulVec_zero, smul_zero, add_zero] using (he v).symm
theorem hecke_condition_from_ker_E (z : E *ᵥ (H *ᵥ v + (2 : K) • v) = 0) : almost_finite_zeros H v := by
  have k := hecke_H3_identity_ker_E g_inverse_lipschitz eval_shifted he z
  have k' := congrArg (H *ᵥ ·) k
  simp only [almost_finite_zeros, mulVec_add, mulVec_sub, mulVec_smul] at k k' ⊢
  linear_combination (norm := module) k + k'
theorem a_le_t_minus_invR_times_J (v) : E *ᵥ (H *ᵥ H *ᵥ H *ᵥ v + (3 : K) • H *ᵥ H *ᵥ v + (2 : K) • H *ᵥ v) = 0 := by
  have := hecke_H2E_identity g_inverse_lipschitz eval_shifted he (v := H *ᵥ v + (2 : K) • v) (by simp only [mulVec_add, mulVec_smul, a_le_t_minus_invR_times_J_t_eq_one g_inverse_lipschitz eval_shifted he]; module)
  simp only [he, mulVec_add, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
theorem hecke_Hv_satisfies_condition (v) : almost_finite_zeros H (H *ᵥ v) := by
  have k := hecke_H3_identity_ker_E g_inverse_lipschitz eval_shifted he (a_le_t_minus_invR_times_J g_inverse_lipschitz eval_shifted he v)
  simp only [almost_finite_zeros, mulVec_add, mulVec_smul] at k ⊢
  linear_combination (norm := module) k
variable (hf : ∀ v, H *ᵥ F *ᵥ v = F *ᵥ H *ᵥ v - (2 : K) • F *ᵥ v)
include hf
theorem double_bracket_vanishes (z : H *ᵥ H *ᵥ v = 0) : H *ᵥ v = 0 := by
  have h1 : E *ᵥ H *ᵥ v = 0 := by
    have := a_le_t_minus_invR_times_J g_inverse_lipschitz eval_shifted he v
    simp only [z, mulVec_add, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h2 : E *ᵥ E *ᵥ v = 0 := by
    have := a_le_t_minus_invR_times_J_t_eq_one g_inverse_lipschitz eval_shifted he v
    rw [h1, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h3 : F *ᵥ H *ᵥ v = 0 := by
    have := hecke_Hv_satisfies_condition g_inverse_lipschitz eval_shifted he (F *ᵥ v)
    simp only [almost_finite_zeros, hf, z, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (-48 : K)⁻¹ • this
  have h4 : F *ᵥ F *ᵥ v = 0 := by
    have := hecke_Hv_satisfies_condition g_inverse_lipschitz eval_shifted he (F *ᵥ F *ᵥ v)
    simp only [almost_finite_zeros, hf, h3, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2880 : K)⁻¹ • this
  have h5 : E *ᵥ E *ᵥ F *ᵥ F *ᵥ v = 0 := by rw [h4, mulVec_zero, mulVec_zero]
  simp only [eval_shifted, he, hf, h1, h2, h3, mulVec_add, mulVec_sub, mulVec_smul, mulVec_zero] at h5
  linear_combination (norm := module) (-2 : K)⁻¹ • h5
theorem ad_H_is_diagonalizable (v) : almost_finite_zeros H v := by
  have k := hecke_Hv_satisfies_condition g_inverse_lipschitz eval_shifted he v
  have := double_bracket_vanishes g_inverse_lipschitz eval_shifted he hf (v := H *ᵥ H *ᵥ H *ᵥ H *ᵥ v - (5 : K) • H *ᵥ H *ᵥ v + (4 : K) • v) (by
    simp only [almost_finite_zeros, mulVec_add, mulVec_sub, mulVec_smul] at k ⊢; linear_combination (norm := module) k)
  simp only [almost_finite_zeros, mulVec_add, mulVec_sub, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
end

variable {D : data_bundle_almost_complex_lattice_automorphic}
section
variable {e h f x v : vec_2 D.n K} {μ ν : K}
def irreducible_triple_structure (e h f : vec_2 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
omit [CharZero K] in
theorem abs_le_one_cases (t : ad D.L K e ^ 3 = 0) (v) : ad D.L K e *ᵥ ad D.L K e *ᵥ ad D.L K e *ᵥ v = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', t, zero_mulVec]
omit [CharZero K] in
theorem tuple_x (t : ad D.L K e *ᵥ f = h) (v) : ad D.L K e *ᵥ ad D.L K f *ᵥ v = ad D.L K f *ᵥ ad D.L K e *ᵥ v + ad D.L K h *ᵥ v := by
  rw [twisted_discriminant, t, add_comm]
omit [CharZero K] in
theorem matrix_to_complex (t : ad D.L K h *ᵥ e = μ • e) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v + μ • ad D.L K e *ᵥ v := by
  rw [tuple_x t, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]
omit [CharZero K] in
theorem ad_h_eigenvector_weight_sum (t : ad D.L K h *ᵥ e = μ • e) (s : ad D.L K h *ᵥ v = ν • v) :
    ad D.L K h *ᵥ ad D.L K e *ᵥ v = (ν + μ) • ad D.L K e *ᵥ v := by rw [matrix_to_complex t, s, mulVec_smul, add_smul]
omit [CharZero K] in
theorem monotone_sub (t : ad D.L K h *ᵥ e = 0) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v := by
  rw [tuple_x t, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, add_zero]
theorem sl2_triple_ad_h_diagonalizable (t : irreducible_triple_structure e h f) (v) : almost_finite_zeros (ad D.L K h) v := ad_H_is_diagonalizable (abs_le_one_cases t.1) (tuple_x t.2.1) (matrix_to_complex t.2.2.1) (fun v => by
  rw [tuple_x t.2.2.2, ad_negation_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds, neg_mulVec, smul_mulVec, sub_eq_add_neg]) v
theorem construct_sl2_triple (t : ad D.L K e ^ 3 = 0) (s : (ad D.L K e * ad D.L K e) *ᵥ f = (-2 : K) • e) :
    irreducible_triple_structure e (ad D.L K e *ᵥ f) (linear_map_lift (ad D.L K (ad D.L K e *ᵥ f)) (-2) f) := by
  have w : ad D.L K (ad D.L K e *ᵥ f) *ᵥ e = (2 : K) • e := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, s, neg_smul, neg_neg]
  refine ⟨t, hecke_eigenvec_l_minus_two (fun v => eq_sub_of_add_eq (matrix_to_complex w v).symm) rfl (by rw [ad_self_zero, sub_self, zero_smul]), w, ?_⟩
  rw [eigenvector_action_on_W (hecke_condition_from_ker_E (abs_le_one_cases t) (tuple_x rfl) (matrix_to_complex w) (by rw [mulVec_add, mulVec_smul, ← matrix_to_complex w, ad_self_zero])) (by decide)]
  push_cast; module
theorem ad_h_eigenvalue_two (t : irreducible_triple_structure e h f) (o : ∀ l : ℤ, -1 ≤ l → ∀ w, ad D.L K h *ᵥ w = (l : K) • w → w ⬝ᵥ transpose_relation D.L K *ᵥ x = 0) :
    ad D.L K h *ᵥ x = (2 : K) • x := by
  refine sub_eq_zero.1 (algebraic_group_decomposition.to_real_block_matrix.Q_to_B (M_nonsingular D.mem) fun v => ?_)
  refine hecke_eigenvec_span_submodule (ad D.L K h) (W := LinearMap.ker ((dotProductBilin K K).flip _)) fun l b => ?_
  have g := eigenvector_action_on_W (sl2_triple_ad_h_diagonalizable t v) b
  show linear_map_lift _ l v ⬝ᵥ _ = 0
  generalize linear_map_lift _ l v = w at g
  have k := ad_skew_orthogonality (L := D.L) h w x
  rw [g, smul_dotProduct] at k
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← neg_eq_iff_eq_neg.2 k]
  rcases (abs_le.1 b).1.eq_or_lt with rfl | c
  · push_cast; module
  · rw [o l c w g]; module
theorem affine_set {h₁ h₂ : vec_2 D.n K} {l₁ l₂ : ℤ} (t : ad D.L K e *ᵥ f = h) (p₁ : ∀ v, almost_finite_zeros (ad D.L K h₁) v) (p₂ : ∀ v, almost_finite_zeros (ad D.L K h₂) v)
    (w₁ : ad D.L K h₁ *ᵥ e = (2 : K) • e) (w₂ : ad D.L K h₂ *ᵥ f = (-2 : K) • f) (v₁ : ad D.L K h₁ *ᵥ v = (l₁ : K) • v)
    (v₂ : ad D.L K h₂ *ᵥ v = (l₂ : K) • v) (b₁ : 0 < l₁) (b₂ : l₂ < 0) : ad D.L K h *ᵥ v = 0 := by
  have := tuple_x t v
  rw [bound_witness (l := l₁ + 2) (p₁ (ad D.L K e *ᵥ v)) (by push_cast; exact ad_h_eigenvector_weight_sum w₁ v₁) (lt_abs.2 (.inl (by omega))),
    bound_witness (l := l₂ + -2) (p₂ (ad D.L K f *ᵥ v)) (by push_cast; exact ad_h_eigenvector_weight_sum w₂ v₂) (lt_abs.2 (.inr (by omega))), mulVec_zero, mulVec_zero, zero_add] at this
  exact this.symm
end

open fast_growing_bounds_algebraic.B fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx Finset
open approximation_growth_bounds (E)
variable {R Q j k a : ℕ} {e x v w : vec_2 D.n ℚ} {q : ℚ}
theorem rational_predicate_implication (h : vanishing_ideal_cone_geometry R q) : rational_bounded_by R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, K.dependence_transfer.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := K.dependence_transfer.action_preserves_membership p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ K.dependence_transfer.den p1 c' e']
open Polynomial in
theorem implies_hecke_eigenvec_and_sl2_triple_3 (h : rational_bounded_by R q) : vanishing_ideal_cone_geometry R q := by
  have a0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  refine ⟨C (q.den : ℤ) * X + C (-q.num), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)),
    natDegree_linear_le.trans (q.den_pos.trans_le h.2), fun i => ?_, by simp⟩
  have := h.1
  have := h.2
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, Int.abs_eq_natAbs]
  split_ifs <;> omega
theorem single_finsupp_probabilistic_independence_bounds (g : growth_param_conditions R) (l : k ≤ 9 * (R * R)) : E k R ≤ A 1 R := by
  have t : ∀ x j, approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [approximation_growth_bounds.tower_succ_recurrence, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  have u : ∀ k, E k R ≤ ack 5 (R + 2 * k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 5 R).le
    | succ k i =>
      rw [approximation_growth_bounds.E_succ_eq, show R + 2 * (k + 1) = R + 2 * k + 1 + 1 from rfl, ack_succ_succ 4, ack_succ_succ 4]
      exact (t _ _).trans (ack_mono_right 4 ((show _ ≤ ack 2 (ack 5 (R + 2 * k)) by rw [ack_two]; omega).trans
        (ack_mono_left _ (show 2 ≤ 4 by omega))))
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by unfold growth_param_conditions at g; omega⟩
  refine (u k).trans (le_of_le_of_eq (ack_mono_right 5 (le_trans ?_ ((N.approximate_function r).trans (N.tower_one_lower_bound r)))) (ack_succ_succ 5 r).symm)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 ≤ r + 3 by omega))
  have : 20 * (r + 3) ^ 2 ≤ (r + 3) * (r + 3) ^ 2 := Nat.mul_le_mul_right _ (by unfold growth_param_conditions at g; omega)
  nlinarith
theorem ext_galois_basis {n : ℕ} {T : Set (vec_2 n ℤ)} (h : ⊤ ≤ Submodule.span ℚ (cast_vec_int_to_rat '' T)) : ∃ P : sq_matrix n ℤ, P.det ≠ 0 ∧ ∀ i, Pᵀ i ∈ T := by
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' ℚ fun w : T => cast_vec_int_to_rat w.1
  rw [Set.image_eq_range, ← s] at h
  let σ := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk l h)
  refine ⟨(of fun i => (f (σ i)).1)ᵀ, fun z => ?_, fun i => (f (σ i)).2⟩
  have : IsUnit (of fun i => cast_vec_int_to_rat (f (σ i)).1) := linearIndependent_rows_iff_isUnit.1 (l.comp σ σ.injective)
  rw [det_transpose] at z
  exact ((isUnit_iff_isUnit_det _).1 this).ne_zero ((Int.cast_det (R := ℚ) _).symm.trans ((congrArg _ z).trans Int.cast_zero))

def vector_weight_support (R j : ℕ) (v : vec_2 D.n ℚ) : Prop := ∀ i, rational_bounded_by (E j R) (v i)
theorem vector_weight_support.mono (h : vector_weight_support R j v) (l : j ≤ k) : vector_weight_support R k v := fun i => bounded_monotone_monotonicity_growth_bounds (h i) (approximation_growth_bounds.E_mono_left l R)
theorem vector_weight_support.dot_product_integral_bound (h : vector_weight_support R j v) (k i) : bounded_at_level k (E j R) (v i) := .le_of_le_R (h i) le_rfl
theorem integer_bounded_by_99 {c : ℤ} (b : |c| ≤ 99) : bounded_at_level j Q c := ⟨99, integer_is_bounded b (by decide), .rational_num_bound⟩
theorem boolean_component_weight (g : growth_param_conditions Q) (l : D.n ≤ Q) {M : sq_matrix D.n ℚ} (m : matrix_entry_bound_diophantine_approximation_bounds_7 j Q M) (b : ∀ i, bounded_at_level j Q (v i)) (i) : bounded_at_level (j + 4) Q ((M *ᵥ v) i) :=
  bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 g (.le_of_le_R ((Fintype.card_fin _).trans_le l)) fun i' => (m i i').mul (b i')
theorem h_lift_zmod (g : growth_param_conditions Q) (l : D.n ≤ Q) {M : sq_matrix D.n ℚ} (m : matrix_entry_bound_diophantine_approximation_bounds_7 4 Q M) (b : ∀ i, bounded_at_level 0 Q (v i)) {c : ℤ} (d : |c| ≤ 99)
    (p : ∀ i, bounded_at_level j Q (w i)) (i) : bounded_at_level (j + 10) Q (has_transition M c v w i) :=
  (boolean_component_weight (j := j + 4) g l m.mono (fun i => (p i).mono) i).add ((integer_bounded_by_99 d).mul (b i)).mono
variable (g : growth_param_conditions R) (s : choice_admissibility D.L R)
include g
theorem integer_scaling_existence (h : vector_weight_support R j v) : ∃ (d : ℚ) (w : vec_2 D.n ℤ), d ≠ 0 ∧ cast_vec_int_to_rat w = d • v ∧ ∀ i, |w i| ≤ E (j + 1) R := by
  have p := (E j R).factorial_pos
  refine ⟨(E j R).factorial, fun i => (((E j R).factorial : ℚ) * v i).num, Nat.cast_ne_zero.2 p.ne', funext fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, e⟩ := Nat.dvd_factorial (v i).den_pos (h i).2
    refine Rat.coe_int_num_of_den_eq_one ?_
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  · rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 ((bounded_at_level.mul ⟨_, ⟨by simp, p⟩, (approximation_growth_bounds.Le.le_of_le_R (j := 0) le_rfl).le_factorial⟩ (h.dot_product_integral_bound 2 i)).approximate_function g).1
include s
theorem ad_holds (h : vector_weight_support R j x) : matrix_entry_bound_diophantine_approximation_bounds_7 4 (E j R) (ad D.L ℚ x) := ad_preserves_property_shifted s (approximation_growth_bounds.growth_param_conditions.E g j) (approximation_growth_bounds.E_geq_R_monotone_lower_bound j R) (h.dot_product_integral_bound 0)
theorem s_of_ad_bracket (h : vector_weight_support R j x) (b : vector_weight_support R j v) : vector_weight_support R (j + 1) (ad D.L ℚ x *ᵥ v) := fun i =>
  (boolean_component_weight (approximation_growth_bounds.growth_param_conditions.E g j) (approximation_growth_bounds.le_R_implies_le_E j s.1) (ad_holds g s h) (b.dot_product_integral_bound 4) i).approximate_function g
theorem linear_combination_preserves_boundedness (h : vector_weight_support R j x) (b : vector_weight_support R j v) {l : ℤ} (c : |l| ≤ 2) : vector_weight_support R (j + 1) (linear_map_lift (ad D.L ℚ x) l v) := fun i => by
  have t := fun j' w => @h_lift_zmod D _ j' v w (approximation_growth_bounds.growth_param_conditions.E g j) (approximation_growth_bounds.le_R_implies_le_E j s.1) _ (ad_holds g s h) (b.dot_product_integral_bound 0)
  obtain ⟨c, d⟩ := abs_le.1 c
  refine (bounded_at_level.mul ((integer_bounded_by_99 (c := 24) (by decide)).imp fun _ a => ⟨height_invariance_under_inverse a.1, a.2⟩)
    (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (b.dot_product_integral_bound 0)))) i)).approximate_function g <;> interval_cases l <;> decide
theorem nilpotent_cubic_solution (h : vector_weight_support R j e) (c : ad D.L ℚ e ^ 3 = 0) : ∃ z, vector_weight_support R (j + 3) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e := by
  obtain ⟨z, hz'⟩ := algebraic_group_decomposition.to_real_block_matrix.nilpotent_adjoint_preimage (M_nonsingular D.mem) ⟨3, c⟩
  have n := fun j => (Fintype.card_fin _).trans_le (approximation_growth_bounds.le_R_implies_le_E j s.1)
  obtain ⟨G, p, b⟩ := linear_combination_of_evaluations _ _ _ _ (approximation_growth_bounds.growth_param_conditions.E g (j + 1)) (n _) (n _) fun x y =>
    (matrix_entry_bound_diophantine_approximation_bounds_7.mul (approximation_growth_bounds.growth_param_conditions.E g j) (n j) (ad_holds g s h) (ad_holds g s h) x y).approximate_function g
  refine ⟨G *ᵥ ((-2 : ℚ) • e), fun i => (boolean_component_weight (j := 1) (approximation_growth_bounds.growth_param_conditions.E g (j + 2)) (approximation_growth_bounds.le_R_implies_le_E _ s.1) (fun x y => .le_of_le_R (b x y) le_rfl)
    (fun i => (integer_bounded_by_99 (c := -2) (by decide)).mul ((h.mono (by omega)).dot_product_integral_bound 0 i)) i).approximate_function g, ?_⟩
  generalize ad D.L ℚ e * ad D.L ℚ e = M at *
  rw [← hz', mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, p]
theorem diag_weight_shift {h : Fin a → vec_2 D.n ℚ} (b : vector_weight_support R j e) (c : ad D.L ℚ e ^ 3 = 0) (t : Finset (Fin a))
    (H : ∀ l ∈ t, vector_weight_support R j (h l) ∧ (∀ v, almost_finite_zeros (ad D.L ℚ (h l)) v) ∧ ad D.L ℚ (h l) *ᵥ e = (2 : ℚ) • e ∧ ∀ k ∈ t, ad D.L ℚ (h k) *ᵥ h l = 0) :
    ∃ z, vector_weight_support R (j + 3 + #t) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e ∧ ∀ l ∈ t, ad D.L ℚ (h l) *ᵥ z = (-2 : ℚ) • z := by
  induction t using Finset.cons_induction with
  | empty => exact (nilpotent_cubic_solution g s b c).imp fun z a => ⟨a.1, a.2, by simp⟩
  | cons k t m ih =>
    obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := ih fun l p => let ⟨a, b, c, d⟩ := H l (mem_cons_of_mem p); ⟨a, b, c, fun k q => d k (mem_cons_of_mem q)⟩
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := H k (mem_cons_self _ _)
    refine ⟨linear_map_lift (ad D.L ℚ (h k)) (-2) z, card_cons m ▸ linear_combination_preserves_boundedness g s (matrix_right_inverse.mono (by omega)) integer_matrix_one (by decide), hecke_eigenvec_l_minus_two (μ := 4) (fun v => ?_) total_scale ?_,
      (forall_mem_cons _ _).2 ⟨eigenvector_action_on_W (matrix_left_inverse z) (by decide), fun l p => hecke_eigenvec_commute (monotone_sub (pair_four_eq_neg_2 l (mem_cons_of_mem p))) (power_p_minus_one_in_closure l p)⟩⟩
    · simp only [← mulVec_mulVec, matrix_to_complex unit_shift_lemma, mulVec_add, mulVec_smul]; module
    · rw [mulVec_smul, unit_shift_lemma]; module
theorem quasi_ordinary_structure_exists {e : Fin a → vec_2 D.n ℚ} (b : ∀ k, vector_weight_support R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, irreducible_triple_structure (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) (t : Finset (Fin a)) :
    ∃ p : Fin a → vec_2 D.n ℚ × vec_2 D.n ℚ, ∀ k ∈ t, vector_weight_support R (#t * (a + 5) + 1) (p k).1 ∧ vector_weight_support R (#t * (a + 5) + 1) (p k).2 ∧
      irreducible_triple_structure (e k) (p k).1 (p k).2 ∧ ∀ l ∈ t, (k ≤ l → ad D.L ℚ (p l).1 *ᵥ (p k).2 = (-2 : ℚ) • (p k).2) ∧ ad D.L ℚ (p l).1 *ᵥ (p k).1 = 0 := by
  induction t using Finset.induction_on_min with
  | empty => exact ⟨0, by simp⟩
  | insert k t m ih =>
    obtain ⟨p, H⟩ := ih
    have w := fun l o => key l _ _ (H l o).2.2.1 k (m l o).le
    obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := diag_weight_shift g s ((b k).mono le_add_self) (c k) t fun l o =>
      ⟨(H l o).1, sl2_triple_ad_h_diagonalizable (H l o).2.2.1, w l o, fun i r => ((H l o).2.2.2 i r).2⟩
    have T := construct_sl2_triple (c k) total_scale
    have h0 : ∀ l ∈ t, ad D.L ℚ (p l).1 *ᵥ ad D.L ℚ (e k) *ᵥ z = 0 := fun l o => by rw [ad_h_eigenvector_weight_sum (w l o) (power_p_minus_one_in_closure l o)]; module
    have h1 := s_of_ad_bracket g s ((b k).mono (by omega)) integer_matrix_one
    have h2 := linear_combination_preserves_boundedness g s h1 (integer_matrix_one.mono (by omega)) (l := -2) (by decide)
    have action_preserves_C : #t ≤ a := (card_le_univ t).trans_eq (Fintype.card_fin a)
    have u : ∀ x, ∀ l ∈ t, Function.update p k x l = p l := fun x l o => Function.update_of_ne (m l o).ne' _ _
    rw [card_insert_of_notMem fun o => (m k o).false, add_one_mul]
    generalize ad D.L ℚ (e k) *ᵥ z = y at *
    use Function.update p k (y, linear_map_lift (ad D.L ℚ y) (-2) z)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩
    · rw [Function.update_self]
      refine ⟨h1.mono (by omega), h2.mono (by omega), T, (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩⟩
      · rw [Function.update_self]; exact ⟨fun _ => T.2.2.2.trans (neg_smul _ _).symm, ad_self_zero _⟩
      · rw [u _ l o]; exact ⟨fun _ => hecke_eigenvec_commute (monotone_sub (h0 l o)) (power_p_minus_one_in_closure l o), h0 l o⟩
    obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := H l o
    rw [u _ l o]
    refine ⟨l1.mono (by omega), choice_q_H_pi_bound.mono (by omega), m_divisible_by_three, (forall_mem_insert _ _ _).2 ⟨?_, fun i r => ?_⟩⟩
    · rw [Function.update_self]; exact ⟨fun x => absurd (m l o) x.not_gt, by rw [ad_antisymmetric_simultaneous_diagonalization_lie, h0 l o, neg_zero]⟩
    · rw [u _ i r]; exact choice_cp_log_q_bound i r
theorem span_covers_top {h : Fin a → vec_2 D.n ℚ} (b : ∀ k, vector_weight_support R j (h k)) (p : ∀ k v, almost_finite_zeros (ad D.L ℚ (h k)) v) (c : ∀ k l, ad D.L ℚ (h k) *ᵥ h l = 0)
    (t : Finset (Fin a)) : ⊤ ≤ Submodule.span ℚ {v | vector_weight_support R (j + 1 + #t) v ∧ ∀ k ∈ t, ∃ l : ℤ, ad D.L ℚ (h k) *ᵥ v = (l : ℚ) • v} := by
  induction t using Finset.cons_induction with
  | empty =>
    refine (Pi.basisFun ℚ _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨fun x => ?_, by simp⟩))
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact (bounded_at_level.ite_bound _ (bounded_at_level.one_2 (j := 0))).approximate_function g
  | cons k t m ih =>
    exact ih.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => hecke_eigenvec_span_submodule (ad D.L ℚ (h k)) fun l d => Submodule.subset_span
      ⟨card_cons m ▸ linear_combination_preserves_boundedness g s ((b k).mono (by omega)) v1 d, (forall_mem_cons _ _).2 ⟨⟨l, eigenvector_action_on_W (p k v) d⟩,
        fun i r => (v2 i r).imp fun _ => hecke_eigenvec_commute (monotone_sub (c i k))⟩⟩)
theorem integrality_transfer_through_injective_map (la : a ≤ R) {e : Fin a → vec_2 D.n ℚ} (b : ∀ k, vector_weight_support R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, irreducible_triple_structure (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) :
    ∃ (h f : Fin a → vec_2 D.n ℚ) (P : sq_matrix D.n ℤ) (l : Fin a → Fin D.n → ℤ), (∀ k i, vanishing_ideal_cone_geometry (A 1 R) (h k i)) ∧ (∀ k i, vanishing_ideal_cone_geometry (A 1 R) (f k i)) ∧
      P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, irreducible_triple_structure (e k) (h k) (f k) ∧ (∀ j, ad D.L ℚ (h k) *ᵥ h j = 0) ∧
        ∀ i, ad D.L ℚ (h k) *ᵥ cast_vec_int_to_rat (Pᵀ i) = (l k i : ℚ) • cast_vec_int_to_rat (Pᵀ i) ∧ ∀ j, 0 < l k i → 0 ≤ l j i := by
  obtain ⟨p, H⟩ := quasi_ordinary_structure_exists g s b c key univ
  simp only [mem_univ, forall_true_left, card_fin] at H
  choose H1 H2 ideal_generation_bounds bounded_degree_and_evaluation_matrix minimal_prime_bounds using H
  have e1 := span_covers_top g s H1 (fun k => sl2_triple_ad_h_diagonalizable (ideal_generation_bounds k)) (fun k l => minimal_prime_bounds l k) univ
  simp only [mem_univ, forall_true_left, card_fin] at e1
  have y : E (a * (a + 5) + 1 + 1 + a + 1) R ≤ A 1 R := single_finsupp_probabilistic_independence_bounds g (by unfold growth_param_conditions at g; nlinarith)
  obtain ⟨P, d, o⟩ := ext_galois_basis (T := {w | (∀ i, |w i| ≤ A 1 R) ∧ ∀ k, ∃ l : ℤ, ad D.L ℚ (p k).1 *ᵥ cast_vec_int_to_rat w = (l : ℚ) • cast_vec_int_to_rat w})
    (e1.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => by
      obtain ⟨d, w, d0, d1, d2⟩ := integer_scaling_existence g v1
      exact (Submodule.smul_mem_iff _ d0).1 (Submodule.subset_span ⟨w, ⟨fun i => (d2 i).trans (Int.ofNat_le.2 y), fun k =>
        (v2 k).imp fun l z => by rw [d1, mulVec_smul, z, smul_comm]⟩, d1⟩)))
  choose one_le_I_one l one_le_two_pow_nat using o
  refine ⟨_, _, P, fun k i => l i k, fun k i => implies_hecke_eigenvec_and_sl2_triple_3 (bounded_monotone_monotonicity_growth_bounds ((H1 k).mono (by omega) i) y), fun k i =>
    implies_hecke_eigenvec_and_sl2_triple_3 (bounded_monotone_monotonicity_growth_bounds ((H2 k).mono (by omega) i) y), d, fun i j => one_le_I_one j i, fun k => ⟨ideal_generation_bounds k, fun j => minimal_prime_bounds j k, fun i => ⟨one_le_two_pow_nat i k, fun j (z : 0 < l i k) => ?_⟩⟩⟩
  by_contra! z'
  have := affine_set (ideal_generation_bounds (min j k)).2.1 (sl2_triple_ad_h_diagonalizable (ideal_generation_bounds k)) (sl2_triple_ad_h_diagonalizable (ideal_generation_bounds j)) (key k _ _ (ideal_generation_bounds k) _ (min_le_right _ _)) (bounded_degree_and_evaluation_matrix _ j (min_le_left _ _))
    (one_le_two_pow_nat i k) (one_le_two_pow_nat i j) z z'
  rw [one_le_two_pow_nat, smul_eq_zero, Int.cast_eq_zero] at this
  rcases this with t | t
  · rcases min_choice j k with r | r <;> rw [r] at t <;> omega
  · exact d (det_eq_zero_of_column_eq_zero i fun x => Int.cast_eq_zero.1 (congrFun t x))

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.algebraic_structure_lift
