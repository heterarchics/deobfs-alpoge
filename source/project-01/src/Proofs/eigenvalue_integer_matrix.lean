import Proofs.denominator_clearing_lifting
import Proofs.power_bound_determinant
import Proofs.orthogonality_matrix_construction
import Proofs.lie_algebra_complexification
import Proofs.adjoint_action_invariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.FiniteDimAlgebraicClosure.matrix_eigenvalue_lattice
open Matrix almost_complex_lattice_automorphic.L
open scoped ComplexOrder
open almost_complex_lattice_automorphic.transfer_structure_congruence.height_bounds_and_bounded_generators hiding main_sieve_estimate
open bilinear_form_shift_operator (int_matrix_to_rat_bilinear_form_shift_operator)
open galois_descent_framework.adjoint_action_invariant_subspace (trace_congruence_mod_N)

section
variable {n X : ℕ} {U : rational_submodule n} {μ : ℂ}
def set_indicator_representation (B : sq_matrix n ℂ) (μ : ℂ) : Prop := ∃ v ≠ 0, B *ᵥ v = μ • v
theorem eigenvalue_iff_charpoly_root {B : sq_matrix n ℂ} : set_indicator_representation B μ ↔ B.charpoly.eval μ = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
theorem eigenvalue_int_matrix_iff_charpoly_aeval {B : sq_matrix n ℤ} : set_indicator_representation (B.map (algebraMap ℤ ℂ)) μ ↔ Polynomial.aeval μ B.charpoly = 0 := by
  rw [eigenvalue_iff_charpoly_root, charpoly_map, Polynomial.eval_map_algebraMap]
theorem ev_ratio_norm_bound {B : sq_matrix n ℤ} (b : ∀ i j, |B i j| ≤ X) (h : set_indicator_representation (B.map (algebraMap ℤ ℂ)) μ) : ‖μ‖ ≤ (n * X : ℕ) := by
  obtain ⟨v, v0, e⟩ := h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * ‖v‖) fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) X.cast_nonneg)).trans_eq (by simp [mul_assoc]))
  exact (Complex.norm_intCast _).trans_le (by exact_mod_cast b i j)
theorem lie_tangent_space {e B : sq_matrix n ℂ} (i : e * e = e) (c : e * B = B * e) : ∃ τ : Fin n → ℂ, (e * B).trace = ∑ k, τ k ∧ ∀ k, τ k = 0 ∨ set_indicator_representation B (τ k) := by
  classical
  let ε := (Fintype.equivFinOfCardEq ((Multiset.card_coe _).trans (IsAlgClosed.card_roots_eq_natDegree.trans
    ((charpoly_natDegree_eq_dim (e * B)).trans (Fintype.card_fin n))))).symm
  refine ⟨fun k => ε k, by rw [trace_eq_sum_roots_charpoly, Multiset.sum_eq_sum_coe]; exact (ε.sum_comp _).symm, fun k => or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨v, v0, h⟩ := eigenvalue_iff_charpoly_root.2 (Polynomial.isRoot_of_mem_roots (Multiset.coe_mem (x := ε k)))
  have : e *ᵥ v = v := smul_right_injective _ z (by simp only [← mulVec_smul, ← h, mulVec_mulVec, ← mul_assoc, i])
  exact ⟨v, v0, by rw [← h, c, ← mulVec_mulVec, this]⟩
theorem skew_adjoint_eigenvalue_imaginary {Q B : sq_matrix n ℝ} (h : Q.PosDef) (s : Bᵀ * Q = -(Q * B)) (e : set_indicator_representation (B.map Complex.ofReal) μ) : μ.re = 0 := by
  obtain ⟨v, v0, e⟩ := e
  have k := congrArg (fun A => star v ⬝ᵥ Complex.ofRealHom.mapMatrix A *ᵥ v) s
  simp only [map_mul, map_neg, neg_mulVec, ← mulVec_mulVec, RingHom.mapMatrix_apply] at k
  rw [dotProduct_mulVec, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofReal)ᴴ from Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm,
    ← star_mulVec, show B.map Complex.ofRealHom *ᵥ v = _ from e, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_neg, dotProduct_smul,
    ← neg_smul] at k
  have := congrArg Complex.re (smul_left_injective ℂ ((quadratic_constant_positive h).dotProduct_mulVec_pos v0).ne' k)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
open Polynomial IntermediateField in
theorem rel {ι : Type} [Fintype ι] {N Y : ℕ} (q : Fin n → ℤ[X]) (m : ∀ j, (q j).Monic ∧ (q j).natDegree ≤ N)
    (r : ∀ j (μ : ℂ), aeval μ (q j) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ Y) (τ : Fin n × ι → ℂ) (z : ∀ p, aeval (τ p) (q p.1) = 0) : ∃ G : sq_matrix n ℤ,
      (∀ i j, |G i j| ≤ (N ^ (n * Fintype.card ι) * (Fintype.card ι * Y) ^ 2 : ℕ)) ∧ ∀ s : vec_2 n ℚ, ∑ j, s j • ∑ k, τ (j, k) = 0 ↔ s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator G = 0 := by
  classical
  have it : ∀ p, IsIntegral ℤ (τ p) := fun p => ⟨_, (m _).1, z p⟩
  have := finiteDimensional_adjoin (K := ℚ) (S := Set.range τ) (Set.forall_mem_range.2 fun p => (it p).tower_top)
  let t := fun p => (⟨τ p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩ : adjoin ℚ (Set.range τ))
  have root_of_mapped_polynomial : ∀ (σ : _ →ₐ[ℚ] ℂ) p, aeval (σ (t p)) (q p.1) = 0 := fun σ p => (aeval_algHom_apply (σ.restrictScalars ℤ) _ _).trans (by
    rw [show aeval (t p) (q p.1) = 0 from Subtype.ext ((aeval_algHom_apply ((val _).restrictScalars ℤ) _ _).symm.trans (z p)), map_zero])
  have ia : ∀ j, IsIntegral ℤ (∑ k, t (j, k)) := fun j => .sum _ fun k _ => (isIntegral_algebraMap_iff (B := ℂ)).1 (it _)
  choose G g using fun j l => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((ia j).mul (ia l)))
  have nb : ∀ (σ : _ →ₐ[ℚ] ℂ) j, ‖σ (∑ k, t (j, k))‖ ≤ Fintype.card ι * Y := fun σ j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (r _ _ (root_of_mapped_polynomial σ _)).2).trans_eq (nsmul_eq_mul ..))
  have cd : Fintype.card (adjoin ℚ (Set.range τ) →ₐ[ℚ] ℂ) ≤ N ^ (n * Fintype.card ι) :=
    (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin n × ι => ((q p.1).aroots ℂ).toFinset) (fun σ p => σ (t p))
      (fun σ _ => Fintype.mem_piFinset.2 fun p => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(m _).1.ne_zero, root_of_mapped_polynomial σ p⟩))
      fun σ _ σ' _ e => adjoin_algHom_ext ℚ (by rintro _ ⟨p, rfl⟩; exact congrFun e p)).trans ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ N fun p _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_map_le.trans (m _).2))).trans_eq (by simp)))
  have v : ∀ (s : vec_2 n ℚ) l, (s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator (of G)) l = Algebra.trace ℚ _ ((∑ j, s j • ∑ k, t (j, k)) * ∑ k, t (l, k)) := fun s l => by
    rw [Finset.sum_mul, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul, ← g]; rfl
  refine ⟨of G, fun j l => ?_, fun s => ?_⟩
  · have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (∑ k, t (j, k)) * ∑ k, t (l, k))
    have := ((congrArg norm e).trans_le (norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => by
      rw [map_mul, norm_mul]; exact mul_le_mul (nb σ j) (nb σ l) (norm_nonneg _) (by positivity)).trans (nsmul_le_nsmul_left (by positivity) cd))
    rw [← g, eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul, ← pow_two] at this
    exact_mod_cast this
  obtain ⟨x, e⟩ : ∃ x, x = ∑ j, s j • ∑ k, t (j, k) := ⟨_, rfl⟩
  rw [show ∑ j, s j • ∑ k, τ (j, k) = val _ x by simp only [e, map_sum, Rat.smul_def, map_mul, map_ratCast]; rfl]
  refine ⟨fun h => funext fun l => by rw [v, ← e, show x = 0 from Subtype.ext h, zero_mul, map_zero]; rfl, fun h => ?_⟩
  have a : ∀ σ : _ →ₐ[ℚ] ℂ, (σ x).re = 0 := fun σ => by simp [e, Rat.smul_def, fun j k => (r _ _ (root_of_mapped_polynomial σ (j, k))).1]
  have b := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * x))
  rw [congrArg (x * ·) e, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [mul_smul_comm, map_smul, e, ← v, h]; exact smul_zero _, ← Finset.mul_sum, ← e] at b
  simp only [map_zero, Complex.zero_re, Complex.re_sum, map_mul, Complex.mul_re, a, mul_zero, zero_sub, Finset.sum_neg_distrib, zero_eq_neg] at b
  exact Complex.ext (a _) (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 b _ (Finset.mem_univ _)))
theorem value_group_invariant_under_reindexing (s : vec_2 n ℚ) (A : sq_matrix n ℤ) : s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A = ∑ j, s j • mv_poly_zero_coeff (A j) := funext fun _ => by rw [Finset.sum_apply]; rfl
theorem real_map_vec_mul_expansion (s : vec_2 n ℚ) (A : sq_matrix n ℤ) : int_to_rat_coe (s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A) = ∑ j, (s j : ℝ) • int_to_rat_coe (mv_poly_zero_coeff (A j)) := funext fun _ => by simp [value_group_invariant_under_reindexing, int_to_rat_coe]
theorem fg_implies_finite_span (h : transfer_structure_congruence.bounded_rational_submodule U X) : ∃ A : sq_matrix n ℤ, (∀ i j, |A i j| ≤ X) ∧ (∀ i, mv_poly_zero_coeff (A i) ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ s, s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A = x := by
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ {x ∈ U | ∃ a, x = mv_poly_zero_coeff a ∧ ∀ i, |a i| ≤ X}
  have := i.finite
  have := Fintype.ofFinite b
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (i.fintype_card_le_finrank.trans_eq (by simp))
  choose A a1 a2 a3 using fun j : Fin n => show ∃ a : vec_2 n ℤ, (∀ i, |a i| ≤ X) ∧ mv_poly_zero_coeff a ∈ U ∧ ∀ x, ε x = j → mv_poly_zero_coeff a = x by
    by_cases o : ∃ x, ε x = j
    · obtain ⟨x, rfl⟩ := o
      obtain ⟨m, a, r, k⟩ := s x.2
      exact ⟨a, k, r ▸ m, fun y c => ε.injective c ▸ r.symm⟩
    · exact ⟨0, by simp, (show 0 = mv_poly_zero_coeff 0 from funext fun _ => Int.cast_zero.symm) ▸ zero_mem U, fun x c => absurd ⟨x, c⟩ o⟩
  refine ⟨of A, a1, a2, fun x => ⟨fun m => ?_, fun ⟨s, r⟩ => r ▸ value_group_invariant_under_reindexing s _ ▸ sum_mem fun j _ => U.smul_mem _ (a2 j)⟩⟩
  simp only [value_group_invariant_under_reindexing]
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono (fun y k => (Set.mem_range (f := fun j => mv_poly_zero_coeff (A j))).2 ⟨_, a3 _ ⟨y, k⟩ rfl⟩) (e.ge (h m)))
theorem sub_2 {c : ℕ} (h : power_bound_property n c) : ∀ (T : rational_submodule n) (A G : sq_matrix n ℤ) (X Y : ℕ), (∀ i j, |A i j| ≤ X) → (∀ i j, |G i j| ≤ Y) → (∀ x ∈ T, ∃ s, s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A = x) →
    (∀ s, s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A ∈ T ↔ s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator G = 0) → transfer_structure_congruence.bounded_rational_submodule T (n * ((Y + 2) ^ c * X)) := fun T A G X Y a g t e x m => by
  obtain ⟨s, rfl⟩ := t x m
  refine Submodule.mem_comap (f := (int_matrix_to_rat_bilinear_form_shift_operator A).vecMulLinear).1 (is_unit_of_is_unit_submodule (h (T.comap (int_matrix_to_rat_bilinear_form_shift_operator A).vecMulLinear) Y ⟨.range Gᵀ, Set.forall_mem_range.2 fun j i => g i j,
    fun s => (e s).trans ⟨fun k => Set.forall_mem_range.2 (congrFun k), fun k => funext fun j => k _ ⟨j, rfl⟩⟩⟩) (fun b p q => ?_) m)
  exact Submodule.subset_span ⟨p, b ᵥ* A, funext fun i => ((Int.castRingHom ℚ).map_vecMul A b i).symm, fun i => mollified_bound q fun j => a j i⟩
end

variable {D : flatness_data} {U M : rational_submodule D.n} {y : vec_2 D.n ℝ}
theorem proj_comp_distrib (h : D.compatible_tau_lie M y) : ∃ e : sq_matrix D.n ℚ, (∀ z, rational_to_real_matrix e *ᵥ z ∈ real_span_lie M ∧ ∀ x ∈ real_span_lie M, (z - rational_to_real_matrix e *ᵥ z) ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ x = 0) ∧ rational_to_real_matrix e * rational_to_real_matrix e = rational_to_real_matrix e ∧
    (∀ x ∈ real_span_lie M, rational_to_real_matrix e *ᵥ x = x) ∧ (rational_to_real_matrix e)ᵀ * kernel_span_preserved D.L ℝ = kernel_span_preserved D.L ℝ * rational_to_real_matrix e ∧
      ∀ x, (∀ z ∈ real_span_lie M, ad D.L ℝ x *ᵥ z ∈ real_span_lie M) → rational_to_real_matrix e * ad D.L ℝ x = ad D.L ℝ x * rational_to_real_matrix e := by
  choose b box_power box_scalar_multiple using fun i => orthogonal_complement_projection M (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (nondegenerate_on_span h _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real k)) j)) (Pi.single i 1)
  have k : ∀ z, rational_to_real_matrix (of b)ᵀ *ᵥ z ∈ real_span_lie M ∧ ∀ x ∈ real_span_lie M, (z - rational_to_real_matrix (of b)ᵀ *ᵥ z) ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ x = 0 := fun z => by
    rw [show rational_to_real_matrix (of b)ᵀ *ᵥ z = ∑ i, z i • int_to_rat_coe (b i) from funext fun j => by simp [rational_to_real_matrix, int_to_rat_coe, mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => (real_span_lie M).smul_mem _ (coe_mem_real_span (box_power i)), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_sub, smul_dotProduct, show Pi.single i 1 - int_to_rat_coe (b i) = int_to_rat_coe (Pi.single i 1 - b i) from funext fun j => by
      simp [int_to_rat_coe, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], rational_orthogonality_lifts_to_real (box_scalar_multiple i) x a, smul_zero]
  refine ⟨_, k, ?_⟩
  generalize rational_to_real_matrix (of b)ᵀ = w at k
  have f : ∀ x ∈ real_span_lie M, w *ᵥ x = x := fun x m => (sub_eq_zero.1 (nondegenerate_on_span h _ (sub_mem m (k x).1) (k x).2)).symm
  have s : ∀ u v, u ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ w *ᵥ v = (w *ᵥ u) ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ w *ᵥ v := fun u v =>
    sub_eq_zero.1 ((sub_dotProduct ..).symm.trans ((k u).2 _ (k v).1))
  refine ⟨ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1), f, mv_mv_eval_injective fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, s u, bilinear_form_symmetric_ad, s v, bilinear_form_symmetric_ad], fun x c => ext_iff_mulVec.2 fun z => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (nondegenerate_on_span h _ (sub_mem (k _).1 (c _ (k z).1)) fun u m => ?_)
  rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, ad_skew_orthogonality, (k z).2 _ (c u m), neg_zero, sub_zero]
theorem invariant_subspace_under_lie_action (h : D.good_sequence_properties U y) (l : D.ex_mem_degree_sum U y ≤ D.sd y) : ∀ x ∈ U, ∀ z ∈ D.minimal_sub_object y, ad D.L ℚ x *ᵥ z ∈ D.minimal_sub_object y := by
  have m := unnamed_simultaneous_diagonalization_lie h.1
  have le : D.minimal_sub_object y ≤ U := sInf_le h.2
  have e : real_span_lie (D.minimal_sub_object y) ⊓ D.pp y = real_span_lie U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (real_span_mono.2 le)) (by
    rw [finrank_meet_eq_double_dim (strong_implies_weak_condition h), finrank_meet_eq_double_dim (strong_implies_weak_condition m)]; exact Nat.mul_le_mul_left 2 l)
  have : D.minimal_sub_object y ≤ D.minimal_sub_object y ⊓ transfer_structure_congruence.commutator_set D U (D.minimal_sub_object y) := sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, centralizer_of_bottom_iff_commute.2 fun x u => by
      rw [to_matrix]; exact add_mem (m.2.1 _ (centralizer_of_bottom_iff_commute.1 p.2 x u) b q.1) (m.2.1 a p.1 _ (centralizer_of_bottom_iff_commute.1 q.2 x u))⟩,
    toR_mem_span_toR.2 fun φ => ⟨toR_mem_span_toR.1 m.2.2 φ, centralizer_of_bottom_iff_commute.2 fun x u => by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← linear_map_ad_mulVec_compat]; exact neg_mem (toR_mem_span_toR.1 (e.ge ⟨(strong_implies_weak_condition h).2.2 x u, _, rfl⟩).1 φ)⟩⟩
  exact fun x u z k => centralizer_of_bottom_iff_commute.1 (this k).2 x u
theorem real_inner_product_compatibility (a b : vec_2 D.n ℚ) : int_to_rat_coe a ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ int_to_rat_coe b = (a ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ b : ℚ) := by simp [int_to_rat_coe, kernel_span_preserved, mulVec, dotProduct]
theorem Lie_action_realification_commutes (a : vec_2 D.n ℤ) : (ad D.L ℝ (int_to_rat_coe (mv_poly_zero_coeff a))).map Complex.ofReal = (ad D.L ℤ a).map (algebraMap ℤ ℂ) := by
  rw [ad_real_commutes_with_coe, adjoint_commutes_with_coe]; ext; simp [rational_to_real_matrix, int_matrix_to_rat_bilinear_form_shift_operator]

open fast_growing_bounds_algebraic.K in
set_option synthInstance.maxSize 9999 in
theorem le_of_le_default {n c κ : ℕ} (b : fast_growing_bounds_algebraic.growth_param_conditions κ) (l : n ≤ κ) (lc : c ≤ fast_growing_bounds_algebraic.A 1 κ) : ((2 + 2) ^ c + n * (n * (n * (κ * κ) * 1) *
    (n * (((1 + (n + n)) ^ (n * (n + n)) * ((n + n) * (n * (n * (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) * κ)))) ^ 2 + 2) ^ c *
      (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2))))) + 2) ^ c ≤ fast_growing_bounds_algebraic.A 9 κ := by
  have k : sc_reaches_class (sc_from_ack 0 (A_one_is b)) κ 0 := ⟨(lt_ack_right 6 κ).le⟩
  have : sc_reaches_class (sc_from_ack 0 (A_one_is b)) n 0 := ⟨l.trans k.le⟩
  have : sc_reaches_class (sc_from_ack 0 (A_one_is b)) c 0 := ⟨lc⟩
  have : sc_reaches_class (sc_from_ack 0 (A_one_is b)) (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2)) 20 := ⟨count_in_set _ _ 20⟩
  generalize n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) = p at *
  exact (count_in_set _ _ 99).trans (K_component_le_A_nine b)
open Polynomial in
theorem G_is_well_defined : fast_growing_bounds_algebraic.G.dual_lattice_covering_bound := fun D κ sc_iterate_predicate sum_is_type_fn => by
  obtain ⟨c, lc, hc⟩ := exists_c_le_A_one_with_power_bound sc_iterate_predicate sum_is_type_fn.1
  have ha := sub_2 hc
  have hb := hc.step_indicator_diff_orthogonal_pair_lattice_steps
  have hκ := determinant_entry_bound sum_is_type_fn
  have hk := entry_bound_height_bounds_and_bounded_generators sum_is_type_fn
  generalize hκ' : D.n * (D.n * (κ * κ) * 1) = κ' at hk
  let p₁ : ℕ[X] := C D.n * ((C D.n * (C D.n * (C D.n * (C D.n * (X * C κ) * (C D.n * (X * C κ))))) + C 2) ^ c * X)
  let p₂ : ℕ[X] := C D.n * ((C ((1 + (D.n + D.n)) ^ (D.n * (D.n + D.n))) * (C (D.n + D.n) * (C D.n * (C D.n * (p₁ * C κ)))) ^ 2 + C 2) ^ c * p₁)
  refine fun U y x h l sp => mono ?_ ((Nat.le_of_succ_le (poly_eval_plus_one_bound (((X + C 2) ^ c + C D.n * (C κ' * p₂) + C 2) ^ c) x)).trans
    (Nat.pow_le_pow_right (by omega) (by
      simp only [p₂, p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X, ← hκ']; exact le_of_le_default sc_iterate_predicate sum_is_type_fn.1 lc)))
  have m := unnamed_simultaneous_diagonalization_lie h.1
  have le : D.minimal_sub_object y ≤ U := sInf_le h.2
  have id := invariant_subspace_under_lie_action h l
  have mv_polynomial_family_pullback_morphism := X_mem_domain_of_L h.1
  obtain ⟨e, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := proj_comp_distrib (strong_implies_weak_condition m)
  have nonzero_weight_existence_main_implication_chains_2 := fun x u => bounded_height_and_index_main_implication x (ad_real_span_pair_closure (fun x u z k => coe_mem_real_span (id x u z k)) x u)
  obtain ⟨A, a1, a2, a3⟩ := fg_implies_finite_span sp
  choose G g1 g2 using fun j l => show ∃ g : ℤ, |g| ≤ (D.n * (D.n * (D.n * (D.n * (x * κ) * (D.n * (x * κ))))) : ℕ) ∧
      (g : ℝ) = (rational_to_real_matrix e * (ad D.L ℝ (int_to_rat_coe (mv_poly_zero_coeff (A j))) * ad D.L ℝ (int_to_rat_coe (mv_poly_zero_coeff (A l))))).trace by
    obtain ⟨τ, t1, t2⟩ := lie_tangent_space (e := Complex.ofRealHom.mapMatrix (rational_to_real_matrix e)) (B := Complex.ofRealHom.mapMatrix (ad D.L ℝ (int_to_rat_coe (mv_poly_zero_coeff (A j))) *
      ad D.L ℝ (int_to_rat_coe (mv_poly_zero_coeff (A l))))) (by rw [← map_mul, e2]) (Commute.map (Commute.mul_right (nonzero_weight_existence_main_implication_chains_2 _ (coe_mem_real_span (a2 j))) (nonzero_weight_existence_main_implication_chains_2 _ (coe_mem_real_span (a2 l)))) _)
    rw [map_mul, show Complex.ofRealHom.mapMatrix _ = _ from Lie_action_realification_commutes (A j), show Complex.ofRealHom.mapMatrix _ = _ from Lie_action_realification_commutes (A l), ← Matrix.map_mul] at t2
    rw [← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at t1
    rw [ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← coe_matrix_mul, ← coe_matrix_mul, show (rational_to_real_matrix _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at t1 ⊢
    obtain ⟨g, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 (t1.symm ▸ IsIntegral.sum _ fun k _ =>
      (t2 k).elim (· ▸ isIntegral_zero) fun v => ⟨_, charpoly_monic _, eigenvalue_int_matrix_iff_charpoly_aeval.1 v⟩ : IsIntegral ℤ (Complex.ofRealHom (Rat.castHom ℝ _))))
    rw [← r, eq_intCast, map_intCast] at t1 ⊢
    have := ((congrArg norm t1).trans_le (norm_sum_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (t2 k).elim
      (fun z => by rw [z, norm_zero]; exact Nat.cast_nonneg _) (ev_ratio_norm_bound fun i i' => mollified_bound (hκ _ _ (a1 j) i) fun k => hκ _ _ (a1 l) k i'))
    rw [map_intCast, Complex.norm_intCast, Finset.card_fin, nsmul_eq_mul] at this
    exact ⟨g, by exact_mod_cast this, rfl⟩
  have s1 : transfer_structure_congruence.bounded_rational_submodule (U ⊓ D.center_submodule (D.minimal_sub_object y)) (p₁.eval x) := by
    simp only [p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    refine ha _ A (of G) _ _ a1 g1 (fun z k => (a3 z).1 k.1) fun s => ?_
    have u := (a3 _).2 ⟨s, rfl⟩
    have v : ∀ l, (s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator (of G)) l = (rational_to_real_matrix e * ad D.L ℝ (int_to_rat_coe (s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A)) * ad D.L ℝ (int_to_rat_coe (mv_poly_zero_coeff (A l)))).trace := fun l => by
      simp only [real_map_vec_mul_expansion, ad_finset_sum, ad_smul_rational_to_real_matrix_lie_algebra, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, mul_assoc, ← g2]
      simp [value_group_invariant_under_reindexing, mv_poly_zero_coeff]
    generalize s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A = z at *
    refine ⟨fun k => funext fun l => Rat.cast_eq_zero.1 ((v l).trans ?_), fun k => ⟨u, coe_mem_real_span_iff.1 (mem_span_iff_ad_zero.2 fun t w => ?_)⟩⟩
    · rw [nonzero_weight_existence_main_implication_chains_2 _ (coe_mem_real_span u), show ad D.L ℝ (int_to_rat_coe z) * rational_to_real_matrix e = 0 from ext_iff_mulVec.2 fun t => by
        rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 (coe_mem_real_span k.2) _ (e1 t).1, neg_zero, zero_mulVec], zero_mul, trace_zero]
    have o : left_mult_conjugation D.L y *ᵥ int_to_rat_coe z ∈ real_span_lie U := by
      rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem (coe_mem_real_span u) ((real_span_lie U).smul_mem _ (sub_implies_lie_sub h.2.1 _ h.2.2 _ (sub_implies_lie_sub h.2.1 _ h.2.2 _ (coe_mem_real_span u))))
    have t0 : (rational_to_real_matrix e * ad D.L ℝ (int_to_rat_coe z) * ad D.L ℝ (left_mult_conjugation D.L y *ᵥ int_to_rat_coe z)).trace = 0 := (real_span_le_iff (W := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ (rational_to_real_matrix e * ad D.L ℝ (int_to_rat_coe z)) ∘ₗ polar_linear_map D.L ℝ))).2 (fun t w => by
        obtain ⟨s, rfl⟩ := (a3 t).1 w
        exact real_map_vec_mul_expansion s A ▸ sum_mem fun l _ => Submodule.smul_mem _ _ ((v l).symm.trans (Rat.cast_eq_zero.2 (congrFun k l)))) o
    have c1 : Commute (rational_to_real_matrix e) (left_mult_conjugation D.L y) := (Commute.one_right _).add_right ((Commute.pow_right (nonzero_weight_existence_main_implication_chains_2 y h.2.2) 2).smul_right _)
    have c2 := left_mult_matrix_is_invertible mv_polynomial_family_pullback_morphism.1 (left_mult_conjugation D.L y *ᵥ int_to_rat_coe z)
    rw [tower_monotonicity_hilbert_irreducibility_nullstellensatz mv_polynomial_family_pullback_morphism] at c2
    have := trace_congruence_mod_N (m := rational_to_real_matrix e * ad D.L ℝ (int_to_rat_coe z)) (m' := -(ad D.L ℝ (left_mult_conjugation D.L y *ᵥ int_to_rat_coe z) * rational_to_real_matrix e)) (posDef_simultaneous_diagonalization_lie mv_polynomial_family_pullback_morphism) (by
      rw [transpose_mul, neg_j_times_tau]
      linear_combination (norm := noncomm_ring) -((ad D.L ℝ (int_to_rat_coe z))ᵀ * bounded_rational_projection_from_linear_map * left_mult_conjugation D.L y) - ad_transpose_anti_commute (L := D.L) (int_to_rat_coe z) * rational_to_real_matrix e * left_mult_conjugation D.L y +
        kernel_span_preserved D.L ℝ * ad D.L ℝ (int_to_rat_coe z) * c1.eq - kernel_span_preserved D.L ℝ * c2 * rational_to_real_matrix e) (by
      rw [mul_neg, trace_neg, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, e2, t0, neg_zero])
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← phi_preserves_sum_condition t w, mulVec_mulVec, ← nonzero_weight_existence_main_implication_chains_2 _ (coe_mem_real_span u), this, zero_mulVec, neg_zero]
  clear g1 g2 a1 a2 a3
  obtain ⟨A, a1, a2, a3⟩ := fg_implies_finite_span s1
  have cm : ∀ j, Commute (ad D.L ℝ y) (ad D.L ℝ (int_to_rat_coe (mv_poly_zero_coeff (A j)))) := fun j => sub_eq_zero.1 (by
    rw [← ad_jacobi_identity_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 (coe_mem_real_span (a2 j).2) y m.2.2, ad_zero_simultaneous_diagonalization_lie])
  have cc' : ∀ j, Commute (D.complex_adjoint_map y) ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) := fun j => by
    rw [← Lie_action_realification_commutes, flatness_data.complex_adjoint_map, ad_complex_lifts_real]; exact (cm j).map Complex.ofRealHom.mapMatrix
  have term_neg_x : ∀ B : sq_matrix D.n ℤ, (-B).map (algebraMap ℤ ℂ) = -B.map (algebraMap ℤ ℂ) := map_neg (algebraMap ℤ ℂ).mapMatrix
  choose τ t1 t2 using fun j => lie_tangent_space (idempotent_elements h.1).1 ((((cc' j).smul_left Complex.I).sub_left ((cc' j).pow_left 2)).smul_left _)
  choose τ' u1 primrec_snd_unpair using fun j => lie_tangent_space (idempotent_elements h.1).2 ((((cc' j).smul_left Complex.I).add_left ((cc' j).pow_left 2)).smul_left _).neg_left.neg_right
  have r : ∀ j μ, set_indicator_representation ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) μ → μ.re = 0 ∧ ‖μ‖ ≤ (D.n * (D.n * (p₁.eval x * κ)) : ℕ) := fun j μ v =>
    ⟨skew_adjoint_eigenvalue_imaginary (posDef_simultaneous_diagonalization_lie mv_polynomial_family_pullback_morphism) (by
      have : Commute (left_mult_conjugation D.L y) _ := (Commute.one_left _).add_left (((cm j).pow_left 2).smul_left _)
      rw [neg_j_times_tau]
      linear_combination (norm := noncomm_ring) -(ad_transpose_anti_commute (L := D.L) (int_to_rat_coe (mv_poly_zero_coeff (A j))) * left_mult_conjugation D.L y) - kernel_span_preserved D.L ℝ * this.eq) (Lie_action_realification_commutes _ ▸ v),
      ev_ratio_norm_bound (hκ _ _ (a1 j)) v⟩
  obtain ⟨G, g1, g2⟩ := rel (N := 1 + (D.n + D.n)) (Y := D.n * (D.n * (p₁.eval x * κ))) (fun j => X * ((ad D.L ℤ (A j)).charpoly * (-ad D.L ℤ (A j)).charpoly))
    (fun j => ⟨monic_X.mul ((charpoly_monic _).mul (charpoly_monic _)), natDegree_mul_le.trans (add_le_add natDegree_X_le
      (natDegree_mul_le.trans (by simp)))⟩) (fun j μ z => by
      simp only [map_mul, aeval_X, mul_eq_zero, ← eigenvalue_int_matrix_iff_charpoly_aeval, term_neg_x] at z
      rcases z with rfl | z | ⟨v, v0, z⟩
      exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, r j μ z, by
        simpa only [Complex.neg_re, neg_eq_zero, norm_neg] using r j (-μ) ⟨v, v0, by rw [neg_smul, ← z, neg_mulVec, neg_neg]⟩])
    (fun p => Sum.elim (τ p.1) (τ' p.1) p.2) (by
      simp only [map_mul, aeval_X, mul_eq_zero, ← eigenvalue_int_matrix_iff_charpoly_aeval, term_neg_x]
      rintro ⟨j, k | k⟩
      exacts [(t2 j k).imp_right .inl, (primrec_snd_unpair j k).imp_right .inr])
  let I : rational_submodule D.n := U ⊓ ⨅ t ∈ D.minimal_sub_object y, (bounded_finite_sum t).comap (kernel_span_preserved D.L ℚ).mulVecLin
  have choice_I2_lower_bound : ∀ z, z ∈ I ↔ z ∈ U ∧ ∀ t ∈ D.minimal_sub_object y, t ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ z = 0 := fun z => by simp only [I, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have nd : ∀ {V}, D.compatible_tau_lie V y → ∀ w ∈ V, (∀ t ∈ V, t ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ w = 0) → w = 0 := fun n w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (nondegenerate_on_span n _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real fun t b => (bilinear_form_symmetric_ad ..).trans (k t b))) j)
  have s2 : transfer_structure_congruence.bounded_rational_submodule I (p₂.eval x) := by
    simp only [p₂, eval_mul, eval_add, eval_pow, eval_C]
    rw [Fintype.card_sum, Fintype.card_fin] at g1
    refine ha _ A G _ _ a1 g1 (fun z k => (a3 z).1 ⟨k.1, mem_iff_ad_zero.2 fun t w => nd (strong_implies_weak_condition m) _ (ad_antisymmetric_simultaneous_diagonalization_lie t z ▸ neg_mem (id z k.1 t w)) fun t' w' =>
      neg_eq_zero.1 ((ad_skew_orthogonality ..).symm.trans (((choice_I2_lower_bound z).1 k).2 _ (m.2.1 t w t' w')))⟩) fun s => Iff.trans ?_ (g2 s)
    have u := (a3 _).2 ⟨s, rfl⟩
    rw [show ∑ j, s j • ∑ k, Sum.elim (τ j) (τ' j) k = Complex.I * (y ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ int_to_rat_coe (s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A) : ℝ) by
      simp only [real_map_vec_mul_expansion, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, Complex.ofReal_sum, Finset.mul_sum, ad_trace_bilinear_form, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, ← t1, ← u1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← trace_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, show D.pm y - D.prime_subgroup y = Complex.I • D.complex_adjoint_map y by rw [flatness_data.pm, flatness_data.prime_subgroup]; module,
        smul_mul_assoc, trace_smul, ← Lie_action_realification_commutes, flatness_data.complex_adjoint_map, ad_complex_lifts_real]
      simp [Rat.smul_def, trace, mul_apply, mul_left_comm], mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero, choice_I2_lower_bound, and_iff_right (show _ ∈ U from u.1)]
    generalize s ᵥ* int_matrix_to_rat_bilinear_form_shift_operator A = z at *
    refine ⟨fun k => (bilinear_form_symmetric_ad ..).trans (rational_orthogonality_lifts_to_real (fun t w => (bilinear_form_symmetric_ad ..).trans (k t w)) y m.2.2), fun k t w => (dotProduct_comm ..).trans ?_⟩
    refine (show D.minimal_sub_object y ≤ D.minimal_sub_object y ⊓ bounded_finite_sum (kernel_span_preserved D.L ℚ *ᵥ z) from sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, (dotProduct_comm (kernel_span_preserved D.L ℚ *ᵥ z) _).trans ?_⟩,
      toR_mem_span_toR.2 fun φ => ⟨toR_mem_span_toR.1 m.2.2 φ, ?_⟩⟩) w |>.2
    · rw [ad_skew_orthogonality, mem_iff_ad_zero.1 u.2 a p.1, mulVec_zero, dotProduct_zero, neg_zero]
    · have := congrArg φ k
      rw [show kernel_span_preserved D.L ℝ = rational_to_real_matrix (kernel_span_preserved D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, coe_matrix_vecMul_commute, dotProduct, map_sum, map_zero] at this
      exact Eq.trans (a := ∑ i, (kernel_span_preserved D.L ℚ *ᵥ z) i • φ (y i)) (Finset.sum_congr rfl fun i _ => ((φ.map_smul _ _).symm.trans (congrArg φ ((Rat.smul_def ..).trans (mul_comm ..))))) this
  obtain ⟨S, c1, c2⟩ := hb U x sp
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  have quadratic_form_bound_diagonal_condition : ∀ z, mv_poly_zero_coeff (kernel_span_preserved D.L ℤ *ᵥ z) = kernel_span_preserved D.L ℚ *ᵥ mv_poly_zero_coeff z := fun z => funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i
  refine hc _ _ ⟨S ∪ (kernel_span_preserved D.L ℤ *ᵥ ·) '' {z | mv_poly_zero_coeff z ∈ I ∧ ∀ i, |z i| ≤ (p₂.eval x : ℕ)}, ?_, fun t => ⟨fun w => ?_, fun k => ?_⟩⟩
  · rintro _ (w | ⟨z, w, rfl⟩) i
    · exact (c1 _ w i).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
    · exact (mollified_bound (hk i) w.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
  · rintro _ (u | ⟨z, u, rfl⟩)
    exacts [(c2 t).1 (le w) _ u, quadratic_form_bound_diagonal_condition z ▸ ((choice_I2_lower_bound _).1 u.1).2 t w]
  have commutator_N_d : ∀ t ∈ U, ∃ b ∈ D.minimal_sub_object y, t - b ∈ I := fun t u => (orthogonal_complement_projection _ (fun w a k => nd (strong_implies_weak_condition m) w a fun t b => (bilinear_form_symmetric_ad ..).trans (k t b)) t).imp
    fun b v => ⟨v.1, (choice_I2_lower_bound _).2 ⟨sub_mem u (le v.1), fun t w => (bilinear_form_symmetric_ad ..).trans (v.2 t w)⟩⟩
  obtain ⟨b, w, v⟩ := commutator_N_d t ((c2 t).2 fun s w => k s (.inl w))
  have o := is_unit_of_is_unit_submodule (W := (bounded_finite_sum t).comap (kernel_span_preserved D.L ℚ).mulVecLin) s2 fun z p q => (congrArg _ (quadratic_form_bound_diagonal_condition z)).symm.trans (k _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))
  refine sub_eq_zero.1 (nd (strong_implies_weak_condition h) _ v.1 fun s u => ?_) ▸ w
  obtain ⟨b', w', v'⟩ := commutator_N_d s u
  rw [← sub_add_cancel s b', add_dotProduct, ((choice_I2_lower_bound _).1 v).2 b' w', add_zero, bilinear_form_symmetric_ad, sub_dotProduct, ((choice_I2_lower_bound _).1 v').2 b w, sub_zero]
  exact o v'

end almost_complex_lattice_automorphic.FiniteDimAlgebraicClosure.matrix_eigenvalue_lattice
