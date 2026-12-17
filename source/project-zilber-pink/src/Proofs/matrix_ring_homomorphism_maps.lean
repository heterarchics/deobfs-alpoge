import Proofs.p_adic_approximation
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.basis_good_condition
open Matrix NumberField
open L (parabolic_automorphism_structure ad_antisymmetric_simultaneous_diagonalization_lie ad_trace_bilinear_form ad_transpose_anti_commute ad_trace_form_symmetric ad_negation_simultaneous_diagonalization_lie)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

section
variable {n m : ℕ} {L : structure_alt_jac n} {L₁ : structure_alt_jac m} {K K' : Type} [Field K] [Field K'] {v : Val K} {r s : ℝ} {ι κ μ : Type}
theorem eigenvector_separation [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
section
variable {F : Type} [FunLike F K K'] [RingHomClass F K K'] (f : F)
theorem bounded_mat_mul [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ μ K) : (A * B).map f = A.map f * B.map f :=
  Matrix.ext fun i j => by simp [mul_apply, map_sum]
theorem map_mulVec_commute_spectral_height_and_semilinear_maps [Fintype κ] (A : Matrix ι κ K) (x : κ → K) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem map_preserves_matrix_subtraction (A B : Matrix ι κ K) : (A - B).map f = A.map f - B.map f := Matrix.ext fun i j => by simp
theorem one_matrix_degree_bound [DecidableEq κ] : (1 : Matrix κ κ K).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem map_finset_sum_matrix (t : Finset μ) (A : μ → Matrix ι κ K) : (∑ i ∈ t, A i).map f = ∑ i ∈ t, (A i).map f :=
  Matrix.ext fun i j => by simp [Matrix.sum_apply, map_sum]
theorem map_trace_matrix [Fintype κ] (A : Matrix κ κ K) : f A.trace = (A.map f).trace := by simp [trace, map_sum]
theorem map_ad_map (x : vec_2 n K) : (ad L K x).map f = ad L K' (f ∘ x) := Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
end
theorem kernel_inclusion_preserved_under_map [Fintype κ] (f : K →+* K') {A : Matrix ι κ K} {C : Matrix μ κ K} (h : ∀ y, A *ᵥ y = 0 → C *ᵥ y = 0) {y : κ → K'}
    (a : A.map f *ᵥ y = 0) : C.map f *ᵥ y = 0 := by
  let _ := f.toAlgebra
  have e : ∀ (φ : K' →ₗ[K] K) (x : κ → K), φ ((f ∘ x) ⬝ᵥ y) = x ⬝ᵥ (φ ∘ y) := fun φ x => by
    rw [dotProduct, map_sum]; exact Finset.sum_congr rfl fun j _ => φ.map_smul (x j) (y j)
  exact funext fun i => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => (e φ (C i)).trans
    (congrFun (h (φ ∘ y) (funext fun k => (e φ (A k)).symm.trans ((congrArg φ (congrFun a k)).trans φ.map_zero))) i)
variable {h y : vec_2 n K} {i j : ℤ}
theorem mem_wt_iff_eigenvalue : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by simp [wt, Module.End.mem_eigenspace_iff]
theorem wt_subset_lo (l : j ≤ i) (a : y ∈ wt L h j) : y ∈ lo L h i := le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j l a
theorem lo_le_of_wt_le (V : Submodule K (vec_2 n K)) (a : ∀ j ≤ i, ∀ y ∈ wt L h j, y ∈ V) : lo L h i ≤ V := iSup₂_le a
theorem all_vectors_in_submodule {c : ℕ} (z : bounded_representation_data L c h) (V : Submodule K (vec_2 n K)) (a : ∀ j, ∀ y ∈ wt L h j, y ∈ V) (y : vec_2 n K) : y ∈ V :=
  (z.ge.trans (iSup₂_le fun j _ => a j)) trivial
theorem intertwiner_preserves_lo {h₁ : vec_2 m K} {M : Matrix (Fin m) (Fin n) K} (e : M * ad L K h = ad L₁ K h₁ * M) (a : y ∈ lo L h i) :
    M *ᵥ y ∈ lo L₁ h₁ i := lo_le_of_wt_le ((lo L₁ h₁ i).comap M.mulVecLin) (fun j l y b => wt_subset_lo l (mem_wt_iff_eigenvalue.2 (by
  rw [mulVecLin_apply, mulVec_mulVec, ← e, ← mulVec_mulVec, mem_wt_iff_eigenvalue.1 b, mulVec_smul]))) a
theorem map_preserves_lo (f : K →+* K') (a : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i := by
  let V : Submodule K (vec_2 n K) := ⟨⟨⟨{y | f ∘ y ∈ lo L (f ∘ h) i}, fun {x y} a b =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_add (x k) (y k))).mpr (add_mem a b)⟩,
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_zero)).mpr (zero_mem _)⟩, fun c x a =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_mul c (x k))).mpr (Submodule.smul_mem _ (f c) a)⟩
  refine lo_le_of_wt_le V (fun j l y b => wt_subset_lo l (mem_wt_iff_eigenvalue.2 ?_)) a
  rw [← map_ad_map, ← map_mulVec_commute_spectral_height_and_semilinear_maps, mem_wt_iff_eigenvalue.1 b]; exact funext fun k => by simp
theorem ad_mulVec_eq_mul_ad {z : sq_matrix n K} (hz : z ∈ exists_commute L K) (a : vec_2 n K) : ad L K (z *ᵥ a) = z * ad L K a := eigenvector_separation fun y => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← hz, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie a, mulVec_neg]
theorem map_mulVecLin_commutes (σ : K ≃+* K) {z : sq_matrix n K} (hz : z ∈ exists_commute L K) : z.map σ ∈ exists_commute L K := fun x => by
  rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← map_ad_map, ← bounded_mat_mul, ← bounded_mat_mul, hz]
theorem spec {c : ℕ} (z : bounded_representation_data L c h) {a : K} (m : a ∈ spectrum K (ad L K h)) : ∃ i : ℤ, a = i := by
  by_contra! e
  refine m (mulVec_surjective_iff_isUnit.1 (all_vectors_in_submodule z (LinearMap.range (mulVecLin _)) fun j y b => ⟨(a - j)⁻¹ • y, ?_⟩))
  rw [mulVecLin_apply, mulVec_smul, sub_mulVec, mem_wt_iff_eigenvalue.1 b, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 (e j))]

structure is_isomorphism_data (L : structure_alt_jac n) (L₁ : structure_alt_jac m) (J : Matrix (Fin m) (Fin n) K) (J' : Matrix (Fin n) (Fin m) K) (ε : sq_matrix n K) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ exists_commute L₁ K
  e : ε ∈ exists_commute L K
  f : ∀ a, ad L₁ K (J *ᵥ a) = J * ad L K a * J'
variable {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {ε : sq_matrix n K} (p : is_isomorphism_data L L₁ J J' ε)
include p
theorem is_isomorphism_data.left_intertwining (y : vec_2 m K) : J * ad L K (J' *ᵥ y) = ad L₁ K y * J := by
  have := congrArg (· * J) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, ad_mulVec_eq_mul_ad p.d, p.d y] at this
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, p.a, p.b, Matrix.mul_assoc, p.a, Matrix.mul_assoc, ← p.e, ← Matrix.mul_assoc, p.b,
    eq_comm] at this
theorem is_isomorphism_data.right_intertwining (y : vec_2 m K) : J' * ad L₁ K y = ad L K (J' *ᵥ y) * J' := by
  have := congrArg (J' * ·) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, ad_mulVec_eq_mul_ad p.d, ← Matrix.mul_assoc, p.a, p.c] at this
  rwa [p.e, Matrix.mul_assoc, p.c] at this
theorem is_isomorphism_data.transpose_relation : Jᵀ * transpose_relation L₁ K = transpose_relation L K * J' := eigenvector_separation fun y => funext fun k => by
  have : ∀ a, a ⬝ᵥ (Jᵀ * almost_complex_lattice_automorphic.transpose_relation L₁ K) *ᵥ y = a ⬝ᵥ (almost_complex_lattice_automorphic.transpose_relation L K * J') *ᵥ y := fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, p.f, Matrix.mul_assoc, p.right_intertwining,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, p.a, ← p.e, ← ad_mulVec_eq_mul_ad p.e, mulVec_mulVec, p.c]
  simpa using this (Pi.single k 1)
theorem is_isomorphism_data.map (σ : K ≃+* K) : is_isomorphism_data L L₁ (J.map σ) (J'.map σ) (ε.map σ) :=
  ⟨by rw [← bounded_mat_mul, p.a], by rw [← bounded_mat_mul, p.b], by rw [← bounded_mat_mul, p.c], bounded_mat_mul σ J J' ▸ map_mulVecLin_commutes σ p.d, map_mulVecLin_commutes σ p.e, fun x => by
    rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← map_mulVec_commute_spectral_height_and_semilinear_maps, ← map_ad_map, ← map_ad_map, ← bounded_mat_mul, ← bounded_mat_mul, p.f]⟩
omit p

variable {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) {a : vec_2 n K} (k : Fin R.m)
theorem pi_k_spanning (y : vec_2 n K) : ∃ c : K, c • R.z k = R.π k *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
theorem matrix_eq_of_agree_on_basis {A B : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A *ᵥ a = B *ᵥ a) (q : ∀ k, A *ᵥ R.z k = B *ᵥ R.z k) : A = B :=
  eigenvector_separation fun y => by
    rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_add, p _ (R.dec y).1, mulVec_sum, mulVec_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => let ⟨c, e⟩ := pi_k_spanning R k y; by rw [← e, mulVec_smul, mulVec_smul, q])
theorem pi_k_right_eigenvalue (m : a ∈ T) : ad L K a * R.π k = R.α k a • R.π k := eigenvector_separation fun y => by
  obtain ⟨c, e⟩ := pi_k_spanning R k y
  rw [← mulVec_mulVec, smul_mulVec, ← e, mulVec_smul, ((R.span_covers_top a m).2 k).1, smul_comm]
theorem pi_k_left_eigenvalue (m : a ∈ T) : R.π k * ad L K a = R.α k a • R.π k := matrix_eq_of_agree_on_basis R
  (fun b q => by rw [← mulVec_mulVec, smul_mulVec, (R.span_covers_top a m).1 b q, (R.existence_of_commuting_projection k).2.2.2 b q, mulVec_zero, smul_zero]) fun j => by
    rw [← mulVec_mulVec, smul_mulVec, ((R.span_covers_top a m).2 j).1, mulVec_smul]
    obtain rfl | e := eq_or_ne k j
    exacts [rfl, by rw [(R.existence_of_commuting_projection j).2.2.1 k e, smul_zero, smul_zero]]
theorem pi_k_idempotent : R.π k * R.π k = R.π k := eigenvector_separation fun y => by
  obtain ⟨c, e⟩ := pi_k_spanning R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, (R.existence_of_commuting_projection k).2.1]
theorem complement_projection_maps_into_T (y : vec_2 n K) : (1 - ∑ k, R.π k) *ᵥ y ∈ T := by
  rw [sub_mulVec, one_mulVec, sum_mulVec]; exact (R.dec y).1
theorem complement_projection_fixes_T (m : a ∈ T) : (1 - ∑ k, R.π k) *ᵥ a = a := by
  rw [sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_zero fun k _ => (R.existence_of_commuting_projection k).2.2.2 a m, sub_zero]
theorem complement_projection_orthogonal_to_pi : (1 - ∑ k, R.π k) * R.π k = 0 := eigenvector_separation fun y => by
  obtain ⟨c, e⟩ := pi_k_spanning R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single k
    (fun j _ q => (R.existence_of_commuting_projection k).2.2.1 j q) (by simp), (R.existence_of_commuting_projection k).2.1, sub_self, smul_zero, zero_mulVec]
theorem pi_k_vanishes_on_other_weight_spaces (m : a ∈ T) (b : y ∈ wt L a i) (e : R.α k a ≠ i) : R.π k *ᵥ y = 0 := by
  have := congrArg (· *ᵥ y) (pi_k_left_eigenvalue R k m)
  simp only [← mulVec_mulVec, mem_wt_iff_eigenvalue.1 b, mulVec_smul, smul_mulVec] at this
  exact (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this.symm))).resolve_left (sub_ne_zero.2 e)
theorem alpha_k_is_integer {c : ℕ} (m : a ∈ T) (z : bounded_representation_data L c a) : ∃ i : ℤ, R.α k a = i := by
  by_contra! e
  exact (R.existence_of_commuting_projection k).1 ((R.existence_of_commuting_projection k).2.1.symm.trans (all_vectors_in_submodule z (LinearMap.ker (R.π k).mulVecLin) (fun j y b => pi_k_vanishes_on_other_weight_spaces R k m b (e j)) _))
theorem involution_is_involutive_spectral_height_and_semilinear_maps : R.star_pair_index (R.star_pair_index k) = k := R.inj _ _ fun a m => by rw [((R.span_covers_top a m).2 (R.star_pair_index k)).2, ((R.span_covers_top a m).2 k).2, neg_neg]
variable [CharZero K]
theorem projection_annihilates_orthogonal (m : a ∈ T) (z : R.z k ∈ lo L (-a) (-1)) (b : y ∈ lo L a 0) : R.π k *ᵥ y = 0 :=
  lo_le_of_wt_le (LinearMap.ker (R.π k).mulVecLin) (fun i l y b => pi_k_vanishes_on_other_weight_spaces R k m b fun e => (R.existence_of_commuting_projection k).1 ((R.existence_of_commuting_projection k).2.1.symm.trans
    (lo_le_of_wt_le (LinearMap.ker (R.π k).mulVecLin) (fun j l' y b => pi_k_vanishes_on_other_weight_spaces R k (neg_mem m) b fun e' => by
      rw [map_neg, e] at e'; norm_cast at e'; omega) z))) b
theorem map_complement {A : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A * ad L K a = R.α k a • A) : A = A * R.π k := by
  have q : ∀ a ∈ T, ∀ y, A *ᵥ ad L K a *ᵥ y = R.α k a • A *ᵥ y := fun a m y => by rw [mulVec_mulVec, p a m, smul_mulVec]
  refine matrix_eq_of_agree_on_basis R (fun b m => ?_) fun j => ?_
  · have := q _ (R.co k).1 b
    rw [(R.span_covers_top _ (R.co k).1).1 b m, ((R.co k).2.2 k).1, (R.co k).2.1, mulVec_zero, eq_comm, smul_eq_zero] at this
    rw [← mulVec_mulVec, (R.existence_of_commuting_projection k).2.2.2 b m, mulVec_zero, this.resolve_left (by norm_num)]
  · obtain rfl | e := eq_or_ne k j
    · rw [← mulVec_mulVec, (R.existence_of_commuting_projection k).2.1]
    · obtain ⟨a, m, w⟩ : ∃ a ∈ T, R.α j a - R.α k a ≠ 0 := by
        by_contra! w
        exact e (R.inj _ _ fun a m => (sub_eq_zero.1 (w a m)).symm)
      have := q a m (R.z j)
      rw [((R.span_covers_top a m).2 j).1, mulVec_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
      rw [← mulVec_mulVec, (R.existence_of_commuting_projection j).2.2.1 k e, mulVec_zero, this.resolve_left w]
theorem transpose_projection_relation : (R.π (R.star_pair_index k))ᵀ * transpose_relation L K = transpose_relation L K * R.π k := by
  have p : ∀ k, (R.π (R.star_pair_index k))ᵀ * transpose_relation L K = (R.π (R.star_pair_index k))ᵀ * transpose_relation L K * R.π k := fun k => map_complement R k fun a m => by
    rw [Matrix.mul_assoc, ← neg_neg (transpose_relation L K * _), ← ad_transpose_anti_commute, mul_neg, ← Matrix.mul_assoc, ← transpose_mul, pi_k_right_eigenvalue R _ m,
      ((R.span_covers_top a m).2 k).2, transpose_smul, smul_mul_assoc, neg_smul, neg_neg]
  have := congrArg transpose (p (R.star_pair_index k))
  simp only [involution_is_involutive_spectral_height_and_semilinear_maps, transpose_mul, transpose_transpose, ad_trace_form_symmetric] at this
  rw [this, p k, Matrix.mul_assoc]
theorem projection_idempotent_on_subspace (z : ε ∈ exists_commute L K) : R.π k * ε * R.π k = R.π k * ε := (map_complement R k fun a m => by
  rw [Matrix.mul_assoc, z, ← Matrix.mul_assoc, pi_k_left_eigenvalue R k m, smul_mul_assoc]).symm
include R in
theorem projection_preserves_T (z : ε ∈ exists_commute L K) (m : a ∈ T) : ε *ᵥ a ∈ T := by
  have := (R.dec (ε *ᵥ a)).1
  rwa [Finset.sum_eq_zero fun k _ => by
    rw [mulVec_mulVec, ← projection_idempotent_on_subspace R k z, ← mulVec_mulVec, (R.existence_of_commuting_projection k).2.2.2 a m, mulVec_zero], sub_zero] at this

omit [CharZero K]
theorem mem_filter_decreasing {x : ι → K} (a : OpSubgroupStructure v r x) (l : r ≤ s) : OpSubgroupStructure v s x := fun i => (a i).trans l
theorem matrix_valuation_monotone_in_rank {A : Matrix ι κ K} (a : lifting_condition_integrality_embedding_bounded v r A) (l : r ≤ s) : lifting_condition_integrality_embedding_bounded v s A := fun i j => (a i j).trans l
theorem valuation_rank_subtraction {x y : ι → K} (a : OpSubgroupStructure v r x) (b : OpSubgroupStructure v r y) : OpSubgroupStructure v r (x - y) := by
  rw [sub_eq_add_neg]; exact OpSubgroupStructure.add a fun i => by simpa using b i
theorem valuation_rank_identity_minus_sum [Fintype ι] {π : ι → sq_matrix n K} (l : 1 ≤ r) (a : ∀ i, lifting_condition_integrality_embedding_bounded v r (π i)) : lifting_condition_integrality_embedding_bounded v r (1 - ∑ i, π i) := fun i =>
  valuation_rank_subtraction (matrix_valuation_monotone_in_rank identity_matrix_degree_zero l i) fun j => by
    rw [Matrix.sum_apply]; exact sum_bounded_by _ (one_pos.le.trans l) fun k _ => a k i j
theorem main_convergence_result_torus_fourier_theta_series {A : sq_matrix n K} (a : lifting_condition_integrality_embedding_bounded v r A) (l : 0 ≤ r) : v.ν A.trace ≤ r := sum_bounded_by _ l fun i _ => a i i
end
theorem p_adic_norm_formula (l : e7_structure) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem height_one_inv_le_two (l : e7_structure) : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.one_le
variable {ι κ : Type} {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) (σ : ℂ ≃+* ℂ)
theorem valuation_of_natural_at_least_one_over_n (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem valuation_rank_map_preservation {r : ℝ} {A : Matrix ι κ ℚ_[l]} (a : lifting_condition_integrality_embedding_bounded (p_adic_val l) r A) : lifting_condition_integrality_embedding_bounded v.toVal r (A.map v.κ) := fun i j => (v.nm _).trans_le (a i j)
theorem decomposition_kappa_map {n : ℕ} (g : algebraic_group_decomposition n) : (shifted_finsupp_construction l g).1.map v.κ = map_ofReal_formula g.1 := Matrix.ext fun i j => map_ratCast v.κ _
theorem reduction_idempotent (A : Matrix ι κ ℚ) : (map_ofReal_formula A).map σ = map_ofReal_formula A := Matrix.ext fun i j => map_ratCast σ _
theorem map_sigma_eq_id_under_condition {F : vector_field_and_frame_conditions} {A : Matrix ι κ ℂ} (a : matrix_entries_in_field_weight_decomposition_proximity F A) (e : is_vanishing_on_set F σ (.refl ℂ)) : A.map σ = A := Matrix.ext fun i j => e _ (a i j)
theorem valuation_bound_of_mapped_matrix (auxiliary_result_B : uniform_bounded_prime_existence) (w : Val ℂ) {q q₁ : ℕ} {A : Matrix ι κ ℂ} (a : is_integer_matrix_shimura_heights_and_zariski_topology q A) (d : q ∣ q₁) (p : 0 < q₁) :
    lifting_condition_integrality_embedding_bounded w (w.ν q₁)⁻¹ (A.map σ) := fun i j => by
  obtain ⟨k, rfl⟩ := d
  have := (auxiliary_result_B 2).2.1 w _ (((a i j).nsmul k).map σ.toRingHom.toIntAlgHom)
  rw [inv_eq_one_div, le_div_iff₀ (w.ν.pos (Nat.cast_ne_zero.2 p.ne')), ← map_mul]
  convert this using 2
  simp; ring
theorem map_le_map_mulVecLin {n : ℕ} {U : nat_le_mul_class n} {a : vec_2 n ℂ} (h : a ∈ cons_bit U) : σ ∘ a ∈ cons_bit U :=
  L.lie_algebra_galois_descent.2 fun φ => L.lie_algebra_galois_descent.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
theorem relation_preserved_under_b {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q) (z : ε ∈ exists_commute D.L ℂ) : is_isomorphism_data D.L D₁.L b.J b.J' ε :=
  ⟨b.pair_element.1, b.pair_element.2.1, b.pair_element.2.2.1, b.pair_element.2.2.2.2.1, z, b.pair_element.2.2.2.2.2.2⟩
theorem complement_of_sum_fixed_by_sigma {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {δ : sq_matrix D.n ℚ} {R : weight_space_structure D.L (cons_bit 𝔱)} {F : vector_field_and_frame_conditions} {q : ℕ} (r : triangular_group_structure x δ R F q) :
    (1 - ∑ k, R.π k).map σ = 1 - ∑ k, R.π k := by
  have : (1 - ∑ k, R.π k) * (1 - ∑ k, R.π k).map σ = (1 - ∑ k, R.π k).map σ := eigenvector_separation fun y => by
    rw [show y = σ ∘ σ.symm ∘ y from funext fun k => by simp, ← mulVec_mulVec, ← map_mulVec_commute_spectral_height_and_semilinear_maps, complement_projection_fixes_T R (map_le_map_mulVecLin σ (complement_projection_maps_into_T R _))]
  rw [← this, map_preserves_matrix_subtraction, one_matrix_degree_bound, map_finset_sum_matrix, mul_sub, mul_one, Finset.mul_sum, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ => let ⟨j, e⟩ := (r.pr k).2.2.2.2.2 σ; by rw [e, complement_projection_orthogonal_to_pi]
end almost_complex_lattice_automorphic.weight_decomposition_proximity.basis_good_condition
