import Proofs.hensel_lifting_deformation
import Proofs.poly_exp_group_element
import Proofs.centralizer_matrix_embedding

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (parabolic_automorphism_structure)
open Lie (is_good_transform)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation ad_embed_eq_mapMatrix)
variable {n m : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']

theorem map_ad_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : vec_2 n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext; simp [ad, Matrix.sum_apply]
theorem of_commute_condition {R : Type} [CommRing R] {g : sq_matrix n R}
    (h : ∀ i, g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g) : parabolic_automorphism_structure L g := fun x => by
  rw [pi_eq_sum_univ' x]
  simp only [almost_complex_lattice_automorphic.L.ad_finset_sum, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem ad_intertwining_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : sq_matrix n R} (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (g.map f) := of_commute_condition fun i => by
  have e : f ∘ (Pi.single i 1 : vec_2 n R) = Pi.single i 1 := funext fun j => by by_cases c : j = i <;> simp [c]
  have := congrArg (fun A : sq_matrix n R => A.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, map_ad_map] at this
  rwa [show f ∘ (g *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec g _), e] at this
theorem invertibility_preserved_under_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : sq_matrix n R} (h : is_good_transform L g) : is_good_transform L (g.map f) :=
  ⟨h.1.map f.mapMatrix, ad_intertwining_map f h.2⟩

omit [CharZero K] in
theorem intertwining_matrix_power {A : sq_matrix n K} {B : sq_matrix m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (i : ℕ) : W * A ^ i = B ^ i * W := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ', ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pow_mul_comm']
theorem matrix_intertwines_exp {A : sq_matrix n K} {B : sq_matrix m K} {W : Matrix (Fin m) (Fin n) K} (a : IsNilpotent A) (b : IsNilpotent B)
    (h : W * A = B * W) : W * exp A = exp B * W := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right i j) a), exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_left j i) b),
    Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, intertwining_matrix_power h]
theorem exp_scalar_nilpotent {A : sq_matrix n K} (a : IsNilpotent A) (k : ℕ) : exp (k • A) = exp A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, exp_add_of_commute ((Commute.refl A).smul_left k) (a.smul k) a, ih, pow_succ]

def ad_module_type (_ : structure_alt_jac n) (K : Type) := vec_2 n K
instance : NonUnitalNonAssocRing (ad_module_type L K) :=
  { (inferInstance : AddCommGroup (vec_2 n K)) with
    mul := fun x y => ad L K x *ᵥ y
    left_distrib := fun _ => mulVec_add _
    right_distrib := fun a b c => (congrArg (· *ᵥ c) (almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants a b)).trans (add_mulVec _ _ _)
    zero_mul := fun a => (congrArg (· *ᵥ a) almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie).trans (zero_mulVec _)
    mul_zero := fun _ => mulVec_zero _ }
instance : Module K (ad_module_type L K) := inferInstanceAs (Module K (vec_2 n K))
instance : Module ℚ (ad_module_type L K) := inferInstanceAs (Module ℚ (vec_2 n K))
theorem exp_ad_is_unipotent {x : vec_2 n K} (h : IsNilpotent (ad L K x)) : is_good_transform L (exp (ad L K x)) := ⟨h.isUnit_exp, fun y => by
  have e : ∀ v, exp (ad L K x) *ᵥ v = exp (toLinAlgEquiv' (ad L K x)) v := fun v =>
    LinearMap.congr_fun (h.map_exp toLinAlgEquiv') v
  refine ext_iff_mulVec.2 fun z => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, e]
  exact @Module.End.exp_mul_of_derivation K (ad_module_type L K) _ _ _ ⟨fun c x y => (mulVec_smul (ad L K x) c y).symm⟩
    ⟨fun c x y => (congrArg (· *ᵥ y) (almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds c x)).trans (smul_mulVec _ _ _)⟩ _ (toLinAlgEquiv' (ad L K x))
    (fun a b => (almost_complex_lattice_automorphic.L.twisted_discriminant x a b).trans (add_comm _ _)) (h.map toLinAlgEquiv') y z⟩

variable (L K) in
def U : Submonoid (sq_matrix n K) := .closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = exp (ad L K x)}
variable {u g s ε : sq_matrix n K} {x : vec_2 n K}
theorem exp_ad_in_unipotent_group (h : IsNilpotent (ad L K x)) : exp (ad L K x) ∈ U L K := Submonoid.subset_closure ⟨x, h, rfl⟩
theorem unipotent_group_induction {P : sq_matrix n K → Prop} (h1 : P 1) (h2 : ∀ x, IsNilpotent (ad L K x) → P (exp (ad L K x)))
    (h3 : ∀ a b, a ∈ U L K → b ∈ U L K → P a → P b → P (a * b)) (h : u ∈ U L K) : P u :=
  Submonoid.closure_induction (fun _ ⟨x, a, e⟩ => e ▸ h2 x a) h1 h3 h
theorem unipotent_has_inverse (h : u ∈ U L K) : ∃ v ∈ U L K, u * v = 1 :=
  unipotent_group_induction (P := fun u => ∃ v ∈ U L K, u * v = 1) ⟨1, one_mem _, mul_one _⟩ (fun x a => ⟨_, exp_ad_in_unipotent_group (x := -x) (by
    rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]; exact a.neg), by rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]; exact a.exp_mul_exp_neg_self⟩) (fun a b _ _ ⟨v, m, e⟩ ⟨w, m', e'⟩ =>
    ⟨w * v, mul_mem m' m, by rw [mul_assoc, ← mul_assoc b, e', one_mul, e]⟩) h
theorem unipotent_left_division (h : u ∈ U L K) (h' : g * u ∈ U L K) : g ∈ U L K :=
  let ⟨v, m, e⟩ := unipotent_has_inverse h; by simpa only [mul_assoc, e, mul_one] using mul_mem h' m
theorem unipotent_map_ring_hom_adic_approximation_submonoids_3 (f : K →+* K') (h : u ∈ U L K) : u.map f ∈ U L K' :=
  unipotent_group_induction (P := fun u => f.mapMatrix u ∈ U L K') (by rw [map_one]; exact one_mem _) (fun x a => by
    have b := a.map f.mapMatrix
    rw [a.map_exp]
    rw [f.mapMatrix_apply, map_ad_map] at b ⊢
    exact exp_ad_in_unipotent_group b) (fun _ _ _ _ a b => by rw [map_mul]; exact mul_mem a b) h
theorem intertwining_unipotent_transfer {W : Matrix (Fin m) (Fin n) K} {f : vec_2 n K → vec_2 m K} (e : ∀ x, IsNilpotent (ad L K x) →
    IsNilpotent (ad L' K (f x)) ∧ W * ad L K x = ad L' K (f x) * W) (h : u ∈ U L K) : ∃ v ∈ U L' K, W * u = v * W :=
  unipotent_group_induction (P := fun u => ∃ v ∈ U L' K, W * u = v * W) ⟨1, one_mem _, by simp⟩ (fun x a => ⟨_, exp_ad_in_unipotent_group (e x a).1,
    matrix_intertwines_exp a (e x a).1 (e x a).2⟩) (fun a b _ _ ⟨v, m, e⟩ ⟨w, m', e'⟩ => ⟨v * w, mul_mem m m', by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, e', Matrix.mul_assoc]⟩) h
theorem intertwining_unipotent_via_split_surjection {W : Matrix (Fin m) (Fin n) K} {S : Matrix (Fin n) (Fin m) K} (i : W * S = 1)
    (e : ∀ x, W * ad L K x = ad L' K (W *ᵥ x) * W) (h : u ∈ U L K) : ∃ v ∈ U L' K, W * u = v * W :=
  intertwining_unipotent_transfer (fun x ⟨k, a⟩ => ⟨⟨k, by
    rw [← Matrix.mul_one (_ ^ k), ← i, ← Matrix.mul_assoc, ← intertwining_matrix_power (e x), a, Matrix.mul_zero, Matrix.zero_mul]⟩, e x⟩) h
theorem central_idempotent_commutes_with_unit (c : ε ∈ compose_single L K) (h : u ∈ U L K) : ε * u = u * ε :=
  unipotent_group_induction (P := fun u => ε * u = u * ε) (by simp) (fun x a => matrix_intertwines_exp a a (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c x))
    (fun a b _ _ e e' => by rw [← mul_assoc, e, mul_assoc, e', mul_assoc]) h
theorem idempotent_unit_decomposition (c : ε ∈ compose_single L K) (i : ε * ε = ε) (h : u ∈ U L K) : ∃ v ∈ U L K, ε * v = ε * u ∧ (1 - ε) * v = 1 - ε :=
  unipotent_group_induction (P := fun u => ∃ v ∈ U L K, ε * v = ε * u ∧ (1 - ε) * v = 1 - ε) ⟨1, one_mem _, rfl, mul_one _⟩ (fun x a => by
    have b : IsNilpotent (ad L K (ε *ᵥ x)) := by rw [ad_embed_eq_mapMatrix c]; exact Commute.isNilpotent_mul_left (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c x) a
    refine ⟨_, exp_ad_in_unipotent_group b, (matrix_intertwines_exp b a ?_).trans (central_idempotent_commutes_with_unit c (exp_ad_in_unipotent_group a)).symm, (matrix_intertwines_exp b .zero ?_).trans (by rw [exp_zero, one_mul])⟩
    · rw [ad_embed_eq_mapMatrix c, ← mul_assoc, i, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c]
    · rw [ad_embed_eq_mapMatrix c, ← mul_assoc, sub_mul, i, one_mul, sub_self, zero_mul, zero_mul])
    (fun a b m _ ⟨v, v1, v2, v3⟩ ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ => ⟨v * w, mul_mem v1 w_of_EE_identity, by
      rw [← mul_assoc, v2, central_idempotent_commutes_with_unit c m, mul_assoc, w_of_WEx_identity, ← mul_assoc, ← central_idempotent_commutes_with_unit c m, mul_assoc], by rw [← mul_assoc, v3, W_cubed_zero]⟩) h

theorem det_nonzero_over_Q_implies_K (h : (transpose_relation L ℚ).det ≠ 0) : (transpose_relation L K).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (transpose_relation L S).det = ((transpose_relation L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation L ℤ)).symm
  rw [e] at h ⊢
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 h)
theorem ad_surjective (h : (transpose_relation L ℚ).det ≠ 0) {δ : sq_matrix n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  have u := (det_nonzero_over_Q_implies_K (K := K) h).isUnit
  let φ : vec_2 n K →ₗ[K] K := traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L K
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ transpose_relation L K *ᵥ y = (ad L K x * δ).trace := ⟨(transpose_relation L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, _root_.map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (almost_complex_lattice_automorphic.L.matrix_bilinear_form_injective fun a b => ?_)⟩
  have := e (ad L K b *ᵥ a)
  rw [almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, d, almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm

theorem finite_selection_bound (h : (transpose_relation L ℚ).det ≠ 0) (h' : (transpose_relation L' ℚ).det ≠ 0) {E : Matrix (Fin m) (Fin n) K} (r : E.rank = m)
    (e : ∀ x, E * ad L K x = ad L' K (E *ᵥ x) * E) : ∃ S : Matrix (Fin n) (Fin m) K, E * S = 1 ∧
      (∀ x, ad L K x * S = S * ad L' K (E *ᵥ x)) ∧ ∀ a, ad L K (S *ᵥ a) = S * ad L' K a * E := by
  have u := (det_nonzero_over_Q_implies_K (K := K) h).isUnit
  have u' := (isUnit_iff_isUnit_det _).2 (det_nonzero_over_Q_implies_K (K := K) h').isUnit
  have sj : Function.Surjective E.mulVec := (LinearMap.range_eq_top (f := E.mulVecLin)).1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun K).symm))
  obtain ⟨S, hS⟩ : ∃ S, transpose_relation L K * S = Eᵀ * transpose_relation L' K := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  have a1 : ∀ x, ad L K x * S = S * ad L' K (E *ᵥ x) := fun x => by
    rw [← nonsing_inv_mul_cancel_left _ (ad L K x * S) u, ← nonsing_inv_mul_cancel_left _ (S * _) u, ← Matrix.mul_assoc (transpose_relation L K),
      ← Matrix.mul_assoc (transpose_relation L K), hS, ← neg_neg (transpose_relation L K * _), ← almost_complex_lattice_automorphic.L.ad_transpose_anti_commute, Matrix.neg_mul, Matrix.mul_assoc (ad L K x)ᵀ, hS,
      ← Matrix.mul_assoc (ad L K x)ᵀ, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc Eᵀ, almost_complex_lattice_automorphic.L.ad_transpose_anti_commute, Matrix.mul_neg Eᵀ, neg_neg,
      Matrix.mul_assoc Eᵀ]
  have a2 : ∀ a, ad L K (S *ᵥ a) = S * ad L' K a * E := fun a => ext_iff_mulVec.2 fun x => by
    rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, a1, ← mulVec_mulVec, almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_neg, ← mulVec_mulVec, ← mulVec_mulVec]
  have c : E * S ∈ compose_single L' K := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun b => by
    obtain ⟨x, rfl⟩ := sj b
    rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
  refine ⟨S, u'.mul_left_cancel (almost_complex_lattice_automorphic.L.matrix_bilinear_form_injective fun b a => ?_), a1, a2⟩
  obtain ⟨x, rfl⟩ := sj b
  have k := almost_complex_lattice_automorphic.L.ad_trace_bilinear_form (L := L) x (S *ᵥ a)
  rw [mulVec_mulVec, hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, a2, ← Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc E, ← ad_embed_eq_mapMatrix c, ← almost_complex_lattice_automorphic.L.ad_trace_bilinear_form] at k
  rw [mul_one, k, mulVec_mulVec]

omit [CharZero K] in
theorem aeval_eigenvalue_action {μ : K} {v : vec_2 n K} (h : s *ᵥ v = μ • v) (P : Polynomial K) : Polynomial.aeval s P *ᵥ v = P.eval μ • v := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Polynomial.eval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  | add p q a b => rw [map_add, add_mulVec, a, b, Polynomial.eval_add, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, h, mulVec_smul, e,
      Polynomial.eval_mul_X, mul_smul, smul_comm]
def set_indicator_representation (s : sq_matrix n K) : Set K := {μ | ∃ v, v ≠ 0 ∧ s *ᵥ v = μ • v}
omit [CharZero K] in
theorem spectrum_is_finite : (set_indicator_representation s).Finite := (Module.End.finite_hasEigenvalue s.mulVecLin).subset fun _ ⟨_, a, b⟩ =>
  Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, a⟩
abbrev cyclic_vector_property_cartan_subalgebra_spectral (s : sq_matrix n K) : Prop := ⨆ μ, Module.End.eigenspace s.mulVecLin μ = ⊤
omit [CharZero K] in
theorem linear_map_agrees_on_diagonalizable (t : cyclic_vector_property_cartan_subalgebra_spectral s) {W : Type} [AddCommGroup W] [Module K W] {f f' : vec_2 n K →ₗ[K] W}
    (h : ∀ (μ : K) v, v ≠ 0 → s *ᵥ v = μ • v → f v = f' v) (v : vec_2 n K) : f v = f' v :=
  (show ⊤ ≤ LinearMap.eqLocus f f' from t.ge.trans (iSup_le fun μ v m => by
    by_cases z : v = 0
    exacts [z ▸ zero_mem _, h μ v z (Module.End.mem_eigenspace_iff.1 m)])) Submodule.mem_top
omit [CharZero K] in
theorem matrix_equal_on_diagonalizable_eigenvectors (t : cyclic_vector_property_cartan_subalgebra_spectral s) {A B : sq_matrix n K} (h : ∀ (μ : K) v, v ≠ 0 → s *ᵥ v = μ • v → A *ᵥ v = B *ᵥ v) : A = B :=
  ext_iff_mulVec.2 (linear_map_agrees_on_diagonalizable t (f := A.mulVecLin) (f' := B.mulVecLin) h)

theorem std_unit_group_bound {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} (σ : algebraic_group_decomposition.Std H) (Ψ) : algebraic_group_decomposition.U H (⊤ : Subring K) Ψ ≤ U H.L K := by
  refine Submonoid.closure_le.2 ?_
  · rintro _ ⟨i, o, -, a, -, rfl⟩
    have c : ad H.L K (a • Pi.single i 1) ^ 3 = 0 := by
      rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, (σ.h_mu_property le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).uniform_ball i o, smul_zero]
    refine Set.mem_of_eq_of_mem ?_ (exp_ad_in_unipotent_group ⟨3, c⟩)
    rw [exp_eq_sum c, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, algebraic_group_decomposition.x, Ring.inverse_eq_inv, mul_smul, ← smul_pow]
    simp [Finset.sum_range_succ, ← Rat.cast_smul_eq_qsmul K]

variable [IsAlgClosed K] (matrix_block_embedding : combined_implications) (hk : (transpose_relation L ℚ).det ≠ 0)
include matrix_block_embedding hk
theorem tor (a : parabolic_automorphism_structure L s) (t : cyclic_vector_property_cartan_subalgebra_spectral s) (φ : K → ℤ) (hφ : ∀ μ ∈ set_indicator_representation s, ∀ ν ∈ set_indicator_representation s, φ (μ * ν) = φ μ + φ ν) {z : K} (z0 : z ≠ 0) :
    ∃ τ ∈ U L K, ∀ (μ : K) v, s *ᵥ v = μ • v → τ *ᵥ v = z ^ φ μ • v := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : sq_matrix n K, ∀ (μ : K) v, s *ᵥ v = μ • v → δ *ᵥ v = (φ μ : K) • v := ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (aeval_eigenvalue_action h (Lagrange.interpolate (spectrum_is_finite (s := s)).toFinset id fun μ => (φ μ : K))).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (spectrum_is_finite.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨y, rfl⟩ := ad_surjective hk (δ := δ) (linear_map_agrees_on_diagonalizable t (f := almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L K ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L K) fun μ v o h => matrix_equal_on_diagonalizable_eigenvectors t fun ν w o' h' => by
      show ad L K (δ *ᵥ v) *ᵥ w = (δ * ad L K v - ad L K v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a.commutator_x, h, h', almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, mul_smul]), hφ μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  obtain ⟨c, c0, hc⟩ := matrix_block_embedding n L hk
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z c0
  obtain ⟨τ, m, hτ⟩ := hc K y r (ne_zero_pow c0.ne' z0) ⟨(spectrum_is_finite (s := s)).toFinset.image φ, matrix_equal_on_diagonalizable_eigenvectors t fun μ v o h => by
    rw [← Polynomial.aeval_map_algebraMap K, aeval_eigenvalue_action (hδ μ v h), zero_mulVec, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_image_of_mem φ (spectrum_is_finite.mem_toFinset.2 ⟨v, o, h⟩)) (by simp), zero_smul]⟩
  exact ⟨τ, m, fun μ v h => by rw [hτ v _ (hδ μ v h), _root_.zpow_mul, _root_.zpow_natCast]⟩

theorem of_card_le_r (a : parabolic_automorphism_structure L s) (t : cyclic_vector_property_cartan_subalgebra_spectral s) (Γ : Subgroup Kˣ) [IsMulTorsionFree Γ] (h : ∀ μ ∈ set_indicator_representation s, ∃ γ : Γ, γ.1.1 = μ) : s ∈ U L K := by
  classical
  let w : Additive Γ → K := fun γ => γ.toMul.1.1
  have nat_log_eval : Function.Injective w := fun _ _ e => Additive.toMul.injective (Subtype.ext (Units.ext e))
  let M := Submodule.span ℤ (w ⁻¹' set_indicator_representation s)
  haveI : Module.Finite ℤ M := .span_of_finite ℤ (spectrum_is_finite.preimage nat_log_eval.injOn)
  have b := Module.Free.chooseBasis ℤ M
  have e : ∀ j (x : M), Function.extend (fun x : M => w x) (b.coord j) 0 (w x) = b.coord j x := fun j =>
    (nat_log_eval.comp Subtype.val_injective).extend_apply _ _
  have k : ∀ μ ∈ set_indicator_representation s, ∃ x : M, w x = μ := fun μ m => let ⟨γ, e⟩ := h μ m
    ⟨⟨.ofMul γ, Submodule.subset_span (show w (.ofMul γ) ∈ set_indicator_representation s from Set.mem_of_eq_of_mem e m)⟩, e⟩
  have l : ∀ T : Finset _, ∃ τ ∈ U L K, ∀ (x : M) v, s *ᵥ v = w x • v → τ *ᵥ v = w (∑ j ∈ T, b.repr x j • b j : M) • v := fun T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, fun x v _ => (one_mulVec v).trans (one_smul K v).symm⟩
    | cons j T m ih =>
      obtain ⟨τ, t1, t2⟩ := ih
      obtain ⟨τ', sum_bounded_by_next_growth, opaque_implication_3⟩ := tor matrix_block_embedding hk a t (Function.extend (fun x : M => w x) (b.coord j) 0) (fun μ m ν m' => by
        obtain ⟨x, rfl⟩ := k μ m
        obtain ⟨y, rfl⟩ := k ν m'
        rw [e, e, ← map_add, ← e]
        rfl) (z := w (b j)) (Units.ne_zero _)
      refine ⟨τ * τ', mul_mem t1 sum_bounded_by_next_growth, fun x v o => ?_⟩
      rw [← mulVec_mulVec, opaque_implication_3 _ v o, mulVec_smul, t2 x v o, e, smul_smul, Finset.sum_cons]
      exact congrArg (fun c => (c * _) • v) (Units.val_zpow_eq_zpow_val _ _).symm
  obtain ⟨τ, m, hτ⟩ := l Finset.univ
  rwa [matrix_equal_on_diagonalizable_eigenvectors t (A := s) (B := τ) fun μ v o c => by
    obtain ⟨x, rfl⟩ := k μ ⟨v, o, c⟩
    rw [hτ x v c, b.sum_repr, c]]

omit hk in
theorem g_le_b {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} (σ : algebraic_group_decomposition.Std H) : algebraic_group_decomposition.G H ⊤ (⊤ : Subring K) ≤ U H.L K := by
  refine sup_le (Submonoid.closure_le.2 ?_) (std_unit_group_bound σ _)
  · rintro _ ⟨ν, z, -, -, rfl⟩
    have nat_log_eval : Function.Injective fun k : ℤ => (2 : K) ^ k := fun a b e => zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)
      (Rat.cast_injective (α := K) (by simpa using e))
    have d : ∀ (z : Kˣ) i, H.nat_poly_bound_growth_bound_predicates ν z *ᵥ Pi.single i 1 = z.1 ^ (H.wt i ⬝ᵥ ν) • (Pi.single i 1 : vec_2 n K) := fun z i => by
      rw [frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_mulVec_single, ← Pi.single_smul', Units.val_zpow_eq_zpow_val, smul_eq_mul]
    have k : ∀ μ ∈ set_indicator_representation (H.nat_poly_bound_growth_bound_predicates ν (Units.mk0 (2 : K) two_ne_zero)), ∃ k : ℤ, (2 : K) ^ k = μ := fun μ ⟨v, o, e⟩ =>
      let ⟨i, c⟩ := Function.ne_iff.1 o
      ⟨_, (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : K) two_ne_zero) _).symm.trans
        (mul_right_cancel₀ c ((mulVec_diagonal _ _ i).symm.trans (congrFun e i)))⟩
    obtain ⟨τ, m, hτ⟩ := tor matrix_block_embedding σ.transpose_relation (algebraic_group_decomposition.group_element_property_algebraic_group_decomposition ν (Units.mk0 (2 : K) two_ne_zero)) (eq_top_iff.2 ((Pi.basisFun K _).span_eq.ge.trans
      (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        rw [Pi.basisFun_apply]
        exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (d _ i))))))
      (Function.extend (fun k : ℤ => (2 : K) ^ k) id 0) (fun μ m ν m' => by
        obtain ⟨a, rfl⟩ := k μ m
        obtain ⟨b, rfl⟩ := k ν m'
        rw [← zpow_add₀ two_ne_zero, nat_log_eval.extend_apply, nat_log_eval.extend_apply, nat_log_eval.extend_apply]
        rfl) z.ne_zero
    rwa [ext_of_mulVec_single (M := H.nat_poly_bound_growth_bound_predicates ν z) (N := τ) fun i => by rw [hτ _ _ (d _ i), d, Units.val_mk0, nat_log_eval.extend_apply]; rfl]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
