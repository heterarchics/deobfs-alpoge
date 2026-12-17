import Proofs.exp_nilpotent_commutator
import Proofs.galois_valuation_ring
import Proofs.integral_unit_mod_three
import Proofs.admissible_ring_torsion
import Proofs.integral_valuation_subring_2
import Proofs.gauss_sum_transcendence_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.X
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (multiplier_structure Eqv map_int_to_rat le_pow_base_bound)
open dense_subfield_structure_def (growth_bound_structure invertible_map)
variable {n m r : ℕ} {L : structure_alt_jac n} {O : Subring ℂ}

theorem eval_grid_pair {ι κ R : Type} {A B : Matrix ι κ R} (h : A = B) (i j) : A i j = B i j := h ▸ rfl
theorem cast_hom_composition (x : vec_2 n ℚ) : unit_conjugate (int_to_rat_coe x) = Rat.castHom ℂ ∘ x := funext fun _ => Complex.ofReal_ratCast _
theorem map_submodule_by_linear {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : vec_2 n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem good_filter {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : vec_2 n R) : ad L S (f ∘ x) = (ad L R x).map f :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem logHeight_scales_by_degree {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {L' : structure_alt_jac m} {A : Matrix (Fin m) (Fin n) R}
    (h : ∀ x, A * ad L R x = ad L' R (A *ᵥ x) * A) (x) : A.map f * ad L S x = ad L' S (A.map f *ᵥ x) * A.map f := by
  rw [pi_eq_sum_univ' x]
  simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show Pi.single i 1 = f ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply], map_submodule_by_linear, good_filter, good_filter, ← Matrix.map_mul, h, Matrix.map_mul]
theorem commute_int_cast_ad {R : Type} [CommRing R] {z : sq_matrix n ℤ} (h : ∀ x, z * ad L ℤ x = ad L ℤ x * z) (x) : Commute (z.map (Int.cast : ℤ → R)) (ad L R x) :=
  .sum_right _ _ _ fun i _ => (Commute.map (show z * L.c i = L.c i * z by simpa [ad, Pi.single_apply, show (Int.cast : ℤ → ℤ) = id from rfl] using h (Pi.single i 1))
    (Int.castRingHom R).mapMatrix).smul_right _
theorem ad_entries_in_subring_adic_matrix_approximation {x : vec_2 n ℂ} (h : ∀ i, x i ∈ O) : ad L ℂ x ∈ O.matrix := sum_mem fun i _ => submatrix_2 (h i) fun _ _ => intCast_mem O _
theorem matrix_mul_entries_in_subring_adic_matrix_approximation {ι κ μ : Type} [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (h : ∀ i j, A i j ∈ O) (k : ∀ i j, B i j ∈ O) (i j) :
    (A * B) i j ∈ O := mul_apply (M := A) ▸ sum_mem fun _ _ => mul_mem (h _ _) (k _ _)
theorem co {ι : Type} (e : Module.Basis ι ℂ (vec_2 n ℂ)) {A : sq_matrix n ℂ} {l : ι → ℂ} (h : ∀ i, A *ᵥ e i = l i • e i) {v k} (q : A *ᵥ v = k • v)
    {i} (z : l i ≠ k) : e.repr v i = 0 := by
  classical
  have : e.repr (A *ᵥ v) i = l i * e.repr v i := DFunLike.congr_fun (e.ext (f₁ := e.coord i ∘ₗ A.mulVecLin) (f₂ := l i • e.coord i)
    fun j => by by_cases c : j = i <;> simp [h, c, Finsupp.single_apply]) v
  rw [q, map_smul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left z.symm
theorem nat_poly_bound_growth_bound_predicates {A : Type} [Ring A] [Algebra ℚ A] {x w : A} (h : IsIntegral ℤ x) {d : ℕ} (z : 0 < d) (c : Commute w ((1 + 3 * x) ^ d)) :
    Commute w (1 + 3 * x) := by
  obtain ⟨p, q, e⟩ := h
  haveI := (AdjoinRoot.powerBasis' (q.map (algebraMap ℤ ℚ))).finite
  let φ : AdjoinRoot (p.map (algebraMap ℤ ℚ)) →ₐ[ℚ] A := Ideal.Quotient.liftₐ _ (Polynomial.aeval x) fun f k => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 k
    rw [map_mul, Polynomial.aeval_map_algebraMap, show Polynomial.aeval x p = 0 from e, zero_mul]
  have k : φ (1 + 3 * .root _) = 1 + 3 * x := by
    rw [map_add, map_mul, map_one, map_ofNat, show φ (.root _) = x from Polynomial.aeval_X (R := ℚ) x]
  have := Subalgebra.mem_map.2 ⟨_, galois_descent_framework.nonintegral_valuation.eta_in_adjoin_extension d z _ ⟨p, q, (Polynomial.aeval_map_algebraMap ℚ _ p).symm.trans
    ((AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self)⟩ (fun s => by rw [AdjoinRoot.adjoinRoot_eq_top]; trivial) _, k⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, map_pow, k] at this
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute this c
theorem den {ι : Type} [Fintype ι] {x : ι → ℂ} (h : ∀ i, x i ∈ algebraic_closure_Q_in_C) : ∃ (K : filtration_structure_filtration_weight_decomposition) (N : ℕ), FiniteDimensional ℚ K ∧ 0 < N ∧
    ∀ i, x i ∈ K ∧ IsIntegral ℤ (N * x i) := by
  classical
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := .range x) (by rintro _ ⟨i, rfl⟩; exact h i)
  have m := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (f := x) i)
  obtain ⟨y, z, k⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun i => (⟨_, m i⟩ : IntermediateField.adjoin ℚ (.range x)))
  refine ⟨_, y.natAbs ^ 2, this, pow_pos (Int.natAbs_pos.2 z) 2, fun i => ⟨m i, ?_⟩⟩
  rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, sq, Int.cast_mul, mul_assoc]
  exact (isIntegral_intCast y).mul (by simpa using map_isIntegral_int (IntermediateField.val _) (k _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
theorem invariance_under_quotient (z : r ≠ 0) {x : ℂ} : x ∈ growth_bound_structure ℂ r ↔ ∀ V : ValuationSubring ℂ, (r : ℂ)⁻¹ ∈ V → x ∈ V := by
  have z' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨fun ⟨k, h⟩ V i => by simpa [z] using mul_mem (pow_mem i k) (dense_subfield_structure_def.integral_in_valuation_subring V h), fun h => ?_⟩
  letI := (IsLocalization.Away.lift (S := Localization.Away (r : ℤ)) (r : ℤ) (g := algebraMap ℤ ℂ) (by simpa using z)).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Localization.Away (r : ℤ)) (A := ℂ) (RingHom.ext_int _ _)
  obtain ⟨⟨_, k, rfl⟩, q⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (.powers (r : ℤ)) x
    (cell_lifting_data.T.integral_criterion_via_valuation_subrings_valuation_galois_descent (R := Localization.Away (r : ℤ)) fun V i => h V (by
      have := congrArg (algebraMap _ ℂ) (IsLocalization.Away.mul_invSelf (S := Localization.Away (r : ℤ)) (r : ℤ))
      rw [map_mul, map_one, eq_intCast, map_intCast, Int.cast_natCast] at this
      exact eq_inv_of_mul_eq_one_right this ▸ i _))
  exact ⟨k, by simpa [Submonoid.smul_def] using q⟩
theorem matrix_coeff_in_valuation_subring {D : data_bundle_almost_complex_lattice_automorphic} {j α} (h : multiplier_structure D D (r ^ j) α) (i k) : le_pow_base_bound α i k ∈ growth_bound_structure ℂ r := let ⟨_, _, _, _, q⟩ := h.2.2; ⟨j, by
  convert isIntegral_intCast (B := ℂ) (((r ^ j : ℕ) * α i k).num) using 1
  rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (q i k).1]; simp⟩
theorem sl2_entries_valuation_bound (V : ValuationSubring ℂ) {N : ℕ} {a b c d : ℂ} (e : a * d - b * c = 1) (h : ∀ i j, N ^ 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function a b c d i j ∈ V) :
    N * a ∈ V ∧ N * b ∈ V ∧ N * c ∈ V ∧ N * d ∈ V ∧ (a ≠ 0 ∧ N / a ∈ V ∨ c ≠ 0 ∧ N / c ∈ V) := by
  have s : ∀ x : ℂ, N ^ 2 * x ^ 2 ∈ V → N * x ∈ V := fun x q => (V.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1
    (by rwa [← map_pow, mul_pow, V.valuation_le_one_iff]))
  have p := s b (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function] using h 0 2)
  have q := s d (h 2 2)
  refine ⟨s a (h 0 0), p, s c (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function] using h 2 0), q, (le_total (V.valuation c) (V.valuation a)).imp (fun l => ?_) fun l => ?_⟩ <;>
    obtain ⟨t, rfl⟩ := (V.valuation_le_iff _ _).1 l
  · have z : a ≠ 0 := fun z => by simp [z] at e
    exact ⟨z, by convert sub_mem q (mul_mem p t.2) using 1; field_simp; linear_combination -N * e⟩
  · have z : c ≠ 0 := fun z => by simp [z] at e
    exact ⟨z, by convert sub_mem (mul_mem q t.2) p using 1; field_simp; linear_combination -N * e⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} (ρ : triangular_group_structure D 𝔱)
abbrev omega_matrix_def : sq_matrix D.n ℂ := ρ.ω.map Int.cast
structure auxiliary_element_data where
  P : Fin ρ.r → Matrix (Fin D.n) (Fin 3) ℂ
  Q : Fin ρ.r → Matrix (Fin 3) (Fin D.n) ℂ
  alg : ∀ σ i j, P σ i j ∈ algebraic_closure_Q_in_C ∧ Q σ j i ∈ algebraic_closure_Q_in_C
  of_symm_c : ∑ σ, P σ * Q σ = 1
  qp : ∀ σ τ, Q σ * P τ = if σ = τ then 1 else 0
  commutator_x : ∀ σ τ x, ad D.L ℂ (P σ *ᵥ x) * P τ = if σ = τ then P τ * a_le_t_minus_invR_times_J_general x else 0
  om : ∀ σ, omega_matrix_def ρ * P σ = ρ.a σ • P σ
  tor : ∀ σ, (P σ).col 1 ∈ cons_bit 𝔱
theorem quasi_ordinary_structure_exists : Nonempty (auxiliary_element_data ρ) := by
  have o := ρ.exists_commute.2.2
  have c : ∀ x j, omega_matrix_def ρ *ᵥ ad D.L ℂ x *ᵥ ρ.e j = ρ.a j.1 • ad D.L ℂ x *ᵥ ρ.e j := fun x j => by
    rw [mulVec_mulVec, (commute_int_cast_ad ρ.exists_commute.2.1 x).eq, ← mulVec_mulVec, o, mulVec_smul]
  have c0 : ∀ i j, i.1 ≠ j.1 → ad D.L ℂ (ρ.e i) *ᵥ ρ.e j = 0 := fun i j z => by
    have := c (ρ.e j) i
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, smul_neg, neg_inj, c, ← sub_eq_zero, ← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left fun q => z (ρ.exists_commute.1 (sub_eq_zero.1 q)).symm
  have w_is_grade_zero : ∀ σ, ad D.L ℂ (ρ.e (σ, 1)) *ᵥ ρ.e (σ, 0) = ρ.e (σ, 0) := fun σ => by simp [ρ.wt]
  have w_of_WEx_identity : ∀ σ, ad D.L ℂ (ρ.e (σ, 1)) *ᵥ ρ.e (σ, 2) = -ρ.e (σ, 2) := fun σ => by simp [ρ.wt]; module
  have al : ∀ i j, ρ.e i j ∈ algebraic_closure_Q_in_C := fun i j => mem_algebraicClosure_iff.2 (ρ.alg i j)
  choose μ μ1 mu_is_nonzero μ2 using fun σ => show ∃ μ ∈ algebraic_closure_Q_in_C, μ ≠ 0 ∧ ad D.L ℂ (ρ.e (σ, 0)) *ᵥ ρ.e (σ, 2) = μ • ρ.e (σ, 1) by
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, ad D.L ℂ (ρ.e (σ, 0)) *ᵥ ρ.e (σ, 2) = μ • ρ.e (σ, 1) := ⟨ρ.e.repr _ (σ, 1), ρ.e.ext_elem fun ⟨τ, i⟩ => by
      obtain rfl | z := eq_or_ne τ σ
      · obtain rfl | z := eq_or_ne i 1
        · simp; rfl
        rw [co ρ.e (ρ.wt τ) (k := 0) (by rw [twisted_discriminant, w_is_grade_zero, w_of_WEx_identity, mulVec_neg, add_neg_cancel, zero_smul]) (by
          fin_cases i <;> simp at z ⊢; norm_num)]
        simp [z]
      · rw [co ρ.e o (c _ _) (ρ.exists_commute.1.ne z)]; simp [z]⟩
    obtain ⟨k, z⟩ := Function.ne_iff.1 (ρ.e.ne_zero (σ, 1))
    refine ⟨μ, (eq_div_iff z).2 (congrFun q k).symm ▸ div_mem (sum_mem (t := .univ) fun j _ => algebraic_closure_Q_in_C.mul_mem (ad_entries_in_subring_adic_matrix_approximation (L := D.L) (O := algebraic_closure_Q_in_C.toSubring)
      (al (σ, 0)) k j) (al (σ, 2) j))
      (al _ k), fun m => ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero _ fun y => ?_)), q⟩
    rw [dotProduct_comm, dot_product_symmetry, ← ρ.e.sum_repr y, mulVec_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun ⟨τ, i⟩ _ => ?_
    rw [mulVec_smul, dotProduct_smul, ← w_is_grade_zero, ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, ad_skew_orthogonality, neg_neg]
    obtain rfl | z := eq_or_ne σ τ
    · fin_cases i
      · simp [ad_self_zero]
      · simp [ad_antisymmetric_simultaneous_diagonalization_lie (ρ.e (σ, 0)), mulVec_neg, ← ad_skew_orthogonality, ad_self_zero, -neg_eq_zero, -mulVec_mulVec]
      · simp [q, m]
    · simp [c0 (σ, 0) (τ, i) z]
  obtain ⟨e, s, he, s0, s1, s2, cancellation_mod_three⟩ : ∃ (e : Module.Basis (Fin ρ.r × Fin 3) ℂ _) (s : _ → ℂ), (∀ i, e i = s i • ρ.e i) ∧ (∀ σ, s (σ, 0) = 1) ∧
      (∀ σ, s (σ, 1) = 1) ∧ (∀ σ, s (σ, 2) * μ σ = 2) ∧ ∀ i, s i ∈ algebraic_closure_Q_in_C := ⟨_, fun i => if i.2 = 2 then 2 / μ i.1 else 1,
    Module.Basis.isUnitSMul_apply fun i => by split_ifs <;> simp [mu_is_nonzero], by simp, by simp, by simp [mu_is_nonzero], fun i => by
      dsimp only; split_ifs; exacts [div_mem (ofNat_mem _ 2) (μ1 _), one_mem _]⟩
  have b := (Pi.basisFun ℂ _).toMatrix_mul_toMatrix_flip e
  have b' := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have hb : ∀ i j, (Pi.basisFun ℂ _).toMatrix e i j = e j i := fun _ _ => rfl
  generalize (Pi.basisFun ℂ _).toMatrix e = B, e.toMatrix (Pi.basisFun ℂ _) = C at b b' hb
  have trace_of_triple_product : ∀ i j, B i j ∈ algebraic_closure_Q_in_C := fun i j => by rw [hb, he]; exact mul_mem (cancellation_mod_three _) (al _ _)
  obtain ⟨π, p⟩ := (Algebra.linearMap algebraic_closure_Q_in_C ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have : B * C.map (fun x => (π x).1) = 1 := Matrix.ext fun i j => by
    have := congrArg (fun x => (π x).1) (show ∑ k, (⟨_, trace_of_triple_product i k⟩ : algebraic_closure_Q_in_C) • C k j = algebraMap algebraic_closure_Q_in_C ℂ ((1 : sq_matrix _ algebraic_closure_Q_in_C) i j) from
      (eval_grid_pair b i j).trans (by simp [one_apply, apply_ite]))
    simp only [show ∀ x : algebraic_closure_Q_in_C, π (algebraMap algebraic_closure_Q_in_C ℂ x) = x from LinearMap.congr_fun p] at this
    simpa [mul_apply, one_apply, apply_ite Subtype.val] using this
  replace this : C = C.map fun x => (π x).1 := by simpa [← Matrix.mul_assoc, b'] using congrArg (C * ·) this.symm
  have v : ∀ σ x, B.submatrix id (σ, ·) *ᵥ x = ∑ j, x j • e (σ, j) := fun σ x => funext fun i => by
    simp [mulVec, dotProduct, hb, mul_comm]
  refine ⟨fun σ => B.submatrix id (σ, ·), fun σ => C.submatrix (σ, ·) id, fun σ i j => ⟨trace_of_triple_product _ _, Set.mem_of_eq_of_mem (eval_grid_pair this _ _) (π _).2⟩,
    Matrix.ext fun i j => ?_, fun σ τ => Matrix.ext fun i j => (eval_grid_pair b' (σ, i) (τ, j)).trans ?_, fun σ τ x => mulVec_injective
      (funext fun y => ?_), fun σ => mulVec_injective (funext fun y => ?_), fun σ => ?_⟩
  · simp [← b, Matrix.sum_apply, mul_apply, Fintype.sum_prod_type]
  · split_ifs with q <;> simp [q, one_apply]
  · rw [← mulVec_mulVec, v, v]
    split_ifs with q
    · subst q
      simp only [← mulVec_mulVec, v, sl2_triple_vector_action, Fin.sum_univ_three, he, s0, s1, one_smul, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, mulVec_add, smul_mulVec,
        mulVec_smul, ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie (ρ.e (σ, 0)) (ρ.e (σ, 1)), ad_antisymmetric_simultaneous_diagonalization_lie (ρ.e (σ, 2)) (ρ.e (σ, 1)), ad_antisymmetric_simultaneous_diagonalization_lie (ρ.e (σ, 2)) (ρ.e (σ, 0)), w_is_grade_zero, w_of_WEx_identity, μ2]
      simp only [cons_val, cons_val_zero, cons_val_one, ← s2 σ]
      module
    · simp [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, he, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, c0 (σ, _) (τ, _) q]
  · rw [← mulVec_mulVec]; simp [v, smul_mulVec, mulVec_sum, mulVec_smul, he, o, Finset.smul_sum, smul_comm (ρ.a σ)]
  · convert ρ.tor σ using 1
    exact funext fun i => by simp [hb, he, s1]

namespace auxiliary_element_data
variable {ρ} (t : auxiliary_element_data ρ) {z : sq_matrix D.n ℂ}
theorem ext {ι : Type} {A B : Matrix ι (Fin D.n) ℂ} (h : ∀ σ, A * t.P σ = B * t.P σ) : A = B := by
  rw [← A.mul_one, ← B.mul_one, ← t.of_symm_c]; simp only [Matrix.mul_sum, ← Matrix.mul_assoc, h]
theorem q_bracket_bound (σ) : t.Q σ * t.P σ = 1 := (t.qp σ σ).trans (if_pos rfl)
theorem fromBlocks_2 (h : Commute (omega_matrix_def ρ) z) (σ) : z * t.P σ = t.P σ * (t.Q σ * z * t.P σ) := by
  rw [← (z * t.P σ).one_mul, ← t.of_symm_c, Matrix.sum_mul, Finset.sum_eq_single σ (fun τ _ q => ?_) (by simp)]
  · simp only [Matrix.mul_assoc]
  have : t.Q τ * omega_matrix_def ρ = ρ.a τ • t.Q τ := t.ext fun υ => by
    rw [Matrix.mul_assoc, t.om, Matrix.mul_smul, Matrix.smul_mul, t.qp]; split_ifs with c <;> simp [c]
  have : (ρ.a τ - ρ.a σ) • (t.Q τ * (z * t.P σ)) = 0 := by
    rw [sub_smul, ← Matrix.smul_mul, ← this, Matrix.mul_assoc, ← Matrix.mul_assoc _ z, h.eq, Matrix.mul_assoc z, t.om]; simp
  rw [Matrix.mul_assoc, (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (ρ.exists_commute.1.ne q)), Matrix.mul_zero]
theorem inj {σ} {ι : Type} {A B : Matrix (Fin 3) ι ℂ} (h : t.P σ * A = t.P σ * B) : A = B := by
  simpa [← Matrix.mul_assoc, t.q_bracket_bound] using congrArg (t.Q σ * ·) h
theorem exists_commute (h : ∀ x, Commute z (ad D.L ℂ x)) (σ) : ∃ l : ℂ, z * t.P σ = l • t.P σ := by
  have c : Commute (omega_matrix_def ρ) z := galois_descent_framework.adjoint_action_invariant_subspace.is_idempotent_adjoint_compatible.special_perm_commutes_with_product (fun x => (commute_int_cast_ad ρ.exists_commute.2.1 x).symm) fun x => (h x).symm
  have b := t.fromBlocks_2 c σ
  generalize t.Q σ * z * t.P σ = M at b
  have q := fun k => eval_grid_pair (show M * a_le_t_minus_invR_times_J_general (Pi.single k 1) = a_le_t_minus_invR_times_J_general (Pi.single k 1) * M from t.inj (σ := σ) (by
    simp only [← Matrix.mul_assoc, ← b, ← (t.commutator_x σ σ _).trans (if_pos rfl)]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← (t.commutator_x σ σ _).trans (if_pos rfl), ← Matrix.mul_assoc, (h _).eq, Matrix.mul_assoc]))
  have a := And.intro (q 1) (q 0)
  simp [a_le_t_minus_invR_times_J_general, mul_apply, Fin.sum_univ_three, Fin.forall_fin_succ, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at a
  refine ⟨M 0 0, b.trans ((congrArg _ (?_ : M = M 0 0 • 1)).trans (by simp))⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind
include t in
theorem mapped_G_satisfies_condition (p : r.Prime) (q : r ≠ 3) {d α} (h : multiplier_structure D D d α) (e : Eqv r 3 α 1) : Commute (omega_matrix_def ρ) (le_pow_base_bound α) := by
  obtain ⟨-, a, β, -, b, b', -⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : (sq_matrix D.n ℂ)ˣ, u = le_pow_base_bound α := ⟨Units.map (Rat.castHom ℂ).mapMatrix.toMonoidHom ⟨α, β, b', b⟩, rfl⟩
  have a : ∀ k : ℕ, parabolic_automorphism_structure D.L (u ^ k).1 := fun k => Nat.rec (fun x => by simp) (fun k i => pow_succ u k ▸ i.mul (hu ▸ invertible_map (Rat.castHom ℂ) a.1)) k
  obtain ⟨i, j, l, c⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (u ^ k).1 * omega_matrix_def ρ * (u ^ k)⁻¹.1) (fun k => by
    intro σ
    obtain ⟨l, c⟩ := t.exists_commute (z := (u ^ k).1 * omega_matrix_def ρ * (u ^ k)⁻¹.1) (fun x => by
      have := (a k).ad_linear_expansion (u ^ k).mul_inv ((u ^ k)⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
      rw [this]
      exact (commute_int_cast_ad ρ.exists_commute.2.1 _).map (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (u ^ k)))) σ
    refine ⟨l, Module.End.hasEigenvalue_of_hasEigenvector (x := ((u ^ k)⁻¹.1 * t.P σ) *ᵥ 1) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => ?_⟩, c.symm⟩
    · rw [toLin'_apply, mulVec_mulVec, ← smul_mulVec, ← Matrix.mul_smul, ← c]; simp only [← Matrix.mul_assoc, Units.inv_mul, one_mul]
    · have := congrArg ((t.Q σ * (u ^ k).1) *ᵥ ·) z
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, mulVec_zero] at this
      rw [Matrix.mul_assoc _ (u ^ k).1, Units.mul_inv, Matrix.mul_one, t.q_bracket_bound, one_mulVec] at this
      exact one_ne_zero this)
    ((Set.Finite.pi' fun σ => (Module.End.finite_hasEigenvalue (toLin' (omega_matrix_def ρ))).image (· • t.P σ)).preimage
      (f := fun (z : sq_matrix D.n ℂ) σ => z * t.P σ) fun _ _ _ _ q => t.ext (congrFun q))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
  replace c : Commute (omega_matrix_def ρ) (u ^ (j + 1)).1 := show _ = _ by
    have := congrArg (fun M => (u ^ i)⁻¹.1 * M * (u ^ (i + j + 1)).1) c
    simpa only [mul_assoc, add_assoc, pow_add u i, Units.val_mul, Units.inv_mul_cancel_left, _root_.mul_inv_rev, Units.inv_mul, mul_one] using this
  obtain ⟨k, A, e⟩ := e
  obtain ⟨s, w⟩ : (3 : ℤ) ∣ (r ^ 2) ^ k - 1 ^ k := .trans (by
    have := mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).1 q.symm
    obtain ⟨s, w | w⟩ : ∃ s : ℤ, r = 3 * s + 1 ∨ r = 3 * s + 2 := ⟨r / 3, by omega⟩
    exacts [⟨3 * s ^ 2 + 2 * s, by rw [w]; ring⟩, ⟨3 * s ^ 2 + 4 * s + 1, by rw [w]; ring⟩]) (sub_dvd_pow_sub_pow _ 1 k)
  have : 1 + 3 * (Int.castRingHom ℂ).mapMatrix (s • 1 + r ^ k • A) = ((r : ℂ) ^ 2) ^ k • le_pow_base_bound α := Matrix.ext fun i j => by
    have e := congrArg (Rat.cast : ℚ → ℂ) (eval_grid_pair e i j)
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [show ∀ B : sq_matrix D.n ℂ, 3 * B = (3 : ℕ) • B from fun B => by simp]
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.smul_apply]
    by_cases c : i = j <;> simp [c, one_apply] at e w ⊢
    exacts [by linear_combination -w - r ^ k * e, by linear_combination -r ^ k * e]
  have c := nat_poly_bound_growth_bound_predicates (w := omega_matrix_def ρ) (map_isIntegral_int ((Int.castRingHom ℂ).mapMatrix (m := Fin D.n)) (Matrix.isIntegral (s • 1 + r ^ k • A))) j.succ_pos (by
    rw [this, smul_pow, ← hu]; exact c.smul_right _)
  rw [this] at c
  exact (Commute.smul_right_iff₀ (by simp [p.ne_zero])).1 c
theorem fiber_set_bounded_dependence_structure (c : Commute (omega_matrix_def ρ) z) (h : parabolic_automorphism_structure D.L z) (u : IsUnit z) (σ) : ∃ a b c d, a * d - b * c = 1 ∧ z * t.P σ = t.P σ * matrix_entrywise_analytic_analytic_matrix_implicit_function a b c d := by
  have b := t.fromBlocks_2 c σ
  generalize t.Q σ * z * t.P σ = M at b
  obtain ⟨a, b', c, d, e, rfl⟩ := ex_in (M := M) (fun x => t.inj (σ := σ) (by
    simp only [← Matrix.mul_assoc, ← b, ← (t.commutator_x σ σ _).trans (if_pos rfl)]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← (t.commutator_x σ σ _).trans (if_pos rfl), ← Matrix.mul_assoc, h, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, b])) fun q => by
    have := congrArg (fun A => (t.Q σ * (z⁻¹ * A)) *ᵥ Pi.single 0 1) b
    simp only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det z).1 u), t.q_bracket_bound] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec, mulVec_single_one M, q] at this
    simpa using congrFun this 0
  exact ⟨a, b', c, d, e, b⟩
end auxiliary_element_data

section
variable {c : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {D₁ : data_bundle_almost_complex_lattice_automorphic} {h_analytic_decomp : nat_le_mul_class D₁.n} {φ z} (f : torus_chart_compatibility c 𝔱 U D₁ h_analytic_decomp φ z)
include f
theorem p_adic_span_submodule (x) : φ.map (Int.cast : ℤ → ℂ) * ad D₁.L ℂ x = ad D.L ℂ (φ.map (Int.cast : ℤ → ℂ) *ᵥ x) * φ.map (Int.cast : ℤ → ℂ) := by
  convert logHeight_scales_by_degree (Rat.castHom ℂ) f.p_lifts_to_ring.1.lie x <;> simp [Function.comp_def]
theorem height_range_card : cons_bit U = LinearMap.range (φ.map (Int.cast : ℤ → ℂ)).mulVecLin := by
  have e : ∀ x, unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat (φ *ᵥ x))) = φ.map (Int.cast : ℤ → ℂ) *ᵥ (Int.castRingHom ℂ ∘ x) := fun x =>
    (funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]).trans (map_submodule_by_linear (Int.castRingHom ℂ) φ x).symm
  refine le_antisymm (Submodule.span_le.2 ?_) ((range_mulVecLin _).trans_le (Submodule.span_le.2 ?_))
  · rintro _ ⟨x, h, rfl⟩
    obtain ⟨d, A, -, p, q, -⟩ := transfer_structure_congruence.exists_common_denominator_for_two_vectors x x
    obtain ⟨y, rfl⟩ := (f.p_lifts_to_ring.2.2 A).1 (q ▸ U.smul_mem _ h)
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 p.ne' : (d : ℂ) ≠ 0)).1 ⟨_, (e y).symm.trans (funext fun i => by simp [q, unit_conjugate, int_to_rat_coe])⟩
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, (f.p_lifts_to_ring.2.2 _).2 ⟨Pi.single i 1, rfl⟩, funext fun j => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]⟩
theorem existence_of_integral_model (first_coord_increases : one_implies_rho) (property_embedding_monotone_in_R : square_root_field_closure_property) (p : r.Prime) (q : r ≠ 3) : ∃ (K : filtration_structure_filtration_weight_decomposition) (d : ℕ), FiniteDimensional ℚ K ∧ 0 < d ∧ ∀ α, power_equivalence_condition D₁ r 3 α →
    ∃ g ∈ height_growth_structure D.L (cons_bit U), g * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) * le_pow_base_bound α ∧ shift_le_out K.toSubring 1 g ∧ shift_le_out (growth_bound_structure ℂ r) d g := by
  obtain ⟨ρ⟩ := first_coord_increases _ _ f.one.1
  obtain ⟨t⟩ := quasi_ordinary_structure_exists ρ
  obtain ⟨K, N, fd, triangular_action_conditions, k⟩ := den (x := fun i : Bool × _ × _ × _ => cond i.1 (t.P i.2.1 i.2.2.1 i.2.2.2) (t.Q i.2.1 i.2.2.2 i.2.2.1))
    (by rintro ⟨_ | _, i⟩; exacts [(t.alg _ _ _).2, (t.alg _ _ _).1])
  obtain ⟨F, adjoin_finite_dim, s⟩ := property_embedding_monotone_in_R K (N * r) fd (mul_pos triangular_action_conditions p.pos)
  have le : K ≤ F := fun x m => s x (pow_mem m 2) fun _ _ => ⟨x, m, rfl⟩
  refine ⟨F, ((D.n.factorial * (N ^ 3) ^ D.n) ^ 4) ^ (Finset.univ : Finset (Fin ρ.r)).card, adjoin_finite_dim, by positivity, fun α ⟨⟨j, h⟩, e⟩ => ?_⟩
  choose a b c d e w using t.fiber_set_bounded_dependence_structure (t.mapped_G_satisfies_condition p q h e) (invertible_map (Rat.castHom ℂ) h.2.1.1) (let ⟨β, _, b, b', _⟩ := h.2.2
    (Units.isUnit ⟨α, β, b', b⟩).map (Rat.castHom ℂ).mapMatrix)
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := multi_component_integrality (L := D.L) (W := cons_bit U) (P := fun σ => φ.map (Int.cast : ℤ → ℂ) * t.P σ) (fun σ τ x => by
    rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← p_adic_span_submodule f, Matrix.mul_assoc, t.commutator_x]; split_ifs <;> simp [Matrix.mul_assoc])
    (fun σ x => height_range_card f ▸ ⟨_, mulVec_mulVec x _ (t.P σ)⟩) e .univ
  have x : ∀ (O : Subring ℂ) (N : ℕ), (∀ σ i j, N * t.P σ i j ∈ O ∧ N * t.Q σ j i ∈ O) → (∀ i j, le_pow_base_bound α i j ∈ O) → ∀ σ,
      (∀ i, (N : ℂ) • ad D.L ℂ ((φ.map (Int.cast : ℤ → ℂ) * t.P σ).col i) ∈ O.matrix) ∧ ∀ i j, N ^ 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function (a σ) (b σ) (c σ) (d σ) i j ∈ O :=
    fun O N u v σ => ⟨fun i => ad_smul_linear_bilinear_symplectic_bounds (N : ℂ) _ ▸ ad_entries_in_subring_adic_matrix_approximation fun j => by
      simpa using matrix_mul_entries_in_subring_adic_matrix_approximation (A := φ.map Int.cast) (B := (N : ℂ) • t.P σ) (fun _ _ => intCast_mem _ _) (fun i j => (u σ i j).1) j i, fun i j => by
      simpa [w, ← Matrix.mul_assoc (t.Q σ) (t.P σ), t.q_bracket_bound, ← mul_assoc, ← sq] using matrix_mul_entries_in_subring_adic_matrix_approximation (A := (N : ℂ) • t.Q σ) (fun i j => (u σ j i).2)
        (matrix_mul_entries_in_subring_adic_matrix_approximation (B := (N : ℂ) • t.P σ) v fun i j => (u σ i j).1) i j⟩
  have y := fun (V : ValuationSubring ℂ) i σ => (x V.toSubring N (fun σ i j => ⟨dense_subfield_structure_def.integral_in_valuation_subring V (k (true, σ, i, j)).2, dense_subfield_structure_def.integral_in_valuation_subring V (k (false, σ, i, j)).2⟩)
    (fun a b => (invariance_under_quotient p.ne_zero).1 (matrix_coeff_in_valuation_subring h a b) V i) σ).imp_right (sl2_entries_valuation_bound V (e σ))
  have u := eta2_over_eta3_cubed F.toSubring 1 fun σ => by
    obtain ⟨x, m⟩ := x K.toSubring 1 (fun σ i j => by simpa using And.intro (k (true, σ, i, j)).1 (k (false, σ, i, j)).1)
      (fun _ _ => SubfieldClass.ratCast_mem K _) σ
    replace m : ∀ (s t : ℚ) i j, s * matrix_entrywise_analytic_analytic_matrix_implicit_function (a σ) (b σ) (c σ) (d σ) i j + t ∈ K := fun s t i j =>
      add_mem (mul_mem (SubfieldClass.ratCast_mem K s) (by simpa using m i j)) (SubfieldClass.ratCast_mem K t)
    have s : ∀ x, x ^ 2 ∈ K → x * a σ ∈ K → x * c σ ∈ K → (1 : ℕ) * x ∈ F.toSubring := fun x x0 x1 c0_prime_bound => mul_mem (natCast_mem _ _) (s x x0 fun V v => by
      have l := fun n : ℕ => (V.valuation_le_one_iff n).2 (natCast_mem V n)
      obtain ⟨v, v'⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_power_ratio_eq_one _ (l N) (l r) (Nat.cast_mul (α := ℂ) N r ▸ v)
      have o : ∀ a : ℂ, N * a ∈ V → a ≠ 0 ∧ N / a ∈ V → V.valuation x = V.valuation (x * a) := fun a i j => by
        simp only [← V.valuation_le_one_iff, map_mul, map_div₀, v, one_mul] at i j
        rw [map_mul, i.antisymm ((div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 j.1))).1 j.2), mul_one]
      obtain ⟨-, y0_in_domain_X, -, one_le_y_x, -, y | y⟩ := y V ((V.valuation_le_one_iff _).1 (by rw [map_inv₀, v', inv_one])) σ
      exacts [⟨_, x1, o _ y0_in_domain_X y⟩, ⟨_, c0_prime_bound, o _ one_le_y_x y⟩])
    have e := e σ
    have a1 := s (a σ) (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function] using m 1 0 0 0) (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function, sq] using m 1 0 0 0) (by convert m (-2⁻¹) 0 1 0 using 1; simp [matrix_entrywise_analytic_analytic_matrix_implicit_function]; ring)
    have c1 := s (c σ) (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function] using m 1 0 2 0) (by convert m (-2⁻¹) 0 1 0 using 1; simp [matrix_entrywise_analytic_analytic_matrix_implicit_function]; ring) (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function, sq] using m 1 0 2 0)
    refine ⟨fun i j l => le (x i j l), a1,
      s _ (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function] using m 1 0 0 2) (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function, mul_comm] using m 1 0 0 1)
        (by convert m 2⁻¹ (-2⁻¹) 1 1 using 1; simp [matrix_entrywise_analytic_analytic_matrix_implicit_function]; linear_combination -2⁻¹ * e), c1,
      s _ (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function] using m 1 0 2 2) (by convert m 2⁻¹ 2⁻¹ 1 1 using 1; simp [matrix_entrywise_analytic_analytic_matrix_implicit_function]; linear_combination 2⁻¹ * e)
        (by simpa [matrix_entrywise_analytic_analytic_matrix_implicit_function, mul_comm] using m 1 0 2 1), (ne_or_eq (a σ) 0).imp (⟨·, by simpa using a1⟩) fun z => ⟨fun z' => ?_, by simpa using c1⟩⟩
    simp [z, z'] at e
  have v : ∀ (A : sq_matrix D.n ℂ) (d : ℕ), 0 < d → (d : ℂ) • A ∈ F.toSubring.matrix → ((1 : ℕ) : ℂ) • A ∈ F.toSubring.matrix := fun A d z m => by
    simpa [smul_smul, z.ne'] using submatrix_2 (F.inv_mem (natCast_mem F d)) m
  exact ⟨g, g1, t.ext fun σ => by simpa [Matrix.mul_assoc, w] using g2 σ, u.imp (v _ _ (by positivity)) (v _ _ (by positivity)),
    fun a b => (invariance_under_quotient p.ne_zero).2 fun V i => (eta2_over_eta3_cubed _ N (y V i)).1 a b, fun a b => (invariance_under_quotient p.ne_zero).2 fun V i => (eta2_over_eta3_cubed _ N (y V i)).2 a b⟩
end
theorem submodule_closing_under_adjoint {U V : nat_le_mul_class n} {W : Submodule ℂ (vec_2 n ℂ)} (h : ∀ v ∈ V, ∀ x ∈ U, unit_conjugate (int_to_rat_coe (ad L ℚ x *ᵥ v)) ∈ W) :
    ∀ v ∈ cons_bit V, ∀ x ∈ cons_bit U, ad L ℂ x *ᵥ v ∈ W := fun v a x b => (Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin)).2 (by
  rintro _ ⟨v, a, rfl⟩
  refine Set.mem_of_eq_of_mem (s := W) (ad_antisymmetric_simultaneous_diagonalization_lie (L := L) x (unit_conjugate (int_to_rat_coe v))) (W.neg_mem ((Submodule.span_le (p := W.comap (ad L ℂ (unit_conjugate (int_to_rat_coe v))).mulVecLin)).2 ?_ b))
  rintro _ ⟨x, b, rfl⟩
  change ad L ℂ (unit_conjugate (int_to_rat_coe v)) *ᵥ unit_conjugate (int_to_rat_coe x) ∈ W
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, cast_hom_composition, cast_hom_composition, good_filter, map_submodule_by_linear, ← cast_hom_composition]; exact neg_mem (h v a x b)) a
theorem fixed_vectors_under_group {U : nat_le_mul_class D.n} {g} (h : g ∈ height_growth_structure D.L (cons_bit U)) : ∀ a ∈ cons_bit (D.exists_commute U), g *ᵥ a = a := fun a m => sub_eq_zero.1
  (gv_minus_v_in_submodule (W' := ⊥) h (by simp) a (submodule_closing_under_adjoint (fun v a x b => by rw [mem_iff_ad_zero.1 a x b]; exact funext fun i => by simp [unit_conjugate, int_to_rat_coe]) a m))
theorem exists_dual_element_for_beta (first_coord_increases : one_implies_rho) (property_embedding_monotone_in_R : square_root_field_closure_property) : integral_matrix_existence_property := by
  intro D c 𝔱 U D₁ h_analytic_decomp φ z r f p q
  obtain ⟨K, d, fd, d0, h⟩ := existence_of_integral_model f first_coord_increases property_embedding_monotone_in_R p q
  refine ⟨K, d, fd, d0, fun α a => ?_⟩
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := h α a
  refine ⟨g, (exists_special_unit_in_adjoin g1).2.2.2, (exists_special_unit_in_adjoin g1).1, (exists_special_unit_in_adjoin g1).2.1.ne_zero, fixed_vectors_under_group g1, g2, fun i j => ⟨by simpa using eta2_over_eta3_cubed.1 i j, ?_⟩⟩
  obtain ⟨k, a⟩ := analytic_zeta_polynomial_dependence_result i j
  obtain ⟨l, b⟩ := integer_null_vector_existence_result i j
  exact ⟨k + l, by rw [mul_assoc]; exact dense_subfield_structure_def.integral_power_monotone_galois_valuation_ring_structure a le_self_add, by rw [mul_assoc]; exact dense_subfield_structure_def.integral_power_monotone_galois_valuation_ring_structure b le_add_self⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.X
