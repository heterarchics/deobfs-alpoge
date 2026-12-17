import Proofs.nonexpansive_endomorphism
import Proofs.central_unit_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module
open lie_adjugation_intertwining (is_symplectic_form abs_val_le_pow)
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n}

abbrev up : sq_matrix n ℤ_[l] →+* sq_matrix n ℚ_[l] := (algebraMap ℤ_[l] ℚ_[l]).mapMatrix
abbrev bounded_of_succ : sq_matrix n ℤ_[l] →+* sq_matrix n (ZMod l) := (PadicInt.toZMod (p := l)).mapMatrix
theorem matrix_int_to_rat_injective : Function.Injective (up (n := n) (l := l)) := Matrix.map_injective Subtype.val_injective
theorem exists_Z_repr_u {A : sq_matrix n ℚ_[l]} (h : ‖A‖ ≤ 1) : ∃ B, up B = A := ⟨of fun i j => ⟨A i j, matrix_norm_one_iff_subring.1 h i j⟩, rfl⟩
theorem norm_one_vector_lifting {x : vec_2 n ℚ_[l]} (h : ‖x‖ ≤ 1) : ∃ y : vec_2 n ℤ_[l], (fun i => algebraMap ℤ_[l] ℚ_[l] (y i)) = x :=
  ⟨fun i => ⟨x i, (norm_le_pi_norm x i).trans h⟩, rfl⟩
theorem int_vector_norm_le_one (y : vec_2 n ℤ_[l]) : ‖fun i => algebraMap ℤ_[l] ℚ_[l] (y i)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (y i).2
theorem matrix_equality_on_adic_open {z : ℤ_[l]} : PadicInt.toZMod z = 0 ↔ ‖algebraMap ℤ_[l] ℚ_[l] z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; rfl
theorem submatrix_as_conjugation {A B : sq_matrix n ℤ_[l]} (h : ‖up A - up B‖ < 1) : bounded_of_succ A = bounded_of_succ B := by
  rw [← map_sub] at h
  rw [← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => matrix_equality_on_adic_open.2 ((matrix_norm_lt_iff_entries_lt one_pos).1 h i j)

omit [Fact l.Prime] in
theorem idempotent_trace_eq_ker_dim {K : Type} [Field K] {u : sq_matrix n K} (h : u * u = u) : (1 - u).trace = finrank K (LinearMap.ker (toLin' u)) := by
  rw [← trace_toLin'_eq]
  exact LinearMap.IsProj.trace ⟨fun x => show u *ᵥ (1 - u) *ᵥ x = 0 by rw [mulVec_mulVec, mul_sub, mul_one, h, sub_self, zero_mulVec],
    fun x m => show (1 - u) *ᵥ x = x by rw [sub_mulVec, one_mulVec, show u *ᵥ x = 0 from m, sub_zero]⟩
omit [Fact l.Prime] in
theorem ring_hom_kernel_vanishing {K : Type} [Field K] {Y : sq_matrix n K} {ρ : ℕ} (h : Y.charpoly.coeff ρ ≠ 0) : finrank K (LinearMap.ker (toLin' Y)) ≤ ρ :=
  (Submodule.finrank_mono (t := End.maxGenEigenspace (toLin' Y) 0) fun x m => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using m⟩).trans
    ((LinearMap.finrank_maxGenEigenspace_zero_eq _).trans_le (Polynomial.natTrailingDegree_le_of_ne_zero (by rwa [charpoly_toLin'])))
theorem charpoly_vanishing_implies_large_kernel (ln : n < l) {Y u : sq_matrix n ℤ_[l]} (id : u * u = u) {k ρ : ℕ} (a : bounded_of_succ Y ^ (k + 1) = bounded_of_succ u)
    (h : ∀ i ≤ ρ, (bounded_of_succ Y).charpoly.coeff i = 0) : ρ < finrank ℚ_[l] (LinearMap.ker (toLin' (up u))) := by
  have id' : bounded_of_succ u * bounded_of_succ u = bounded_of_succ u := by rw [← map_mul, id]
  have e1 := idempotent_trace_eq_ker_dim (u := up u) (by rw [← map_mul, id])
  have e2 := idempotent_trace_eq_ker_dim id'
  rw [← map_one up, ← map_sub, ← map_natCast (algebraMap ℤ_[l] ℚ_[l])] at e1
  rw [← map_one bounded_of_succ, ← map_sub] at e2
  have g_inverse_lipschitz := (AddMonoidHom.map_trace (PadicInt.toZMod (p := l)) (1 - u)).trans e2
  rw [Subtype.val_injective ((AddMonoidHom.map_trace (algebraMap ℤ_[l] ℚ_[l]) (1 - u)).trans e1), map_natCast,
    ZMod.natCast_eq_natCast_iff] at g_inverse_lipschitz
  rw [g_inverse_lipschitz.eq_of_lt_of_lt ((Submodule.finrank_le _).trans_lt (by simpa using ln)) ((Submodule.finrank_le _).trans_lt (by simpa using ln))]
  refine lt_of_lt_of_le ?_ (Submodule.finrank_mono (s := End.maxGenEigenspace (toLin' (bounded_of_succ Y)) 0) fun x m => ?_)
  · rw [LinearMap.finrank_maxGenEigenspace_zero_eq, charpoly_toLin']
    exact Polynomial.le_natTrailingDegree (charpoly_monic _).ne_zero fun i m => h i (Nat.lt_succ_iff.1 m)
  · obtain ⟨j, hj⟩ := (End.mem_maxGenEigenspace _ _ _).1 m
    rw [zero_smul, sub_zero] at hj
    rw [← IsIdempotentElem.pow_succ_eq j id', ← a, ← pow_mul, toLin'_pow]
    exact End.pow_map_zero_of_le (by nlinarith) hj

omit [Fact l.Prime] in
theorem commutator_relation_implies_nilpotent {K : Type} [Field K] [CharZero K] {X H : sq_matrix n K} (h : X * H - H * X = X) : IsNilpotent X := by
  by_contra nn
  refine Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K)) (fun j => End.hasEigenvalue_of_hasEigenvector
    (x := X ^ j) ⟨End.mem_eigenspace_iff.2 ?_, fun z => nn ⟨j, z⟩⟩)
    (End.finite_hasEigenvalue (LinearMap.mulRight K H - LinearMap.mulLeft K H))
  show X ^ j * H - H * X ^ j = _
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, eq_add_of_sub_eq h, mul_add, ← mul_assoc, eq_add_of_sub_eq ih, Nat.cast_succ, add_smul,
      one_smul, add_mul, smul_mul_assoc, mul_assoc]; abel

omit [Fact l.Prime] in
theorem nilpotent_ad_jordan_chain_exists {k : Type} [Field k] (u : (transpose_relation L k).det ≠ 0) {P : sq_matrix n k} (id : P * P = P) (property_B_monotone_in_R : Pᵀ * transpose_relation L k = transpose_relation L k * P) {y : vec_2 n k}
    (m : P *ᵥ y = y) (c : ad L k y * P = P * ad L k y) (nil : IsNilpotent (ad L k y)) : ∃ h, (ad L k y * P) *ᵥ h = y := by
  by_contra f
  have kf : ∀ x y, (P *ᵥ x) ⬝ᵥ transpose_relation L k *ᵥ y = x ⬝ᵥ transpose_relation L k *ᵥ P *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, property_B_monotone_in_R]
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L k y * P).mulVecLin) f inferInstance
  obtain ⟨z, hz⟩ : ∃ z, ∀ x, x ⬝ᵥ transpose_relation L k *ᵥ z = φ x := ⟨(transpose_relation L k)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  have e : ad L k y *ᵥ P *ᵥ z = 0 := vanishing_by_trace_condition u fun x => by
    rw [← neg_eq_zero, ← ad_skew_orthogonality, ← kf, mulVec_mulVec, ← c, hz]
    exact q.le ⟨_, ⟨x, rfl⟩, rfl⟩
  have e' := ad_antisymmetry_lie_algebra_adjoint_properties (L := L) y (P *ᵥ z)
  rw [e, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at e'
  refine p ?_
  rw [← hz, ← m, kf, ad_trace_bilinear_form]
  exact (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right e' nil)).eq_zero

variable {π : sq_matrix n ℚ_[l]} {V : is_symplectic_form n ℚ_[l]}
theorem ad_commutes_with_polarization (u : (transpose_relation L ℚ_[l]).det ≠ 0) (h : good_pair_structure_good_pair_approximation L π V) {y : vec_2 n ℚ_[l]} (m : ∀ x ∈ V, ad L ℚ_[l] y *ᵥ x ∈ V) :
    ad L ℚ_[l] y * π = π * ad L ℚ_[l] y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← projection_fixes_V h (m _ (projection_maps_into_V h x)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact vanishing_by_trace_condition u fun w => by
    rw [← projection_adjoint_identity h, ← neg_eq_zero, ← ad_skew_orthogonality, ← projection_fixes_V h (m _ (projection_maps_into_V h w)), projection_adjoint_identity h, mulVec_sub π, projection_fixes_V h (projection_maps_into_V h x), sub_self,
      mulVec_zero, dotProduct_zero]

theorem exists_nilpotent_ad_product (ln : n < l) (u1 : ‖(transpose_relation L ℚ_[l]).det‖ = 1) (h : good_pair_structure_good_pair_approximation L π V) {y : vec_2 n ℚ_[l]} (m : y ∈ V) (n1 : ‖y‖ = 1) {k : ℕ}
    (t : ‖ad L ℚ_[l] y ^ (k + 1)‖ < 1) : ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z)) := by
  have c := ad_commutes_with_polarization (norm_ne_zero_iff.1 (u1.trans_ne one_ne_zero)) h (h.2.2.2.2 y m)
  obtain ⟨x, max_bound_bounded_arithmetic_instances_3_2, iterate_99, d⟩ : ∃ x ∈ V, ‖x‖ ≤ 1 ∧ ‖(ad L ℚ_[l] x - 1) *ᵥ y‖ < 1 := by
    have f := projection_fixes_V h m
    obtain ⟨P, rfl⟩ := exists_Z_repr_u ((ball_norm_equivalence zero_le_one).1 h.1)
    obtain ⟨y, rfl⟩ := norm_one_vector_lifting n1.le
    rw [← map_ad_map] at c t
    obtain ⟨x, hx⟩ := nilpotent_ad_jordan_chain_exists (L := L) (P := bounded_of_succ P) (y := fun i => PadicInt.toZMod (y i)) (by
        rw [← ring_hom_map_identity_matrix (PadicInt.toZMod (p := l)), ← RingHom.map_det, Ne, matrix_equality_on_adic_open, RingHom.map_det, ring_hom_map_identity_matrix, u1]; exact lt_irrefl 1)
      (by rw [← map_mul, matrix_int_to_rat_injective ((map_mul _ _ _).trans h.2.1)]) (by
        have right_block_submatrix : Pᵀ * transpose_relation L ℤ_[l] = transpose_relation L ℤ_[l] * P := matrix_int_to_rat_injective (by rw [map_mul, map_mul, ring_hom_map_identity_matrix]; exact h.2.2.1)
        have := congrArg bounded_of_succ right_block_submatrix
        rw [map_mul, map_mul, ring_hom_map_identity_matrix] at this
        exact this)
      (by rw [ring_hom_map_matVec_mul, show P *ᵥ y = y from funext fun i => Subtype.val_injective (congrFun ((ring_hom_map_matVec_mul _ P y).symm.trans f) i)])
      (by rw [← map_ad_map, ← map_mul, ← map_mul, matrix_int_to_rat_injective ((map_mul _ _ _).trans (c.trans (map_mul _ _ _).symm))])
      ⟨k + 1, by rw [← map_ad_map, ← map_pow, submatrix_as_conjugation (B := 0) (by rwa [map_zero, sub_zero, map_pow]), map_zero]⟩
    choose x' hx' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (x i)
    rw [← funext hx', ← map_ad_map, ← map_mul, ring_hom_map_matVec_mul] at hx
    refine ⟨_, neg_mem (projection_maps_into_V h _), (norm_neg _).trans_le ((contraction_matrix_vector_bound ((ball_norm_equivalence zero_le_one).1 h.1) _).trans (int_vector_norm_le_one x')), ?_⟩
    rw [sub_mulVec, one_mulVec, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, ← ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← map_ad_map, ← map_mul, ring_hom_map_matVec_mul]
    exact (pi_norm_lt_iff one_pos).2 fun i => by
      rw [Pi.sub_apply, ← map_sub, ← matrix_equality_on_adic_open, map_sub, congrFun hx i, sub_self]
  have h_shift := (ad_L_norm_bound (L := L) x).trans iterate_99
  obtain ⟨Q, h_size_bound_9, mQ, box_theta_transform, id, -, cl⟩ := nilpotent_vector_in_span (norm_sub_le_max h_shift E.p_adic_complete_regular.sum_cubic_bound)
  have sc_from_ack_two : ad L ℚ_[l] x - 1 ∈ lift_matrix_invariance V := sub_mem (h.2.2.2.2 x max_bound_bounded_arithmetic_instances_3_2) (one_mem _)
  obtain ⟨z, hz⟩ : ∃ z, z = y - ((ad L ℚ_[l] x - 1) * Q) *ᵥ y := ⟨_, rfl⟩
  have z0 : z ≠ 0 := fun e => by
    rw [hz, sub_eq_zero, box_theta_transform, ← mulVec_mulVec] at e
    exact (n1.symm.trans_le ((congrArg norm e).trans_le (contraction_matrix_vector_bound h_size_bound_9 _))).not_gt d
  have cast_vec_int_to_rat := (cl z).1 (by rw [hz, mulVec_sub, mulVec_mulVec, id, sub_self])
  rw [map_sub, toLin'_one, ← End.one_eq_id, ← one_smul ℚ_[l] (1 : End _ _)] at cast_vec_int_to_rat
  exact ⟨x, max_bound_bounded_arithmetic_instances_3_2, z, hz ▸ sub_mem m (mul_mem sc_from_ack_two (mQ (lift_matrix_invariance V).toSubmodule fun k => (lift_matrix_invariance V).pow_mem sc_from_ack_two k) y m), fun e => (cast_vec_int_to_rat.span_covers_top (c := -1) (by simp [e]) z0).ne
    (by simp), n, ad_nilpotent_small_degree ln iterate_99 (cast_vec_int_to_rat.map ((Commute.refl _).sub_left ((Commute.one_left _).smul_left _)) (ad_unit_norm_quasi_nilpotent iterate_99))⟩

theorem matrix_to_complex {d m : ℕ} {F : MvPolynomial (Fin d) ℤ_[l]} (hom : F.IsHomogeneous m) (m0 : m ≠ 0) (h : m < d) :
    ∃ c : Fin d → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ PadicInt.toZMod (MvPolynomial.eval c F) = 0 := by
  classical
  replace hom := hom.map (PadicInt.toZMod (p := l))
  have z0 : MvPolynomial.eval (0 : Fin d → ZMod l) (MvPolynomial.map (PadicInt.toZMod (p := l)) F) = 0 := by
    rw [MvPolynomial.eval_zero]; exact hom.coeff_eq_zero (d := 0) (by simpa using m0.symm)
  have dvd_map := char_dvd_card_solutions l (hom.totalDegree_le.trans_lt (h.trans_eq (Fintype.card_fin d).symm))
  obtain ⟨⟨c, hc⟩, c0⟩ := Fintype.exists_ne_of_one_lt_card ((Fact.out : l.Prime).one_lt.trans_le (Nat.le_of_dvd
    (Fintype.card_pos_iff.2 ⟨⟨0, z0⟩⟩) dvd_map)) ⟨0, z0⟩
  choose c' hc' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (c i)
  obtain rfl : (fun i => PadicInt.toZMod (c' i)) = c := funext hc'
  refine ⟨c', fun e => c0 (Subtype.ext e), Eq.trans ?_ hc⟩
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp _ _ _
theorem eigenspace_closed_under_ad_product {h x y : vec_2 n ℚ_[l]} (n1 : ‖h‖ ≤ 1) (a : compatible_subring_structure (toLin' (ad L ℚ_[l] h)) x) (b : compatible_subring_structure (toLin' (ad L ℚ_[l] h)) y) :
    compatible_subring_structure (toLin' (ad L ℚ_[l] h)) (ad L ℚ_[l] x *ᵥ y) := by simpa using ad_shifted_eigenvector_product n1 (c := 0) (by simp) a (by simpa using b)

set_option maxHeartbeats 1000000 in
theorem nilpotent_element_existence_unit_approximation_norm_bounds : nilpotent_element_existence_valuation_integrality_spectral := by
  rintro n L l _ ⟨J, left_kernel_of_one_minus_eps⟩ ln u1 π V h
  induction hd : finrank ℚ_[l] V using Nat.strong_induction_on generalizing π V with
  | _ d ih =>
  intro le_add_dup
  by_contra no
  have u := M_nonsingular (R := ℚ_[l]) left_kernel_of_one_minus_eps
  obtain ⟨V', hV'⟩ : ∃ V', V' = Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b} := ⟨_, rfl⟩
  have le : V' ≤ V := hV' ▸ Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact h.2.2.2.2 a p b q)
  have commutator_x : ∀ a ∈ V, ∀ b ∈ V, ad L ℚ_[l] a *ᵥ b ∈ V' := fun a p b q => hV' ▸ Submodule.subset_span ⟨a, p, b, q, rfl⟩
  obtain ⟨P, rfl⟩ := exists_Z_repr_u ((ball_norm_equivalence zero_le_one).1 h.1)
  obtain ⟨j, hj⟩ : ∃ j : vec_2 n ℤ_[l] →ₗ[ℤ_[l]] vec_2 n ℚ_[l], ∀ x, j x = fun i => algebraMap ℤ_[l] ℚ_[l] (x i) :=
    ⟨(Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft _, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ_[l] (vec_2 n ℤ_[l]), ∀ x, x ∈ N ↔ j x ∈ V' := ⟨(V'.restrictScalars _).comap j, fun _ => Iff.rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : N →ₗ[ℤ_[l]] End ℤ_[l] (vec_2 n ℤ_[l]), ∀ x, φ x = toLin' (ad L ℤ_[l] x.1 * P) :=
    ⟨(toLin' (R := ℤ_[l]) (m := Fin n) (n := Fin n)).toLinearMap ∘ₗ LinearMap.mulRight _ P ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℤ_[l] ∘ₗ N.subtype, fun _ => rfl⟩
  let b := finBasis ℤ_[l] N
  have ev : ∀ c i, MvPolynomial.eval c ((φ.polyCharpoly b).coeff i) = (ad L ℤ_[l] (b.equivFun.symm c).1 * P).charpoly.coeff i :=
    fun c i => by
    have := φ.polyCharpoly_coeff_eval b (b.equivFun.symm c) i
    rwa [hφ, charpoly_toLin', ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  have gen : ∀ c₀, ∃ c, finrank ℚ_[l] (LinearMap.ker (toLin' (ad L ℚ_[l] (j (b.equivFun.symm (c₀ + (l : ℤ_[l]) ^ 3 • c)).1) * up P))) ≤
      φ.nilRank := fun c₀ => by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero b (MvPolynomial.funext_set (fun i => Set.range fun t => c₀ i + (l : ℤ_[l]) ^ 3 * t)
      (fun i => Set.infinite_range_of_injective fun s t e => mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.2
        (Fact.out : l.Prime).ne_zero)) (add_left_cancel e)) fun x m => ?_)
    choose c hc using fun i => m i trivial
    obtain rfl : c₀ + (l : ℤ_[l]) ^ 3 • c = x := funext hc
    rw [map_zero, ev]
    refine by_contra fun k => (z c).not_ge (ring_hom_kernel_vanishing ?_)
    rw [hj, ← map_ad_map, ← map_mul, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map]
    exact fun e => k (Subtype.val_injective e)
  have rk : finrank ℚ_[l] V' ≤ finrank ℤ_[l] N := (Submodule.finrank_mono (t := Submodule.span ℚ_[l] (Set.range fun i => j (b i).1))
    fun x m => by
      obtain ⟨k, hk⟩ := (reversed_projection (l := l) ‖x‖ one_pos).exists
      obtain ⟨y, hy⟩ := norm_one_vector_lifting (x := (l : ℚ_[l]) ^ k • x) (by rw [norm_smul, norm_pow]; exact hk.le)
      rw [← hj] at hy
      have := congrArg (j ∘ₗ N.subtype) (b.sum_repr ⟨y, (hN y).2 (hy ▸ V'.smul_mem _ m)⟩)
      rw [map_sum] at this
      refine (Submodule.smul_mem_iff _ (pow_ne_zero k (p_adic_prime_nonzero (l := l)))).1 ((this.trans hy) ▸ sum_mem fun i _ => ?_)
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have dg : n - φ.nilRank < finrank ℤ_[l] N := by
    obtain ⟨c, hc⟩ := gen 0
    have max_bound_bounded_arithmetic_instances_3_2 := (hN _).1 (b.equivFun.symm (0 + (l : ℤ_[l]) ^ 3 • c)).2
    generalize j _ = x at hc max_bound_bounded_arithmetic_instances_3_2
    have e := (toLin' (ad L ℚ_[l] x * up P)).finrank_range_add_finrank_ker
    have lt := Submodule.finrank_lt_finrank_of_lt (s := LinearMap.range (toLin' (ad L ℚ_[l] x * up P))) (t := V') (lt_of_le_not_ge
      (by rintro _ ⟨w, rfl⟩; rw [toLin'_apply, ← mulVec_mulVec]; exact commutator_x x (le max_bound_bounded_arithmetic_instances_3_2) _ (projection_maps_into_V h w)) fun ge => by
        obtain ⟨w, hw⟩ := ge max_bound_bounded_arithmetic_instances_3_2
        rw [toLin'_apply, ← mulVec_mulVec] at hw
        refine no ⟨x, le max_bound_bounded_arithmetic_instances_3_2, _, projection_maps_into_V h w, fun z => ?_, hw.symm ▸ commutator_relation_implies_nilpotent ((ad_antisymmetry_lie_algebra_adjoint_properties x _).symm.trans (congrArg _ hw))⟩
        obtain ⟨a, p, q⟩ := le_add_dup
        refine q fun b' r => ?_
        obtain ⟨w', hw'⟩ := ge (commutator_x a p b' r)
        rw [← hw, z, ad_zero_simultaneous_diagonalization_lie, zero_mul, map_zero] at hw'
        exact hw'.symm)
    rw [finrank_fin_fun] at e
    have d0 : 0 < finrank ℤ_[l] N := (Nat.zero_le _).trans_lt (lt.trans_le rk)
    exact (Nat.sub_lt_iff_lt_add' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))).2
      (e.symm.trans_lt ((Nat.add_lt_add_of_lt_of_le (lt.trans_le rk) hc).trans_eq (add_comm _ _)))
  have hom := (φ.polyCharpoly_coeff_isHomogeneous b φ.nilRank (n - φ.nilRank) (by
    rw [finrank_fin_fun]; exact Nat.add_sub_cancel' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))))
  obtain ⟨c, c0, hc⟩ : ∃ c : _ → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ (φ.nilRank = n ∨
      PadicInt.toZMod (MvPolynomial.eval c ((φ.polyCharpoly b).coeff φ.nilRank)) = 0) := by
    by_cases z : n - φ.nilRank = 0
    · exact ⟨1, fun e => one_ne_zero ((map_one _).symm.trans (congrFun e ⟨0, z ▸ dg⟩)), .inl (le_antisymm
        (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _)) (Nat.sub_eq_zero_iff_le.1 z))⟩
    exact (matrix_to_complex hom z dg).imp fun _ k => ⟨k.1, .inr k.2⟩
  obtain ⟨c', hc'⟩ := gen c
  rw [ev] at hc
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul] at hc'
  have lo := φ.nilRank_le_natTrailingDegree_charpoly (b.equivFun.symm c)
  rw [hφ, charpoly_toLin'] at lo
  obtain ⟨⟨w, complement_wrt_subalgebra_sup⟩, hw⟩ : ∃ w, w = b.equivFun.symm c' := ⟨_, rfl⟩
  obtain ⟨⟨Y, def_height_bounds_and_constructions_5⟩, hY⟩ : ∃ w, w = b.equivFun.symm c := ⟨_, rfl⟩
  rw [← hY] at hc hc' lo
  rw [← hw] at hc'
  have my := (hN Y).1 def_height_bounds_and_constructions_5
  have n1 : ‖j Y‖ = 1 := le_antisymm (hj Y ▸ int_vector_norm_le_one Y) (not_lt.1 fun lt => c0 (by
    rw [hj] at lt
    have h_lower_bound_20 := (pi_norm_lt_iff one_pos).1 lt
    choose t ht using fun i => (PadicInt.norm_lt_one_iff_dvd (Y i)).1 (h_lower_bound_20 i)
    obtain rfl : Y = (l : ℤ_[l]) • t := funext ht
    rw [map_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], V'.smul_mem_iff p_adic_prime_nonzero] at my
    have := congrArg b.equivFun (show (l : ℤ_[l]) • (⟨t, (hN t).2 my⟩ : N) = _ from hY)
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact funext fun i => by simp [← this]))
  have teichmuller_lift_one_teichmuller_lift_aggregation : up (ad L ℤ_[l] Y) = ad L ℚ_[l] (j Y) := hj Y ▸ map_ad_map _ Y
  generalize j Y = y at *
  have ny := (ad_L_norm_bound (L := L) y).trans n1.le
  have cayley_transform_cayley_transform_exponential := ad_commutes_with_polarization u h (h.2.2.2.2 y (le my))
  obtain ⟨Q, h_size_bound_9, mQ, box_theta_transform, id, ⟨k, hk⟩, cl⟩ := nilpotent_vector_in_span ((coordinate_cell ny _).trans ny)
  have c2 : Commute (ad L ℚ_[l] y * ad L ℚ_[l] y) (up P) := Commute.mul_left cayley_transform_cayley_transform_exponential cayley_transform_cayley_transform_exponential
  have countable_polynomial : Commute Q (up P) := (mQ (topologically_generates (up P) 0).toSubmodule fun k => ⟨c2.pow_left k, mul_zero _⟩).1
  have witt_trunc_lift : (ad L ℚ_[l] y * ad L ℚ_[l] y)ᵀ * transpose_relation L ℚ_[l] = transpose_relation L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) := by
    rw [transpose_mul, mul_assoc, ad_transpose_anti_commute, mul_neg, ← mul_assoc, ad_transpose_anti_commute, neg_mul, neg_neg, mul_assoc]
  have sQ : Qᵀ * transpose_relation L ℚ_[l] = transpose_relation L ℚ_[l] * Q := mQ (LinearMap.eqLocus (LinearMap.mulRight _ (transpose_relation L ℚ_[l]) ∘ₗ
    (transposeLinearEquiv _ _ _ _).toLinearMap) (LinearMap.mulLeft _ (transpose_relation L ℚ_[l]))) fun k =>
      show ((ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k)ᵀ * transpose_relation L ℚ_[l] = transpose_relation L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k by
        rw [transpose_pow]
        exact (SemiconjBy.pow_right (a := transpose_relation L ℚ_[l]) (x := ad L ℚ_[l] y * ad L ℚ_[l] y) witt_trunc_lift.symm k).eq.symm
  have h_in_closure_2 : ∀ x, (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) *ᵥ x = 0 ↔ compatible_subring_structure (toLin' (ad L ℚ_[l] y)) x := fun x => (cl x).trans (by
    rw [toLin'_mul]
    exact ⟨fun a => homogeneity_natural (m := 2) (ad_unit_norm_quasi_nilpotent n1.le) (by rw [pow_two]; exact a), fun a => a.mul (Commute.refl _) (ad_unit_norm_quasi_nilpotent n1.le)⟩)
  have sU : (ad L ℚ_[l] y * ad L ℚ_[l] y * Q)ᵀ * transpose_relation L ℚ_[l] = transpose_relation L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) := by
    rw [transpose_mul, mul_assoc, witt_trunc_lift, ← mul_assoc, sQ, mul_assoc, ← box_theta_transform]
  have param_bound := c2.mul_left countable_polynomial
  obtain ⟨U, hU⟩ := exists_Z_repr_u ((coordinate_cell ((coordinate_cell ny _).trans ny) Q).trans h_size_bound_9)
  have matrix_right_inverse : ∀ x, ad L ℚ_[l] y *ᵥ x = 0 → up U *ᵥ x = 0 := fun x e => by
    rw [hU, box_theta_transform, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero, mulVec_zero]
  have matrix_left_inverse : ∀ x, ad L ℚ_[l] y *ᵥ (ad L ℚ_[l] y * Q) *ᵥ x = up U *ᵥ x := fun x => by rw [hU, mulVec_mulVec, mul_assoc]
  have sz : ∀ x ∈ V, (ad L ℚ_[l] y * Q) *ᵥ x ∈ V := fun x m => by
    rw [← projection_fixes_V h m, mulVec_mulVec, (Commute.mul_left cayley_transform_cayley_transform_exponential countable_polynomial).eq, ← mulVec_mulVec]; exact projection_maps_into_V h _
  rw [← hU] at id hk h_in_closure_2 sU param_bound
  obtain ⟨E, hE⟩ : ∃ E : is_symplectic_form n ℚ_[l], ∀ x, x ∈ E ↔ x ∈ V ∧ up U *ᵥ x = 0 := ⟨V ⊓ LinearMap.ker (up U).mulVecLin, fun _ => Iff.rfl⟩
  have E_in_algebra : ∀ x ∈ V, x - up U *ᵥ x ∈ E := fun x m => (hE _).2 ⟨sub_mem m (matrix_left_inverse x ▸ h.2.2.2.2 y (le my) _ (sz x m)), by
    rw [mulVec_sub, mulVec_mulVec, id, sub_self]⟩
  by_cases all : V ≤ E
  · obtain ⟨k, hk⟩ := ad_power_norm_decay ln n1.le (hV' ▸ my) fun x m => (h_in_closure_2 x).1 ((hE x).1 (all m)).2
    exact no (exists_nilpotent_ad_product ln u1 h (le my) n1 hk)
  have bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound : E ≤ V := fun x m => ((hE x).1 m).1
  by_cases ad_orthogonality : ∃ x ∈ E, ¬ E ≤ proj_second_component L x
  · have c1 : Commute (1 - up U) (up P) := (Commute.one_left _).sub_left param_bound
    obtain ⟨x, p, z, q, r⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound all)) ((1 - up U) * up P) E
      ⟨(ball_norm_equivalence zero_le_one).2 ((coordinate_cell (norm_sub_le_max almost_complex_lattice_automorphic.E.p_adic_complete_regular.sum_cubic_bound (matrix_norm_one_iff_subring.2 fun i j => (U i j).2)) _).trans ((ball_norm_equivalence zero_le_one).1 h.1)),
        IsIdempotentElem.mul_of_commute c1 (IsIdempotentElem.one_sub id) h.2.1,
        by rw [transpose_mul, mul_assoc, transpose_sub, transpose_one, sub_mul, one_mul, sU, ← mul_one_sub, ← mul_assoc, h.2.2.1,
          mul_assoc, c1.eq], le_antisymm (by
          rintro _ ⟨x, rfl⟩
          rw [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec]; exact E_in_algebra _ (projection_maps_into_V h x)) fun x m => ⟨x, by
          rw [mulVecLin_apply, ← mulVec_mulVec, projection_fixes_V h (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound m), sub_mulVec, one_mulVec, ((hE x).1 m).2, sub_zero]⟩,
        fun a p a' q => (hE _).2 ⟨h.2.2.2.2 a (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound p) a' (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound q), (h_in_closure_2 _).2
          (eigenspace_closed_under_ad_product n1.le ((h_in_closure_2 a).1 ((hE a).1 p).2) ((h_in_closure_2 a').1 ((hE a').1 q).2))⟩⟩ rfl ad_orthogonality
    exact no ⟨x, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound p, z, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound q, r⟩
  push Not at ad_orthogonality
  have exponential_bound_k_bounded_field_degree_framework : V ⊓ proj_second_component L y = E := le_antisymm (fun x m => (hE x).2 ⟨m.1, matrix_right_inverse x m.2⟩) (le_inf bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound (ad_orthogonality y ((hE y).2 ⟨le my, matrix_right_inverse y (ad_self_zero y)⟩)))
  obtain ⟨v, ⟨boolean_component_weight, ev⟩, -⟩ := exists_close_unit_approximation (b := 1) (le my) (add_mem (le my) (V.smul_of_tower_mem ((l : ℤ_[l]) ^ 3) (le ((hN w).1 complement_wrt_subalgebra_sup)))) h.2.2.2.2
    le_rfl n1.le (exponential_bound_k_bounded_field_degree_framework.symm ▸ ad_orthogonality) (fun x m => ⟨_, sz x m, (contraction_matrix_vector_bound ((coordinate_cell ny Q).trans h_size_bound_9) x).trans_eq (one_mul _).symm,
      matrix_left_inverse x ▸ (exponential_bound_k_bounded_field_degree_framework.ge (E_in_algebra x m)).2⟩) (by
      rw [one_pow, one_mul, add_sub_cancel_left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
        Nat.cast_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hj w ▸ int_vector_norm_le_one w))
  have matrix_map_subtype := (ad_transfer_to_pi_pi_prime (π' := 0) boolean_component_weight fun x m => ⟨ad_commutes_with_polarization u h (h.2.2.2.2 x m), mul_zero _⟩).2.1
  have phi_le_psi_of_neg_shift : finrank ℚ_[l] (LinearMap.ker (toLin' (up (U * P)))) ≤ φ.nilRank := ((finrank_map_eq_of_injective_on (f := v) fun x _ e =>
    norm_le_zero_iff.1 ((unit_mulVecLin_norm_lower_bound boolean_component_weight x).trans_eq (by rw [e, norm_zero]))).symm.trans_le (Submodule.finrank_mono (by
      rintro _ ⟨x, m, rfl⟩
      have := (ev.le ⟨_, exponential_bound_k_bounded_field_degree_framework.ge ((hE _).2 ⟨projection_maps_into_V h x, (mulVec_mulVec _ _ _).trans (map_mul up U P ▸ m)⟩), rfl⟩).2
      rw [mulVecLin_apply, mulVec_mulVec, matrix_map_subtype, ← mulVec_mulVec] at this
      rw [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
      exact mem_proj_second_iff.1 this))).trans hc'
  have quadratic_form_decomposition_identity : U * P * (U * P) = U * P := matrix_int_to_rat_injective (by
    simp only [map_mul]; exact IsIdempotentElem.mul_of_commute param_bound id h.2.1)
  have a2 : bounded_of_succ (ad L ℤ_[l] Y * P) ^ (2 * k + 1 + 1) = bounded_of_succ (U * P) := by
    rw [← map_pow]
    refine submatrix_as_conjugation ?_
    rw [map_pow, map_mul, map_mul, teichmuller_lift_one_teichmuller_lift_aggregation, Commute.mul_pow cayley_transform_cayley_transform_exponential, IsIdempotentElem.pow_succ_eq _ h.2.1, ← sub_mul,
      show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, pow_mul, pow_two]
    exact (fiber_norm_scaling ((ball_norm_equivalence zero_le_one).1 h.1) _).trans_lt hk
  have co : ∀ i < φ.nilRank, (bounded_of_succ (ad L ℤ_[l] Y * P)).charpoly.coeff i = 0 := fun i m => by
    rw [RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (m.trans_le lo),
      map_zero]
  rcases hc with hc | hc
  · obtain ⟨x, p, q⟩ := SetLike.not_le_iff_exists.1 all
    have n0 : n ≠ 0 := by rintro rfl; exact q (Subsingleton.elim 0 x ▸ zero_mem E)
    have lt := charpoly_vanishing_implies_large_kernel ln quadratic_form_decomposition_identity a2 (ρ := n - 1) fun i m => co i (by omega)
    have := Submodule.eq_top_of_finrank_eq (S := LinearMap.ker (toLin' (up (U * P)))) (le_antisymm (Submodule.finrank_le _)
      (by rw [finrank_fin_fun]; exact (by omega : n ≤ n - 1 + 1).trans lt))
    exact q ((hE x).2 ⟨p, by rw [← projection_fixes_V h p, mulVec_mulVec, ← map_mul]; exact this.ge (x := x) trivial⟩)
  · exact (charpoly_vanishing_implies_large_kernel ln quadratic_form_decomposition_identity a2 fun i m => m.eq_or_lt.elim (fun e => by
      rw [e, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, hc]) (co i)).not_ge phi_le_psi_of_neg_shift

end almost_complex_lattice_automorphic.valuation_integrality_spectral.A
