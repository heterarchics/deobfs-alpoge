import Proofs.cubic_idempotent_det
import Proofs.galois_equivariant_equiv
import Proofs.adjoint_reduction_commutation
import Proofs.eigenbasis_weight_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)
open almost_complex_lattice_automorphic.derivations_valuations_frobenius

section
variable {P Q : ∀ p, transcendental_witness p → Prop} {a : ℂ}
theorem ab_monotone_implication (h : contraction_like_map P) (k : ∀ p v, p.Prime → P p v → Q p v) : contraction_like_map Q :=
  h.imp fun _ a => ⟨a.1, fun p c d V l l' => k p _ c (a.2 p c d V l l')⟩
theorem dense_intersection (h : contraction_like_map P) (k : contraction_like_map Q) : contraction_like_map fun p v => P p v ∧ Q p v :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l l' => ⟨b p i (mt (·.mul_right N) j) V l l', d p i (mt (·.mul_left M) j) V l l'⟩⟩
theorem large_prime_predicate (N : ℕ) : contraction_like_map fun p _ => N < p := ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem ab_bindall {ι : Type} [Finite ι] {P : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, contraction_like_map (P i)) : contraction_like_map fun p v => ∀ i, P i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l'⟩
theorem induction_into_subalgebra (h : a ∈ algebraic_closure_Q_in_C) : contraction_like_map fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := r_le_f_r (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, not_dvd_implies_valuation_eq_one a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact mem_of_valuation_le_one_2 this
theorem matrix_subring_condition_predicate {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring A) : contraction_like_map fun _ v => matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring A :=
  ab_bindall fun i => ab_bindall fun j => induction_into_subalgebra (h i j)
theorem span_extension_predicate {n : ℕ} {S : Set (sq_matrix n ℚ)} {X} (h : X ∈ Submodule.span ℚ S) : contraction_like_map fun _ v => ∀ A B : sq_matrix n ℂ,
    (∀ s ∈ S, matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (A * le_pow_base_bound s * B)) → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (A * le_pow_base_bound X * B) := by
  induction h using Submodule.span_induction with
  | mem x m => exact ab_monotone_implication (large_prime_predicate 0) fun _ _ _ _ _ _ k => k x m
  | zero => exact ab_monotone_implication (large_prime_predicate 0) fun _ _ _ _ _ _ _ _ _ => by simp
  | add x y _ _ a b =>
    refine ab_monotone_implication (dense_intersection a b) fun _ _ _ c A B k => ?_
    rw [show le_pow_base_bound (x + y) = le_pow_base_bound x + le_pow_base_bound y from map_add (Rat.castHom ℂ).mapMatrix x y, mul_add, add_mul]
    exact (c.1 A B k).add (c.2 A B k)
  | smul t x _ a =>
    refine ab_monotone_implication (dense_intersection a (induction_into_subalgebra (SubfieldClass.ratCast_mem algebraic_closure_Q_in_C t))) fun _ _ _ c A B k => ?_
    rw [show le_pow_base_bound (t • x) = (t : ℂ) • le_pow_base_bound x from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, smul_mul_assoc]
    exact (c.1 A B k).smul c.2
end

theorem eigenvalue_submodule_bound {n p : ℕ} [Fact p.Prime] {F : Type} [Field F] [DecidableEq F] (ι : ZMod p →+* F) {ω K : sq_matrix n (ZMod p)} {E E' : sq_matrix n F}
    {a : Fin n → F} (s : F) (i : E' * E = 1) (e : ω.map ι = E * diagonal a * E') (c : Fintype.card {j // a j = s} ≤ 3)
    (witt_trunc_lift : ωᵀ * K = K * ω) (k : K.det ≠ 0) : ∃ W : Submodule (ZMod p) (vec_2 n (ZMod p)), Module.finrank (ZMod p) W ≤ 3 ∧
      (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ K *ᵥ y = 0) → x = 0) ∧ ∀ x, ι ∘ (ω *ᵥ x) = s • ι ∘ x → x ∈ W := by
  by_cases h : s ∈ ι.fieldRange
  swap
  · refine ⟨⊥, by simp, fun x m _ => m, fun x q => funext fun j => by_contra fun n => h ⟨(ω *ᵥ x) j / x j, ?_⟩⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero ι).2 n)]
    exact congrFun q j
  obtain ⟨t, rfl⟩ := h
  have i' := mul_eq_one_comm.1 i
  have m : ∀ d d' : Fin n → F, E * diagonal d * E' * (E * diagonal d' * E') = E * diagonal (fun j => d j * d' j) * E' := fun d d' => by
    rw [← diagonal_mul_diagonal]; simp only [mul_assoc]; rw [← mul_assoc E', i, one_mul]
  have o : (ω - t • 1).map ι = E * diagonal (fun j => a j - ι t) * E' := by
    rw [← diagonal_sub, mul_sub, sub_mul, ← e, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, i']
    ext x y; simp [one_apply, apply_ite ι]
  have pr : ∀ {l : Type} (X : Matrix (Fin n) l (ZMod p)), (ω - t • 1) * X = 0 →
      E * diagonal (fun j => if a j = ι t then 1 else 0) * E' * X.map ι = X.map ι := fun X z => by
    have := congrArg (fun Y : Matrix _ _ _ => (E * diagonal (fun j => (a j - ι t)⁻¹) * E' : Matrix _ _ _) * (Y.map ι : Matrix _ _ F)) z
    simp only [Matrix.map_mul, o, ← Matrix.mul_assoc _ _ (X.map ι), m, Matrix.map_zero _ (map_zero ι), Matrix.mul_zero] at this
    rw [← add_zero (_ * X.map ι), ← this, ← Matrix.add_mul, ← add_mul, ← mul_add, diagonal_add, show diagonal _ = 1 from congrArg _
      (funext fun j => by by_cases q : a j = ι t <;> simp [q, sub_eq_zero]), mul_one, i', Matrix.one_mul]
  refine ⟨LinearMap.ker (ω - t • 1).mulVecLin, ?_, fun x hx q => ?_, fun x q => ?_⟩
  · set W := LinearMap.ker (ω - t • 1).mulVecLin
    let b := Module.finBasis (ZMod p) W
    obtain ⟨g, r⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    have u := congrArg (fun f => (LinearMap.toMatrix b b f).map ι) r
    simp only [LinearMap.toMatrix_comp b (Pi.basisFun _ _) b, LinearMap.toMatrix_id, Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)] at u
    rw [← pr (LinearMap.toMatrix b _ W.subtype) (Matrix.ext fun x y => by
      simpa [mul_apply, LinearMap.toMatrix_apply, mulVec, dotProduct] using congrFun (show (ω - t • 1) *ᵥ _ = 0 from (b y).2) x)] at u
    have := congrArg rank u
    rw [rank_one, Fintype.card_fin] at this
    refine this ▸ (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)))
    simpa [rank_diagonal] using c
  · have d : LinearMap.ker (ω - t • 1).mulVecLin ⊔ LinearMap.range (ω - t • 1).mulVecLin = ⊤ :=
      Submodule.eq_top_of_disjoint _ _ ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker _)).ge (Submodule.disjoint_def.2 (by
        rintro _ z ⟨y, rfl⟩
        have := pr ((ω - t • 1) * replicateCol Unit y) (by
          rw [← replicateCol_mulVec, ← replicateCol_mulVec]; exact (congrArg _ z).trans replicateCol_zero)
        rw [Matrix.map_mul, ← Matrix.mul_assoc, congrArg (_ * ·) o, m, show diagonal _ = 0 from (congrArg _ (funext fun j => by
          by_cases q : a j = ι t <;> simp [q])).trans diagonal_zero, mul_zero, zero_mul, Matrix.zero_mul, ← Matrix.map_mul] at this
        exact funext fun j => ι.injective ((congrFun₂ this j ()).symm.trans (map_zero ι).symm)))
    refine eq_zero_of_vecMul_eq_zero k (dotProduct_eq_zero _ fun y => ?_)
    obtain ⟨w, hw, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (d.ge (Submodule.mem_top (x := y)))
    rw [← dotProduct_mulVec, mulVec_add, dotProduct_add, q w hw, zero_add, mulVecLin_apply, mulVec_mulVec,
      show K * (ω - t • 1) = (ω - t • 1)ᵀ * K by simp [mul_sub, sub_mul, witt_trunc_lift], ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      show (ω - t • 1) *ᵥ x = 0 from hx, zero_dotProduct]
  · exact funext fun j => ι.injective (by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using congrFun q j)

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {ρ : triangular_group_structure D 𝔱} {p M d : ℕ} {v : transcendental_witness p} {σ : Fin ρ.r} {β β' δ : sq_matrix D.n ℚ} {γ : gl_int D.n}
theorem centralizer_transpose_commute {R : Type} [CommRing R] {z : sq_matrix D.n R} (h : ∀ t, z * ad D.L R t = ad D.L R t * z) : zᵀ * transpose_relation D.L R = transpose_relation D.L R * z := by
  have e : ∀ t, ad D.L R (z *ᵥ t) = z * ad D.L R t := fun t => ext_iff_mulVec.2 fun w => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie t, mulVec_neg]
  exact matrix_bilinear_form_injective fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, e, e, h a, mul_assoc]
theorem representation_transpose_commute (ρ : triangular_group_structure D 𝔱) (R : Type) [CommRing R] : (ρ.ω.map Int.cast)ᵀ * transpose_relation D.L R = transpose_relation D.L R * ρ.ω.map Int.cast := by
  have := congrArg (Int.castRingHom R).mapMatrix (centralizer_transpose_commute ρ.exists_commute.2.1)
  rw [map_mul, map_mul] at this
  exact this
open transfer_structure_congruence.modular_matrix_reduction in
theorem commutation_divisibility (l_fixes_vector_c : transfer_structure_congruence.uniform_scaling_bound) (d : 3 ∣ M) (h : γ ∈ D.tag_of M) {z : sq_matrix D.n ℤ} (c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) : γ.1 * z = z * γ.1 := by
  obtain ⟨a, b⟩ := ((field_property_instance D M).1 γ).1 h
  have k : ∀ z, main_hypothesis_structure_hypothesis_chains_and_bounded_existence (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := ring_equiv_fixes_zeta3 l_fixes_vector_c (posDef_simultaneous_diagonalization_lie D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => transfer_structure_congruence.congruent_mod_N_refl) (fun _ _ => γ.mul_inv ▸ transfer_structure_congruence.congruent_mod_N_refl) (transfer_structure_congruence.approx_cong_of_dvd d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨eigenvector_transpose_commutation (central_element_commutes_after_reduction c) _, _, fun x => ?_, k z⟩) z c _ (k z)
  · conv_rhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.parabolic_automorphism_structure.action_preserves_membership a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
theorem inverse_property (γ : gl_int D.n) : (map_int_to_rat γ.1)⁻¹ = map_int_to_rat γ⁻¹.1 := inv_eq_right_inv (gl_int_to_matrix_R_inv γ).1
theorem unit_for (h : γ ∈ D.tag_of M) : multiplier_structure D D 1 (map_int_to_rat γ.1) := by
  have k : ∀ γ ∈ D.tag_of M, D.Hom D (map_int_to_rat γ.1) := fun γ h => ((field_property_instance D M).2 γ (((field_property_instance D M).1 γ).1 h).1).2.2
  rw [iff_integral_extension_automorphism, inverse_property, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (gl_int_to_matrix_R_inv γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem zeta_first_n_coords {n : ℕ} (A : sq_matrix n ℤ) : le_pow_base_bound (map_int_to_rat A) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem int_matrix_entries_integral {n : ℕ} {S : Subring ℂ} (A : sq_matrix n ℤ) : matrix_entries_in_subring_factorization_bound_matrix_iterates S (le_pow_base_bound (map_int_to_rat A)) := zeta_first_n_coords A ▸ fun _ _ => intCast_mem S _
theorem membership_in_rho_H_iff : β ∈ ρ.H v.V p M σ ↔ multiplier_structure D D p β ∧ Eqv p M β 1 ∧ Commute β (map_int_to_rat ρ.ω) ∧
    matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * le_pow_base_bound β) ∧ ¬ matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound β) := by
  simp only [matrix_entries_in_subring_factorization_bound_matrix_iterates, not_forall]; rfl
theorem commute_implies_mul_commute (h : Commute β (map_int_to_rat ρ.ω)) : (ρ.ω.map Int.cast - ρ.a σ • 1) * le_pow_base_bound β = le_pow_base_bound β * (ρ.ω.map Int.cast - ρ.a σ • 1) := by
  rw [← zeta_first_n_coords, sub_mul, mul_sub, ← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4, h.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem commute_inverse (h : multiplier_structure D D d β) {z} (c : Commute β z) : Commute β⁻¹ z := show β⁻¹ * z = z * β⁻¹ by
  linear_combination (norm := noncomm_ring) left_inv_2 h * z * β⁻¹ - β⁻¹ * z * right_inv_2 h - β⁻¹ * c.eq * β⁻¹
theorem adjugate_relation_inverse (h : multiplier_structure D D d β) : transpose_relation D.L ℂ * le_pow_base_bound β⁻¹ = (le_pow_base_bound β)ᵀ * transpose_relation D.L ℂ := by
  conv_lhs => rw [← (weight_and_action h).transpose_relation (unit_mul_inv_eq_one_sieve_and_relation_foundation h), mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation h, mul_one]
theorem lattice_matrix_times_element_integral {S : Subring ℂ} : matrix_entries_in_subring_factorization_bound_matrix_iterates S (transpose_relation D.L ℂ) := fun _ _ => intCast_mem _ _
section
variable (k : (transpose_relation D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem derivation_vanishes_on_k0 {X : sq_matrix D.n ℂ} (h : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (transpose_relation D.L ℂ * X)) : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring X := fun i j =>
  lattice_matrix_times_element_integral.unique_solution_bound (x := fun i => X i j) k (inv_mul_cancel₀ (M_nonsingular D.mem)) (fun i => h i j) i
theorem inverse_in_rho_H (h : β ∈ ρ.H v.V p M σ) : β⁻¹ ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := membership_in_rho_H_iff.1 h
  refine membership_in_rho_H_iff.2 ⟨inv_integral_extension_automorphism a, equiv_symm_inner_product_convergence ?_, commute_inverse a c, derivation_vanishes_on_k0 k ?_, fun m => n (derivation_vanishes_on_k0 k ?_)⟩
  · have := eqv_mul_left (j := 1) ((pow_one p).symm ▸ (iff_integral_extension_automorphism.1 a).2.2.2.2.2) b
    rwa [left_inv_2 a, mul_one] at this
  · rw [commute_implies_mul_commute (commute_inverse a c), ← mul_assoc, adjugate_relation_inverse a, mul_assoc, show transpose_relation D.L ℂ * (ρ.ω.map Int.cast - ρ.a σ • 1) =
      (ρ.ω.map Int.cast - ρ.a σ • 1)ᵀ * transpose_relation D.L ℂ by simp [mul_sub, sub_mul, representation_transpose_commute], ← mul_assoc, ← transpose_mul]
    exact matrix_entries_in_subring_factorization_bound_matrix_iterates.mul (fun i j => e j i) lattice_matrix_times_element_integral
  · rw [← hom_inverse_involutive a, adjugate_relation_inverse (inv_integral_extension_automorphism a)]
    exact matrix_entries_in_subring_factorization_bound_matrix_iterates.mul (fun i j => m j i) lattice_matrix_times_element_integral
theorem no_conjugation_into_subring (h : β ∈ ρ.H v.V p M σ) (m : ∀ i, matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound β⁻¹ * le_pow_base_bound (ad D.L ℚ (Pi.single i 1)) * le_pow_base_bound β)) : False := by
  refine (membership_in_rho_H_iff.1 (inverse_in_rho_H k h)).2.2.2.2 (derivation_vanishes_on_k0 k fun i j => ?_)
  have e := m j
  rw [show le_pow_base_bound (ad D.L ℚ _) = _ from map_ad_map (Rat.castHom ℂ) _, ← (weight_and_action (inv_integral_extension_automorphism h.1)).ad_linear_expansion (norm_of_unit_mul_inv_eq_one h.1),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (transpose_relation D.L ℂ * le_pow_base_bound β⁻¹) i j = Pi.single i 1 ⬝ᵥ transpose_relation D.L ℂ *ᵥ le_pow_base_bound β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], ad_trace_bilinear_form]
  refine sum_mem fun y _ => (matrix_entries_in_subring_factorization_bound_matrix_iterates.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem scalar_mul_preserves_rho_H (l_fixes_vector_c : transfer_structure_congruence.uniform_scaling_bound) (d : 3 ∣ M) (g : γ ∈ D.tag_of M) (h : β ∈ ρ.H v.V p M σ) : map_int_to_rat γ.1 * β ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := membership_in_rho_H_iff.1 h
  have o : Commute (map_int_to_rat γ.1) (map_int_to_rat ρ.ω) := (mul_integral_extension_automorphism_2 ..).symm.trans ((congrArg map_int_to_rat (commutation_divisibility l_fixes_vector_c d g ρ.exists_commute.2.1)).trans (mul_integral_extension_automorphism_2 ..))
  refine membership_in_rho_H_iff.2 ⟨one_mul p ▸ mul_integral_extension_automorphism_3 (unit_for g) a, equiv_trans_inner_product_convergence ?_ b, o.mul_left c, ?_, fun m => n ?_⟩
  · simpa only [norm_one_integral_extension_automorphism, one_mul] using eqv_mul_right (j := 1) ((pow_one p).symm ▸ (iff_integral_extension_automorphism.1 a).2.2.2.2.1) (equiv_implies_eqv (((field_property_instance D M).1 γ).1 g).2)
  · rw [mul_integral_extension_automorphism_4, ← mul_assoc, commute_implies_mul_commute o, mul_assoc]; exact (int_matrix_entries_integral _).mul e
  · simpa only [← mul_integral_extension_automorphism_4, ← mul_assoc, ← inverse_property, left_inv_2 (unit_for g), one_mul] using (int_matrix_entries_integral γ⁻¹.1).mul m
theorem eigenbasis_diagonalization (ρ : triangular_group_structure D 𝔱) : ∃ (E E' : sq_matrix D.n ℂ) (t : Fin D.n ≃ Fin ρ.r × Fin 3), E' * E = 1 ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring E ∧
    matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring E' ∧ (∀ i j, E i j = ρ.e (t j) i) ∧
      ∀ (X : sq_matrix D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ ρ.e i = l i • ρ.e i) → X = E * diagonal (l ∘ t) * E' := by
  let t := (Pi.basisFun ℂ (Fin D.n)).indexEquiv ρ.e
  let e := ρ.e.reindex t.symm
  let E : sq_matrix D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have r : ∀ j, e j = ρ.e (t j) := ρ.e.reindex_apply _
  have q : matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (show IsAlgebraic ℚ (e j i) from r j ▸ ρ.alg _ i)
  refine ⟨E, _, t, i, q, fun a j => q.unique_solution_bound (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (algebraic_closure_Q_in_C.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => (i' ▸ matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2 : matrix_entries_in_subring_factorization_bound_matrix_iterates _ (E * _)) a j) a, fun a j => congrFun (r j) a, fun X l h => ?_⟩
  rw [show E * diagonal (l ∘ t) = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans
    (congrFun (show X *ᵥ e j = l (t j) • e j from r j ▸ h _) a).symm), mul_assoc, i', mul_one]
theorem diagonal_subring_membership_iff {S : Subring ℂ} {E E' : sq_matrix D.n ℂ} (i : E' * E = 1) (a : matrix_entries_in_subring_factorization_bound_matrix_iterates S E) (a' : matrix_entries_in_subring_factorization_bound_matrix_iterates S E') {l : Fin D.n → ℂ} :
    matrix_entries_in_subring_factorization_bound_matrix_iterates S (E * diagonal l * E') ↔ ∀ j, l j ∈ S := by
  refine ⟨fun h j => ?_, fun h => (a.mul fun x y => ?_).mul a'⟩
  · simpa only [← mul_assoc, i, one_mul, mul_assoc _ E' E, mul_one, diagonal_apply_eq] using (a'.mul h).mul a j j
  · rw [diagonal_apply]; split_ifs; exacts [h x, zero_mem _]

open IsLocalRing in
theorem count_in_set (l_fixes_vector_c : transfer_structure_congruence.uniform_scaling_bound) (opaque_theorem_with_five_hypotheses : ad_image_span_condition) (trace_norm_lt_one_implies_x_small : modular_bilinear_vanishing) (abs_le_one_cases : isotropic_subspace_structure) : m_def_7 := fun D 𝔱 ρ M M0 block_matrix_type sc_inv_lam_pow_c => by
  classical
  obtain ⟨E, E', t, i, e_poly, h_matrix_inv, -, dg⟩ := eigenbasis_diagonalization ρ
  have h_mul_decompose := dg _ _ ρ.exists_commute.2.2
  have am : ∀ {S : Subring ℂ}, matrix_entries_in_subring_factorization_bound_matrix_iterates S E → matrix_entries_in_subring_factorization_bound_matrix_iterates S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonal_subring_membership_iff i a a').1 (h_mul_decompose ▸ zeta_first_n_coords ρ.ω ▸ int_matrix_entries_integral ρ.ω) _
    rwa [t.apply_symm_apply] at this
  obtain ⟨N, triangular_action_conditions, H⟩ := dense_intersection (dense_intersection (large_prime_predicate M) (dense_intersection (matrix_subring_condition_predicate e_poly) (matrix_subring_condition_predicate h_matrix_inv))) (dense_intersection (dense_intersection (induction_into_subalgebra (algebraic_closure_Q_in_C.inv_mem (lattice_matrix_times_element_integral (D := D) (S := algebraic_closure_Q_in_C.toSubalgebra.toSubring)).det))
    (ab_bindall fun σ => ab_bindall fun τ => induction_into_subalgebra (algebraic_closure_Q_in_C.inv_mem (algebraic_closure_Q_in_C.sub_mem (am e_poly h_matrix_inv σ) (am e_poly h_matrix_inv τ)))))
      (ab_bindall fun j => span_extension_predicate (opaque_theorem_with_five_hypotheses D M M0 block_matrix_type sc_inv_lam_pow_c (Pi.single j 1))))
  refine ⟨N, triangular_action_conditions, fun p hp d V l σ => ?_⟩
  obtain ⟨⟨tower_one_lower_bound, a, a'⟩, ⟨k, u⟩, sp⟩ := H p hp d V l l
  obtain ⟨v, rfl⟩ : ∃ v : transcendental_witness p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have := Nat.le_of_dvd M0 block_matrix_type
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using submatrix_2 m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have inverse_right_mul_eq_one : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (inverse_right_mul_eq_one β ▸ inverse_in_rho_H k h), fun γ m => ?_, by_contra fun n => no_conjugation_into_subring k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact scalar_mul_preserves_rho_H l_fixes_vector_c block_matrix_type b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, inverse_right_mul_eq_one, e] at b
      rw [← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4]
      exact (congrArg (fun X => matrix_entries_in_subring_factorization_bound_matrix_iterates _ (le_pow_base_bound X)) b).mpr (int_matrix_entries_integral _)
    have := Fact.mk hp
    have := weighted_trace (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : sq_matrix D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : sq_matrix D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_mul_decompose.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have determinant_nat_abs : ∀ (R : Type) [CommRing R], (transpose_relation D.L R).det = (transpose_relation D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := eigenvalue_submodule_bound ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.exists_commute.1.ne n)) (u _ _) ((residue_zero_iff_valuation_lt_one_etale_ring_hom (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (representation_transpose_commute ρ _) (fun z => nu (M_nonsingular D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((determinant_nat_abs _).symm.trans z)
        rw [determinant_nat_abs, e, Int.cast_mul, Int.cast_natCast]; exact submatrix_2 (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := abs_le_one_cases _ p _ W (by omega) ad_trace_form_symmetric w_of_EE_identity w_of_WEx_identity
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have real_inner_product_compatibility : ∀ {B B' : sq_matrix D.n ℤ} {β β'}, map_int_to_rat B = (p : ℚ) • β → map_int_to_rat B' = (p : ℚ) • β' → map_int_to_rat (Bᵀ * transpose_relation D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * transpose_relation D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, show map_int_to_rat Bᵀ = (map_int_to_rat B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let local_chart_structure_nonvanishing_interpolation := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, map_int_to_rat B = (p : ℚ) • μ β ∧ congruent_mod_n (p ^ 2) (Bᵀ * transpose_relation D.L ℤ * B) 0 ∧
      ∃ u : vec_2 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, local_chart_structure_nonvanishing_interpolation β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := membership_in_rho_H_iff.1 h
      obtain ⟨-, bound_iterated, k_leq_R_bound, -, ⟨B, eB⟩, -⟩ := iff_integral_extension_automorphism.1 b
      have o : Bᵀ * transpose_relation D.L ℤ * B = (p : ℤ) ^ 2 • transpose_relation D.L ℤ := norm_injective (by rw [real_inner_product_compatibility eB eB, L.parabolic_automorphism_structure.transpose_relation k_leq_R_bound.1 bound_iterated, coe_int_smul_compat]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ transpose_relation D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, transpose_relation, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have inverse_twelve_k_sq : B.map Int.cast = (p : ℂ) • le_pow_base_bound (μ β) := (zeta_first_n_coords B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have scaled_card_term : ∀ j, x j ∈ W := fun j => W_cubed_zero _ (funext fun y => by
        have := (residue_zero_iff_valuation_lt_one_etale_ring_hom ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : sq_matrix D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * le_pow_base_bound (μ β) : sq_matrix D.n ℂ) := by
            rw [← mul_smul_comm, ← inverse_twelve_k_sq, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (submatrix_2 (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * le_pow_base_bound (μ β) y j by simpa [e] using congrFun₂ inverse_twelve_k_sq y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (scaled_card_term j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (scaled_card_term j) _ (scaled_card_term j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨transpose_relation D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, local_chart_structure_nonvanishing_interpolation β s → local_chart_structure_nonvanishing_interpolation β' s → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using trace_norm_lt_one_implies_x_small _ p _ B B' s hp (by omega) ad_trace_form_symmetric (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : map_int_to_rat (of Z) = (μ β)ᵀ * transpose_relation D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (real_inner_product_compatibility e e') x y))
      refine derivation_vanishes_on_k0 k ?_
      have := int_matrix_entries_integral (S := v.V.toSubring) (of Z)
      rwa [o, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, show le_pow_base_bound (transpose_relation D.L ℚ) = transpose_relation D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show le_pow_base_bound (μ β)ᵀ = (le_pow_base_bound (μ β))ᵀ from rfl, ← adjugate_relation_inverse h.1, mul_assoc, ← mul_integral_extension_automorphism_4] at this
    choose! y hy using fun s (h : ∃ β, local_chart_structure_nonvanishing_interpolation β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := lift_to_set_member hp (Nat.coprime_of_lt_prime M0.ne' tower_one_lower_bound hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (equiv_trans_inner_product_convergence c'.1.2.1 (equiv_symm_inner_product_convergence h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, inverse_right_mul_eq_one, e, ← mul_assoc, left_inv_2 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using fixed_weight_structure.group_element_eigenvalue ρ.wt (weight_and_action hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (linear_map_norm_smul δ _).symm.trans (congrArg unit_conjugate ((coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (f a m))))) (ρ.tor τ)
  have h_delta_eq := dg _ _ hx
  have commutation_with_action : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk h_delta_eq fun j => commutation_with_action _
  obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 hk
  have q' := equiv_scaling_preservation (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (iff_integral_extension_automorphism.1 h).2.2.2.2.1.choose_spec (iff_integral_extension_automorphism.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (norm_is_integral_at_p (v := v) hp co h).le constructed_subring_le_valuation_ring
  have r' := (norm_is_integral_at_p (v := v) hp co (inv_integral_extension_automorphism h)).le constructed_subring_le_valuation_ring
  refine membership_in_rho_H_iff.2 ⟨prime_divisibility_from_equiv hp v co h (inv_integral_extension_automorphism h) (iff_integral_extension_automorphism.2 ⟨hp.pos, h1, h2, h3, coprime_power_reduction hp hk c1, coprime_power_reduction hp (inv_integral_extension_automorphism hk) c2⟩) (norm_one_integral_extension_automorphism.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (commute_inverse h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((mul_integral_extension_automorphism_4 ..).trans (Eq.trans ?_ (mul_integral_extension_automorphism_4 ..).symm))
    exact fixed_weight_structure.eigenvector_separation ρ.e fun j => by simp only [zeta_first_n_coords, ← mulVec_mulVec, ρ.exists_commute.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← mul_assoc, ← mul_assoc, commute_implies_mul_commute c, mul_assoc (le_pow_base_bound η), dg (_ * le_pow_base_bound δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.exists_commute.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((diagonal_subring_membership_iff i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (mem_of_valuation_le_one_2 (by simp [commutation_with_action, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4, mul_assoc, mul_assoc, left_inv_2 h, mul_one, ← mul_assoc, left_inv_2 h, one_mul, h_delta_eq, diagonal_subring_membership_iff i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (mem_of_valuation_le_one_2 ?_) l
    simpa [commutation_with_action] using r_le_f_r (this (t.symm (σ, 2)))

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
