import Proofs.group_decomposition_bound
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing MvPolynomial
variable {Λ : lie_algebra_basis_structure l} {y y₀ : vec_2 n R} {t t' : Fin l → R} {g u : sq_matrix n R} {w : integer_vector_equiv l}

def dot_product_eval (v : Fin l → ℤ) (t : Fin l → R) : R := (fun k => (v k : R)) ⬝ᵥ t
theorem dot_product_single_basis (k) (t : Fin l → R) : dot_product_eval (Pi.single k 1) t = t k := by simp [dot_product_eval, dotProduct, Pi.single_apply]
theorem dot_product_linear_map_commutes {ω : commutant_of_J l} (h : ∀ k, dot_product_eval (ω (Pi.single k 1)) t = t' k) (v) : dot_product_eval (ω v) t = dot_product_eval v t' := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [dot_product_eval, dotProduct, ← h, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem Std.finite_set_of_standard_forms (σ : Std H) : (transform_submonoid H Λ : Set (commutant_of_J l)).Finite :=
  Set.Finite.of_injOn (f := fun (w : commutant_of_J l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h b => (σ.submonoid_element_properties h).1 _ ⟨b, rfl⟩)
    (fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b) (Set.Finite.pi' fun _ => Set.finite_range _)
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (s : Finset (commutant_of_J l)) (t : Fin l → R) : MvPolynomial (Option (Fin l)) R :=
  ∏ ω ∈ s, (X none - ∑ k, C (dot_product_eval (ω (Pi.single k 1)) t) * X (some k))
variable (H) in
def structure_lt_m (y : vec_2 n R) (t : Fin l → R) : Prop :=
  ∃ g ∈ G H ⊤ (⊤ : Subring R), ∃ y₀ ∈ vanishing_submodule_algebraic_group_decomposition H R {0}, g *ᵥ y - y₀ ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set 1) ∧ ad H.L R y₀ = digit_weighted_with_piecewise_gamma H t
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem poly_product_map_compat (s) (t : Fin l → R) : map φ (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition s t) = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition s (φ ∘ t) := by simp [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, dot_product_eval, dotProduct]
theorem matrix_map_compat (t : Fin l → R) : φ.mapMatrix (digit_weighted_with_piecewise_gamma H t) = digit_weighted_with_piecewise_gamma H (φ ∘ t) := by simp [digit_weighted_with_piecewise_gamma, diagonal_map, dotProduct]
theorem structure_lt_m.map (h2 : IsUnit (2 : R)) (h : structure_lt_m H y t) : structure_lt_m H (φ ∘ y) (φ ∘ t) :=
  let ⟨_, a, y₀, b, c, d⟩ := h
  ⟨_, map_matrix_preserves_group φ h2 a, _, map_preserves_algebraic_group_decomposition_2 φ b, by rw [map_matrix_mul_vec_commute]; exact fun i e => (map_sub φ _ _).symm.trans (map_preserves_algebraic_group_decomposition_2 φ c i e), by rw [← map_ad_map, d, matrix_map_compat]⟩
end
theorem Std.matrix_injective_algebraic_group_decomposition (σ : Std H) (h : digit_weighted_with_piecewise_gamma H t = digit_weighted_with_piecewise_gamma H t') : t = t' := funext fun k => by
  obtain ⟨b, e⟩ := σ.base.1 k
  rw [← dot_product_single_basis k t, ← dot_product_single_basis k t', ← e]; exact congrFun (diagonal_injective h) b
theorem Std.rep (σ : Std H) (hg : g ∈ G H ⊤ ⊤) (h : g *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H R (differential_matrix_data (l := l) 1)) : ∃ t, structure_lt_m H y t :=
  let ⟨p, a, b⟩ := decompose_weighted_element (differential_order.all_ones_satisfies_weight_condition σ) h; let ⟨t, c⟩ := σ.admissible_decomposition a; ⟨t, g, hg, p, a, b, c⟩
theorem nonzero_membership (h : y ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set 1)) : y ∈ vanishing_submodule_algebraic_group_decomposition H R {0}ᶜ := fun a b => h a (by simp [show H.wt a = 0 from not_not.1 b, positive_dot_set])
theorem hypothesis_structure_nonzero_weights.group_action_preserves_coset (γ : hypothesis_structure_nonzero_weights H R) (hu : u ∈ p_adic_field_data H Λ ⊤ 1) (h0 : y₀ ∈ vanishing_submodule_algebraic_group_decomposition H R {0}) (h : y - y₀ ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set 1)) : u *ᵥ y - y₀ ∈ vanishing_submodule_algebraic_group_decomposition H R (positive_dot_set 1) := by
  convert add_mem ((nonneg_stabilizer_decomposition (γ.mem_unipotent_of_mem_congruous hu)).1 _ h) (mulVec_composite_vanishing (γ.up_positive_definite_criterion.1 hu).2 h0 (by rintro v a _ rfl; rw [add_zero]; exact a.2)) using 1
  rw [mulVec_sub, sub_mulVec, one_mulVec, sub_add_sub_cancel]
theorem Std.finset_valuation_eq_of_pointwise_eq (σ : Std H) {ω} (h : ω ∈ transform_submonoid H Λ) (e : ∀ v, dot_product_eval (ω v) t = dot_product_eval v t') : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := Λ)).toFinset t' = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := Λ)).toFinset t :=
  let ⟨ω', a, b, c⟩ := submonoid_le_normalizer h
  Finset.prod_nbij' (ω * ·) (ω' * ·) (fun _ f => by simpa using mul_mem h (by simpa using f)) (fun _ f => by simpa using mul_mem a (by simpa using f))
    (fun _ _ => by simp only [← mul_assoc, c, one_mul]) (fun _ _ => by simp only [← mul_assoc, b, one_mul]) fun _ _ => by
      simp only [Module.End.mul_apply, e]
theorem exists_element_matching_valuation_algebraic_group_decomposition [IsDomain R] {s : Finset (commutant_of_J l)} (h : 1 ∈ s) (e : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition s t = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition s t') : ∃ ω ∈ s, ∀ v, dot_product_eval (ω v) t = dot_product_eval v t' := by
  have := congrArg (aeval fun o : Option (Fin l) => (o.elim (∑ k, C (t' k) * X k) X : MvPolynomial (Fin l) R)) e
  simp only [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, map_prod] at this
  obtain ⟨ω, a, b⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero h (by simp [dot_product_single_basis])))
  exact ⟨ω, a, dot_product_linear_map_commutes fun k => Eq.symm (by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single k 1)) b)⟩
theorem structure_lt_m.int {A : Type} [CommRing A] (φ : A →+* R) (γ : hypothesis_structure_nonzero_weights H R) {y : vec_2 n A} (h : structure_lt_m H (φ ∘ y) t) (a) : φ.IsIntegralElem (dot_product_eval (H.wt a) t) := by
  obtain ⟨g, g1, p, -, p2, two_pow_le_ack_three⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.G_has_inverses g1
  have h1 := ad_vanishing_in_weight_support p2
  rw [ad_subtractive_simultaneous_diagonalization_lie, two_pow_le_ack_three] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L R (φ ∘ y)))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.group_G_le_weight_submonoid g1).1 (φ ∘ y)) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (power_preserves_nilpotent_set h1 i a a (by simp [positive_dot_set])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  refine ⟨_, charpoly_monic (ad H.L A y), ?_⟩
  rw [← Polynomial.eval_map, ← charpoly_map, ← φ.mapMatrix_apply, map_ad_map, Polynomial.eval_eq_sum_range]
  exact h2
theorem structure_lt_m.val {K : Type} [Field K] {O : ValuationSubring K} (δ : graded_hopf_algebra_structure H O) {y : vec_2 n O} {t} (h : structure_lt_m H (O.subtype ∘ y) t) :
    ∃ t₀, O.subtype ∘ t₀ = t ∧ structure_lt_m H y t₀ := by
  obtain ⟨g, g1, p, p1, p2, two_pow_le_ack_three⟩ := h
  obtain ⟨u, u1, _, r1, k, matrix_right_inverse, matrix_left_inverse⟩ := matrix_factorization_in_valuation δ g1
  obtain ⟨z, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 r1
  have h1 := (nonneg_stabilizer_decomposition (torus_le_unipotent_submonoid _ r1).2).1 _ ((δ.map O.subtype).group_action_preserves_coset u1 p1 p2)
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← matrix_left_inverse, map_matrix_mul_vec_commute, show differential_order.diagonal_torus_element_root_group_frobenius H z *ᵥ p = p from funext fun a => by
    by_cases e : H.wt a = 0 <;> simp [differential_order.diagonal_torus_element_root_group_frobenius, mulVec_diagonal, e, differential_order.prod_pow_units_at_zero_equals_one, p1 a]] at h1
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := decompose_weighted_element (differential_order.all_ones_satisfies_weight_condition δ.constant_direction_field) (reflect_injective_algebraic_group_decomposition_2 _ O.subtype_injective (y := k *ᵥ y) (sub_add_cancel (O.subtype ∘ (k *ᵥ y)) p ▸
    add_mem (fun a b => h1 a fun c => b (le_of_lt c : 0 ≤ H.wt a ⬝ᵥ 1)) fun a b => p1 a fun c => b (c ▸ zero_mem (differential_matrix_data (l := l) 1))))
  obtain ⟨t₀, ev_negation_identity⟩ := δ.constant_direction_field.admissible_decomposition q_bracket_bound
  refine ⟨t₀, δ.constant_direction_field.matrix_injective_algebraic_group_decomposition ?_, k, matrix_right_inverse, q, q_bracket_bound, pm_identity, ev_negation_identity⟩
  rw [← matrix_map_compat, ← ev_negation_identity, map_ad_map, ← two_pow_le_ack_three, sub_eq_zero.1 (complementary_intersection_trivial (sub_mem (map_preserves_algebraic_group_decomposition_2 O.subtype q_bracket_bound) p1) (nonzero_membership ?_))]
  convert sub_mem h1 (map_preserves_algebraic_group_decomposition_2 O.subtype pm_identity) using 1
  ext; simp
theorem alg_closure_extends_to_alg_closed {A K : Type} [CommRing A] [IsDomain A] [Field K] [IsAlgClosed K] (f : A →+* K) (i : Function.Injective f) :
    ∃ e : AlgebraicClosure (FractionRing A) →+* K, e.comp (algebraMap A _) = f := by
  let _ := (IsFractionRing.lift i : FractionRing A →+* K).toAlgebra
  let e : AlgebraicClosure (FractionRing A) →ₐ[FractionRing A] K := IsAlgClosed.lift
  exact ⟨e.toRingHom, RingHom.ext fun a => (e.commutes (algebraMap A _ a)).trans (IsFractionRing.lift_algebraMap i a)⟩
theorem structure_lt_m.is_lift_unique {k : Type} [Field k] (γ : unit_separated_ring H k) {y : vec_2 n k} {t t'} (h : structure_lt_m H y t) (h' : structure_lt_m H y t') :
    approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (γ.constant_direction_field.finite_set_of_standard_forms (Λ := ⊤)).toFinset t' = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (γ.constant_direction_field.finite_set_of_standard_forms (Λ := ⊤)).toFinset t := by
  obtain ⟨g, g1, p, p1, p2, two_pow_le_ack_three⟩ := h
  obtain ⟨f, f1, q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := h'
  obtain ⟨f', f2, -, l_fixes_vector_c⟩ := γ.G_has_inverses f1
  obtain ⟨u, u1, s, ⟨s1, w, s2, cancellation_mod_three⟩, v, v1, e⟩ := γ.bruhat_decomposition_gauss (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) (mul_mem g1 f2)
  obtain ⟨u', double_submodule_via_product, -, triple_product_of_t_minus_one_is_zero⟩ := γ.U_has_inverses u1
  have h1 := nonzero_membership (γ.group_action_preserves_coset double_submodule_via_product p1 p2)
  rw [← mul_one g, ← l_fixes_vector_c, ← mul_assoc, e, mulVec_mulVec, mul_assoc u, mul_assoc u, ← mul_assoc u', triple_product_of_t_minus_one_is_zero, one_mul, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  have h2 := sub_mem h1 (mulVec_preserves_vanishing (g := s) (S := {0}ᶜ) (fun a b c d => s2 a b fun z => d ((map_eq_zero_iff w w.injective).1 (z.symm.trans (not_not.1 c))))
    (nonzero_membership (γ.group_action_preserves_coset v1 q_bracket_bound pm_identity)))
  rw [mulVec_sub s, sub_sub_sub_cancel_left] at h2
  have h3 := (γ.group_G_le_weight_submonoid s1).1 q
  rw [sub_eq_zero.1 (complementary_intersection_trivial (sub_mem (mulVec_preserves_vanishing (S := {0}) (S' := {0}) (fun a b c d => s2 a b fun z => c (z.trans ((congrArg w d).trans (map_zero w)))) q_bracket_bound) p1) h2),
    two_pow_le_ack_three, ev_negation_identity] at h3
  refine γ.constant_direction_field.finset_valuation_eq_of_pointwise_eq cancellation_mod_three (dot_product_linear_map_commutes fun j => ?_)
  obtain ⟨b, hb⟩ := γ.constant_direction_field.base.1 j
  obtain ⟨a, ha⟩ := differential_order.invertible_matrix_nonzero_column (γ.G_has_inverses s1).choose_spec.2.1 b
  have := congrFun₂ h3 a b
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, mul_diagonal, diagonal_mul, mul_comm, not_not.1 (mt (s2 a b) ha), hb] at this
  exact (mul_right_cancel₀ ha this).symm.trans (dot_product_single_basis j t')

theorem full_rank_square_matrix_invertible (reg : ring_closure_property) : product_in_number_field := fun n l H σ => by
  classical
  obtain ⟨c1, c0, h1⟩ := exists_uniform_bound_for_structural_properties reg σ
  obtain ⟨c2, -, h2⟩ := σ.parameterized_level_map
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : vec_2 n k, ∃ t, structure_lt_m H y t := fun k _ _ u y =>
    let ⟨γ, δ, t_is_divisible_by_p⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.group_action_reach_target δ (t_is_divisible_by_p ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have h_gamma_nonneg := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom h_gamma_nonneg.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((poly_product_map_compat _ _ _).trans (ht.is_lift_unique h_gamma_nonneg this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := poly_product_map_compat (integralClosure A K).val.toRingHom (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact dot_product_single_basis j t ▸ e ▸ ht.int _ h_gamma_nonneg.tohypothesis_structure_nonzero_weights b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : vec_2 n k) s, structure_lt_m H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, bound_iterated, k_leq_R_bound⟩ := toZModPow_injective (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := alg_closure_extends_to_alg_closed (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (bound_iterated _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using k_leq_R_bound (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := structure_lt_m.val δ (y := β' ∘ X) (by
      have := ht.map e h_gamma_nonneg.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have sum_bounded_by_next_growth := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at sum_bounded_by_next_growth
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, poly_product_map_compat, poly_product_map_compat, t1]), poly_product_map_compat, poly_product_map_compat]
    exact (hs.map lam (h2 k u).1.two).is_lift_unique (γ.map (residue O)) sum_bounded_by_next_growth
  refine ⟨c1 + c2, by omega, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (map_matrix_preserves_group φ γ.two ((K_equals_G_when_two_is_unit γ.two).le hg)), by
      rwa [← mulVec_mulVec, map_matrix_mul_vec_commute]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.admissible_decomposition (y := y) a
  obtain ⟨s', hs'⟩ := σ.admissible_decomposition (y := y') a'
  obtain ⟨ω, one_le_I_one, one_le_two_pow_nat⟩ := exists_element_matching_valuation_algebraic_group_decomposition (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.linear_map_lift_to_group_element (Λ := ⊤) (by simpa using one_le_I_one)
  obtain ⟨g', -, eta2_over_eta3_cubed, -⟩ := γ.G_has_inverses g1
  refine ⟨g, γ.element_of_group_in_normalizer ⟨g1, w, g2, by simpa using one_le_I_one⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [ad_subtractive_simultaneous_diagonalization_lie, (γ.group_G_le_weight_submonoid g1).1.ad_linear_expansion eta2_over_eta3_cubed, hs, hs', show g * digit_weighted_with_piecewise_gamma H s = digit_weighted_with_piecewise_gamma H s' * g from Matrix.ext fun p q => ?_, mul_assoc, eta2_over_eta3_cubed, mul_one, sub_self]
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (one_le_two_pow_nat _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]

end almost_complex_lattice_automorphic.algebraic_group_decomposition
