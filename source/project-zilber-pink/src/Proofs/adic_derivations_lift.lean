import Proofs.derivation_levi_rule
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion
open Matrix MvPowerSeries filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)

variable {n l p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A : Type} [CommRing A]

theorem ad_diagonal_commutation (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : vec_2 n A) :
    ad H.L A (directional_log_derivative p H μ A *ᵥ x) * directional_log_derivative p H μ A = (p : A) • directional_log_derivative p H μ A * ad H.L A x := by
  rw [directional_log_derivative, ← diagonal_smul]
  refine (diag_weight_shift (μ := μ) _ _ _ (fun q i j e => ?_) x).symm
  have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]; congr 1; omega
theorem ad_operator_alternate_commutation (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : vec_2 n A) :
    weight_condition_commute_frobenius p H μ A * ad H.L A (directional_log_derivative p H μ A *ᵥ x) = (p : A) • ad H.L A x * weight_condition_commute_frobenius p H μ A := by
  ext i j
  simp only [weight_condition_commute_frobenius, directional_log_derivative, mul_diagonal, diagonal_mul, ad_formula_weight_support_and_adic_conditions, mulVec_diagonal, Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  have e : H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ := by rw [H.to_onnf_abbrev q j i z, add_dotProduct]
  have : (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat * p ^ (1 + H.wt q ⬝ᵥ μ).toNat = p * p ^ (1 - H.wt j ⬝ᵥ μ).toNat := by
    have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
    rw [← pow_succ', ← pow_add]; congr 1; omega
  linear_combination (x q * H.L.c q i j) * this
theorem derivation_kills_diagonal_powers (d : Derivation ℤ A A) (k : Fin n → ℕ) : (diagonal fun i => (p : A) ^ k i).map d = 0 := by
  ext i j
  rw [map_apply, diagonal_apply]
  split_ifs
  · rw [← Nat.cast_pow]; exact d.map_natCast _
  · exact map_zero d
theorem exponential_map_derivation (G : hypothesis_structure_nonzero_weights H μ A) (d : Derivation ℤ A A) {Z : vec_2 n A} (a : main_arithmetic_geometry_results H μ Λ Z) (b : main_arithmetic_geometry_results H μ Λ (d ∘ Z)) :
    (ex H Z).map d = ex H Z * ad H.L A (d ∘ Z) := by
  have h0 : d (Ring.inverse 2) = 0 := by
    have := congrArg d G.iterate_R_ge_two
    rw [d.leibniz, d.map_one_eq_zero, show d 2 = 0 from d.map_natCast 2, smul_zero, zero_add, smul_eq_mul] at this
    rw [← one_mul (d _), ← G.iterate_R_ge_two, mul_assoc, this, mul_zero]
  have h1 : (ex H Z).map d = (ad H.L A Z).map d + Ring.inverse (2 : A) • (ad H.L A Z * ad H.L A Z).map d := by
    ext i j
    simp [ex, sq, h0, one_apply, apply_ite d]
  have h2 := L.ad_antisymmetry_lie_algebra_adjoint_properties (L := H.L) Z (d ∘ Z)
  rw [G.ad_orthogonality a b, L.ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at h2
  rw [h1, derivation_matrix_product_levi, derivation_ad_map, ← h2, ← two_smul A, smul_smul, G.iterate_R_ge_two, one_smul, ex, add_mul, add_mul, one_mul, smul_mul_assoc, sq,
    mul_assoc, G.three_way_shifted_sum a a b, smul_zero, add_zero]
theorem derivation_power_product_rule_teichmuller_lift_and_adic_derivations (d : jacobian_criterion_structure A) (k : ℕ) {a b c f g : A} (h0 : d a = 0) (h1 : d f = c * b * g) : d (a ^ k * f) = b * a ^ k * c * g := by
  rw [derivation_levi_rule, derivation_power_rule_teichmuller_lift_and_adic_derivations, h0, h1]; ring
theorem matvec_mem_S {I : Ideal A} {v : vec_2 n A} (M : sq_matrix n A) (i) (h : ∀ j, M i j ≠ 0 → v j ∈ I) : (M *ᵥ v) i ∈ I := by
  show ∑ j, M i j * v j ∈ I
  refine sum_mem fun j _ => ?_
  by_cases z : M i j = 0
  · simp [z]
  · exact I.mul_mem_left _ (h j z)

theorem p_adic_lift_to_power_series_holds : p_adic_lift_to_power_series := fun n l H s => (lift_preserves_property_probabilistic_independence_bounds s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w A _ φ₀ G₀ h1 h2 h3 ⟨g₀, a₀, e₀⟩ => by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}
  replace e := e.symm
  obtain ⟨φ, h, -⟩ := (power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations p m A φ₀ hp h1 h2).1
  have G : hypothesis_structure_nonzero_weights H μ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) := (hc.2 p μ hp cp w).2 _ _ (pad_prefix h1).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have vec_to_int : IsAdicComplete (irrelevant_ideal (Fin m) A) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) := inferInstance
  have h_mem_24 : ∀ i, (X i ^ (r + 1) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) ∈ irrelevant_ideal (Fin m) A := fun i => Ideal.pow_mem_of_mem _ (col_elem_in_span i) _ r.succ_pos
  have dX : ∀ i j, prime_span_is_prime i (X j : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) = if i = j then 1 else 0 := fun i j => by
    rw [show prime_span_is_prime i (X j : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) = _ from pderiv_X i j, Pi.single_apply]; simp only [eq_comm]
  have vec_val_fin_to_nat_valued : ∀ i j, prime_span_is_prime i (φ (X j)) = if i = j then ((r + 2 : ℕ) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) * X i ^ (r + 1) else 0 := fun i j => by
    rw [h.2.2.1, derivation_power_rule_teichmuller_lift_and_adic_derivations, dX]
    split_ifs with z
    · subst z; simp
    · simp
  have h_diff_2 : ∀ i f, prime_span_is_prime i (φ f) = ((r + 2 : ℕ) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) * X i ^ (r + 1) * φ (prime_span_is_prime i f) := fun i f => by
    rw [derivation_expansion_via_phi h hp _ (partial_derivative_vanishes_on_constants i)]; simp only [vec_val_fin_to_nat_valued, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let u : Fin m → vec_2 n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) := fun i => Pi.single (e i).1 1
  have lie_subalgebra_from_embedding : ∀ i, main_arithmetic_geometry_results H μ Λ (u i) := fun i c z => by
    obtain rfl : c = (e i).1 := by_contra fun y => z (Pi.single_eq_of_ne y _)
    exact (e i).2
  have du : ∀ i j c, prime_span_is_prime i (u j c) = 0 := fun i j c => by simp [u, Pi.single_apply, apply_ite (prime_span_is_prime i), derivation_maps_one_to_zero_teichmuller_lift_and_adic_derivations]
  let Z : vec_2 n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) := ∑ i, (X i : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) • u i
  have zmod_q_independence : main_arithmetic_geometry_results H μ Λ Z := fun c z => by
    obtain ⟨i, -, y⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply c _ _).symm.trans_ne z)
    exact lie_subalgebra_from_embedding i c (right_ne_zero_of_mul y)
  have single_derivation : ∀ i, prime_span_is_prime i ∘ Z = u i := fun i => funext fun c => by simp [Z, du, dX, derivation_levi_rule]
  obtain ⟨g, hg⟩ : ∃ g, g = g₀.map C * ex H Z := ⟨_, rfl⟩
  have component_x : weight_condition_and_lattice_diff H Λ g := hg ▸ bounded_mul_F (map_weight_support_and_adic_conditions_3 a₀ C) (G.ex_mul_vec_eq_id zmod_q_independence)
  have dg : ∀ i, g.map (prime_span_is_prime i) = g * ad H.L _ (u i) := fun i => by
    rw [hg, derivation_matrix_product_levi, exponential_map_derivation G _ zmod_q_independence (single_derivation i ▸ lie_subalgebra_from_embedding i), single_derivation, show (g₀.map C).map (prime_span_is_prime i) = 0 from Matrix.ext fun _ _ => partial_derivative_vanishes_on_constants i _,
      zero_mul, zero_add, mul_assoc]
  set Q := directional_log_derivative (r + 2) H μ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) with hQ
  choose B hB using fun i => adic_contractive_fixed_point vec_to_int (fun v => (X i ^ (r + 1) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) • (g⁻¹ * Q) *ᵥ (φ ∘ v) - u i) fun k v v' z c => by
    rw [← Pi.sub_apply, sub_sub_sub_cancel_right, ← smul_sub, ← mulVec_sub]
    exact ideal_mul_power_increments (h_mem_24 i) (matvec_mem_S _ _ fun j _ => by simpa using phi_preserves_ideal_power h hp (z j))
  have block_count_with_ceil : ∀ i, g *ᵥ (u i + B i) = (X i ^ (r + 1) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) • Q *ᵥ (φ ∘ B i) := fun i => by
    nth_rewrite 1 [← hB i]
    rw [add_sub_cancel, mulVec_smul, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (bounded_det_F component_x)]
  refine ⟨m, ⟨X, prime_span_is_prime, B, φ, weight_condition_commute_frobenius _ H μ _ * g⟩, ⟨⟨pad_prefix h1, lift hp h2 h.2.2.1 h.2.2.2⟩,
    fun T _ I hI project_onto_lie_g x τ hτ => etale_and_subring hp h2 h3.2 hI project_onto_lie_g x τ hτ, dX, fun i c => not_imp_comm.1 fun z => ?_,
    fun i j c => ?_, ⟨e, ?_⟩, fun i => ?_, g, component_x, rfl⟩, h, fun i => ⟨rfl, partial_derivative_vanishes_on_constants i⟩, ?_⟩
  · refine krull_intersection_zero vec_to_int fun k => ?_
    show B i c ∈ _
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [← hB i, Pi.sub_apply, show u i c = 0 from by_contra fun y => z (lie_subalgebra_from_embedding i c y).2, sub_zero]
      refine ideal_mul_power_increments (h_mem_24 i) (matvec_mem_S _ _ fun j y => phi_preserves_ideal_power h hp (ih j fun y' => z ?_))
      rw [hQ, directional_log_derivative, mul_diagonal] at y
      simpa using add_mem ((action_inverse_id component_x).2 c j (left_ne_zero_of_mul y)) y'
  · show prime_span_is_prime i (B j c) - prime_span_is_prime j (B i c) = (ad H.L _ (B i) *ᵥ B j) c
    by_cases nat_log_eval : i = j
    · subst nat_log_eval
      have := congrFun (L.ad_antisymmetric_simultaneous_diagonalization_lie (L := H.L) (B i) (B i)) c
      rw [sub_self, ← one_mul ((ad H.L _ (B i) *ᵥ B i) c), ← G.iterate_R_ge_two]
      rw [Pi.neg_apply] at this
      linear_combination -Ring.inverse (2 : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) * this
    have D : ∀ i j, i ≠ j → g *ᵥ (ad H.L _ (u i) *ᵥ B j + prime_span_is_prime i ∘ B j) =
        (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) • Q *ᵥ (φ ∘ prime_span_is_prime i ∘ B j) := fun i j nat_log_eval => by
      have := congrArg (prime_span_is_prime i ∘ ·) (block_count_with_ceil j)
      simp only [← mulVec_smul, has_deriv_at_smul_mul] at this
      rw [dg, show Q.map (prime_span_is_prime i) = 0 from derivation_kills_diagonal_powers _ _, zero_mulVec, zero_add, ← mulVec_mulVec, ← mulVec_add, mulVec_add (ad _ _ _),
        G.ad_orthogonality (lie_subalgebra_from_embedding i) (lie_subalgebra_from_embedding j), zero_add] at this
      rwa [show prime_span_is_prime i ∘ (u j + B j) = prime_span_is_prime i ∘ B j from funext fun c => by simp [du],
        show prime_span_is_prime i ∘ ((X j ^ (r + 1) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) • φ ∘ B j) = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) • φ ∘ prime_span_is_prime i ∘ B j
          from funext fun c => derivation_power_product_rule_teichmuller_lift_and_adic_derivations (prime_span_is_prime i) (r + 1) ((dX i j).trans (if_neg nat_log_eval)) (h_diff_2 i (B j c)), mulVec_smul] at this
    have E := L.parabolic_automorphism_structure.commutator_x component_x.1.2 (u i + B i) (u j + B j)
    rw [block_count_with_ceil, block_count_with_ceil, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul, mulVec_mulVec _ _ Q, hQ, ad_diagonal_commutation w, ← hQ, smul_mul_assoc,
      smul_mulVec, smul_smul, ← mulVec_mulVec, map_ad_map, phi_mul_vec_compat, L.ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add (ad _ _ _), mulVec_add (ad _ _ _),
      G.ad_orthogonality (lie_subalgebra_from_embedding i) (lie_subalgebra_from_embedding j), L.ad_antisymmetric_simultaneous_diagonalization_lie (B i) (u j)] at E
    let K : vec_2 n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) := prime_span_is_prime i ∘ B j - prime_span_is_prime j ∘ B i - ad H.L _ (B i) *ᵥ B j
    have F : g *ᵥ K = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) • Q *ᵥ (φ ∘ K) := by
      rw [show φ ∘ K = φ ∘ prime_span_is_prime i ∘ B j - φ ∘ prime_span_is_prime j ∘ B i - φ ∘ (ad H.L _ (B i) *ᵥ B j) from funext fun c => by simp [K],
        mulVec_sub Q, mulVec_sub Q, smul_sub, smul_sub, ← D i j nat_log_eval, ← E, mul_comm (X i ^ _), ← D j i (Ne.symm nat_log_eval),
        ← mulVec_sub, ← mulVec_sub]
      congr 1
      simp only [K]; abel
    replace F := congrArg (g⁻¹ *ᵥ ·) F
    simp only [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (bounded_det_F component_x), one_mulVec] at F
    refine sub_eq_zero.1 (krull_intersection_zero vec_to_int (x := K c) fun k => ?_)
    clear_value K
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [F]
      exact ideal_mul_power_increments (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (h_mem_24 i))) (matvec_mem_S _ _ fun j _ => phi_preserves_ideal_power h hp (ih j))
  · rw [isUnit_iff_constantCoeff, RingHom.map_det, show constantCoeff.mapMatrix _ = -1 from Matrix.ext fun i j => ?_]
    · exact (isUnit_iff_isUnit_det _).1 isUnit_one.neg
    show constantCoeff (B i (e j).1) = _
    rw [← hB i]
    clear * -
    by_cases z : i = j <;> simp [u, Pi.single_apply, one_apply, Subtype.val_inj, eq_comm, z]
  · show (weight_condition_commute_frobenius _ H μ _ * g).map (prime_span_is_prime i) + weight_condition_commute_frobenius _ H μ _ * g * ad H.L _ (B i) =
      ad H.L _ (∑ j, prime_span_is_prime i (φ (X j)) • φ ∘ B j) * (weight_condition_commute_frobenius _ H μ _ * g)
    simp only [vec_val_fin_to_nat_valued, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [derivation_matrix_product_levi, show (weight_condition_commute_frobenius _ H μ _).map (prime_span_is_prime i) = 0 from derivation_kills_diagonal_powers _ _, zero_mul, zero_add, dg, mul_assoc, ← mul_add, ← mul_add,
      ← L.ad_additive_adjoint_structure_constants, component_x.1.2, block_count_with_ceil, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_smul_linear_bilinear_symplectic_bounds, ← mul_assoc, ← mul_assoc, mul_smul_comm, hQ, ad_operator_alternate_commutation w, mul_comm _ (X i ^ _),
      mul_smul, smul_mul_assoc _ (_ • _)]
  · show (weight_condition_commute_frobenius _ H μ _ * g).map constantCoeff = G₀
    rw [e₀, hg, Matrix.map_mul, Matrix.map_mul, map_weight_support_and_adic_conditions_4, G.ex_base_change, show constantCoeff ∘ Z = 0 from funext fun c => by simp [Z],
      show (g₀.map C).map constantCoeff = g₀ from Matrix.ext fun _ _ => constantCoeff_C _]
    simp [ex, L.ad_zero_simultaneous_diagonalization_lie]⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion
