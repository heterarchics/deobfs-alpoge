import Proofs.frobenius_lift_compatible
import Proofs.p_adic_local_existence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A R : Type} [CommRing A] [CommRing R]
  {φ : A →+* A} {G G' G₁ galois_group_eq Γ c c' s : sq_matrix n A}
theorem hypothesis_structure_nonzero_weights.low (E : hypothesis_structure_nonzero_weights H μ A) (P : p_adic_complete_regular p A) (L' : Lift p φ) (r : prime_power_divisibility_property p A) (w₁ : index_type_third_coproduct p H μ Λ G₁) (w : index_type_third_coproduct p H μ Λ G) (h : commutes_with_all_tovs φ G₁ G c)
    (i j : Fin n) (q : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : (p : A) ∣ c i j := truncated_composition_in_kernel L' r (by
  obtain ⟨g, -, rfl⟩ := w
  obtain ⟨g₀, g1, rfl⟩ := w₁
  have e : weight_condition_commute_frobenius p H μ A * (g * c * g₀⁻¹) = c.map φ * weight_condition_commute_frobenius p H μ A := by
    rw [← mul_assoc, ← mul_assoc, h, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (bounded_det_F g1)]
  have e := congrFun₂ e i j
  have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
  obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
    ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
  rw [weight_condition_commute_frobenius, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (c.map φ i j), pow_succ', mul_assoc] at e
  exact ⟨_, ((P.1.pow _).left e).symm⟩)
theorem hypothesis_structure_nonzero_weights.over_preserves_membership (E : hypothesis_structure_nonzero_weights H μ A) (P : p_adic_complete_regular p A) (L' : Lift p φ) (r : prime_power_divisibility_property p A) (w₁ : index_type_third_coproduct p H μ Λ G₁) (w : index_type_third_coproduct p H μ Λ G) (h : commutes_with_all_tovs φ G₁ G c)
    (a : IsUnit c.det) (u : IsUnit (restricted_submatrix_determinant H μ G)) : IsUnit (restricted_submatrix_determinant H μ G₁) := by
  have z : ∀ v, (p : A) ∣ v → Ideal.Quotient.mk (Ideal.span {(p : A)}) v = 0 := fun v d =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 d)
  have m := fun M => evaluation_mul_under_vanishing (H := H) (μ := μ) (X' := M) (Y := c.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) fun j b s t =>
    z _ (E.low P L' r w₁ w h j b (by have := abs_le.1 (E.w j); omega))
  have e := congrArg (fun M => restricted_submatrix_determinant H μ (M.map (Ideal.Quotient.mk (Ideal.span {(p : A)})))) h
  have o := m (c⁻¹.map (Ideal.Quotient.mk _))
  rw [← Matrix.map_mul, nonsing_inv_mul _ a, evaluation_commutes_with_map_sieve_and_relation_foundation, restricted_submatrix_determinant, submatrix_one _ Subtype.val_injective, det_one, map_one] at o
  obtain ⟨g, -, rfl⟩ := w₁
  simp only [Matrix.map_mul (L := G), Matrix.map_mul (L := c.map φ), m] at e
  rw [evaluation_mul_under_vanishing (Y := (weight_condition_commute_frobenius p H μ A * g).map (Ideal.Quotient.mk _)) fun j b s t => z _ (by
    have := abs_le.1 (E.w j)
    rw [weight_condition_commute_frobenius, diagonal_mul]; exact (dvd_pow_self _ (by omega)).mul_right _), evaluation_commutes_with_map_sieve_and_relation_foundation (G := _ * g)] at e
  exact is_unit_mod_p_adic ((Ideal.span_singleton_le_iff_mem _).2 (twisted_discriminant P)) (isUnit_of_mul_isUnit_right
    (e ▸ (is_unit_preserved_under_ring_map u _).mul (isUnit_of_mul_isUnit_right (o ▸ isUnit_one))))
theorem conj {ψ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A} (e : ψ.comp C = C.comp φ) (a : weight_condition_and_lattice_diff H Λ c) (a' : weight_condition_and_lattice_diff H Λ c') (b : weight_condition_and_lattice_diff H Λ s)
    (d : c * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * s) (h : commutes_with_all_tovs φ G₁ G c) (h' : commutes_with_all_tovs φ galois_group_eq G' c') {U U' V : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A)}
    (q : is_good_embedding_p_adic_galois_framework p H μ Λ ψ G G' Γ U U' V) : ∃ S S', is_good_embedding_p_adic_galois_framework p H μ Λ ψ G₁ galois_group_eq (c'⁻¹ * Γ * c) S S' ((c'.map C)⁻¹ * V * c.map C) ∧
      commutes_with_all_tovs ψ S U (c.map C) ∧ commutes_with_all_tovs ψ S' U' (c'.map C) := by
  obtain ⟨g, α, α', β, β', rfl, k, e1, e2, rfl, g_inverse_lipschitz, rfl⟩ := q
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at k
  have as : ∀ {a b c d : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A)}, a * b = c * d → ∀ X, a * (b * X) = c * (d * X) := fun e X => by rw [← mul_assoc, e, mul_assoc]
  have t : ∀ (u : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A)) (c : sq_matrix n A), weight_condition_and_lattice_diff H Λ c → weight_condition_and_lattice_diff H Λ u ∧ u.map constantCoeff = 1 →
      weight_condition_and_lattice_diff H Λ ((c.map C)⁻¹ * u * c.map C) ∧ ((c.map C)⁻¹ * u * c.map C).map constantCoeff = 1 := fun u c a b =>
    ⟨bounded_mul_F (bounded_mul_F (action_inverse_id (map_weight_support_and_adic_conditions_3 a _)) b.1) (map_weight_support_and_adic_conditions_3 a _), by
      rw [Matrix.map_mul, Matrix.map_mul, b.2, mul_one, ← inv_map_ring_hom (bounded_det_F a)]; exact nonsing_inv_mul _ (bounded_det_F a)⟩
  have d0 := congrArg (·.map φ) d
  have d1 := congrArg (·.map (C : A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A)) d
  have d2 := congrArg (·.map ψ) d1
  have d3 : (s.map φ).map C = (s.map C).map ψ := (congrArg (fun f : A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A => s.map f) e).symm
  have D4_vec_mul_injective := (nonsing_inv_mul_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 a' C) ψ))).symm.trans (congrArg (_ * ·) (phi_galois_ring_map_compat h' C e).symm)
  simp only [Matrix.map_mul, map_weight_support_and_adic_conditions_4] at d0 d1 d2
  have finrank_dual_sum := as e2
  simp only [mul_assoc] at finrank_dual_sum
  refine ⟨_, ((c'.map C).map ψ)⁻¹ * U' * c'.map C, ⟨(s.map φ)⁻¹ * g * c, _, _, _, _, (map_weight_support_and_adic_conditions_3 a φ).1.1.mul_left_cancel (by
    rw [← h, ← mul_assoc, d0, mul_assoc _ (s.map φ), mul_assoc _ g, mul_assoc _ g, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 b φ))]),
    Set.forall_mem_insert.2 ⟨t _ c a k.1, Set.forall_mem_insert.2 ⟨t _ c' a' k.2.1, Set.forall_mem_insert.2 ⟨t _ s b k.2.2.1,
      Set.forall_mem_singleton.2 (t _ c' a' k.2.2.2)⟩⟩⟩, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [commutes_with_all_tovs, Matrix.map_mul, inv_map_ring_hom (bounded_det_F a'), inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 b φ)), inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 b C)), d3, D4_vec_mul_injective, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 b C) ψ)), mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 a C)),
    mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 a' C)), mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 b C)),
    mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 b C) ψ)), mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 a' C) ψ)),
    as e1, finrank_dual_sum, as g_inverse_lipschitz, d1, as d1, as d2]
theorem maximal_ideal_implies_regular (h : (Ideal.span {(p : A)}).IsMaximal) : prime_power_divisibility_property p A := fun _ d =>
  Ideal.mem_span_singleton.1 (h.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 d))
theorem property_transfer_via_ring_map {τ : A →+* R} (s : truncation_cone_approximation p τ) (h : prime_power_divisibility_property p R) : prime_power_divisibility_property p A := fun v d => s v (h _ (by simpa using map_dvd τ d))
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N : ℕ} {κ : sq_matrix D.n (contraction_like_map p)} {A : Type} [CommRing A]
theorem power_map_multiplicativity (b h : sq_matrix e.s.N e.K) (c : sq_matrix e.s.N e.W) (N : ℕ) :
    e.iterated_twist b N (h * c.map e.W.subtype) = e.iterated_twist b N h * (c.map (e.sigma_on_W ^ N : _ →+* _)).map e.W.subtype := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.iterated_twist, Loc.iterated_twist, ih, Matrix.map_mul, ← mul_assoc, ← matrix_map_phi_iterate_succ]; rfl
namespace good_prong_structure
variable (J : good_prong_structure e) {a a' : matrix_degree_bounded.refined_local_solution_data e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {j : e.W →+* A}
include J ha'
theorem relation_composition_with_maximal_ideal (P : p_adic_complete_regular p A) {x x' x₂ Γ Y} (h : frame_ring_homomorphism_structure a a' N κ j x x' Γ) (t : ideal_congruence_condition a' (Ideal.span {(p : A)}) x' x₂ Y) :
    frame_ring_homomorphism_structure a a' N κ j x x₂ (Y * Γ) := by
  obtain ⟨z, Z, u, s⟩ := h
  have m := congruent_trans (congruent_symm (t (.id _)).1) (u (.id _)).1
  obtain ⟨Y', t'⟩ := J.unique_transition_matrix ha' (J.prime_span_is_prime P) m
  exact ⟨z, Y', t', by rw [← mul_assoc, J.unique_group_congruence_and_maximal_ideal ha' (J.prime_span_is_prime P) (u (.id _)).1 (J.transitive_product ha' (J.prime_span_is_prime P) (t (.id _)).1 t m t') u]; exact s⟩
include ha
theorem relation_inversion_under_coprime (ok : main_inductive_structure_p_adic_valuation_galois_2 e) (c : L.Coprime p) (m : κ ∈ unit_approximation_set D p 3) {φ : A →+* A} (t : maximal_ideal_lift_condition e j φ) {G G' Γ x x₂ Y x' k'}
    (pr : Pair p e.H e.μ ⊤ φ N G G' Γ) (u : IsUnit (restricted_submatrix_determinant e.H e.μ G)) (u' : IsUnit (restricted_submatrix_determinant e.H e.μ G')) (b : lift_compatibility_condition e a φ x G)
    (F' : lift_approximation_property a' φ (G'.map (φ ^ N : A →+* A)) x' k') (y : ideal_congruence_condition a (Ideal.span {(p : A)}) x x₂ Y)
    (h : frame_ring_homomorphism_structure a a' N κ j x x' (k'⁻¹ * exponent_q_P φ G Γ N)) : frame_ring_homomorphism_structure a a' N κ j x₂ x' (k'⁻¹ * exponent_q_P φ G Γ N * Y⁻¹) := by
  obtain ⟨φ₀, l₀, b⟩ := b
  have o := modulus_exponent_shifted.lift_trivial_congruence e ha l₀
  obtain ⟨one_le_y_x, y2⟩ := J.implies_conditions ha (J.prime_span_is_prime t.1) (y φ₀).1 y
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (J.h_mu_property t.1).unique_Z_mod_pi_exists t.1.1 (twisted_discriminant t.1) one_le_y_x fun s v q => by
    simpa [one_apply_ne (ne_of_apply_ne (e.H.wt · ⬝ᵥ e.μ) q.ne), Ideal.mem_span_singleton] using y2 s v
  obtain ⟨p_ne_o, φ', l', f1, f2⟩ := (J.power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations p 0 _ _ J.W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2
  have st : truncation_cone_approximation p (Polynomial.coeToPowerSeries.ringHom (R := A)) := fun q ⟨g, d⟩ => map_natCast (Polynomial.C : A →+* _) p ▸
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ⟨PowerSeries.coeff k g, (Polynomial.coeff_coe q k).symm.trans
      ((congrArg _ d).trans (by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]))⟩
  have e0 : φ'.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.X ^ p)) := Polynomial.ringHom_ext (by simp [f2]) (by simp [f1])
  obtain ⟨B, _, i, ψ, β, β₁, PB, h_lin_indep_8, h_lifted_ring, -, s₁, index_three, l_fixes_vector_c, bound_iterated⟩ := existence_of_lifted_ring_with_compatible_maps J.exists_compl_x J.W.hp.1 ((Commute.isRegular_iff (Commute.all _)).2
    fun q q' d => Polynomial.coe_injective A (p_ne_o.1.left (by
      have := congrArg Polynomial.coeToPowerSeries.ringHom (show (p : Polynomial A) * q = p * q' from d)
      rwa [map_mul, map_mul, map_natCast] at this)))
    (fun q => Ideal.mem_span_singleton.2 (st _ (by
      rw [map_sub, map_pow]; exact DFunLike.congr_fun e0 q ▸ Ideal.mem_span_singleton.1 (l' _)))) 1 p_ne_o st e0 (by simp) t.1
    (Polynomial.evalRingHom 1) (by simp)
  obtain ⟨ι, s, ring_hom_commute, c0, s0, c1, s1⟩ : ∃ (ι : A →+* B) (s : B), ψ.comp ι = ι.comp φ ∧ β.comp ι = PowerSeries.C ∧
      PowerSeries.constantCoeff.comp β s = 0 ∧ β₁.comp ι = .id A ∧ β₁ s = 1 := ⟨i.comp Polynomial.C, i Polynomial.X,
    RingHom.ext fun v => (DFunLike.congr_fun h_lifted_ring _).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun index_three _).trans (by simp),
    (congrArg PowerSeries.constantCoeff (DFunLike.congr_fun index_three Polynomial.X)).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun bound_iterated _).trans (by simp),
    (DFunLike.congr_fun bound_iterated _).trans (by simp)⟩
  have E := J.h_mu_property PB
  have growth_factor_expr := property_transfer_via_ring_map s₁ (maximal_ideal_implies_frobenius_lift t.2.2.2 J.W.hp.1.ne_zero)
  have select_good_mf := (vector_weight_support.map (S := {s | s ⬝ᵥ e.μ = -1 ∧ s ∈ (⊤ : algebraic_group_decomposition.lie_algebra_basis_structure _)}) z ι).smul s
  obtain ⟨K, k_le_pred_submodule, iterated_shift_composition, gamma_def⟩ : ∃ K : sq_matrix _ B, weight_condition_and_lattice_diff e.H ⊤ K ∧ (∃ V, weight_condition_and_lattice_diff e.H ⊤ V ∧ weight_condition_commute_frobenius p e.H e.μ B * V = K * weight_condition_commute_frobenius p e.H e.μ B) ∧
      ∀ τ : B →+* A, τ.comp ι = .id A → K.map τ = ex e.H ((p : A) • τ s • Z) := ⟨_, E.ex_mul_vec_eq_id (select_good_mf.smul p), ⟨_, E.ex_mul_vec_eq_id select_good_mf, E.mul_ex_right select_good_mf⟩,
    fun τ q => (E.ex_base_change τ _).trans (congrArg _ (funext fun v => by simpa using congrArg (fun y => (p : A) * (τ s * y)) (DFunLike.congr_fun q (Z v))))⟩
  have pB := pair_preserved_under_map pr ring_hom_commute
  have cm : commutes_with_all_tovs ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (G.map ι) K := (mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 k_le_pred_submodule ψ))).symm
  have wn : index_type_third_coproduct p e.H e.μ ⊤ ((K.map ψ)⁻¹ * (G.map ι * K)) := by
    obtain ⟨V, v, d⟩ := iterated_shift_composition
    obtain ⟨g, g1, q⟩ := pB.wn.1
    have d := congrArg (·.map ψ) d
    simp only [Matrix.map_mul, map_weight_support_and_adic_conditions_4] at d
    exact ⟨_, bounded_mul_F (action_inverse_id (map_weight_support_and_adic_conditions_3 v ψ)) (bounded_mul_F g1 k_le_pred_submodule), (map_weight_support_and_adic_conditions_3 k_le_pred_submodule ψ).1.1.mul_left_cancel (by
      rw [← cm, ← mul_assoc, ← d, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 v ψ)), q, mul_assoc])⟩
  obtain ⟨⟨w, k⟩, ⟨F, T, zero_label, q⟩, -⟩ := J.W.move o PB h_lin_indep_8 growth_factor_expr (hasse_deriv_transport_ring_hom b ι ring_hom_commute) wn (action_inverse_id k_le_pred_submodule) (phi_galois_inverse cm (bounded_det_F k_le_pred_submodule))
  have q_bracket_bound : K * k * T = 1 := by rw [mul_assoc, q, mul_nonsing_inv _ (bounded_det_F k_le_pred_submodule)]
  have pm_identity : k⁻¹ = T * K := inv_eq_left_inv (by rw [mul_assoc]; exact mul_eq_one_comm.1 q_bracket_bound)
  have key : ∀ τ : B →+* A, τ.comp ι = .id A → ∀ x₃ Y₃, ideal_congruence_condition a (Ideal.span {(p : A)}) x x₃ Y₃ → strict_weight_vanishing e.H e.μ (Y₃ * K.map τ) →
      τ.comp w = x₃ ∧ τ.comp (ι.comp x') = x' ∧ ((k'.map ι)⁻¹ * exponent_q_P ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (Γ.map ι * K) N * k).map τ =
        k'⁻¹ * exponent_q_P φ G Γ N * Y₃⁻¹ := fun τ d x₃ Y₃ y₃ f₃ => by
    have t' := ideal_relation_map zero_label τ (computable_pred_nat_le_computable_function_closure_5 τ)
    rw [← RingHom.comp_assoc, d] at t'
    obtain ⟨r1, rfl⟩ := J.W.uniqueness_of_modpi_lift o (J.prime_span_is_prime t.1) (bounded_det_F (map_weight_support_and_adic_conditions_3 k_le_pred_submodule τ)).isRegular t'.1 t' (by
      rw [← Matrix.map_mul, ← pm_identity]; exact quotient_ker_map_first (product_inverse_in_S F.2.1 (bounded_det_F F.1)) τ) (y₃ φ₀).1 (y₃ φ₀) f₃
    refine ⟨r1, by rw [← RingHom.comp_assoc, d]; rfl, ?_⟩
    rw [construction_scales_with_coset cm, ← matrix_construction_map_ring_hom ring_hom_commute, ← inv_map_ring_hom (bounded_det_F (characterization_of_G_property.1 F').1), ← mul_assoc, ← Matrix.map_mul, mul_assoc, ← inv_eq_left_inv q_bracket_bound,
      Matrix.map_mul, inv_map_ring_hom (isUnit_det_of_left_inverse q_bracket_bound)]
    exact congrArg (fun f : A →+* A => Matrix.map _ f * _) d
  obtain ⟨Y₀, y₀⟩ := J.unique_transition_matrix ha (J.prime_span_is_prime t.1) (reflexivity_of_relation (x := x))
  obtain rfl : Y₀ = 1 := (J.implies_conditions ha (J.prime_span_is_prime t.1) reflexivity_of_relation y₀).1.1.1.mul_eq_left.1
    (J.unique_group_congruence_and_maximal_ideal ha (J.prime_span_is_prime t.1) reflexivity_of_relation (J.transitive_product ha (J.prime_span_is_prime t.1) reflexivity_of_relation y₀ reflexivity_of_relation y₀) y₀)
  have c2 : (PowerSeries.constantCoeff.comp β).comp ι = .id A := by rw [RingHom.comp_assoc, c0]; rfl
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := key _ c2 x 1 y₀ (by
    rw [gamma_def _ c2, s0, zero_smul, smul_zero, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one, mul_one]; exact iff_nonneg.2 (diagonal_matrix_weight_support (to_nat_primrec e.μ).zero_mem _))
  obtain ⟨fin24_to_fin4_integer_table, etale_lifting_2, invariant_poly_extension⟩ := key _ c1 x₂ Y y (by rwa [gamma_def _ c1, s1, one_smul])
  have := relation_preserved_under_ring_map_weight_support_and_adic_conditions (J.relation_transfer_via_frobenius_lift (N := N) ok c ha ha' m t (i := ι.comp j) PB h_lin_indep_8 s₁ (by rw [← RingHom.comp_assoc, c0]) f1 f2 l_fixes_vector_c
    ⟨⟨wn, pB.wn.2⟩, additive_weight_support_and_adic_conditions pB.up (zero_case_weight_support_and_adic_conditions k_le_pred_submodule), sandwich_mul_distrib cm pB.mapped_G_satisfies_condition⟩ (E.over_preserves_membership PB h_lin_indep_8 growth_factor_expr wn pB.wn.1 cm (bounded_det_F k_le_pred_submodule) (is_unit_preserved_under_ring_map u ι)) (is_unit_preserved_under_ring_map u' ι) ⟨φ₀, l₀, F⟩
    (map_pow_commutes_with_ring_hom ring_hom_commute N G' ▸ G_property_under_ring_hom F' ι ring_hom_commute) (by rwa [r1, r2, minimum_exponential_sum_implies_zero_derivative, inv_one, mul_one])) β₁
  rwa [fin24_to_fin4_integer_table, etale_lifting_2, invariant_poly_extension, ← RingHom.comp_assoc, c1] at this
omit ha' in
theorem factorization_lift_existence (r : PerfectoidData e.toLoc) {G U f k c} (F : lift_approximation_property a r.φ₁ G f k) (w : index_type_third_coproduct p e.H e.μ ⊤ U) (u : weight_condition_and_lattice_diff e.H ⊤ c) (h : commutes_with_all_tovs r.φ₁ U G c) :
    ∃ f' k' Y, lift_approximation_property a r.φ₁ U f' k' ∧ ideal_congruence_condition a (Ideal.span {(p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)}) f f' Y ∧ c * (k' * Y) = k := by
  obtain ⟨φ₀, l₀, matrix_right_inverse, -, G₁, b, q⟩ := F
  obtain ⟨s, ⟨F, Y, t, d⟩, -⟩ := J.W.move (modulus_exponent_shifted.lift_trivial_congruence e ha l₀) J.pS (J.phi_one_is_lift r) (property_transfer_via_ring_map r.local_ring_lift_condition.2.2.2 (maximal_ideal_implies_regular r.local_ring_lift_condition.2.2.1)) b w (bounded_mul_F (action_inverse_id u) matrix_right_inverse)
    (sandwich_mul_distrib q (phi_galois_inverse h (bounded_det_F u)))
  exact ⟨_, _, Y, ⟨φ₀, l₀, F⟩, good_matrix_ideal_congruence t, by rw [d, mul_nonsing_inv_cancel_left _ _ (bounded_det_F u)]⟩
end good_prong_structure

set_option maxHeartbeats 1000000 in
theorem co_exp_ad_eq_xi (J : set_indicator_representation good_prong_structure) (coherence_axiom_holds : coherence_axiom) (main_theorem_24 : local_existence_condition_p_adic_valuation_galois_2) : period_axiom := (J.tower_le_prod (set_indicator_representation.tower_le_prod coherence_axiom_holds main_theorem_24)).mono fun {_ _ p _} e ⟨J, coherence_axiom_holds, main_theorem_24⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, option_elim_int⟩ P Q P' Q' h₂ _ h_u0_property ⟨⟨k₁, m₁, -, mk⟩, -, s⟩ p_is_nonunit evaluation_norm_bound partial_sum_mul_element v' ⟨c', mc', e'⟩ scale_integer_matrix
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id option_elim_int
  obtain ⟨U₀, v⟩ := J.existence_of_G partial_sum_mul_element
  obtain ⟨c, rfl, ac⟩ : ∃ c : sq_matrix _ e.W, h₂ = h * c.map e.W.subtype ∧ weight_condition_and_lattice_diff e.H ⊤ c := by
    obtain ⟨k₂, m₂, -, mk'⟩ := partial_sum_mul_element
    obtain ⟨k₃, m₃, q⟩ := (((coherence_axiom_holds.2 P _ b mk).2.2.2.2.1 P' _ b mk').1 p_is_nonunit).2
    obtain ⟨c, q', ac⟩ := (J.inverse_and_lift_in_subring (mul_mem (mul_mem m₁ m₃) (J.inverse_and_lift_in_subring m₂).1)).2
    exact ⟨c, by rw [q', ← mul_assoc, ← mul_assoc, ← q, mul_assoc, (J.unit_inverse_in_group (seq_q_param_toM m₂)).1, mul_one], ac⟩
  obtain ⟨c', rfl, ac'⟩ := (J.inverse_and_lift_in_subring mc').2
  subst e'
  have c1 := J.auxiliary_scalar_multiplication_condition w.1 w.2.2 v.2.2
  have c2 := J.auxiliary_scalar_multiplication_condition w'.1 w'.2.2 v'.2.2
  have E := J.h_mu_property J.w_is
  obtain ⟨d, ad, hd⟩ := E.regular_p_divisibility_factorization J.w_is.1 (twisted_discriminant J.w_is) ac (E.low J.w_is J.lift_p_exists (maximal_ideal_implies_regular (J.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ IsLocalRing.maximalIdeal.isMaximal _)) v.2.1 w.2.1 c1)
  obtain ⟨S, S', a₂, q, q'⟩ := conj (RingHom.ext r.nat_poly_bound_growth_bound_predicates.1.2.2.2) ac ac' ad hd c1 c2 ar
  have p₀ : Pair p e.H e.μ ⊤ e.sigma_on_W N U₀ h_u0_property (c'⁻¹ * γ * c) := ⟨⟨v.2.1, v'.2.1⟩, conjugation_weight_support_and_adic_conditions (action_inverse_id ac') pr.up ac,
    sandwich_mul_distrib c1 (sandwich_mul_distrib pr.mapped_G_satisfies_condition (phi_galois_inverse c2 (bounded_det_F ac')))⟩
  have p₁ := J.perturbed_matrix _ N _ _ _ pr 1 _ _ _ _ r.nat_poly_bound_growth_bound_predicates.1 ar
  have p₂ := J.perturbed_matrix _ N _ _ _ p₀ 1 _ _ _ _ r.nat_poly_bound_growth_bound_predicates.1 a₂
  have valuation_subring_from_family : ∀ G, ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ G → IsUnit (restricted_submatrix_determinant e.H e.μ (G.map r.ι)) := fun G n => by rw [evaluation_commutes_with_map_sieve_and_relation_foundation]; exact unit_of_not_dvd_O n
  have nz : ∀ S G c, index_type_third_coproduct p e.H e.μ ⊤ S → index_type_third_coproduct p e.H e.μ ⊤ G → commutes_with_all_tovs r.φ₁ S G c → weight_condition_and_lattice_diff e.H ⊤ c → ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ G →
      ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ S := fun S G c a b q u n d => galois_root_adjoin.nonunit_iff_valuation_lt_one r ((J.h_mu_property r.local_ring_lift_condition.1).over_preserves_membership r.local_ring_lift_condition.1 r.local_ring_lift_condition.2.1 (maximal_ideal_implies_regular r.local_ring_lift_condition.2.2.1)
    (map_preservation_p_adic_approximation_main_3 a _) (map_preservation_p_adic_approximation_main_3 b _) (phi_galois_ring_map_compat q r.ι r.nat_poly_bound_growth_bound_predicates.2.1) (bounded_det_F (map_weight_support_and_adic_conditions_3 u _)) (valuation_subring_from_family G n)) (by rw [evaluation_commutes_with_map_sieve_and_relation_foundation]; simpa using map_dvd r.ι d)
  refine ⟨⟨b, _, _, S, S', _, U₀, h_u0_property, _, v, v', by
    rw [mul_assoc, ← Matrix.map_mul, mul_assoc c'⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det_F ac'), Matrix.map_mul, ← mul_assoc, t,
      smul_mul_assoc], p₀, a₂, nz _ _ _ p₂.wn.1 p₁.wn.1 q (map_weight_support_and_adic_conditions_3 ac _) n, nz _ _ _ p₂.wn.2 p₁.wn.2 q' (map_weight_support_and_adic_conditions_3 ac' _) n'⟩,
    rfl, rfl, rfl, partial_sum_mul_element, scale_integer_matrix, fun M countable_mv_polynomial => ?_⟩
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, span_of_algebra_map_image⟩ := s M countable_mv_polynomial
  dsimp only at F O F' O' span_of_algebra_map_image
  have ne : ∀ P P' P₁ : triplet_structure e, approx_pair_polynomial_approximation_bounds_2 P P' → Eq P P₁ → approx_pair_polynomial_approximation_bounds_2 P₁ P' := fun P P' P₁ n q => (coherence_axiom_holds.1 _ _ ((coherence_axiom_holds.1 _ _ (coherence_axiom_holds.1 _ _ n).1).2.1 _ (.inr q))).1
  have inverse_matrix_is_positive := map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 ac' C) (r.φ₁ ^ N)
  obtain ⟨f₂, k₂, Y, F₂, y, rfl⟩ := J.factorization_lift_existence ha r F p₂.wn.1 (map_weight_support_and_adic_conditions_3 ac C) q
  obtain ⟨f₂', k₂', Y', F₂', y', rfl⟩ := J.factorization_lift_existence ha' r F' (map_preservation_p_adic_approximation_main_3 p₂.wn.2 (r.φ₁ ^ N)) inverse_matrix_is_positive
    (phi_galois_ring_map_compat q' _ ((pow_succ' r.φ₁ N).symm.trans (pow_succ r.φ₁ N)))
  obtain ⟨P₂, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := main_theorem_24 M countable_mv_polynomial a ha P₁ P' b _ h _ _ _ _ _ m O (ne _ _ _ p_is_nonunit e1) partial_sum_mul_element (relation_monotone_in_ideal y constantCoeff (computable_pred_nat_le_computable_function_closure_5 _))
    (map_weight_support_and_adic_conditions_3 (characterization_of_G_property.1 F₂).1 _) (quotient_ker_map_first (characterization_of_G_property.1 F₂).2.1 _) (by simp only [Matrix.map_mul, mul_assoc]; rfl)
  obtain ⟨Q₂, modular_existence_of_good_triple, h_mul_le_mul_20, modular_property, h_main_7⟩ := main_theorem_24 M countable_mv_polynomial a' ha' Q₁ Q' b _ _ _ _ _ _ _ m' O' (ne _ _ _ evaluation_norm_bound e2) scale_integer_matrix (relation_monotone_in_ideal y' constantCoeff (computable_pred_nat_le_computable_function_closure_5 _))
    (map_weight_support_and_adic_conditions_3 (characterization_of_G_property.1 F₂').1 _) (quotient_ker_map_first (characterization_of_G_property.1 F₂').2.1 _) (by
      simp only [Matrix.map_mul, mul_assoc, power_map_multiplicativity, map_pow_commutes_with_ring_hom (local_ring_hom_commutes_with_constant_coeff r)]; rfl)
  refine ⟨P₂, Q₂, a, a', _, _, g1, modular_existence_of_good_triple, ha, ha', g2, h_mul_le_mul_20, f₂, k₂, f₂', k₂', rfl, rfl, ⟨F₂, analytic_zeta_polynomial_dependence_result⟩, ⟨F₂', h_main_7⟩, ?_⟩
  show composed_joint_approximation a a' r N (Q₂.a * P₂.a⁻¹) f₂ f₂' (k₂'⁻¹ * exponent_q_P r.φ₁ S ((c'.map C)⁻¹ * Γ * c.map C) N * k₂)
  clear * - J ok F F' y y' span_of_algebra_map_image ha ha' p₁ q valuation_subring_from_family nz n n' m m' g2 eta2_over_eta3_cubed modular_property ac' countable_mv_polynomial
  obtain ⟨matrix_right_inverse, matrix_left_inverse, G₁, ⟨φ₀, l₀, b₁⟩, q₁⟩ := characterization_of_G_property.1 F
  have w₁ := J.implies_group_congruence_and_maximal_ideal_3 ha J.pS (J.phi_one_is_lift r) ⟨φ₀, l₀, b₁⟩
  have coefficient_inl := (J.implies_conditions ha (J.prime_span_is_prime J.pS) (y φ₀).1 y).1
  have implies_conditions_2 := (J.implies_conditions ha' (J.prime_span_is_prime J.pS) (y' (.id _)).1 y').1
  have pp : Pair p e.H e.μ ⊤ r.φ₁ N G₁ G' (Γ * _) := ⟨⟨w₁, p₁.wn.2⟩, additive_weight_support_and_adic_conditions p₁.up (zero_case_weight_support_and_adic_conditions matrix_right_inverse), sandwich_mul_distrib q₁ p₁.mapped_G_satisfies_condition⟩
  have F₃ := G_property_under_ring_hom F' r.ι r.nat_poly_bound_growth_bound_predicates.2.1
  rw [map_pow_commutes_with_ring_hom r.nat_poly_bound_growth_bound_predicates.2.1] at F₃
  obtain ⟨z, Z, poly_size_bound, s⟩ := J.relation_composition_with_maximal_ideal ha' r.local_ring_lift_condition.1 (J.relation_inversion_under_coprime ha ha' ok (countable_mv_polynomial.pow_left 2) (K.modular_set_mul_closed m' (K.inverse_in_level_set J.p_gt_three m)) (local_ring_lift_condition r)
    (pair_preserved_under_map pp r.nat_poly_bound_growth_bound_predicates.2.1) (valuation_subring_from_family _ (nz _ _ _ w₁ p₁.wn.1 q₁ matrix_right_inverse n)) (valuation_subring_from_family _ n')
    ⟨φ₀, l₀, hasse_deriv_transport_ring_hom b₁ r.ι r.nat_poly_bound_growth_bound_predicates.2.1⟩ F₃ (relation_monotone_in_ideal y r.ι (computable_pred_nat_le_computable_function_closure_5 _)) (by
      rw [← matrix_construction_map_ring_hom r.nat_poly_bound_growth_bound_predicates.2.1, construction_scales_with_coset q₁, ← inv_map_ring_hom (bounded_det_F (characterization_of_G_property.1 F').1), ← Matrix.map_mul, ← mul_assoc]; exact span_of_algebra_map_image)) (relation_monotone_in_ideal y' r.ι (computable_pred_nat_le_computable_function_closure_5 _))
  refine ⟨z, Z, poly_size_bound, replace_kappa (κ := Q₁.a * P₁.a⁻¹) (equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 modular_property q).sandwich_mul_distrib ?_ (norm_nonneg _) (K.modular_set_implies_condition m') (K.modular_set_implies_condition (K.inverse_in_level_set J.p_gt_three g2))) ?_⟩
  · have := ((K.modular_set_implies_condition (K.inverse_in_level_set J.p_gt_three m)).mul (equiv_iff_valuation.1 eta2_over_eta3_cubed q).symm zero_le_one (norm_nonneg _)).mul (K.modular_set_implies_condition (K.inverse_in_level_set J.p_gt_three g2))
      (by positivity) zero_le_one
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_assoc, K.right_inverse_in_units_set J.p_gt_three g2.1, K.left_inverse_in_units_set J.p_gt_three m.1, mul_one, one_mul] at this
  rw [← matrix_construction_map_ring_hom r.nat_poly_bound_growth_bound_predicates.2.1, construction_scales_with_coset q₁, ← inv_map_ring_hom (bounded_det_F (characterization_of_G_property.1 F').1), ← inv_map_ring_hom (bounded_det_F coefficient_inl), ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at s
  convert s using 3
  rw [construction_scales_with_coset q]
  simp only [exponent_q_P, Matrix.map_mul, inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 ac' C)), Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv _ (bounded_det_F coefficient_inl), mul_one,
    mul_nonsing_inv_cancel_left _ _ (bounded_det_F implies_conditions_2)]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
