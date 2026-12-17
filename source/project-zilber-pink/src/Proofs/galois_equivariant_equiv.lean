import Proofs.prime_predicate_lift
import Proofs.dual_submodule_transfer
import Proofs.valuation_integral_closure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)
open transfer_structure_congruence (approx_sequence ad_mul_vec_swap_right mod_p_map approx_to_adic_matrix_mul of_real_implies_complex adjoint_map_commutes one_in_subgroup integral_lift_via_coprime_denominator zmod_matrix_equiv_iff equiv_iff_rational_matrix_eq rat_matrix_det_mul rat_matrix_det_one matrix_cast_injective)

section
variable {n p M N d d' : ℕ} {α β X Y : sq_matrix n ℚ} {A B : sq_matrix n ℤ} {u u' w : ℕ → sq_matrix n ℤ}
theorem equiv_implies_eqv (h : congruent_mod_n N A B) : Eqv p N (map_int_to_rat A) (map_int_to_rat B) := by
  choose Z e using h
  refine ⟨0, of Z, Matrix.ext fun i j => ?_⟩
  simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)
theorem equiv_scaling_preservation (h : Eqv p (N * d * d') X Y) (b : map_int_to_rat B = (d : ℚ) • β) (a : map_int_to_rat A = (d' : ℚ) • α) : Eqv p N (β * X * α) (β * Y * α) :=
  let ⟨k, Z, e⟩ := h
  ⟨k, B * Z * A, by
    rw [← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, a, b]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_assoc, mul_comm (d' : ℚ)]⟩
theorem equiv_implies_power_multiple (h : Eqv p N X (map_int_to_rat A)) : ∃ k B, map_int_to_rat B = ((p ^ k : ℕ) : ℚ) • X :=
  let ⟨k, Z, e⟩ := h
  ⟨k, (p : ℤ) ^ k • A + (N : ℤ) • Z, by
    rw [show map_int_to_rat (_ + _) = map_int_to_rat _ + map_int_to_rat _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, coe_int_smul_compat, coe_int_smul_compat]
    push_cast
    linear_combination (norm := module) -e⟩
theorem exists_scaled_beta_from_alpha (c : approx_sequence u') (c' : approx_sequence w) (i : ad_mul_vec_swap_right u * ad_mul_vec_swap_right u' = 1) (e : ad_mul_vec_swap_right w * mod_p_map α = mod_p_map β * ad_mul_vec_swap_right u) (a : map_int_to_rat A = (d : ℚ) • α) :
    ∃ B, map_int_to_rat B = (d : ℚ) • β := (integral_lift_via_coprime_denominator ((c'.mul (.const A)).mul c) (by
  rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, show transfer_structure_congruence.map_int_to_rat A = _ from a, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc, mul_assoc, i, mul_one])).imp
    fun _ => Eq.symm
theorem scaled_equiv_under_scalar_multiples (c : approx_sequence u) (c' : approx_sequence w) (e : ad_mul_vec_swap_right w * mod_p_map α = mod_p_map β * ad_mul_vec_swap_right u) (a : map_int_to_rat A = (d : ℚ) • α) (b : map_int_to_rat B = (d : ℚ) • β) (o : 0 < N) :
    congruent_mod_n N (w N * A) (B * u N) := (zmod_matrix_equiv_iff (c'.mul (.const A)) ((approx_sequence.const B).mul c)).2 (by
  rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, of_real_implies_complex, show transfer_structure_congruence.map_int_to_rat A = _ from a, show transfer_structure_congruence.map_int_to_rat B = _ from b, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc]) N o
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p M N d : ℕ} {α β δ : sq_matrix D.n ℚ} {u w : ℕ → sq_matrix D.n ℤ} {σ : ℂ ≃+* ℂ} {y y' z : vec_2 D.n ℝ} {v : transcendental_witness p}
theorem galois_equivariant_pair_implies_approx_sequence (m : C.is_Galois_equivariant_pair σ y y' u) : approx_sequence u := (C.wf _ _ _ _ m).2.2.2.1
theorem inverse_twist_relation (m : C.is_Galois_equivariant_pair σ y y' u) : ∃ u', C.is_Galois_equivariant_pair σ.symm y' y u' ∧ ad_mul_vec_swap_right u * ad_mul_vec_swap_right u' = 1 :=
  let ⟨u', a, b⟩ := C.inv _ _ _ _ m
  ⟨u', a, mul_eq_one_comm.1 ((approx_to_adic_matrix_mul u' u).symm.trans ((adjoint_map_commutes b).trans one_in_subgroup))⟩
theorem fixed_point_transfer (fn : homomorphism_compatibility) (h : multiplier_structure D D d α) (m : C.is_Galois_equivariant_pair σ y y' u) (m' : C.is_Galois_equivariant_pair σ (transpose_2 α y) z w) :
    ∃ β, multiplier_structure D D d β ∧ ad_mul_vec_swap_right w * mod_p_map α = mod_p_map β * ad_mul_vec_swap_right u ∧ z = transpose_2 β y' := by
  obtain ⟨β, b, l, e⟩ := fn D D C C σ α y y' z u w h.2.1 m m'
  obtain ⟨β', b', l', -⟩ := fn D D C C σ α⁻¹ _ z y' w u (inv_integral_extension_automorphism h).2.1 m' (show C.is_Galois_equivariant_pair σ (transpose_2 α⁻¹ (transpose_2 α y)) y' u by
    rwa [← hom_composition_action, left_inv_2 h, hom_identity_action])
  rw [equiv_iff_rational_matrix_eq (galois_equivariant_pair_implies_approx_sequence m) (galois_equivariant_pair_implies_approx_sequence m')] at l
  rw [equiv_iff_rational_matrix_eq (galois_equivariant_pair_implies_approx_sequence m') (galois_equivariant_pair_implies_approx_sequence m)] at l'
  obtain ⟨u', a, i⟩ := inverse_twist_relation m
  obtain ⟨w', a', i'⟩ := inverse_twist_relation m'
  have r : β * β' = 1 := matrix_cast_injective (by
    rw [rat_matrix_det_mul, rat_matrix_det_one, ← mul_one (mod_p_map β'), ← i', ← mul_assoc (mod_p_map β'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (ad_mul_vec_swap_right w), ← rat_matrix_det_mul,
      right_inv_2 h, rat_matrix_det_one, mul_one])
  obtain rfl := inv_eq_right_inv r
  obtain ⟨o, -, -, -, ⟨_, s⟩, _, t⟩ := iff_integral_extension_automorphism.1 h
  exact ⟨β, iff_integral_extension_automorphism.2 ⟨o, r, b, b', exists_scaled_beta_from_alpha (galois_equivariant_pair_implies_approx_sequence a) (galois_equivariant_pair_implies_approx_sequence m') i l s, exists_scaled_beta_from_alpha (galois_equivariant_pair_implies_approx_sequence a') (galois_equivariant_pair_implies_approx_sequence m) i' l' t⟩, l, e⟩
theorem equiv_from_compatible_units (h : multiplier_structure D D d α) (h' : multiplier_structure D D d β) (c : approx_sequence u) (c' : approx_sequence w) (e : ad_mul_vec_swap_right w * mod_p_map α = mod_p_map β * ad_mul_vec_swap_right u) (o : 0 < N) :
    Eqv p N (β * map_int_to_rat (u (N * d * d)) * α⁻¹) (map_int_to_rat (w N)) := by
  obtain ⟨d0, -, -, -, ⟨A, a⟩, A', a'⟩ := iff_integral_extension_automorphism.1 h
  obtain ⟨B, b⟩ := (iff_integral_extension_automorphism.1 h').2.2.2.2.1
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have q := mul_pos (mul_pos o d0) d0
  have := equiv_scaling_preservation (equiv_implies_eqv (p := p) (scaled_equiv_under_scalar_multiples c c' e a b q)) (β := (d : ℚ)⁻¹ • 1) (norm_one_integral_extension_automorphism.trans (smul_inv_smul₀ n _).symm) a'
  rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, a, b] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, inv_smul_smul₀ n, smul_inv_smul₀ n, mul_assoc _ α, right_inv_2 h, mul_one] at this
  exact equiv_symm_inner_product_convergence (equiv_trans_inner_product_convergence (equiv_implies_eqv (c' _ _ q ⟨_, mul_assoc ..⟩)) this)
theorem power_preserves_relation (hp : p.Prime) (h : multiplier_structure D D d α) {k : ℕ} {A} (a : map_int_to_rat A = ((p ^ k : ℕ) : ℚ) • α) : ∃ j, multiplier_structure D D (p ^ j) α := by
  obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 h
  have e := congrArg det (L.parabolic_automorphism_structure.transpose_relation h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (M_nonsingular D.mem)] at e
  obtain ⟨s, t⟩ : ∃ s : ℤ, s = α.det := (mul_self_eq_one_iff.1 e).elim (⟨1, by simp [·]⟩) (⟨-1, by simp [·]⟩)
  refine ⟨k + k * (D.n - 1), iff_integral_extension_automorphism.2 ⟨pow_pos hp.pos _, h1, h2, h3, ⟨(p : ℤ) ^ (k * (D.n - 1)) • A, ?_⟩, ((p : ℤ) ^ k * s) • A.adjugate, ?_⟩⟩
  · rw [coe_int_smul_compat, a, smul_smul]; congr 1; push_cast; ring
  · rw [coe_int_smul_compat, show map_int_to_rat A.adjugate = (map_int_to_rat A).adjugate from (Int.castRingHom ℚ).map_adjugate A, a, adjugate_smul,
      inv_eq_left_inv (B := α.det • α.adjugate) (by rw [smul_mul_assoc, adjugate_mul, smul_smul, e, one_smul]), smul_smul, smul_smul, ← t]
    congr 1; push_cast; rw [Fintype.card_fin]; ring
theorem integral_element_in_subring_factorization_bound_matrix_iterates {S : Subring ℂ} (h : multiplier_structure D D d α) : matrix_entries_in_subring_factorization_bound_matrix_iterates S ((d : ℂ) • le_pow_base_bound α) := fun i j => by
  obtain ⟨A, e⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
  have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this ⊢
  exact this ▸ intCast_mem S _
theorem prime_divisibility_from_equiv (hp : p.Prime) (v : transcendental_witness p) (c : d.Coprime p) (h : multiplier_structure D D d α) (h' : multiplier_structure D D d β) (k : multiplier_structure D D p δ) {A}
    (e : Eqv p M (α * δ * β) (map_int_to_rat A)) : multiplier_structure D D p (α * δ * β) := by
  obtain ⟨_, _, a⟩ := equiv_implies_power_multiple e
  obtain ⟨j, b⟩ := power_preserves_relation hp (mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 h k) h') a
  have r : ∀ {α β δ}, multiplier_structure D D d α → multiplier_structure D D d β → multiplier_structure D D p δ → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((p : ℂ) • le_pow_base_bound (α * δ * β)) := fun h h' k => by
    rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← smul_mul_assoc, ← mul_smul_comm]
    exact (((norm_is_integral_at_p hp c h).mul (integral_element_in_subring_factorization_bound_matrix_iterates k)).mul (norm_is_integral_at_p hp c h')).le constructed_subring_le_valuation_ring
  obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 b
  exact iff_integral_extension_automorphism.2 ⟨hp.pos, h1, h2, h3, coprime_power_reduction hp b (r h h' k), coprime_power_reduction hp (inv_integral_extension_automorphism b) (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc]; exact r (inv_integral_extension_automorphism h') (inv_integral_extension_automorphism h) (inv_integral_extension_automorphism k))⟩
open IntermediateField in
theorem span_implies (derive_transcendence_axioms_from_chain : valuation_and_prime) (K : filtration_structure_filtration_weight_decomposition) (f : FiniteDimensional ℚ K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) :
    group_action_analytic_solution fun p v => ∀ σ, function_definable v.V p σ → σ ζ = ζ ∧ ∀ a ∈ K, σ a = a :=
  have := adjoin.finiteDimensional a.isIntegral
  isUnit'_monotone (isUnit'_conj (finite_dim_number_field_valuation (ℚ⟮ζ⟯ ⊔ K) inferInstance) (prime_predicate_of (derive_transcendence_axioms_from_chain.1 _ inferInstance))) fun _ _ _ h σ s =>
    ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_left (b := K) (mem_adjoin_simple_self ℚ ζ)), fun _ m => h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_right (b := K) m)⟩
variable {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex}
theorem zeta_one_nonzero (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 := by
  obtain ⟨I, h, -⟩ := m.derivative_injectivity x
  exact ⟨_, left_ne_zero_of_mul (map_mul (T.ev x) _ _ ▸ h)⟩
theorem deriv_coefficient_vanishing (is : Is o 1 C M m) {x x'} (h : matrix_quadratic_form_bounds.F.filtered_module_data D.X (C.θ M) σ (o.pr x) (o.pr x')) :
    ∃ t, ∀ i, t * T.ev x' (m.z i) = σ (T.ev x (m.z i)) := by
  obtain ⟨a, e, k, -⟩ := is.deriv_coefficient_vanishing
  obtain ⟨s, b⟩ := k x
  obtain ⟨s', b'⟩ := k x'
  obtain ⟨t, t0, r⟩ := h.2.2
  obtain ⟨i, n⟩ := zeta_one_nonzero m x'
  have := left_ne_zero_of_mul (b' i ▸ n)
  refine ⟨σ s / (s' * t ^ (a + 1)), fun i => ?_⟩
  rw [b, b', hom_identity_action, hom_identity_action, r, map_mul, map_prod]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
theorem mat_inverse_homomorphism (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem jet_universe_contains_special_set : hypothesis_implies_d := fun _ fn cn ex derive_transcendence_axioms_from_chain A_factorial_bound nat_literal_bound D C M T o m M0 block_matrix_type is c 𝔱 b r => by
  obtain ⟨K, f, k⟩ := A_factorial_bound D C c M (nat_literal_bound D c 𝔱 b).1 M0 block_matrix_type
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (span_implies derive_transcendence_axioms_from_chain K f (C.base M M0 block_matrix_type).2) (prime_predicate_bounded M)) (isUnit'_conj r.1.2 (cn D c 𝔱 M b M0 block_matrix_type)))
    fun p v hp ⟨⟨fx, tower_one_lower_bound⟩, rc, hh⟩ δ η x d ty e submonoid_element_is_nonsingular co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 block_matrix_type (fx σ s).1
  obtain ⟨z, w, complement_wrt_subalgebra_sup, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := fixed_point_transfer fn h mu complement_wrt_subalgebra_sup
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' tower_one_lower_bound hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := equiv_trans_inner_product_convergence (equiv_trans_inner_product_convergence (equiv_scaling_preservation q (iff_integral_extension_automorphism.1 h').2.2.2.2.1.choose_spec (iff_integral_extension_automorphism.1 h).2.2.2.2.2.choose_spec)
    (equiv_from_compatible_units h h' (galois_equivariant_pair_implies_approx_sequence mu) (galois_equivariant_pair_implies_approx_sequence complement_wrt_subalgebra_sup) l M0)) (equiv_implies_eqv g)
  obtain ⟨t, ht⟩ := deriv_coefficient_vanishing (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ complement_wrt_subalgebra_sup g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, mat_inverse_homomorphism]
    exact ⟨prime_divisibility_from_equiv hp v co h' (inv_integral_extension_automorphism h) (hh _ ty).1.1 q, norm_one_integral_extension_automorphism ▸ q, d, _, _, co, h, h', by rw [mul_assoc, left_inv_2 h, mul_one]⟩
  · have := m.ev_is_algebraic_dense_approximation_module_transfer submonoid_element_is_nonsingular (T.ρ η⁻¹ (m.z i))
    rwa [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
