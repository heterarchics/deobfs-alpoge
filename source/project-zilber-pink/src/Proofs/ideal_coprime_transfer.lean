import Proofs.dense_approximation_conditions

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q (integer_matrix_iff_scalar_multiple galois_equivariant_pair_implies_approx_sequence constant_positive_in_set set_closed_under_mul_representation_galois_scaled_hom theta_ratio_preserved_under_sigma exists_compatible_pair_with_theta_invariance hom_identity_action)
open almost_complex_lattice_automorphic.LT.A (B b_eq_ad_mul_vec integer_cast_bound_at_level complex_exponential_at_rational int_matrix_mul_compat_complex)
open almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors (span_le_iff)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat embedding_mul_vec embedding_injective_transfer_structure_congruence exists_common_denominator_for_two_matrices spectral_sl2_analytic transfer_from_class approx_cong_of_dvd relation_M_symmetric relation_M_transitive approx_cong_vec_mul)
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data good_submodule_condition growth_param_conditions le_pow_base_bound admissible_moduli has_good_index ramification_controlled_set)
open almost_complex_lattice_automorphic.Top.special_element_embedding (mulvec_injective_cancellation mulvec_injective_trivial_kernel injective_mul_vec_of_ker_eq_bot algebra_map_int_to_real submodule_eq_image_of_mul_vec)

variable {N M d j p : ℕ} {D D₁ : data_bundle_almost_complex_lattice_automorphic} {c z : vec_2 D.n ℝ} {𝔱 U : nat_le_mul_class D.n} {h_analytic_decomp : nat_le_mul_class D₁.n} {φ : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℤ} {v : transcendental_witness p}
theorem monotone_nat_index {m n : ℕ} (hp : p.Prime) (h : m ≤ n) (a : M ∈ admissible_moduli n p) : M ∈ admissible_moduli m p := ⟨a.1, fun l b e k => a.2 l b e (by
  have := Fact.mk b
  rw [card_GL_field, ZMod.card, hp.dvd_mul] at k ⊢
  refine k.imp_right fun k => ?_
  obtain ⟨i, -, k⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 k
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine (k.mul_right (l ^ r)).trans ?_
  rw [Nat.sub_mul, ← pow_add, ← pow_add]
  exact Finset.dvd_prod_of_mem (fun i : Fin (m + r) => l ^ (m + r) - l ^ (i : ℕ)) (Finset.mem_univ (i.addNat r)))⟩
theorem ideal_membership_via_subring {O : Subring ℂ} {a : ℂ} : a ∈ (principal_ideal_pair O N).I ↔ ∃ w ∈ O, a = N * w := exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem ideal_contains_multiple {O : Subring ℂ} (h : M ∣ N) : (N : ℂ) ∈ (principal_ideal_pair O M).I := let ⟨r, e⟩ := h; ideal_membership_via_subring.2 ⟨r, natCast_mem _ r, by simp [e]⟩
theorem ideal_coprime_cancellation (J : ideal_pair) (e : J.O = v.V.toSubring) (hp : p.Prime) (h : d.Coprime p) {a : ℂ} (k : d * a ∈ J.I) : a ∈ J.I := by
  have u := valuation_of_prime_coprime (v := v) hp h
  have := J.mul (d : ℂ)⁻¹ (e ▸ (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one])) _ k
  rwa [inv_mul_cancel_left₀ fun z => by simp [z] at u] at this
theorem dual_pairing_orthogonality {a} {y} (h : spectral_sl2_analytic D y (cast_vec_int_to_rat a)) : D.embed_right_real y *ᵥ integer_cast_bound_at_level a = 0 :=
  LT_A_map_eq a ▸ (LT.A.real_embed_preserves_ad y (int_to_rat_coe (cast_vec_int_to_rat a))).symm.trans ((congrArg unit_conjugate h).trans (funext fun _ => Complex.ofReal_zero))
theorem complex_interpolation_identity (y : vec_2 D.n ℝ) (ω ω' : ℂ) : 1 + (ω - 1) • D.pm y + (ω' - 1) • D.filter_add_step y =
    1 + (Complex.I * (ω - ω') / 2) • D.embed_right_real y + (1 - (ω + ω') / 2) • D.embed_right_real y ^ 2 := by
  rw [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.filter_add_step]; match_scalars <;> ring

section
variable (l : torus_chart_compatibility c 𝔱 U D₁ h_analytic_decomp φ z)
include l
theorem min_gap_nnreal : ∃ ψ : algebraic_structure_data_centralizer_adjoin_approximation D₁.n D.n ℤ, ψ * φ = 1 ∧ ∀ x ∈ U, map_int_to_rat φ *ᵥ map_int_to_rat ψ *ᵥ x = x := by
  obtain ⟨P, hP⟩ := tensor_extraction U
  choose x hx using fun j => (l.p_lifts_to_ring.2.2 (P *ᵥ Pi.single j 1)).1 (embedding_mul_vec P _ ▸ (hP _).1)
  have e : φ * of (fun i j => x j i) = P := ext_of_mulVec_single fun j => by rw [hx, ← mulVec_mulVec, mulVec_single_one]; rfl
  refine ⟨of fun i j => x j i, mulvec_injective_cancellation l.p_lifts_to_ring.2.1 ?_, fun y u => by rw [mulVec_mulVec, ← mul_integral_extension_automorphism_2, e, (hP y).2 u]⟩
  rw [← Matrix.mul_assoc, e, Matrix.mul_one]
  exact ext_iff_mulVec.2 fun a => embedding_injective_transfer_structure_congruence (by rw [← mulVec_mulVec, embedding_mul_vec P]; exact (hP _).2 ((l.p_lifts_to_ring.2.2 _).2 ⟨a, rfl⟩))
theorem injective_matrix_action {x} (h : complex_exponential_at_rational φ *ᵥ x = 0) : x = 0 := by
  obtain ⟨ψ, e, -⟩ := min_gap_nnreal l
  rw [← one_mulVec x, ← Matrix.map_one (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_one, ← e]
  exact (congrArg (· *ᵥ x) (map_mul_is_homomorphism ψ φ)).trans (by rw [← mulVec_mulVec, h, mulVec_zero])
theorem mem_growth_index_set_iff (x) : map_int_to_rat φ *ᵥ x ∈ U := (submodule_eq_image_of_mul_vec l.p_lifts_to_ring.2.2).ge ⟨x, trivial, rfl⟩
theorem annihilator_is_zero : c = map_to_real_x (map_int_to_rat φ) *ᵥ D₁.y₀ + z := (algebra_map_int_to_real φ).symm ▸ l.pt.1
theorem ad_equivariance (y) : D.embed_right_real (map_to_real_x (map_int_to_rat φ) *ᵥ y + z) * complex_exponential_at_rational φ = complex_exponential_at_rational φ * D₁.embed_right_real y := by
  have := congrArg (·.map Complex.ofRealHom) (adjoint_commutation_with_map l.p_lifts_to_ring.1 y)
  simp only [Matrix.map_mul] at this
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ad_complex_lifts_real, show complex_exponential_at_rational φ = (map_to_real_x (map_int_to_rat φ)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [complex_exponential_at_rational, map_to_real_x]]
  exact this
theorem D_action_on_c_via_phi : D.embed_right_real c * complex_exponential_at_rational φ = complex_exponential_at_rational φ * D₁.embed_right_real D₁.y₀ := (congrArg (D.embed_right_real · * complex_exponential_at_rational φ) (annihilator_is_zero l)).trans (ad_equivariance l _)
theorem height_one_real {ψ : algebraic_structure_data_centralizer_adjoin_approximation D₁.n D.n ℤ} (h2 : ∀ x ∈ U, map_int_to_rat φ *ᵥ map_int_to_rat ψ *ᵥ x = x) {α} (h : D.Hom D α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a) :
    α * map_int_to_rat φ = map_int_to_rat φ * (map_int_to_rat ψ * α * map_int_to_rat φ) ∧ D₁.Hom D₁ (map_int_to_rat ψ * α * map_int_to_rat φ) := by
  have e : α * map_int_to_rat φ = map_int_to_rat φ * (map_int_to_rat ψ * α * map_int_to_rat φ) := ext_iff_mulVec.2 fun x => by
    simp only [← mulVec_mulVec]; exact (h2 _ (iterate_f_bound l.one.2.1 l.one.2.2.2.1 h.1 f (mem_growth_index_set_iff l x))).symm
  generalize map_int_to_rat ψ * α * map_int_to_rat φ = β at e ⊢
  have iq := mulvec_injective_trivial_kernel l.p_lifts_to_ring.2.1
  have lie : ∀ x, map_int_to_rat φ * ad D₁.L ℚ x = ad D.L ℚ (map_int_to_rat φ *ᵥ x) * map_int_to_rat φ := l.p_lifts_to_ring.1.lie
  refine ⟨e, fun x => mulvec_injective_cancellation (φ := map_int_to_rat φ) (LinearMap.ker_eq_bot.1 iq) ?_, fun y u => ?_⟩
  · rw [← Matrix.mul_assoc (map_int_to_rat φ) β, ← e, Matrix.mul_assoc α, lie, ← Matrix.mul_assoc α, h.1, ← Matrix.mul_assoc (map_int_to_rat φ), lie,
      Matrix.mul_assoc, Matrix.mul_assoc, e, mulVec_mulVec, mulVec_mulVec, e]
  have epsilon_M : z ∈ real_span_lie 𝔱 := (add_mem_cancel_left (real_span_mono.2 (l.tor.le.trans inf_le_right)
    ((span_map_eq_map_span _).ge ⟨_, l.one.1.1.1.2.2, rfl⟩))).1 ((annihilator_is_zero l).subst (motive := (· ∈ real_span_lie 𝔱)) l.one.2.1.1.2.2)
  have az : map_to_real_x α *ᵥ z = z :=
    real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x α).mulVecLin .id).2 (fun a o => (coe_matrix_vecMul_commute α a).trans (congrArg _ (f a o))) epsilon_M
  have k : map_to_real_x α *ᵥ (map_to_real_x (map_int_to_rat φ) *ᵥ y + z) = map_to_real_x (map_int_to_rat φ) *ᵥ map_to_real_x β *ᵥ y + z := by
    rw [mulVec_add, az, mulVec_mulVec, ← rat_det_mul, e, rat_det_mul, ← mulVec_mulVec]
  obtain ⟨y', u', q⟩ := l.pt.2.le (show map_to_real_x (map_int_to_rat φ) *ᵥ map_to_real_x β *ᵥ y + z ∈ D.shifted_set U c from ⟨k ▸ h.2 _ (l.p_lifts_to_ring.1.mem y u), by
    rw [congrArg (_ - ·) (annihilator_is_zero l), add_sub_add_right_eq_sub, ← mulVec_sub]
    exact span_rational_comap_iff.1 (real_span_mono.2 (fun x _ => mem_growth_index_set_iff l x) mem_real_span_top)⟩)
  rw [← algebra_map_int_to_real] at q
  exact (injective_mul_vec_of_ker_eq_bot iq (add_right_cancel q)).subst (motive := (· ∈ D₁.X)) u'
theorem lift_zmod_equidistribution_approximation {δ : sq_matrix D.n ℚ} (t : weight_decomposition_data v c 𝔱 δ) : ∃ δ₁ : sq_matrix D₁.n ℚ, weight_decomposition_data v D₁.y₀ h_analytic_decomp δ₁ ∧ δ * map_int_to_rat φ = map_int_to_rat φ * δ₁ := by
  obtain ⟨ψ, h1, h2⟩ := min_gap_nnreal l
  obtain ⟨⟨j, ring_int_embedding, hm, β, hb, i_two_ge_one, inv_gamma_mul_eq_one, bounded_of_succ⟩, f, ⟨k, A, e⟩, ty⟩ := t
  obtain ⟨a1, a2⟩ := height_one_real l h2 hm f
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := height_one_real l h2 hb fun a u => (congrArg (β *ᵥ ·) (f a u)).symm.trans (by rw [mulVec_mulVec, i_two_ge_one, one_mulVec])
  have q_bracket_bound : map_int_to_rat ψ * map_int_to_rat φ = 1 := by rw [← mul_integral_extension_automorphism_2, h1]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have sc : ∀ X : sq_matrix D.n ℚ, (∀ i k, ((p ^ j : ℕ) * X i k).den = 1) → ∀ i k, ((p ^ j : ℕ) * (map_int_to_rat ψ * X * map_int_to_rat φ) i k).den = 1 :=
    fun X h => let ⟨A, e⟩ := integer_matrix_iff_scalar_multiple.1 h; integer_matrix_iff_scalar_multiple.2 ⟨ψ * A * φ, by rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, e, Matrix.mul_smul, Matrix.smul_mul]⟩
  refine ⟨_, ⟨⟨j, ring_int_embedding, a2, _, k_leq_R_bound, by rw [Matrix.mul_assoc, ← a1, Matrix.mul_assoc, ← Matrix.mul_assoc β, i_two_ge_one, Matrix.one_mul, q_bracket_bound],
    by rw [Matrix.mul_assoc, ← bound_iterated, Matrix.mul_assoc, ← Matrix.mul_assoc δ, inv_gamma_mul_eq_one, Matrix.one_mul, q_bracket_bound],
    fun i k => ⟨sc δ (fun i k => (bounded_of_succ i k).1) i k, sc β (fun i k => (bounded_of_succ k i).2) k i⟩⟩, fun a u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, f (map_int_to_rat φ *ᵥ a) (l.tor.le ⟨a, u, rfl⟩).2, mulVec_mulVec, q_bracket_bound, one_mulVec],
    ⟨k, ψ * A * φ, ?_⟩, fun x r s x0 w w' => ty (complex_exponential_at_rational φ *ᵥ x) r s (mt (injective_matrix_action l) x0) ?_ ?_⟩, a1⟩
  · show _ = _ • map_int_to_rat _
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, ← Matrix.smul_mul, ← Matrix.mul_smul, ← show _ = _ • map_int_to_rat A from e, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, q_bracket_bound]
  · rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec] at w ⊢
    rw [← mulVec_smul (complex_exponential_at_rational φ), ← w, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (_ • · *ᵥ x) (D_action_on_c_via_phi l)
  · rw [← mulVec_smul, ← w', mulVec_mulVec, mulVec_mulVec, e_map_i_idempotent a1]
theorem teichmuller_downward (J : ideal_pair) (hN : (N : ℂ) ∈ J.I) {g : sq_matrix D.n ℂ} {g₁ : sq_matrix D₁.n ℂ} {u : sq_matrix D.n ℤ} {u₁ : sq_matrix D₁.n ℤ} (e : g * complex_exponential_at_rational φ = complex_exponential_at_rational φ * g₁)
    (cg : congruent_mod_n N (u * φ) (φ * u₁)) {x : vec_2 D.n ℂ} (a : x ∈ cons_bit U) (o : ∀ i, x i ∈ J.O) 
    (k : ∀ x₁ : vec_2 D₁.n ℂ, (∀ i, x₁ i ∈ J.O) → complex_exponential_at_rational φ *ᵥ x₁ = x → ∀ i, ((g₁ - complex_exponential_at_rational u₁) *ᵥ x₁) i ∈ J.I) (i) :
    ((g - complex_exponential_at_rational u) *ᵥ x) i ∈ J.I := by
  obtain ⟨ψ, -, h⟩ := min_gap_nnreal l
  have q : complex_exponential_at_rational φ *ᵥ complex_exponential_at_rational ψ *ᵥ x = x := span_le_iff (V := LinearMap.eqLocus ((complex_exponential_at_rational φ).mulVecLin ∘ₗ (complex_exponential_at_rational ψ).mulVecLin) .id).2 (fun a u =>
    ((LT.A.mul_integral_extension_automorphism_4 φ _).trans (congrArg _ (LT.A.mul_integral_extension_automorphism_4 ψ a))).symm.trans (congrArg _ (h a u))) a
  have one_le_I_one := J.ideal_O_mul_vec_closed (J.entry_in_O ψ) o
  generalize complex_exponential_at_rational ψ *ᵥ x = y at q one_le_I_one
  subst q
  rw [show (g - complex_exponential_at_rational u) *ᵥ complex_exponential_at_rational φ *ᵥ y = complex_exponential_at_rational φ *ᵥ (g₁ - complex_exponential_at_rational u₁) *ᵥ y - (complex_exponential_at_rational (u * φ) - complex_exponential_at_rational (φ * u₁)) *ᵥ y by
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, map_mul_is_homomorphism, map_mul_is_homomorphism, Matrix.sub_mul, Matrix.mul_sub, e, sub_sub_sub_cancel_right]]
  exact sub_mem (J.search_elimination (J.entry_in_O φ) (k y one_le_I_one rfl) i) (J.matrix_update_algebra_hom (J.congr_pred hN cg) one_le_I_one i)
theorem good_pair_local_version (le_H_plus_one_times_pi : F.gram_matrix_determinant) (matrix_entry_bound_conjTranspose : transfer_structure_congruence.pair_zmod_function_space) (pc : transfer_structure_congruence.expressible_by_small_circuit) {C : D.galois_descent_data_approximation_admissibility} {C₁ : D₁.galois_descent_data_approximation_admissibility} {σ u u₁} (m₁ : C₁.is_Galois_equivariant_pair σ D₁.y₀ D₁.y₀ u₁)
    (m : C.is_Galois_equivariant_pair σ c c u) (hN : 0 < N) : congruent_mod_n N (u N * φ) (φ * u₁ N) := fun i k => by
  obtain ⟨b, A, -, e, h, h'⟩ := special_perm_commutes_with_product le_H_plus_one_times_pi matrix_entry_bound_conjTranspose (pc D₁ D C₁ C) ((annihilator_is_zero l).symm.subst (motive := transfer_structure_congruence.respects_quadratic_scaling D₁ D ⊤ (map_int_to_rat φ) D₁.y₀)
    (v_implies_w_condition l.p_lifts_to_ring.1 l.one.1.2.1)) m₁ m hN (a := Pi.single k 1) trivial (embedding_mul_vec φ _)
  obtain rfl := embedding_injective_transfer_structure_congruence (e.trans (embedding_mul_vec φ b).symm)
  have := dvd_sub (h' i) (frechet_deriv_mul φ h i)
  rwa [← Pi.sub_apply, mulVec_sub, sub_sub_sub_cancel_right, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, mulVec_single_one] at this
end

theorem D_satisfies_property : is_idempotent_adjoint_compatible D 1 := ⟨one_mul _, fun x => by simp⟩
variable (hp : p.Prime) (b : growth_param_conditions D c 𝔱) (G : field_data c 𝔱 d) (dp : d.Coprime p) {C : D.galois_descent_data_approximation_admissibility} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
  (m : C.is_Galois_equivariant_pair σ c c u)
include hp b G dp m
theorem component_x {E} (ce : is_idempotent_adjoint_compatible D E) (kl : ∀ x, def_null_condition D x ↔ E *ᵥ x = x) (shift_odd_indexed_linear_map : ∀ i j, E i j ∈ v.V) {δ : sq_matrix D.n ℚ} (hm : parabolic_automorphism_structure D.L δ)
    (fx : ∀ a, spectral_sl2_analytic D c a → le_pow_base_bound δ *ᵥ LT.A.le_pow_base_bound a = LT.A.le_pow_base_bound a) (M0 : 0 < M * d) (h : ∀ U, good_submodule_condition c 𝔱 U → ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (h_analytic_decomp : _)
      (φ : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℤ) (z : _) (δ₁ : sq_matrix D₁.n ℚ) (u₁ : sq_matrix D₁.n ℤ),
      torus_chart_compatibility c 𝔱 U D₁ h_analytic_decomp φ z ∧ δ * map_int_to_rat φ = map_int_to_rat φ * δ₁ ∧ congruent_mod_n (M * d * p ^ j) (u (M * d * p ^ j) * φ) (φ * u₁) ∧ is_vanishing_on_set v (M * d) j δ₁ (map_int_to_rat u₁)) :
    is_vanishing_on_set v M j δ (map_int_to_rat (u (M * p ^ j))) := by
  have triangular_action_conditions := mul_pos M0 (pow_pos hp.pos j)
  have wf := (C.wf _ _ _ _ m).2.2.2.2 _ triangular_action_conditions
  have hc : parabolic_automorphism_structure D.L (le_pow_base_bound δ) := Top.U.intertwines_ad.bounded_of_le ℂ hm
  have co := relation_M_symmetric (galois_equivariant_pair_implies_approx_sequence m (M * p ^ j) _ triangular_action_conditions ⟨d, mul_right_comm _ _ _⟩)
  have fx' : ∀ a, (∀ y ∈ D.X, spectral_sl2_analytic D y (cast_vec_int_to_rat a)) → le_pow_base_bound δ *ᵥ integer_cast_bound_at_level a = integer_cast_bound_at_level a := fun a r => LT_A_map_eq a ▸ fx _ (r c b.1.1)
  refine ⟨(equiv_power_char hp.ne_zero).2 fun i k => ?_, fun x o r i => ?_⟩
  · have n := ideal_contains_multiple (O := over_implies p) (Dvd.intro (p ^ j) (rfl (a := M * d * p ^ j)))
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := ideal_membership_via_subring.1 (index_type_constructor _ b G n wf hc D_satisfies_property (identity_matrix_entry_in_subring _)
      (fun a r => ⟨one_mulVec _, fx' a r⟩) (fun U r x a o _ => by
        obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
        exact teichmuller_downward l _ n (e_map_i_idempotent e) cg a o fun x₁ o₁ _ => ideal_pair.matrix_update_algebra_hom _ (of_eq_dense_approximation_module_transfer _ ▸ (equiv_power_char hp.ne_zero).1 s.1) o₁) i k)
    rw [mul_one, Nat.cast_mul, mul_comm _ (d : ℂ), mul_assoc (d : ℂ), mul_right_inj' (Nat.cast_ne_zero.2 (pos_of_mul_pos_right M0
      M.zero_le).ne')] at w_of_WEx_identity
    have := add_mem (ideal_membership_via_subring.2 ⟨w, w_of_EE_identity, w_of_WEx_identity⟩) (ideal_pair.congr_pred _ (ideal_contains_multiple (Dvd.intro _ rfl)) co i k)
    rwa [← Matrix.add_apply, sub_add_sub_cancel, ← of_eq_dense_approximation_module_transfer] at this
  have n := ideal_contains_multiple (O := v.V.toSubring) (Dvd.intro_left (M * d) (rfl (a := M * d * p ^ j)))
  have := add_mem (ideal_pair.matrix_update_algebra_hom _ (fun i k => ideal_coprime_cancellation _ rfl hp dp (index_type_constructor _ b G n wf hc ce shift_odd_indexed_linear_map
    (fun a r => ⟨(kl _).1 fun y t => dual_pairing_orthogonality (r y t), fx' a r⟩) (fun U r x a o q => by
      obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
      refine teichmuller_downward l _ n (e_map_i_idempotent e) cg a o fun x₁ o₁ t i => ideal_membership_via_subring.2 ?_
      rw [← of_eq_dense_approximation_module_transfer, ← content_sub, Nat.cast_pow]
      exact s.2 x₁ o₁ (fun y w => injective_matrix_action l (by
        rw [mulVec_mulVec, ← ad_equivariance l, ← mulVec_mulVec, t, (kl x).2 q _ (l.p_lifts_to_ring.1.mem y w)])) i) i k)) o i)
    (ideal_pair.matrix_update_algebra_hom _ (ideal_pair.congr_pred _ (ideal_contains_multiple (Dvd.intro_left _ rfl)) co) o i)
  rw [← mulVec_mulVec, (kl x).1 r, ← Pi.add_apply, ← add_mulVec, sub_add_sub_cancel, ideal_membership_via_subring, Nat.cast_pow, ← of_eq_dense_approximation_module_transfer] at this
  exact (content_sub _ _).symm ▸ this
theorem monomial_to_poly {ω ω' : ℂ} (e : ω * ω' = 1) (h : ∀ U, good_submodule_condition c 𝔱 U → ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (h_analytic_decomp : _) (φ : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℤ) (z : _) (u₁ : sq_matrix D₁.n ℤ),
      torus_chart_compatibility c 𝔱 U D₁ h_analytic_decomp φ z ∧ congruent_mod_n p (u p * φ) (φ * u₁) ∧
      ∀ i j, v.V.valuation ((le_pow_base_bound (map_int_to_rat u₁) - (1 + (ω - 1) • D₁.pm D₁.y₀ + (ω' - 1) • D₁.filter_add_step D₁.y₀) : sq_matrix D₁.n ℂ) i j) < 1) (i k) :
    v.V.valuation ((le_pow_base_bound (map_int_to_rat (u p)) - (1 + (ω - 1) • D.pm c + (ω' - 1) • D.filter_add_step c)) i k) < 1 := by
  have swap_flag : ∀ {n : ℕ} (A : sq_matrix n ℤ) (X : sq_matrix n ℂ) i j, v.V.valuation ((le_pow_base_bound (map_int_to_rat A) - X) i j) < 1 ↔ (X - complex_exponential_at_rational A) i j ∈ (max_bound_bounded_arithmetic_instances_3_2 v.V).I :=
    fun A X i j => by rw [of_eq_dense_approximation_module_transfer, Matrix.sub_apply, v.V.valuation.map_sub_swap]; rfl
  simp only [complex_interpolation_identity, swap_flag] at h ⊢
  have := ideal_coprime_cancellation (max_bound_bounded_arithmetic_instances_3_2 v.V) rfl hp dp (index_type_constructor (max_bound_bounded_arithmetic_instances_3_2 v.V) b G v.lt ((C.wf _ _ _ _ m).2.2.2.2 _ hp.pos)
    (compose_power_map (ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ b.1.1)) (a := Complex.I * (ω - ω') / 2) (b := 1 - (ω + ω') / 2)
      (by linear_combination e + (ω - ω') ^ 2 / 4 * Complex.I_sq)) D_satisfies_property (identity_matrix_entry_in_subring _) (fun a r => ⟨one_mulVec _, by
        have : ad D.L ℂ (unit_conjugate c) *ᵥ integer_cast_bound_at_level a = 0 := dual_pairing_orthogonality (r c b.1.1)
        simp only [add_mulVec, smul_mulVec, one_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]⟩)
    (fun U r x a o _ => by
      obtain ⟨D₁, _, φ, _, _, l, cg, s⟩ := h U r
      have q : ad D.L ℂ (unit_conjugate c) * complex_exponential_at_rational φ = _ := D_action_on_c_via_phi l
      refine teichmuller_downward l (max_bound_bounded_arithmetic_instances_3_2 v.V) v.lt ?_ cg a o fun x₁ o₁ _ => ideal_pair.matrix_update_algebra_hom (max_bound_bounded_arithmetic_instances_3_2 v.V) s o₁
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, q]
      rw [← Matrix.mul_assoc (ad D.L ℂ _), q, Matrix.mul_assoc]) i k)
  rwa [mul_one] at this

omit hp b G dp m
theorem asymptotic_condition_implies : implies_property_galois_descent_and_valuation_bounds_2 := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ le_H_plus_one_times_pi matrix_entry_bound_conjTranspose derive_transcendence_axioms_from_chain A_factorial_bound nat_literal_bound - sub rc main_implication_chain_B_conclusion D C c 𝔱 ⟨S⟩ b
  obtain ⟨d, d0, G⟩ := gen sp b
  obtain ⟨E, ce, kl, shift_odd_indexed_linear_map⟩ := existence_of_commuting_projection D
  have : Finite {U // good_submodule_condition c 𝔱 U} := (nat_literal_bound D c 𝔱 b).2.1
  choose D₁ h_analytic_decomp φ z l using fun U : {U // good_submodule_condition c 𝔱 U} => sub D c 𝔱 U b U.2
  choose K f k using fun U => A_factorial_bound (D₁ U) (S.C _) _ 3 (nat_literal_bound _ _ _ (l U).one.1.1).1 three_pos dvd_rfl
  have mk := ab_bindall fun U => ab_monotone_implication (derive_transcendence_axioms_from_chain.1 (K U) (f U)) fun p v _ h σ t => (k U σ (h σ t)).2.1
  have r := fun U => rc _ (S.C _) _ (l U).one.1
  have o : parabolic_automorphism_structure D.L (1 : sq_matrix D.n ℚ) ∧ ∀ a, spectral_sl2_analytic D c a → le_pow_base_bound 1 *ᵥ LT.A.le_pow_base_bound a = LT.A.le_pow_base_bound a := ⟨fun x => by simp, fun a _ => by rw [one_integral_extension_automorphism, one_mulVec]⟩
  have a := dense_intersection (dense_intersection mk shift_odd_indexed_linear_map) (dense_intersection (dense_coprime_condition d0) (dense_coprime_condition three_pos))
  refine ⟨⟨ab_monotone_implication (dense_intersection (dense_intersection a (ab_iff_val_membership (constant_positive_in_set D.n d0))) (ab_bindall fun U => (r U).1))
      fun p v hp ⟨⟨⟨⟨mk, shift_odd_indexed_linear_map⟩, dp, _⟩, al⟩, h⟩ M matrix_M_is_positive σ u F m => component_x hp b G dp m ce kl shift_odd_indexed_linear_map o.1 o.2 (mul_pos matrix_M_is_positive.1 d0) fun U t => ?_,
    finite_index_pi (ι := _ ⊕ _) (R := Sum.elim _ fun U p v => weight_data_structure_analytic_structural_axioms (K U) v.V p) (Sum.forall.2 ⟨fun U => (r U).2, fun U =>
      ⟨K U, f U, 1, one_pos, fun _ _ _ _ _ _ s => s⟩⟩) a fun p v hp h ⟨⟨mk, shift_odd_indexed_linear_map⟩, dp, two_pow_le_ack_three⟩ M j countable_mv_polynomial => ?_⟩,
    finite_index_pi (fun U => main_implication_chain_B_conclusion _ (S.C _) _ (l U).one.1) a fun p v hp h ⟨⟨mk, _⟩, dp, _⟩ σ u π F m e => monomial_to_poly hp b G dp m ?_ fun U t => ?_⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, good_pair_local_version (l _) le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc m₁ m (by simpa using ⟨matrix_M_is_positive.1, d0⟩), h _ _ (monotone_nat_index hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (mulvec_injective_trivial_kernel (l ⟨U, t⟩).p_lifts_to_ring.2.1))) (set_closed_under_mul_representation_galois_scaled_hom matrix_M_is_positive al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using countable_mv_polynomial))) d0
    have triangular_action_conditions := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => component_x hp b G dp m ce kl shift_odd_indexed_linear_map o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      component_x hp b G dp m ce kl shift_odd_indexed_linear_map ty.1.choose_spec.2.1.1 (fun _ => galois_descent hp two_pow_le_ack_three b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, good_pair_local_version (l _) le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc m₁ m triangular_action_conditions, (h (.inl ⟨U, t⟩) _ j (countable_mv_polynomial.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨h (.inr ⟨U, t⟩), F⟩)
      obtain ⟨δ₁, t₁, e⟩ := lift_zmod_equidistribution_approximation (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, good_pair_local_version (l _) le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc m₁ m triangular_action_conditions, (h (.inl ⟨U, t⟩) _ j (countable_mv_polynomial.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, good_pair_local_version (l _) le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
