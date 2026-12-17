import Proofs.integral_matrix_properties
import Proofs.integral_embedding_denominator

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.adic_convergence_intertwining
open Matrix lie_adjoint_and_bilinear_forms Filter Topology IntermediateField
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex omega_is_good)

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pp (k : ℕ) : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
def lifting_condition_integrality_embedding_bounded (u : ℕ → Matrix ι ι ℤ) (V : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ d, 0 < d → Tendsto (fun k => complex_norm_bound l (u (d * l ^ k))) atTop (𝓝 V)
theorem lifting_condition_integrality_embedding_bounded.one_2 {u : ℕ → Matrix ι ι ℤ} {V : Matrix ι ι ℚ_[l]} (h : lifting_condition_integrality_embedding_bounded u V) :
    Tendsto (fun k => complex_norm_bound l (u (l ^ k))) atTop (𝓝 V) := by simpa only [one_mul] using h 1 one_pos
variable (l) in
theorem adic_matrix_inverse_pair {u u' : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j)
    (h' : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u' N - u' N') i j)
    (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (u' N * u N - 1) i j) :
    ∃ V : (Matrix ι ι ℚ_[l])ˣ, (V.1 ∈ p_adic_integer_matrix_subring l ∧ V⁻¹.1 ∈ p_adic_integer_matrix_subring l) ∧ lifting_condition_integrality_embedding_bounded u V.1 ∧ lifting_condition_integrality_embedding_bounded u' V⁻¹.1 := by
  obtain ⟨V, m, a⟩ := convergence_from_compatibility l h
  obtain ⟨V', m', a'⟩ := convergence_from_compatibility l h'
  have e1 : V' * V = 1 := ultralimit_unique (A := fun k => u' (l ^ k) * u (l ^ k)) (B := fun _ => 1)
    (by simp only [map_mul]; exact (lifting_condition_integrality_embedding_bounded.one_2 a').mul (lifting_condition_integrality_embedding_bounded.one_2 a)) (by simp only [map_one]; exact tendsto_const_nhds)
    fun k => e _ (pp k)
  exact ⟨⟨V, V', mul_eq_one_comm.1 e1, e1⟩, ⟨m, m'⟩, a, a'⟩
theorem adic_limit_congruence {A B : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => complex_norm_bound l (A k)) atTop (𝓝 X))
    (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : Tendsto (fun k => complex_norm_bound l (B k)) atTop (𝓝 X) := by
  have : Tendsto (fun k => complex_norm_bound l (A k - B k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => padic_tendsto_zero fun k => h k i j
  simpa only [map_sub, sub_sub_cancel, sub_zero] using a.sub this
theorem adic_matrix_vector_product_limit {A : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (h : Tendsto (fun k => complex_norm_bound l (A k)) atTop (𝓝 X)) {a : ι → ℤ}
    {b : ℕ → ι → ℤ} {d : ℕ} (c : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (A k *ᵥ a - b k) i) :
    Tendsto (fun k i => (b k i : ℚ_[l])) atTop (𝓝 (X *ᵥ fun i => (a i : ℚ_[l]))) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (tendsto_finset_sum Finset.univ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).mul_const (a j : ℚ_[l])).sub
    (padic_tendsto_zero fun k => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c k i))
  simpa [mulVec, dotProduct] using this
theorem proportional_entries_from (V : (Matrix ι ι ℚ_[l])ˣ) : ∃ γ : (Matrix ι ι ℚ)ˣ, ∀ a b, V.1 * semiconj_map _ a = semiconj_map _ b * V.1 → γ.1 * a * γ⁻¹.1 = b := by
  obtain ⟨φ, h⟩ := dense_range_linear_functional_approximation (Padic.denseRange_ratCast l) V.1 (O := {x | x.det ≠ 0})
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ((isUnit_iff_isUnit_det _).1 V.isUnit).ne_zero)
  obtain ⟨γ, e⟩ : IsUnit (V.1.map φ) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => h (by
    rw [← RingHom.map_det, z, map_zero]))
  exact ⟨γ, fun a b k => by rw [Units.mul_inv_eq_iff_eq_mul, e, ← right_mul_map_phi_commutes, k, map_mul_coe_commute]⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {U U' : nat_le_mul_class D.n} {u : ℕ → sq_matrix D.n ℤ} {v : ℕ → matrix_over g ℤ} {w : sq_matrix D.n ℚ_[l]} {V : matrix_over g ℚ_[l]}
theorem span_of_algebra_map_image (h : lifting_condition_integrality_embedding_bounded v V) {a b : matrix_over g ℚ} (k : matrix_quadratic_form_bounds.canonical_submodule_pair v v a b) : V * semiconj_map _ a = semiconj_map _ b * V := by
  obtain ⟨d, A, B, p, e1, e2, c⟩ := k
  have : V * complex_norm_bound l A = complex_norm_bound l B * V := ultralimit_unique (A := fun k => v (l ^ k) * A) (B := fun k => B * v (l ^ k))
    (by simp only [map_mul]; exact h.one_2.mul_const _) (by simp only [map_mul]; exact h.one_2.const_mul _) fun k => c _ (pp k)
  rw [← reduction_compatibility_integer_matrix_properties, ← reduction_compatibility_integer_matrix_properties, show matrix_int_cast A = _ from e1, show matrix_int_cast B = _ from e2, map_commutes_with_nsmul, map_commutes_with_nsmul, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (by exact_mod_cast p.ne') this
theorem exists_commute {σ : ℂ ≃+* ℂ} {τ τ' : triplet_structure g} (m : matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v) (h : lifting_condition_integrality_embedding_bounded v V) (X : matrix_over g ℚ_[l]) :
    digit_weighted_with_piecewise_gamma V * V * X = X * (digit_weighted_with_piecewise_gamma V * V) := by
  choose κ _ c using fun k => m.mul (l ^ k) (pp k)
  have integrality_of_jacobian_radical_rat : complex_norm_bound l (J (Fin g) ℤ) = J (Fin g) ℚ_[l] := Matrix.map_J _ _
  have t : Tendsto (fun k => complex_norm_bound l ((v (l ^ k))ᵀ * J (Fin g) ℤ * v (l ^ k))) atTop (𝓝 (Vᵀ * J (Fin g) ℚ_[l] * V)) := by
    simp only [map_mul, integrality_of_jacobian_radical_rat]
    exact (((continuous_id.matrix_transpose.tendsto V).comp h.one_2).mul_const _).mul h.one_2
  have t2 := (adic_limit_congruence t c).const_mul (-J (Fin g) ℚ_[l])
  have e : ∀ k, -J (Fin g) ℚ_[l] * complex_norm_bound l (κ k • J (Fin g) ℤ) = κ k • 1 := fun k => by
    rw [map_zsmul, integrality_of_jacobian_radical_rat, mul_smul_comm, neg_mul, J_squared, neg_neg]
  simp only [e] at t2
  rw [show digit_weighted_with_piecewise_gamma V * V = -J (Fin g) ℚ_[l] * (Vᵀ * J (Fin g) ℚ_[l] * V) by simp only [digit_weighted_with_piecewise_gamma, mul_assoc]]
  exact tendsto_nhds_unique (t2.mul_const X) ((t2.const_mul X).congr fun k => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
theorem eval_shift_hom (h : lifting_condition_integrality_embedding_bounded u w) (c : perm_agreeing_below u U U') : ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l], w *ᵥ x ∈ ultrametric_bounded_ultrametric_germ_davenport U' ℚ_[l] := by
  refine intertwining_equiv_over_extension (P := (ultrametric_bounded_ultrametric_germ_davenport U' ℚ_[l]).comap w.mulVecLin) one_pos fun a m => ?_
  choose b bound_iterated k_leq_R_bound using fun k => c (1 * l ^ k) (mul_pos one_pos (pp k)) a m
  rw [one_smul]
  exact (Submodule.closed_of_finiteDimensional (ultrametric_bounded_ultrametric_germ_davenport U' ℚ_[l])).mem_of_tendsto (adic_matrix_vector_product_limit (h 1 one_pos) k_leq_R_bound)
    (Eventually.of_forall fun k => Submodule.subset_span ⟨_, bound_iterated k, funext fun i => Rat.cast_intCast _⟩)
theorem adic_scalar_compatibility {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {A : matrix_over g ℤ} {d : ℕ} {a : vec_2 D.n ℤ} (h : omega_is_good A = (d : ℚ) • ρ (cast_vec_int_to_rat a)) :
    complex_norm_bound l A = (d : ℚ_[l]) • block_embed ρ _ fun i => (a i : ℚ_[l]) := by
  rw [← reduction_compatibility_integer_matrix_properties, show matrix_int_cast A = _ from h, map_commutes_with_nsmul, Rat.cast_natCast,
    show (fun i => (a i : ℚ_[l])) = fun i => (cast_vec_int_to_rat a i : ℚ_[l]) from funext fun i => (Rat.cast_intCast _).symm, representation_to_matrix_rational]
  rfl
theorem commutation_with_action (hw : lifting_condition_integrality_embedding_bounded u w) (hV : lifting_condition_integrality_embedding_bounded v V) {ρ ρ' : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} (c : perm_agreeing_below u U U') {d : ℕ} (p : 0 < d)
    (H : ∀ N : ℕ, 0 < N → ∀ a b (A B : matrix_over g ℤ), cast_vec_int_to_rat a ∈ U → cast_vec_int_to_rat b ∈ U' → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) →
      omega_is_good A = (d : ℚ) • ρ (cast_vec_int_to_rat a) → omega_is_good B = (d : ℚ) • ρ' (cast_vec_int_to_rat b) → matrix_quadratic_form_bounds.approx_mod_integer N (v N * A) (B * v N)) :
    ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l], V * block_embed ρ _ x = block_embed ρ' _ (w *ᵥ x) * V := by
  obtain ⟨e, q, R⟩ := linear_map_integer_denominator ρ
  obtain ⟨e', q', R'⟩ := linear_map_integer_denominator ρ'
  refine intertwining_equiv_over_extension (P := LinearMap.eqLocus (LinearMap.mulLeft _ V ∘ₗ block_embed ρ _) (LinearMap.mulRight _ V ∘ₗ block_embed ρ' _ ∘ₗ w.mulVecLin))
    (mul_pos q q') fun a m => ?_
  change V * block_embed ρ _ _ = block_embed ρ' _ (w *ᵥ _) * V
  choose b bound_iterated k_leq_R_bound using fun k => c (d * l ^ k) (mul_pos p (pp k)) a m
  obtain ⟨A, hA⟩ := R (e * e') d a (Dvd.intro _ rfl)
  choose B hB using fun k => R' (e * e') d (b k) (Dvd.intro_left _ rfl)
  have card_le_two_pow_T : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (u (d * l ^ k) *ᵥ (e * e') • a - (e * e') • b k) i := fun k i => by
    rw [mulVec_smul, ← smul_sub, Pi.smul_apply, nsmul_eq_mul]; exact (k_leq_R_bound k i).mul_left _
  have t := ((((block_embed ρ' ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (adic_matrix_vector_product_limit (hw d p) card_le_two_pow_T)).const_smul (d : ℚ_[l])).mul hV.one_2
  have := ultralimit_unique (A := fun k => v (l ^ k) * A) (B := fun k => B k * v (l ^ k))
    (by simp only [map_mul]; exact hV.one_2.mul_const _) (t.congr fun k => by rw [map_mul, adic_scalar_compatibility (hB k)]; rfl) fun k =>
      H _ (pp k) _ _ _ _ (by rw [map_smul_int]; exact U.smul_mem _ m) (by rw [map_smul_int]; exact U'.smul_mem _ (bound_iterated k)) (card_le_two_pow_T k) hA (hB k)
  rw [adic_scalar_compatibility hA, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 p.ne') this
end

theorem matrix_conjugate (a1 : matrix_quadratic_form_bounds.self_referential_minimal_divisor) (a3 : matrix_quadratic_form_bounds.automorphism_inverse_symplectic_matrix_quadratic_form_bounds) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (t_is_divisible_by_p : real_transfer_property) (mk_indexed_function : transfer_structure_congruence.relation_preservation_under_U) (matrix_int_to_zmod : uniform_algebraic_conditions) (S : zeta_measure_structure) : isogeny_relation_ideal S := fun D g => by
  obtain ⟨ζ, gamma_in_level3_implies, mk⟩ := modular_triple_existence a1 g
  obtain ⟨_, matrix_int_to_zmod⟩ := matrix_int_to_zmod D g
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (opaque_implication_3 D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, abs_le_one_cases⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, action_preserves_C, d, p, H⟩ := t_is_divisible_by_p S D g U ρ σ y y u τ τ' v un.re mu mv abs_le_one_cases
  obtain ⟨u', mu', valuation_prime_not_dvd⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', h_exists_32, inv_apply_2⟩, en⟩ := a3 g σ τ τ' v mv
  choose V eval_subst_valuation gl_lift_valuation_cover _ using fun (l : ℕ) (_ : Fact l.Prime) => adic_matrix_inverse_pair l mv.galois_equivariant_pair_implies_approx_sequence h_exists_32.galois_equivariant_pair_implies_approx_sequence inv_apply_2
  choose w w_of_EE_identity w_of_WEx_identity W_cubed_zero using fun (l : ℕ) (_ : Fact l.Prime) =>
    adic_matrix_inverse_pair l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 valuation_prime_not_dvd
  have c1 := mk_indexed_function _ _ _ _ _ _ mu un.re.1
  have c2 := mk_indexed_function _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => element_in_set_if_embedding_in_span (K := ℚ_[2]) (by
    have := eval_shift_hom (w_of_WEx_identity 2 f) action_preserves_C _ (eval_shift_hom (W_cubed_zero 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := proportional_entries_from (V 2 f)
  have k : ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, (∀ l h, (V l h).1 * semiconj_map _ b = semiconj_map _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      semiconj_map ℝ (γ.1 * b * γ⁻¹.1) * cast_to_complex τ' = cast_to_complex τ' * semiconj_map ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', matrix_right_inverse, matrix_left_inverse⟩ := en b ((matrix_int_to_zmod y U ρ τ i un).inverse_jacobian_column b m).1.symm
    rw [hγ b b' (span_of_algebra_map_image (gl_lift_valuation_cover 2 f) matrix_right_inverse)]
    exact ⟨fun l h => span_of_algebra_map_image (gl_lift_valuation_cover l h) matrix_right_inverse, matrix_left_inverse.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨eval_subst_valuation l h, w_of_EE_identity l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨eval_shift_hom (w_of_WEx_identity l h) c1 x m, eval_shift_hom (W_cubed_zero l h) c2 x m⟩, commutation_with_action (w_of_WEx_identity l h) (gl_lift_valuation_cover l h) action_preserves_C p H x m⟩⟩, v, mv⟩
  have e : digit_weighted_with_piecewise_gamma (V 2 f)⁻¹.1 * digit_weighted_with_piecewise_gamma (V 2 f).1 = 1 := by rw [← mul_reverses_order, Units.mul_inv, conj_one_eq_one]
  rw [valuation_commutes_with_scalar_lift, valuation_commutes_with_scalar_lift, ← one_mul ((V 2 f).1 * _), ← one_mul (digit_weighted_with_piecewise_gamma _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (digit_weighted_with_piecewise_gamma (V 2 f).1),
    exists_commute mv (gl_lift_valuation_cover 2 f), ← mul_assoc (digit_weighted_with_piecewise_gamma (V 2 f).1), symplectic_conjugate_intertwine ((k b m).1 2 f) rfl rfl, mul_assoc]

end almost_complex_lattice_automorphic.integer_matrix_properties.adic_convergence_intertwining
