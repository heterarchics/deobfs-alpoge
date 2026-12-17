import Proofs.weight_space_adjoint_action
import Proofs.exp_submodule_coordinates

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.matrix_valuation_torsion
open Matrix Finset galois_valuation_matrix_polynomial p_adic_norm_denominator_and_twist_reduction valuation_filtration_and_conjugate_bounds almost_complex_lattice_automorphic.L NumberField
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open W (integrality_conditions_main)
section
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q) {A : algebraic_group_decomposition D₁.n}
theorem twisted_j_conjugation_identity {A₀ : sq_matrix D.n ℂ} (h : b.J' * map_ofReal_formula A.1 = A₀ * b.J') {l : e7_structure} (v : transcendental_witness l) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (shifted_finsupp_construction l A).1.map v.κ = A₀.map σ * b.J'.map σ := by
  rw [← Matrix.map_mul, ← h, Matrix.map_mul, reduction_idempotent]
  exact congrArg _ (ext fun _ _ => map_ratCast v.κ _)
theorem inverse_bound_explicit {k : GL (Fin D.n) ℂ} (h : b.p_adic_field_data A k.1) : b.J' * map_ofReal_formula A⁻¹.1 = k⁻¹.1 * b.J' :=
  swap_flag (X := GeneralLinearGroup.map (Rat.castHom ℂ) A) h.2
theorem map_one_eq_one_congruence_adic_lifting {n : ℕ} (A : sq_matrix n ℂ) (σ : ℂ ≃+* ℂ) : (A - 1).map σ = A.map σ - 1 := by
  rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
theorem up_integer_matrix_bound (pl : uniform_bounded_prime_existence) {k : GL (Fin D.n) ℂ} (h : b.p_adic_field_data A k.1) {l : e7_structure} (v : transcendental_witness l) {r R : ℝ} (height_zero_real : 0 ≤ r)
    (a : ∀ σ : ℂ ≃+* ℂ, lifting_condition_integrality_embedding_bounded v.toVal r ((k.1 - 1).map σ) ∧ lifting_condition_integrality_embedding_bounded v.toVal r ((k⁻¹.1 - 1).map σ))
    (e : (v.ν q)⁻¹ * (r * (v.ν q)⁻¹) ≤ R) (bad_reduction_condition : 1 ≤ R) : shift_le_out (p_adic_val l) R (shifted_finsupp_construction l A) :=
  bound_mono_real ⟨swap_sum_components b pl v height_zero_real fun σ => ⟨_, twisted_j_conjugation_identity b h.2 v σ, map_one_eq_one_congruence_adic_lifting _ σ ▸ (a σ).1⟩,
    swap_sum_components b pl v height_zero_real fun σ => ⟨_, twisted_j_conjugation_identity b (inverse_bound_explicit b h) v σ, map_one_eq_one_congruence_adic_lifting _ σ ▸ (a σ).2⟩⟩ (max_le e bad_reduction_condition)
theorem up_rational_id (q_properties_instance : q_properties) (e : ε ∈ exists_commute D.L ℂ) {k : GL (Fin D.n) ℂ} (g : k ∈ G D.L ℂ) (h : b.p_adic_field_data A k.1) {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ}
    (a : D.good_sequence_properties 𝔱 x) (f : ∀ s ∈ cons_bit 𝔱, k.1 *ᵥ s = s) : A ∈ Q D₁ ∧ integrality_conditions_main A.1 (integrality_conditions_main (matrix_int_cast ℚ b.ι) x) = integrality_conditions_main (matrix_int_cast ℚ b.ι) x := by
  have : integrality_conditions_main A.1 (integrality_conditions_main (matrix_int_cast ℚ b.ι) x) = integrality_conditions_main (matrix_int_cast ℚ b.ι) x := by
    change map_to_real_x _ *ᵥ map_to_real_x _ *ᵥ _ = map_to_real_x _ *ᵥ _
    rw [mulVec_mulVec, ← rat_det_mul]
    refine transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.matrix_agree_on_module (fun s m => ?_) x a.2.2
    have := ring_hom_coeq_embedding b (A := A.1 * matrix_int_cast ℚ b.ι * replicateCol Unit s) (B := matrix_int_cast ℚ b.ι * replicateCol Unit s) (by
      rw [mapMatrix_mul, mapMatrix_mul, mapMatrix_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc k.1, J_prime_map_identity,
        ← bottom_iff_le_closure.1 g.2 ε e, Matrix.mul_assoc]
      exact congrArg _ (ext fun i _ => congrFun (f (fun i => (s i : ℂ)) (Submodule.subset_span ⟨s, m, funext fun _ =>
        Complex.ofReal_ratCast _⟩)) i))
    rw [coe_matrix_vecMul_commute, coe_matrix_vecMul_commute]
    exact congrArg int_to_rat_coe (funext fun i => congrFun₂ this i ())
  exact ⟨((q_properties_instance D₁).1 A h.1).2.2 ⟨_, b.quarter_min.2.2.1.2.2.2.1 x a.1, this.symm ▸ b.quarter_min.2.2.1.2.2.2.1 x a.1⟩, this⟩
end
theorem centralizer_commutes_adjoint {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {k : GL (Fin n) K} (g : k ∈ G L K) {a : vec_2 n K} (h : k.1 *ᵥ a = a) :
    k.1 * ad L K a = ad L K a * k.1 := by
  have : parabolic_automorphism_structure L k.1 := g.1.1
  rw [this a, h]
theorem map_ad_map {n : ℕ} {L : structure_alt_jac n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : vec_2 n R) :
    ad L S (f ∘ x) = (ad L R x).map f := ext fun i j => by simp [ad, Matrix.sum_apply]
theorem ring_hom_map_matVec_mul {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : sq_matrix n R) (x : vec_2 n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem exists_invertible_central_element {l : e7_structure} (v : transcendental_witness l) (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem ratio_bound_from_product {x y m a : ℝ} (m0 : 0 < m) (a0 : 0 < a) (h : x ≤ 1) (k : m ≤ y * a) : x / y ≤ m⁻¹ * a := by
  have y0_in_domain_X : 0 < y := (mul_pos_iff_of_pos_right a0).1 (m0.trans_le k)
  rw [div_le_iff₀ y0_in_domain_X, mul_assoc, le_inv_mul_iff₀ m0, mul_comm a]
  exact (mul_le_of_le_one_right m0.le h).trans k

set_option maxHeartbeats 800000 in
theorem diagonal_torus_element_root_group_frobenius (cls : list_extension_existence) (ex : algebra_extension_step) (q_properties_instance : q_properties) (pl : uniform_bounded_prime_existence) : global_element_property := by
  intro c₁
  obtain ⟨cc, cls⟩ := cls (c₁ * c₁)
  refine ⟨(6 + 1 + 1) * cc + c₁ + 5, fun D D' D₁ i c q q₁ s τ b qq hn hF sp => ?_⟩
  have q0 := b.quarter_min.2.1
  have h_lam_eq_3 := s.determinant_nat_abs.1.fa.2.2.1
  have ex := (ex _ _ _ _ _ b h_lam_eq_3).2.1
  have cm := analytic_matrix_implicit_function.lie_algebra_of_join s.scaling_factor_existence.1.pt.2.2 s.fl.1
  obtain ⟨_, place_ideal, lie_algebra_map_abbrev⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨transformed_cubic, hh⟩ := tor pl s.scaling_factor_existence.1 qq q0 τ.top_level_sigma_equals_base.mem.1 τ.top_level_sigma_equals_base.ty.level_c_preservation.1
  obtain ⟨H_satisfies_conditions, hx⟩ := tor pl s.scaling_factor_existence.1 qq q0 τ.top_level_sigma_equals_base.mem.2.1 τ.top_level_sigma_equals_base.ty.level_c_preservation.2.1
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := s.un
  obtain ⟨w_of_EE_identity, -, w_of_WEx_identity, -, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max, -⟩ := s.determinant_nat_abs.1.ww
  have u0 := left_ne_zero_of_mul_eq_one double_submodule_via_product
  obtain ⟨co, f1, ⟨k₁, g1, e1, h_finrank_sum_eq⟩, i_two_ge_one, n1⟩ := hh _ u0
  obtain ⟨δ, h_triangular⟩ := ex k₁ g1 (e1 ▸ i_two_ge_one.2 _ s.fl.1 s.fl.2.1 ((le_sup_left : s.L ≤ _) u1) double_submodule_via_product)
  obtain ⟨w, adjusted_weight⟩ := ex _ w_of_EE_identity fun x y => have := s.fl.1.1; analytic_matrix_implicit_function.fixed_by_all_equiv_implies_in_field fun σ a =>
    congrFun₂ (h_val_eq_max σ (ext fun x y => a _ (s.fl.2.2.1 x y).2)) x y
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (i.p ^ q₁.factorization i.p * i.p' ^ q₁.factorization i.p') ^ 3 := ⟨_, rfl⟩
  obtain ⟨-, -, -, pp, h_idempotent_5, -, of_symm_c, -⟩ := s.hy
  have Q_nonneg_diagonal : 0 < Q := hQ ▸ pow_pos (mul_pos (pow_pos pp.pos _) (pow_pos h_idempotent_5.pos _)) 3
  obtain ⟨π, m, pi_base_change, m0, hm, -, h_valuation_lt_one, h_last_obtained⟩ := cls (s.L ⊔ i.F) Q τ.𝓛 τ.a τ.v ((IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul (by
      have := s.scaling_factor_existence.1.pt.2.2.1
      have := s.scaling_factor_existence.2.1.pt.2.2.1
      exact (IntermediateField.finrank_le_of_le_right le_sup_left).trans (s.scaling_factor_existence.2.2.trans (by omega))) hF)) Q_nonneg_diagonal fun l weight_div_mul_left h =>
    (τ.pl l weight_div_mul_left).1 (((Nat.Prime.dvd_mul l.2).1 (l.2.dvd_of_dvd_pow (hQ ▸ h))).elim
      (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _)
  have mp : ∀ l : e7_structure, 0 < (τ.v l).ν m := fun l => (τ.v l).ν.pos (Nat.cast_ne_zero.2 m0.ne')
  have lp : ∀ (l : e7_structure) k, (1 : ℝ) ≤ l.1 ^ k := fun l k => one_le_pow₀ (height_one_inv_le_two l).le
  have h_card_bound_42 : ∀ l σ, ¬ (l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).direct_sum_decomposition ρ ∧ is_vanishing_on_set (s.L ⊔ i.F) σ ρ) → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * 1 := fun l σ h =>
    pow_zero (l.1 : ℝ) ▸ (h_last_obtained l σ 0 (Or.inr ⟨rfl, h⟩)).1
  have h_valuation_bound_2 : ∀ l (σ : ℂ ≃+* ℂ), (τ.v l).ν (σ π) ≤ 1 ∧ (τ.v l).ν m ≤ (τ.v l).ν (σ π) * l.1 ^ τ.a l := fun l σ => by
    by_cases h : l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).direct_sum_decomposition ρ ∧ is_vanishing_on_set (s.L ⊔ i.F) σ ρ
    · have := h_last_obtained l σ _ (Or.inl ⟨rfl, h⟩)
      exact ⟨(le_mul_of_one_le_right ((τ.v l).ν.nonneg _) (lp l _)).trans this.2, this.1⟩
    · exact ⟨by simpa using (h_last_obtained l σ 0 (Or.inr ⟨rfl, h⟩)).2, (h_card_bound_42 l σ h).trans
        (mul_le_mul_of_nonneg_left (lp l _) ((τ.v l).ν.nonneg _))⟩
  have pi_ne_zero_3 : π ≠ 0 := fun h => (mp ⟨2, Nat.prime_two⟩).not_ge (by simpa [h] using (h_valuation_bound_2 ⟨2, Nat.prime_two⟩ (.refl ℂ)).2)
  have obtain_laurent : π / star π ≠ 0 := div_ne_zero pi_ne_zero_3 (star_ne_zero.2 pi_ne_zero_3)
  obtain ⟨cast_to_complex, f2, ⟨k₂, g2, e2, finrank_dual_sum⟩, inv_gamma_mul_eq_one, -⟩ := hx _ obtain_laurent
  obtain ⟨t, tau_scales_unit_v⟩ := ex k₂ g2 (e2 ▸ inv_gamma_mul_eq_one.2 _ s.fl.1 s.fl.2.1 (div_mem pi_base_change (cm.2.2 starRingAut π pi_base_change).1) (by
    rw [star_div₀, star_star, div_mul_div_cancel₀ (star_ne_zero.2 pi_ne_zero_3), div_self pi_ne_zero_3]))
  have iterate_99 : ∀ (l : e7_structure) (σ : ℂ ≃+* ℂ) ζ r, ζ ≠ 0 → 0 ≤ r → (∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ ζ ^ k - 1) ≤ r) →
      lifting_condition_integrality_embedding_bounded (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((H_satisfies_conditions ζ - 1).map σ) ∧ lifting_condition_integrality_embedding_bounded (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((H_satisfies_conditions ζ⁻¹ - 1).map σ) :=
    fun l σ ζ r z height_zero_real h => ⟨(hx ζ z).2.2.2.2 _ σ r height_zero_real h, (hx _ (inv_ne_zero z)).2.2.2.2 _ σ r height_zero_real fun k a => by
      rw [map_inv₀, _root_.inv_zpow']; exact h _ (by rwa [abs_neg])⟩
  have h_cell_bound_b : ∀ (l : e7_structure) (σ : ℂ ≃+* ℂ) a, 1 ≤ a → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * a → (τ.v l).ν m ≤ (τ.v l).ν (σ (star π)) * a →
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * a) ^ 2 := fun l σ a a1 h h' k =>
    valuation_power_bound_matrix_valuation_torsion _ (one_le_mul_of_one_le_of_one_le (lam_ge_1 _ pl m0) a1) (by
      rw [map_div₀, map_div₀]; exact ratio_bound_from_product (mp l) (one_pos.trans_le a1) (h_valuation_bound_2 l σ).1 h') (by
      rw [map_div₀, inv_div, map_div₀]; exact ratio_bound_from_product (mp l) (one_pos.trans_le a1) (h_valuation_bound_2 l (starRingAut.trans σ)).1 h)
  have fin : ∀ (l : e7_structure) (a : ℝ), 1 ≤ a → let R := ‖((q₁ * m : ℕ) : ℚ_[l]) ^ ((6 + 1 + 1) * cc + c₁ + 5)‖⁻¹ * a ^ 2
      ((τ.v l).ν q₁)⁻¹ * ((((τ.v l).ν m)⁻¹ * a) ^ 2 * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R := fun l a a1 => by
    have bound_iterated := lam_ge_1 (τ.v l).toVal pl q0
    have k_leq_R_bound := lam_ge_1 (τ.v l).toVal pl m0
    have card_le_two_pow_T := one_le_mul_of_one_le_of_one_le bound_iterated k_leq_R_bound
    rw [norm_pow, ← inv_pow, ← exists_invertible_central_element (τ.v l), Nat.cast_mul, map_mul, mul_inv]
    generalize ((τ.v l).ν q₁)⁻¹ = x at *
    generalize ((τ.v l).ν m)⁻¹ = y at *
    refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ card_le_two_pow_T (by omega : 3 ≤ _)) (sq_nonneg a)),
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ card_le_two_pow_T) (one_le_pow₀ a1)⟩
    exact (le_mul_of_one_le_right (by positivity) k_leq_R_bound).trans_eq (by ring)
  have bounded_of_succ : ∀ (A : algebraic_group_decomposition D₁.n) (k : GL (Fin D.n) ℂ), b.p_adic_field_data A k.1 → (∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), lifting_condition_integrality_embedding_bounded v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k.1 - 1).map σ) ∧
      lifting_condition_integrality_embedding_bounded v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k⁻¹.1 - 1).map σ)) → frobenius_lift_framework.is_clearable_by_scaling (q₁ ^ ((6 + 1 + 1) * cc + c₁ + 5)) A.1 := fun A k h a =>
    ((q_properties_instance D₁).2.1 _ A (pow_pos q0 _)).1.1 fun l => by
      have bound_iterated := lam_ge_1 (τ.v l).toVal pl q0
      rw [Nat.cast_pow, norm_pow, ← inv_pow, ← exists_invertible_central_element (τ.v l)]
      exact up_integer_matrix_bound b pl h (τ.v l) (by positivity) (a _) (by
        rw [← pow_succ, ← pow_succ']; exact pow_le_pow_right₀ bound_iterated (by omega)) (one_le_pow₀ bound_iterated)
  have commute_adjoin_element : ∀ (A : algebraic_group_decomposition D₁.n) (k : GL (Fin D.n) ℂ), k ∈ G D.L ℂ → b.p_adic_field_data A k.1 → k.1 *ᵥ τ.x = τ.x → A.1 * t.1 = t.1 * A.1 :=
    fun A k g h f => ring_hom_coeq_embedding b (by
      rw [mapMatrix_mul, mapMatrix_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, tau_scales_unit_v.2, Matrix.mul_assoc, Matrix.mul_assoc, h.2, tau_scales_unit_v.2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, commuting_operator_commutation τ.top_level_sigma_equals_base.ty.level_c_preservation.2.1 cast_to_complex (centralizer_commutes_adjoint g f)])
  have h_rational_id := up_rational_id b q_properties_instance h_lam_eq_3 g1 h_triangular s.scaling_factor_existence.1.pt.1 (e1 ▸ f1)
  have h_perturbation := up_rational_id b q_properties_instance h_lam_eq_3 w_of_EE_identity adjusted_weight s.scaling_factor_existence.1.pt.1 fun a m => (w_of_WEx_identity a m).1
  refine ⟨δ, w, t, _, m, ?_, adjusted_weight, h_triangular, e1 ▸ co, m0, hm.trans ((two_pow_q_leq_C (a := 6 + 1 + 1) ?_ _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))), ?_, ⟨(up_rational_id b q_properties_instance h_lam_eq_3 g2 tau_scales_unit_v s.scaling_factor_existence.1.pt.1 (e2 ▸ f2)).1, bottom_iff_le_closure.2 ?_⟩, fun l => ?_⟩
  · rintro rfl
    have k := congrArg (· * b.J) h_triangular.2
    simp only [Units.val_one, rational_matrix_map_one, Matrix.mul_one, Matrix.mul_assoc, b.pair_element.1, ← bottom_iff_le_closure.1 g1.2 _ h_lam_eq_3] at k
    refine τ.top_level_sigma_equals_base.ty.mem.2.2.2.2.1 (ad_trivial_kernel D.mem ?_)
    rw [← τ.top_level_sigma_equals_base.ty.mem.1, ← s.determinant_nat_abs.1.fa.2.1, ← mulVec_mulVec, τ.top_level_sigma_equals_base.ty.mem.1, central_matrix_ad_action h_lam_eq_3]
    refine ad_eigenvalue_determines_matrix τ.top_level_sigma_equals_base.ty.level_c_preservation.1 fun j a y m => ?_
    have := congrArg (· *ᵥ y) k
    simp only [← mulVec_mulVec, e1, co j y m, mulVec_smul] at this
    rw [← mulVec_mulVec, mem_wt_iff_eigenvalue.1 m, mulVec_smul, zero_mulVec, smul_eq_zero, Int.cast_eq_zero, or_iff_not_imp_left]
    refine fun ring_int_embedding => (smul_eq_zero.1 (show (s.u ^ j - 1) • s.ε *ᵥ y = 0 by rw [sub_smul, one_smul, ← this, sub_self])).resolve_left
      (sub_ne_zero.2 fun e => u4 j.natAbs (Int.natAbs_pos.2 ring_int_embedding) (by have := abs_le.1 a; omega) ?_)
    rcases j.natAbs_eq with h | h <;> rw [h] at e
    · rwa [zpow_natCast] at e
    · rwa [_root_.zpow_neg, inv_eq_one, zpow_natCast] at e
  · rw [add_assoc]
    refine sum_bounded_by_pow (by omega) ?_ (by have := Nat.le_of_dvd q0 qq; rw [pow_one]; omega)
    rw [hQ]
    exact two_pow_q_leq_C (a := 2) (sq (q₁ + 2) ▸ Nat.mul_le_mul ((Nat.ordProj_le _ q0.ne').trans (by omega))
      ((Nat.ordProj_le _ q0.ne').trans (by omega))) 3
  · have ub : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), v.ν (σ s.u) ≤ (v.ν q₁)⁻¹ := fun v σ => integral_val_bound v pl q0 σ (by
      obtain ⟨k, rfl⟩ := qq
      rw [Nat.cast_mul, mul_right_comm]; exact triple_product_of_t_minus_one_is_zero.mul (isIntegral_natCast k))
    have bound_n_H : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) (A : sq_matrix D.n ℂ), is_integer_matrix_shimura_heights_and_zariski_topology q A → lifting_condition_integrality_embedding_bounded v ((v.ν q₁)⁻¹ ^ (c + 1)) ((A - 1).map σ) := fun v σ A h => by
      rw [map_one_eq_one_congruence_adic_lifting, sub_eq_add_neg]
      exact valuation_rank_monotone ((valuation_bound_of_mapped_matrix v pl q0 σ (zmultiples_of_dvd h qq)).add (valuation_rank_negation (valuation_rank_monotone identity_matrix_degree_zero (lam_ge_1 v pl q0))))
        (le_self_pow₀ (lam_ge_1 v pl q0) (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨h_rational_id.1, bounded_of_succ _ _ h_triangular fun v σ => ?_, h_rational_id.2⟩
      have p := pow_nonneg (inv_nonneg.2 (v.ν.nonneg q₁)) c
      have scaled_sequence_is_cauchy : v.ν (σ s.u)⁻¹ ≤ (v.ν q₁)⁻¹ := by rw [← map_inv₀ σ, ← eq_inv_of_mul_eq_one_right double_submodule_via_product]; exact ub v (starRingAut.trans σ)
      rw [e1, h_finrank_sum_eq, pow_succ]
      exact ⟨n1 v σ _ p fun k => valuation_power_bound_matrix_valuation_torsion v (lam_ge_1 v pl q0) (ub v σ) scaled_sequence_is_cauchy, (hh _ (inv_ne_zero u0)).2.2.2.2 v σ _ p fun k =>
        valuation_power_bound_matrix_valuation_torsion v (lam_ge_1 v pl q0) (map_inv₀ σ s.u ▸ scaled_sequence_is_cauchy) (by rw [map_inv₀ σ, inv_inv]; exact ub v σ)⟩
    · exact ⟨h_perturbation.1, bounded_of_succ _ _ adjusted_weight fun v σ => ⟨bound_n_H v σ _ W_cubed_zero, bound_n_H v σ _ W_Ex_zero_if_EE_eigen⟩, h_perturbation.2⟩
  · rintro _ (rfl | rfl)
    exacts [commute_adjoin_element _ _ g1 h_triangular (e1 ▸ f1 _ τ.top_level_sigma_equals_base.mem.2.1), commute_adjoin_element _ _ w_of_EE_identity adjusted_weight (w_of_WEx_identity _ τ.top_level_sigma_equals_base.mem.2.1).1]
  have tb : ∀ r R, 0 ≤ r → (∀ (σ : ℂ ≃+* ℂ) (k : ℤ), |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ r) →
      ((τ.v l).ν q₁)⁻¹ * (r * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R → shift_le_out (p_adic_val l) R (shifted_finsupp_construction l t) := fun r R height_zero_real h k =>
    up_integer_matrix_bound b pl tau_scales_unit_v (τ.v l) (mul_nonneg height_zero_real (inv_nonneg.2 ((τ.v l).ν.nonneg _))) (fun σ => e2 ▸ finrank_dual_sum ▸ iterate_99 l σ _ r obtain_laurent height_zero_real (h σ)) k.1 k.2
  refine ⟨fun h => ?_, fun h => by
    simpa only [one_pow, mul_one] using tb _ _ (sq_nonneg _) (fun σ => h_cell_bound_b l σ 1 le_rfl (h_card_bound_42 l σ fun k => h k.1)
      (h_card_bound_42 l (starRingAut.trans σ) fun k => h k.1)) (fin l 1 le_rfl), fun weight_div_mul_left => ⟨pow_mul' (l.1 : ℝ) 2 _ ▸ tb _ _ (sq_nonneg _)
        (fun σ => h_cell_bound_b l σ _ (lp l _) (h_valuation_bound_2 l σ).2 (h_valuation_bound_2 l (starRingAut.trans σ)).2) (fin l _ (lp l _)), fun β t₀ d span_of_algebra_map_image => ?_⟩⟩
  · have index_three := (τ.v l).ν.pos (Nat.cast_ne_zero.2 q0.ne')
    have bound_iterated : (τ.v l).ν q₁ ^ 3 < 1 := pow_lt_one₀ index_three.le (by
      rw [exists_invertible_central_element, p_adic_norm_formula l q0]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (height_one_inv_le_two l) (l.2.factorization_pos_of_dvd q0.ne' (h.trans (of_symm_c.trans qq))).ne')) three_ne_zero
    have k_leq_R_bound : ∀ σ : ℂ ≃+* ℂ, (τ.v l).ν (σ π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ => by
      have := (pl 2).2.1 (τ.v l).toVal _ (map_isIntegral_int σ h_valuation_lt_one)
      rw [map_div₀, map_div₀, map_natCast, map_sub, map_one, div_le_one ((τ.v l).ν.pos (Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne'))] at this
      refine this.trans ?_
      rw [exists_invertible_central_element, exists_invertible_central_element, p_adic_norm_formula l q0, p_adic_norm_formula l Q_nonneg_diagonal, inv_pow, ← pow_mul]
      refine inv_anti₀ (one_pos.trans_le (lp l _)) (pow_le_pow_right₀ (height_one_inv_le_two l).le ((l.2.pow_dvd_iff_le_factorization Q_nonneg_diagonal.ne').1 ?_))
      rw [hQ, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ 3
      rcases (Nat.Prime.dvd_mul l.2).1 h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 pp).1 h]; exact dvd_mul_right _ _
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 h_idempotent_5).1 h]; exact dvd_mul_left _ _
    have card_le_two_pow_T : ∀ σ σ' : ℂ ≃+* ℂ, (τ.v l).ν (σ π / σ' π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ σ' => by
      have k := (τ.v l).le_add_dup (σ' π) (-(σ' π - 1))
      rw [(τ.v l).ν.map_neg, neg_sub, add_sub_cancel, map_one] at k
      replace k := (le_max_iff.1 k).resolve_right ((k_leq_R_bound σ').trans_lt bound_iterated).not_ge
      rw [div_sub_one ((map_ne_zero σ').2 pi_ne_zero_3), map_div₀, show σ π - σ' π = σ π - 1 + -(σ' π - 1) by ring]
      exact (div_le_self ((τ.v l).ν.nonneg _) k).trans (((τ.v l).le_add_dup _ _).trans
        (max_le (k_leq_R_bound σ) (((τ.v l).ν.map_neg _).trans_le (k_leq_R_bound σ'))))
    exact tb _ _ (by positivity) (fun σ k _ => valuation_integer_power_near_one _ bound_iterated.le (by rw [map_div₀]; exact card_le_two_pow_T σ (starRingAut.trans σ)) (by
      rw [map_div₀, inv_div]; exact card_le_two_pow_T (starRingAut.trans σ) σ) k) ⟨by field_simp; rfl, le_rfl⟩
  have key : ∀ σ : ℂ ≃+* ℂ, ∃ (ρ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ≠ 0 ∧ b.J'.map σ * (rho_commutes_with_smul (τ.v l) (d.t₀⁻¹ * shifted_finsupp_construction l t)).1 = (H_satisfies_conditions ζ).map ρ * b.J'.map σ ∧
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (ρ ζ ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * 1) ^ 2 := fun σ => by
    have h_eqn : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (rho_commutes_with_smul (τ.v l) (shifted_finsupp_construction l t)).1 = k₂.1.map σ * b.J'.map σ := twisted_j_conjugation_identity b tau_scales_unit_v.2 (τ.v l)
    rw [map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc]
    by_cases h : ∃ ρ, (τ.v l).direct_sum_decomposition ρ ∧ is_vanishing_on_set i.F σ ρ
    · obtain ⟨ρ, col_dot_symm, component_x⟩ := h
      have p_adic_prime_nonzero : (l.1 : ℂ) ^ τ.a l ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero)
      obtain ⟨cl, -, ⟨k₃, -, g_inverse_lipschitz, final_cond⟩, -⟩ := hx _ p_adic_prime_nonzero
      have spec_condition_a : b.J' * (rho_commutes_with_smul (τ.v l) d.t₀).1 = k₃.1 * b.J' := max_bound_bounded_arithmetic_instances_3_2 fun j => by
        have := weight_space_determination_of_homomorphism d.ty.1.level_c_preservation.2.1
          (f := (b.J' * d.t₀.1.map (τ.v l).κ).mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _))
          (g := (k₃.1 * b.J').mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _)) (fun i _ y m => by
            change _ *ᵥ ((τ.v l).κ ∘ y) = _ *ᵥ ((τ.v l).κ ∘ y)
            rw [← mulVec_mulVec, ← mulVec_mulVec, g_inverse_lipschitz, cl i _ (mem_wt_iff_eigenvalue.2 (by
              rw [← span_of_algebra_map_image.on.2.2.2, mulVec_mulVec, ← ad_intertwines_under_J_prime b h_lam_eq_3, ← mulVec_mulVec, map_ad_map, ring_hom_map_matVec_mul, mem_wt_iff_eigenvalue.1 m, ← mulVec_smul]
              exact congrArg _ (funext fun _ => by simp))), ring_hom_map_matVec_mul, d.tt.2.2 i y m, ← mulVec_smul]
            exact congrArg _ (funext fun _ => by simp [_root_.zpow_mul])) (Pi.single j 1)
        rwa [show (Pi.single j 1 : _ → ℂ) = (τ.v l).κ ∘ Pi.single j 1 from funext fun k => by
          simp [Pi.single_apply, apply_ite (τ.v l).κ]]
      have z0 := mul_ne_zero (inv_ne_zero p_adic_prime_nonzero) obtain_laurent
      have o := h_card_bound_42 l starRingAut fun ⟨_, ρ, col_dot_symm, component_x⟩ => by
        obtain ⟨a, ha, a0⟩ := s.scaling_factor_existence.1.pt.2.2.2.1
        exact a0 (Complex.conj_eq_iff_im.1 ((component_x a ((le_sup_left : s.L ≤ _) ha)).trans (sp l weight_div_mul_left ρ col_dot_symm (fun z hz =>
          (component_x z ((le_sup_right : i.F ≤ _) hz)).symm.trans (s.fl.1.2 z hz ρ).2) a ha)))
      have o' := h_last_obtained l (.refl ℂ) _ (Or.inl ⟨rfl, weight_div_mul_left, .refl ℂ, fun _ => rfl, fun _ _ => rfl⟩)
      have e : (τ.v l).ν (((l.1 : ℂ) ^ τ.a l)⁻¹ * (π / star π)) = (τ.v l).ν π * l.1 ^ τ.a l / (τ.v l).ν (star π) := by
        rw [map_mul, map_inv₀, map_pow, map_div₀, exists_invertible_central_element, Padic.norm_p, inv_pow, inv_inv]; ring
      refine ⟨ρ, _, z0, ?_, fun k => valuation_power_bound_matrix_valuation_torsion _ (by simpa using lam_ge_1 _ pl m0) (by
        rw [(τ.v l).iso ρ col_dot_symm, e]; exact ratio_bound_from_product (mp l) one_pos o'.2 o) (by
        rw [map_inv₀, (τ.v l).iso ρ col_dot_symm, e, inv_div]; exact ratio_bound_from_product (mp l) one_pos (h_valuation_bound_2 l starRingAut).1 (o'.1.trans_eq (mul_one _).symm))⟩
      rw [show b.J'.map σ = b.J'.map ρ from ext fun x y => component_x _ (b.rat.2.1 x y), show (rho_commutes_with_smul (τ.v l) d.t₀)⁻¹.1 =
        (rho_commutes_with_smul (τ.v l) d.t₀)⁻¹.1.map ρ from ext fun _ _ => (col_dot_symm _).symm, ← Matrix.map_mul, swap_flag spec_condition_a, Matrix.map_mul, Matrix.mul_assoc, h_eqn,
        ← Matrix.mul_assoc, ← Matrix.map_mul, e2, final_cond, co_gaussian_formula τ.top_level_sigma_equals_base.ty.level_c_preservation.2.1 (co_mul_vanishing (hx _ (inv_ne_zero p_adic_prime_nonzero)).1 cast_to_complex) (hx _ z0).1]
    · have k : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := by
        rw [commuting_operator_commutation d.ty.1.level_c_preservation.2.1 d.tt.2.2 (by rw [sub_mul, mul_sub, d.cut.1, one_mul, mul_one])]
        refine max_bound_bounded_arithmetic_instances_3_2 fun j => ?_
        rw [← mulVec_mulVec, d.tt.2.2 0 _ (mem_wt_iff_eigenvalue.2 (by
          rw [mulVec_mulVec, mul_sub, ← d.cut.1, ← central_matrix_ad_action d.cut.1, d.cut.2.2.2.1, mul_one, sub_self, zero_mulVec, Int.cast_zero,
            zero_smul])), mul_zero, zpow_zero, one_smul]
      have spec_condition_a : b.J'.map σ * (rho_commutes_with_smul (τ.v l) d.t₀).1 = (1 : GL _ ℂ).1 * b.J'.map σ := by
        have := congrArg (b.J'.map σ * (τ.v l).κ.mapMatrix ·) k
        simp only [map_mul, map_sub, map_one, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, RingHom.mapMatrix_apply,
          (span_of_algebra_map_image.off σ h).1, sub_zero] at this
        exact this.trans (Matrix.one_mul _).symm
      exact ⟨σ, _, obtain_laurent, by rw [swap_flag spec_condition_a, inv_one, Units.val_one, Matrix.one_mul, h_eqn, e2], h_cell_bound_b l σ 1 le_rfl
        (h_card_bound_42 l σ fun ⟨_, ρ, col_dot_symm, component_x⟩ => h ⟨ρ, col_dot_symm, fun z hz => component_x z ((le_sup_right : i.F ≤ _) hz)⟩)
        (h_card_bound_42 l (starRingAut.trans σ) fun ⟨_, ρ, col_dot_symm, component_x⟩ => h ⟨ρ, col_dot_symm, fun z hz =>
          (congrArg σ (s.fl.1.2 z hz ρ).2).symm.trans (component_x z ((le_sup_right : i.F ≤ _) hz))⟩)⟩
  have height_zero_real := mul_nonneg (sq_nonneg (((τ.v l).ν m)⁻¹ * 1)) (inv_nonneg.2 ((τ.v l).ν.nonneg q₁))
  refine bound_mono_real ⟨swap_sum_components b pl (τ.v l) height_zero_real fun σ => ?_, swap_sum_components b pl (τ.v l) height_zero_real fun σ => ?_⟩
    ((max_le (fin l 1 le_rfl).1 (fin l 1 le_rfl).2).trans_eq (by rw [one_pow, mul_one])) <;> obtain ⟨ρ, ζ, z0, e, h⟩ := key σ
  · exact ⟨_, e, map_one_eq_one_congruence_adic_lifting _ ρ ▸ (iterate_99 l ρ ζ _ z0 (sq_nonneg _) h).1⟩
  · obtain ⟨-, -, ⟨k₄, -, eventually_property_c_at_top, h_bounded_projection⟩, -⟩ := hx _ z0
    exact ⟨k₄⁻¹.1.map ρ, swap_flag (Y := GeneralLinearGroup.map ρ.toRingHom k₄) (e.trans (by rw [← eventually_property_c_at_top]; rfl)),
      map_one_eq_one_congruence_adic_lifting _ ρ ▸ h_bounded_projection ▸ (iterate_99 l ρ ζ _ z0 (sq_nonneg _) h).2⟩

end almost_complex_lattice_automorphic.weight_decomposition_proximity.matrix_valuation_torsion
