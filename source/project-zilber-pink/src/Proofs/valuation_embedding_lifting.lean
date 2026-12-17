import Proofs.hecke_polynomial_lifting
import Proofs.galois_span_eigenvectors

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A matrix_degree_bounded.galois_span_eigenvectors Complex Submodule
open Top (main_hypothesis_bundle_derivation_property_equivalence)
variable {D : data_bundle_almost_complex_lattice_automorphic} {E : Top.filtration_structure_filtration_weight_decomposition} {p : main_hypothesis_bundle_derivation_property_equivalence D E} (a : p.holds_free_lattice_evaluation) (j : Fin p.m)
include a

theorem mu_sigma_subtraction (σ l) : ∃ ρ, (p.P j).μ ρ = (p.P j).μ σ - p.A j *ᵥ Pi.single l ((p.P j).μ σ l) :=
  a j σ _ ⟨_, .s 0 l .z, by simp⟩
theorem nonzero_mu_component (l) : ∃ σ, (p.P j).μ σ l ≠ 0 := by
  obtain ⟨-, witt_trunc_lift, -, σ, h⟩ := p.opaque_composition_claim j
  refine Set.eq_univ_iff_forall.1 ((p.P j).eval_shift_hom.1.con {l | ∃ σ, (p.P j).μ σ l ≠ 0} ((Function.ne_iff.1 h).imp fun _ u => ⟨σ, u⟩) ?_) l
  rintro i ⟨σ, u⟩ k d
  obtain ⟨ρ, e⟩ := mu_sigma_subtraction a j σ i
  by_contra! z
  simp only [Set.mem_setOf_eq, not_exists, not_not] at z
  simpa [z, u, d, show p.A j k i = p.A j i k from congrFun₂ witt_trunc_lift i k] using congrFun e k
theorem nonzero_inner_product_valuation_embedding_lifting {v} (h : v ≠ 0) : ∃ σ, v ⬝ᵥ (p.P j).μ σ ≠ 0 := by
  by_contra! z
  obtain ⟨l, u⟩ := nonzero_weight_nonzero_image (p.P j) h
  obtain ⟨σ, w⟩ := nonzero_mu_component a j l
  obtain ⟨ρ, e⟩ := mu_sigma_subtraction a j σ l
  have := z ρ
  rw [e, dotProduct_sub, z, dotProduct_mulVec, dotProduct_single, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim (Int.cast_ne_zero.1 u) w
theorem projection_preserves_T {x} (h : ∀ σ, B D.L (S σ (unit_conjugate D.y₀)) x = 0) : x ∈ T p := (mem_torus_iff_diagonal p).2 fun j τ i => by
  obtain ⟨q, R⟩ := exists_root_at_places D.mem (bilinear_form_preserves_component p j)
  have t := three_way_shifted_sum (p.P j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S τ.symm x) ((p.P j).e i)) (by simp) (basis_vector_is_joint_eigenvector _ i) (t.e0 i) ⟨bilinear_form_preserves_component p j _ _ (e_i_in_minimal_lie_sub i), fun l => by
    obtain ⟨σ, w⟩ := nonzero_mu_component a j l
    obtain ⟨ρ, e⟩ := mu_sigma_subtraction a j σ l
    replace e : ∀ i, ((p.P j).μ ρ i : ℂ) = (p.P j).μ σ i - p.A j i l * (p.P j).μ σ l := fun i => by
      rw [e, Pi.sub_apply, mulVec, dotProduct_single, Int.cast_sub, Int.cast_mul]
    have y : ∀ (σ : fixed_weight_structure) v (m : ℤ), B D.L (unit_conjugate D.y₀) (S σ v) = (I * m) • S σ v → B D.L (S σ.symm (-I • unit_conjugate D.y₀)) v = (m : ℂ) • v :=
      fun σ v m u => by
        rw [← s_symm_inverse_right σ v, ← s_preserves_b, map_smul, LinearMap.smul_apply, u, smul_smul, s_smul_compat, neg_mul, ← mul_assoc, I_mul_I]; simp
    have ye := fun σ i => y σ _ _ (eigenvalue_equation_for_P_e (p.P j) σ i)
    have height_bound_from_derivations_weight_support_and_adic_conditions := fun σ i => y σ _ (-(p.P j).μ σ i) ((bilinear_form_action_on_basis (p.P j) p.cm σ i).trans (by simp))
    have k : ∀ v ∈ W (p.P j), B D.L (S σ.symm (-I • unit_conjugate D.y₀) - S ρ.symm (-I • unit_conjugate D.y₀) - ((p.P j).μ σ l : ℂ) • hi_expand (p.P j) l) v = 0 :=
      orthogonal_complement_mem_iff.1 (exists_nonneg_weight_vector B_with_bot_is_bot fun i => by
        simp only [mem_bot, map_sub, map_smul (B D.L), LinearMap.sub_apply, LinearMap.smul_apply, ye, height_bound_from_derivations_weight_support_and_adic_conditions, t.he, t.unit_factor_of_two, smul_smul, ← sub_smul,
          Int.cast_neg, e]
        exact ⟨smul_eq_zero_of_left (by ring) _, smul_eq_zero_of_left (by ring) _⟩)
    have z : ∀ σ : fixed_weight_structure, B D.L (S σ (-I • unit_conjugate D.y₀)) (S τ.symm x) = 0 := fun σ => by
      rw [bilinear_equiv_commute, s_composition, s_smul_compat, map_smul, LinearMap.smul_apply, h, smul_zero, map_zero]
    have matrix_right_inverse := k _ (bilinear_form_preserves_component p j (S τ.symm x) _ (e_i_in_minimal_lie_sub i))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, b_jacobi_identity (S _ (-I • unit_conjugate D.y₀)), z, ye, map_zero, LinearMap.zero_apply,
      zero_add, ← sub_smul, sub_eq_zero, e] at matrix_right_inverse
    rw [sub_sub_cancel, mul_comm, mul_smul] at matrix_right_inverse
    rw [single_one_vecMul]
    exact smul_right_injective _ (Int.cast_ne_zero.2 w : ((p.P j).μ σ l : ℂ) ≠ 0) matrix_right_inverse.symm⟩
  exact ⟨τ c, by rw [← s_smul_compat, e, s_preserves_b, s_symm_inverse_left]⟩
omit a
variable {𝔱 : nat_le_mul_class D.n} {l : ℕ} {H : frobenius_lift_framework.graded_structure D.n l} {P : sq_matrix D.n ℂ} (m : main_structure_graded_algebra_evaluation_complex D 𝔱 H P) {o : Fin D.n}
include m
theorem main_structure_graded_algebra_evaluation_complex.i_two_ge_one (z) : P *ᵥ P⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 m.un), one_mulVec]
theorem main_structure_graded_algebra_evaluation_complex.nat_log_eval {x y} (h : P *ᵥ x = P *ᵥ y) : x = y := mulVec_injective_iff_isUnit.2 m.un h
theorem main_structure_graded_algebra_evaluation_complex.polynomial_nat_bounded_by_power (x y) : P *ᵥ B H.L x y = B D.L (P *ᵥ x) (P *ᵥ y) := by rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec, m.hm, ← mulVec_mulVec]
theorem main_structure_graded_algebra_evaluation_complex.d_scaler_nonzero (i) : P *ᵥ prime_bound i ≠ 0 := fun u => weight_vector_nonzero_valuation_embedding_lifting (m.nat_log_eval (u.trans (mulVec_zero P).symm))
theorem main_structure_graded_algebra_evaluation_complex.conjugate_fixed_by_galois (approx_zero_diophantine_approximation_main_3 : H.wt o ≠ 0) (σ) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ S σ (P *ᵥ prime_bound o) = c • P *ᵥ prime_bound i := by
  have u : P *ᵥ (P⁻¹ * P.map σ) *ᵥ prime_bound o = S σ (P *ᵥ prime_bound o) := by
    rw [← mulVec_mulVec, m.i_two_ge_one, s_matrix_compat, show S σ (prime_bound o) = prime_bound o from funext fun i => show σ (prime_bound o i) = _ by simp [Pi.single_apply, apply_ite σ]]
  obtain ⟨i, v⟩ : ∃ i, (P⁻¹ * P.map σ) i o ≠ 0 := by
    by_contra! z
    rw [mulVec_single_one, show col _ o = 0 from funext z, mulVec_zero] at u
    exact s_nonzero_preservation (m.d_scaler_nonzero o) u.symm
  exact ⟨i, _, v, by rw [← u, (m.sj σ).vec_single_of_vanishing v ((m.sj σ).nonzero_weight_reflects_from_H0 v approx_zero_diophantine_approximation_main_3), mulVec_smul]⟩
include a
theorem P_maps_H_to_T {h} (u : h ∈ kernel_zero_submodule H) : P *ᵥ h ∈ T p := projection_preserves_T a fun σ => by
  have : S σ (unit_conjugate D.y₀) ∈ cons_bit 𝔱 := span_le_iff (V := (cons_bit 𝔱).comap (S σ)).2 (fun v w => show S σ (LT.A.le_pow_base_bound v) ∈ cons_bit 𝔱 by
    rw [show S σ (LT.A.le_pow_base_bound v) = LT.A.le_pow_base_bound v from funext fun i => map_ratCast σ _]; exact mem_span_iff_x.2 w) (maps_into_submodule.2 m.tower_one_lower_bound.1.2.2)
  rw [← m.i_two_ge_one (S σ _)] at this ⊢
  rw [← m.polynomial_nat_bounded_by_power, bilinear_form_vanishes_on_weight_set m.σ ((m.eval_shift_hom _).1 this) u, mulVec_zero]
theorem P_inv_maps_T_to_H {t} (u : t ∈ T p) : P⁻¹ *ᵥ t ∈ kernel_zero_submodule H :=
  orthogonal_complement_is_weight_set m.σ fun h v => m.nat_log_eval (by rw [m.polynomial_nat_bounded_by_power, m.i_two_ge_one, T_is_isotropic (P_maps_H_to_T a m v) u, mulVec_zero])
theorem bilinear_form_eigenvalue_relation (τ : fixed_weight_structure) {h} (u : h ∈ kernel_zero_submodule H) : ∃ c : _ → ℂ, ∀ w x, matrix_degree_bounded.galois_span_eigenvectors.joint_eigenvector (p.P j) w x →
    B D.L (P *ᵥ h) (S τ x) = τ (∑ k, w k * c k) • S τ x :=
  (T_action_is_scalar_on_components (submodule_T_satisfies_opaque_property p τ.symm _ (P_maps_H_to_T a m u)) j).imp fun c e w x v => by rw [bilinear_equiv_commute, e w x v, s_smul_compat]
theorem exponential_integral_bound (approx_zero_diophantine_approximation_main_3 : H.wt o ≠ 0) : ∃ j τ w x, w ≠ 0 ∧ matrix_degree_bounded.galois_span_eigenvectors.joint_eigenvector (p.P j) w x ∧ P *ᵥ prime_bound o = S τ x := by
  by_contra! z
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (vec_2 D.n ℂ), ∀ y, y ∈ V ↔ (P⁻¹ *ᵥ y) o = 0 :=
    ⟨LinearMap.ker ((LinearMap.proj o).comp P⁻¹.mulVecLin), fun _ => Iff.rfl⟩
  have := (hV _).1 (all p (fun j τ y u => span_le (p := comap (S τ) V).2 (by
    rintro y (⟨i, rfl⟩ | ⟨-, w, w_is_grade_zero, -, v⟩)
    · exact (hV _).2 (P_inv_maps_T_to_H a m (submodule_T_satisfies_opaque_property p τ _ (basis_element_in_T p j i)) o approx_zero_diophantine_approximation_main_3)
    refine (hV (S τ y)).2 (by_contra fun d => ?_)
    obtain ⟨c, e⟩ := mem_span_singleton.1 (submodule_contains_weight_vector m.σ (W := ℂ ∙ P⁻¹ *ᵥ S τ y) (fun h u _ s => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 s
      obtain ⟨b, e⟩ := bilinear_form_eigenvalue_relation a j m τ u
      exact mem_span_singleton.2 ⟨c * τ (∑ k, w k * b k), m.nat_log_eval (by
        rw [m.polynomial_nat_bounded_by_power, mulVec_smul, mulVec_smul, m.i_two_ge_one, map_smul, e w _ v, smul_smul])⟩) (mem_span_singleton_self _) d approx_zero_diophantine_approximation_main_3)
    exact z j τ w (τ.symm c • y) w_is_grade_zero ⟨smul_mem _ _ v.1, fun i => by rw [map_smul, v.2, smul_comm]⟩ (by
      rw [← e, mulVec_smul, m.i_two_ge_one, s_smul_compat, τ.apply_symm_apply])) ((exists_root_at_places D.mem (bilinear_form_preserves_component p j)).choose_spec.span u)) (P *ᵥ prime_bound o))
  rw [m.nat_log_eval (m.i_two_ge_one _)] at this
  simp at this
theorem weight_sum_vanishes {τ w x y i} {c : ℂ} (slice_by_bool : matrix_degree_bounded.galois_span_eigenvectors.joint_eigenvector (p.P j) w x) (rotated_exponential : matrix_degree_bounded.galois_span_eigenvectors.joint_eigenvector (p.P j) (-w) y) (e : P *ᵥ prime_bound o = S τ x) (v : c ≠ 0)
    (u : S τ y = c • P *ᵥ prime_bound i) : H.wt o + H.wt i = 0 := funext fun r => Int.cast_injective (α := ℂ) (by
  obtain ⟨h, h1, h2⟩ := weight_condition_existence m.σ (Pi.single r 1)
  obtain ⟨c, b⟩ := bilinear_form_eigenvalue_relation a j m τ h1
  have bound_iterated := b _ _ slice_by_bool
  have k_leq_R_bound := b _ _ rotated_exponential
  rw [← e, ← m.polynomial_nat_bounded_by_power, bilinear_on_weight_vector h1, mulVec_smul, h2] at bound_iterated
  rw [u, map_smul, ← m.polynomial_nat_bounded_by_power, bilinear_on_weight_vector h1, mulVec_smul, h2, smul_comm] at k_leq_R_bound
  replace bound_iterated := smul_left_injective ℂ (m.d_scaler_nonzero o) bound_iterated
  replace k_leq_R_bound := smul_left_injective ℂ (smul_ne_zero v (m.d_scaler_nonzero i)) k_leq_R_bound
  simp only [dotProduct_single, mul_one, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_neg] at bound_iterated k_leq_R_bound
  rw [Pi.add_apply, Int.cast_add, bound_iterated, k_leq_R_bound, add_neg_cancel, Pi.zero_apply, Int.cast_zero])
omit a m

theorem ite_choice : consequences := fun D 𝔱 l H P ⟨E, p, a⟩ m o approx_zero_diophantine_approximation_main_3 => by
  obtain ⟨j, τ, w, x, w_is_grade_zero, slice_by_bool, e⟩ := exponential_integral_bound a m approx_zero_diophantine_approximation_main_3
  have x0 : x ≠ 0 := fun u => m.d_scaler_nonzero o (by rw [e, u, map_zero])
  obtain ⟨ρ, d⟩ := nonzero_inner_product_valuation_embedding_lifting a j w_is_grade_zero
  refine ⟨⟨τ.symm.trans ρ, ?_⟩, (W (p.P j)).comap (S τ.symm), fun y z u => ?_, ?_, fun σ => ?_⟩
  · rw [e, ← s_composition, s_symm_inverse_right, slice_by_bool.eigenvalue_equation_for_P_e p.cm]
    exact smul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)) (s_nonzero_preservation x0)
  · rw [mem_comap, s_preserves_b]
    exact bilinear_form_preserves_component p j _ _ u
  · rw [mem_comap, e, s_symm_inverse_right]
    exact slice_by_bool.1
  obtain ⟨χ, s⟩ : ∃ χ, S σ (P *ᵥ prime_bound o) = S τ (S χ x) := ⟨(τ.trans σ).trans τ.symm, by rw [e, ← s_composition τ.symm, s_symm_inverse_left, s_composition]⟩
  by_cases q : transcendental_witness E χ (.refl ℂ)
  swap
  · refine .inr fun z u => ?_
    have := (three_way_shifted_sum (p.P j)).mapped_G_satisfies_condition (p.opaque_composition_claim j).1 q slice_by_bool.1 (mem_comap.1 u)
    rw [s, ← s_symm_inverse_left τ z, ← s_preserves_b]
    exact (congrArg (S τ) this).trans (map_zero _)
  refine .inl ((group_action_eigenvector_dichotomy (P := p.P j) p.cm q).elim (fun k => ?_) fun k => ?_)
  · obtain ⟨c, u⟩ := (exists_root_at_places D.mem (bilinear_form_preserves_component p j)).choose_spec.line w x _ w_is_grade_zero slice_by_bool x0 (k w x slice_by_bool)
    exact ⟨o, τ c, .inl rfl, by rw [s, ← u, s_smul_compat, e]⟩
  obtain ⟨i, c, v, u⟩ := m.conjugate_fixed_by_galois approx_zero_diophantine_approximation_main_3 σ
  exact ⟨i, c, .inr (weight_sum_vanishes a j m slice_by_bool (k w x slice_by_bool) e v (s.symm.trans u)), u⟩

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
