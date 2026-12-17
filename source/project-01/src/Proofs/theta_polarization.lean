import Proofs.theta_abelian_heights_2
import Proofs.hermitian_bilinear_decomposition
import Proofs.lattice_rational_approximation
import Proofs.c_function_cocycle_identities
import Proofs.teichmuller_polarization
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open group_action_lifting.T ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions vanishing_ideal_cone_geometry generic_point_structure Matrix

theorem lattice_and_complex_arithmetic.joint_vanishing_ideal {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] {Λ : AddSubgroup E} {X : E → I → ℂ}
    (t : T_analytic_structure (RingHom.id ℂ) Λ X) (L : (I → ℂ) ≃L[ℂ] J → ℂ) : T_analytic_structure (RingHom.id ℂ) Λ (L ∘ X) := by
  refine ⟨L.differentiable.comp t.diff, fun z q => t.ne z (L.injective (q.trans (map_zero L).symm)),
    fun z w => (exists_congr fun c => ?_).trans (t.inj z w), fun z v c q => ?_, t.compact_set_of_matrices, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, ← map_smul, L.injective.eq_iff]
  · rw [L.comp_fderiv] at q
    exact t.injective_linear_preserves_rank z v c (L.injective (q.trans (map_smul L _ _).symm))

theorem lattice_and_complex_arithmetic.matrix_image {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : symmetric_positive_definite_imaginary W) {r : (Fin h → ℂ) → ℂ} (r1 : Differentiable ℂ r) {R : V (Fin h) → ℂ}
    (hR : ∀ v, R v = ex ((4 : ℕ) ^ 2 * (cast_to_complex v.1 ⬝ᵥ affine_transform W v)) * r (affine_transform W v))
    (galois_root_adjoin : ∀ l v, R (v + lattice_span l) = ex ((4 : ℕ) ^ 2 * sym v (lattice_span l)) * R v) : ∃ γ : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 → ℂ, ∀ v, R v = γ ⬝ᵥ to_int_finsupp 4 W v := by
  obtain ⟨π, hπ⟩ := s.lift_equiv_from_images
  have existence_of_z_v_t_pi : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.matrix_image (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : affine_transform W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • affine_transform W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : cast_to_complex (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • cast_to_complex a.1 := funext fun i => by simp [cast_to_complex]
      beta_reduce
      rw [hR, e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ existence_of_z_v_t_pi, galois_root_adjoin, ← mul_assoc, ← ex_additive_law, sym_smul_left_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_antisymmetric_theta_exponential_symmetry a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, ex_zero, one_mul]) _ _ ?_
      push_cast
      ring
  refine ⟨γ, fun v => ?_⟩
  have := congrFun hγ (((4 : ℕ) : ℝ) • v)
  rw [inv_smul_smul₀ existence_of_z_v_t_pi, Finset.sum_apply] at this
  exact this

theorem existence_of_theta_with_polarization_theta_height_main_proofs : theta_abelian_variety_heights.existence_of_theta_with_polarization_theta_abelian_variety_heights := by
  intro h e W c₀ ε θ ex_mem_degree_sum T _ x τ ρ matrix_factorization_consequence
  have s := ex_mem_degree_sum.sg
  obtain ⟨H, hH, k⟩ := hermitian_form_exponential_identities.nonvanishing_on_sphere_implies_nonzero s.1 s.2
  replace k (a b) : (subfield_bounded_by_D_w H (affine_transform W a) (affine_transform W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, integer_valued_index_function⟩ := c_function_identities.c_prime_is_valid s hH k
  obtain ⟨Λ, hΛ, t⟩ := exists_perfect_closure_with_property s
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  have coeff_map_sum : ∀ z, ∃ a, affine_transform W a = z := fun z => hP ▸ P.surjective z
  have v (a) : Complex.exp (Real.pi / 2 * f (affine_transform W a)) • discrete_gaussian_lattice 4 W (affine_transform W a) =
      Complex.exp (Real.pi / 2 * subfield_bounded_by_D_w H (affine_transform W a) (affine_transform W a)) • to_int_finsupp 4 W a := by
    rw [integer_valued_index_function, hermitian_form_exponential_identities.exp_split_pi_i_16, s.gaussian_power_formula, smul_smul, ex]
  obtain ⟨u, hu⟩ : ∃ u : AddSubgroup ((Fin h → ℂ) × T), ∀ a b, (affine_transform W a, b) ∈ u ↔ ρ b = a :=
    ⟨(ρ.comp (AddMonoidHom.snd _ _)).eqLocus ((QuotientAddGroup.mk' (fiber_structure h)).comp
      (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _))), fun a b => by
        show ρ b = ((P.symm (affine_transform W a) : V (Fin h)) : V (Fin h) ⧸ fiber_structure h) ↔ _
        rw [← hP, P.symm_apply_apply]⟩
  have p0 : affine_transform W 0 = 0 := (congrFun hP 0).symm.trans (map_zero P)
  refine ⟨Λ, u, H, fun z => Complex.exp (Real.pi / 2 * f z) • discrete_gaussian_lattice 4 W z, ⟨⟨lattice_and_complex_arithmetic.kahler_span P Λ fun a => ?_,
    ⟨Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4), Λ, _, le_rfl, lattice_and_complex_arithmetic.joint_vanishing_ideal t (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩, fun a => ?_,
    ⟨fun z => ?_, fun a m => ?_⟩, fun z n n0 m => ?_⟩, ⟨hH, (d.const_mul _).cexp.smul t.diff, fun l m => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z => smul_ne_zero (Complex.exp_ne_zero _) (t.ne z), fun z a m => ?_, fun z w c q => (t.inj z w).1 ?_, fun z c η q => ?_⟩,
    ⟨s, hΛ, hu, k⟩, fun F vec_val_fin_to_nat_valued hF => ?_⟩
  · rw [hP]
    exact (hΛ a).trans polarization_lattice_membership.mem_implies_exists_l
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ρ a)
    exact ⟨_, (hu b a).2 hb.symm⟩
  · obtain ⟨a, rfl⟩ := coeff_map_sum z
    rw [hu, hΛ, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
  · rw [← p0, hu] at m
    exact matrix_factorization_consequence.inj (m.trans (map_zero ρ).symm)
  · obtain ⟨a, rfl⟩ := coeff_map_sum z
    rw [← hP, ← map_nsmul, hP, hΛ] at m
    obtain ⟨l, hl⟩ := c_function_identities.mem_implies_exists_l m
    obtain ⟨q, rfl⟩ := lattice_and_complex_arithmetic.ratio_in_field n0 hl
    exact ⟨τ q, (hu _ _).2 (matrix_factorization_consequence.tor q)⟩
  · obtain ⟨b, rfl⟩ := coeff_map_sum l
    obtain ⟨l', rfl⟩ := c_function_identities.mem_implies_exists_l ((hΛ b).1 m)
    obtain ⟨a, rfl⟩ := coeff_map_sum z
    beta_reduce
    rw [v a, ← omega_form_additive, v, s.gaussian_even_power_shift (by decide), omega_form_additive, c_function_identities.bilinear_c_function_identities, c_function_identities.hermitian_symmetry_c_function_identities hH (affine_transform W a) (affine_transform W (lattice_span l')),
      smul_smul, smul_smul, ex, hermitian_form_exponential_identities.e2 _ _ _ (k _ _)]
  · obtain ⟨b, rfl⟩ := coeff_map_sum z
    obtain ⟨c, hc⟩ := matrix_factorization_consequence.val a b ((hu b a).1 m)
    exact ⟨_, (v b).trans ((congrArg _ hc).trans (smul_smul _ _ _))⟩
  · exact ⟨_, ((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 (q.trans (smul_smul _ _ _))).trans (smul_smul _ _ _)⟩
  · obtain ⟨b, rfl⟩ := coeff_map_sum z
    exact (matrix_factorization_consequence.all b _ η (((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 ((v b).symm.trans q)).trans (smul_smul _ _ _))).imp
      fun a => (hu b a).2
  · obtain ⟨γ, hγ⟩ := lattice_and_complex_arithmetic.matrix_image s (r := fun z => (Complex.exp (Real.pi / 2 * f z))⁻¹ * F z)
      (((d.const_mul _).cexp.inv fun _ => Complex.exp_ne_zero _).mul vec_val_fin_to_nat_valued)
      (R := fun a => (Complex.exp (Real.pi / 2 * subfield_bounded_by_D_w H (affine_transform W a) (affine_transform W a)))⁻¹ * F (affine_transform W a))
      (fun a => by
        beta_reduce
        rw [integer_valued_index_function, hermitian_form_exponential_identities.exp_split_pi_i_16]
        exact (lattice_and_complex_arithmetic.complex_cancel_product_inverse _ (Complex.exp_ne_zero _)).symm) fun l a => by
        beta_reduce
        rw [omega_form_additive, hF _ ((hΛ _).2 (polarization_lattice_membership.mem_implies_exists_l.2 ⟨l, rfl⟩)), c_function_identities.bilinear_c_function_identities, c_function_identities.hermitian_symmetry_c_function_identities hH (affine_transform W a) (affine_transform W (lattice_span l))]
        exact lattice_and_complex_arithmetic.adjoin_algebraic_of_algebraically_independent _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (hermitian_form_exponential_identities.e2 _ _ _ (k _ _))
    refine ⟨γ, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := coeff_map_sum z
    beta_reduce
    rw [v a, dotProduct_smul, ← hγ, smul_eq_mul, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end theta_abelian_variety_heights.P
