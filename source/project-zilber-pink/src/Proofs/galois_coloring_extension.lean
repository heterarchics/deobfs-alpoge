import Proofs.matrix_ring_hom_compat
import Proofs.gauss_sum_transcendence_2
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.X
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius NumberField
open matrix_degree_bounded (multiplier_structure Eqv map_int_to_rat le_pow_base_bound)
open dense_subfield_structure_def (growth_bound_structure invertible_map)
variable {r m : ℕ} (K : filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ K]

theorem lift_zmod_equidistribution_approximation (p : r.Prime) (z : 0 < m) : ∃ (F : Type) (_ : Finite F) (c : ℂ → F), ∀ x ∈ K, ∀ y ∈ K, x ∈ growth_bound_structure ℂ r → y ∈ growth_bound_structure ℂ r → c x = c y →
    (x - y) / m ∈ growth_bound_structure ℂ r := by
  haveI : NumberField K := {}
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  choose! t h using fun x (a : x ∈ K ∧ x ∈ growth_bound_structure ℂ r) => show ∃ t : 𝓞 K, (x - (t : K)) / m ∈ growth_bound_structure ℂ r by
    obtain ⟨a, k, b⟩ := a
    obtain ⟨e, s, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' r p.one_lt.ne'
    obtain ⟨u, v, w⟩ := (Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 q)).pow_left (m := k)
    refine ⟨⟨⟨_, mul_mem (intCast_mem K u) (mul_mem (pow_mem (natCast_mem K r) k) a)⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
      Subtype.val_injective).1 ((isIntegral_intCast u).mul b)⟩, k + e, ?_⟩
    convert (isIntegral_intCast v).mul b using 1
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [← mul_div_assoc, div_eq_iff m0]
    change _ * (x - u * (r ^ k * x)) = _
    simp at w ⊢
    linear_combination -r ^ (k + e) * x * w
  refine ⟨_, Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simp [z.ne']), fun x => Ideal.Quotient.mk _ (t x),
    fun x a y b a' b' e => ?_⟩
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have e := congrArg (fun t : 𝓞 K => ((t : K) : ℂ)) e
  convert add_mem (sub_mem (h x ⟨a, a'⟩) (h y ⟨b, b'⟩)) (show ((s : K) : ℂ) ∈ growth_bound_structure ℂ r from ⟨0, by
    simpa using map_isIntegral_int K.val s.isIntegral_coe⟩) using 1
  simp at e
  field_simp; linear_combination e
theorem proportional_entries_from : ∃ τ : (K →ₐ[ℚ] ℂ) → ℂ →+* ℂ, ∀ x ∈ K, (∀ ι, τ ι x = x) → ∃ q, Rat.castHom ℂ q = x := by
  haveI : NumberField K := {}
  choose τ h using fun ι : K →ₐ[ℚ] ℂ => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main K.toSubfield (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.countable_subfield_of_algebraic_elements _ fun _ => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic K) ι.toRingHom
  refine ⟨fun ι => τ ι, fun x a e => ⟨Algebra.trace ℚ K ⟨x, a⟩ / Fintype.card (K →ₐ[ℚ] ℂ), ?_⟩⟩
  rw [map_div₀, show Rat.castHom ℂ _ = _ from trace_eq_sum_embeddings ℂ, Finset.sum_congr rfl fun ι _ => show ι ⟨x, a⟩ = x from (h ι ⟨x, a⟩).symm.trans (e ι)]
  simp [Module.finrank_pos.ne']

theorem ext (first_coord_increases : one_implies_rho) (property_embedding_monotone_in_R : square_root_field_closure_property) (nat_literal_bound : basis_diagonalization) : algebra_extension_step := by
  intro D c 𝔱 U D₁ h_analytic_decomp φ z r M f p q M0
  obtain ⟨K, d, _, d0, h⟩ := existence_of_integral_model f first_coord_increases property_embedding_monotone_in_R p q
  choose! g g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result using h
  obtain ⟨F, _, cl, hc⟩ := lift_zmod_equidistribution_approximation K p (mul_pos M0 (mul_pos d0 d0))
  obtain ⟨τ, hτ⟩ := proportional_entries_from K
  obtain ⟨-, -, e, -, he⟩ := nat_literal_bound D c 𝔱 f.one.2.1
  have i := fun α a => (exists_special_unit_in_adjoin (g1 α a)).2.1
  have st := submodule_closing_under_adjoint (W := cons_bit U) fun v a x b => Submodule.subset_span ⟨_, f.one.2.2.1.1.2.1 x b v a, rfl⟩
  have twisted_coeval_term := submodule_closing_under_adjoint (W := cons_bit U) fun v a x b => Submodule.subset_span ⟨_, (ad_antisymmetric_simultaneous_diagonalization_lie x v).symm ▸ neg_mem (f.one.2.2.2.1 v a x b), rfl⟩
  have gl_int_to_matrix_R := fun ι α a => reduction_commutes_with_eval (g1 α a) (τ ι) fun x m => by
    obtain ⟨x, rfl⟩ := height_range_card f ▸ m
    exact height_range_card f ▸ ⟨τ ι ∘ x, .trans (by simp [Function.comp_def]) (map_submodule_by_linear (τ ι) (φ.map Int.cast) x)⟩
  let cs := fun α => (fun ι => (g α)⁻¹ * (g α).map (τ ι), fun i j => cl (d * g α i j))
  have fin : (cs '' {α | power_equivalence_condition D₁ r 3 α}).Finite := ((Set.Finite.pi' fun _ => finite_special_elements (L := D.L) (W := almost_complex_lattice_automorphic.cons_bit U) e).prod Set.finite_univ).subset (by
    rintro _ ⟨α, a, rfl⟩
    refine ⟨fun ι => ?_, trivial⟩
    have m := mul_mem (exists_special_unit_in_adjoin (g1 α a)).2.2.1 (gl_int_to_matrix_R ι α a)
    have u : (g α)⁻¹ * (g α).map (τ ι) * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) := by
      have := congrArg (·.map (τ ι)) (g2 α a)
      simp only [Matrix.map_mul, map_map, Function.comp_def, map_intCast, map_ratCast] at this
      rw [Matrix.mul_assoc, this, ← g2 α a, nonsing_inv_mul_cancel_left _ _ (i α a)]
    dsimp only [cs]
    generalize (g α)⁻¹ * (g α).map (τ ι) = w at m u
    have u' : ∀ x ∈ almost_complex_lattice_automorphic.cons_bit U, w *ᵥ x = x := fun x m => by
      obtain ⟨x, rfl⟩ := height_range_card f ▸ m
      exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) u)
    refine ⟨m, u', fun j => (he j).2 w (exists_special_unit_in_adjoin m).1 fun y k => ?_⟩
    obtain ⟨v, b⟩ := height_range_card f ▸ gv_minus_v_in_submodule m st y (twisted_coeval_term y k)
    rw [← sub_eq_zero, ← b, ad_trivial_kernel D₁.mem (x := v) (mulVec_injective (funext fun x => eq_zero_of_mulVec_eq_zero
      (M := (Int.castRingHom ℂ).mapMatrix (φᴴ * φ)) (fun o => ?_) ?_ |>.trans (zero_mulVec x).symm)), map_zero]
    · obtain ⟨v, v0, o⟩ := exists_mulVec_eq_zero_iff.2 (Int.cast_eq_zero.1 ((RingHom.map_det _ _).trans o))
      exact v0 (f.p_lifts_to_ring.2.1 (((conjTranspose_mul_self_mulVec_eq_zero φ v).1 o).trans (mulVec_zero _).symm))
    have k' : φ.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ almost_complex_lattice_automorphic.cons_bit U := height_range_card f ▸ ⟨x, rfl⟩
    have := (exists_special_unit_in_adjoin m).1.commutator_x y (φ.map Int.cast *ᵥ x)
    rw [u' _ k', u' _ ((ad_antisymmetric_simultaneous_diagonalization_lie y _).symm ▸ neg_mem (twisted_coeval_term y k _ k')), eq_comm, ← sub_eq_zero, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, ← b, mulVec_mulVec,
      mulVecLin_apply, ← p_adic_span_submodule f, ← mulVec_mulVec] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← mulVec_mulVec, Int.coe_castRingHom, this, mulVec_zero])
  have key : ∀ s t, power_equivalence_condition D₁ r 3 s → power_equivalence_condition D₁ r 3 t → cs s = cs t → ∃ α : sq_matrix D.n ℚ, α.map (Rat.castHom ℂ) = g s * (g t)⁻¹ ∧
      g s * (g t)⁻¹ ∈ dense_subfield_structure_def.pure_shimura_bounds_composite_structure D.L ℂ (D.exists_commute U) r M ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s ∧
      (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ β, α * β = 1 → D.Hom D α := fun s t a b u => by
    obtain ⟨u, u'⟩ := Prod.ext_iff.1 u
    have m := mul_mem (g1 s a) (exists_special_unit_in_adjoin (g1 t b)).2.2.1
    choose α hα using fun x y => hτ _ (show (g s * (g t)⁻¹) x y ∈ K by simpa using mul_mem (eta2_over_eta3_cubed s a).1 (eta2_over_eta3_cubed t b).2 x y) fun ι => eval_grid_pair
      (show (g s * (g t)⁻¹).map (τ ι) = _ from ((isUnit_iff_isUnit_det _).2 (exists_special_unit_in_adjoin (gl_int_to_matrix_R ι t b)).2.1).mul_right_cancel (by
        rw [← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (i t b), mul_assoc, ← show _ * _ = (g t)⁻¹ * _ from congrFun u ι,
          mul_nonsing_inv_cancel_left _ _ (i s a)])) x y
    replace hα : (of α).map (Rat.castHom ℂ) = _ := Matrix.ext hα
    generalize of α = α at hα
    have w : α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s := map_injective (Rat.castHom ℂ).injective (by
      simp only [Matrix.map_mul, hα, map_map, Function.comp_def, map_intCast]
      erw [Matrix.mul_assoc, ← g2 t b, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (i t b), g2 s a]; rfl)
    have k := fun α a x y => mul_mem (natCast_mem K d) (show g α x y ∈ K by simpa using (eta2_over_eta3_cubed α a).1 x y)
    refine ⟨α, hα, ⟨(exists_special_unit_in_adjoin m).1, fun x n => fixed_vectors_under_group m _ (Submodule.subset_span ⟨x, n, cast_hom_composition x⟩), _, ?_, matrix_mul_entries_in_subring_adic_matrix_approximation (A := ((M * (d * d) : ℕ) : ℂ)⁻¹ •
      (d : ℂ) • (g s - g t)) (fun x y => ?_) (analytic_zeta_polynomial_dependence_result t b).2⟩, w, fun x n => ?_, fun β o => ?_⟩
    · rw [smul_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show (_ * _ : ℂ) = 1 by
        have := Nat.cast_ne_zero (R := ℂ).2 M0.ne'; have := Nat.cast_ne_zero (R := ℂ).2 d0.ne'; push_cast; field_simp, one_smul, sub_mul,
        mul_nonsing_inv _ (i t b), add_sub_cancel]
    · convert hc _ (k s a x y) _ (k t b x y) ((analytic_zeta_polynomial_dependence_result s a).1 x y) ((analytic_zeta_polynomial_dependence_result t b).1 x y) (congrFun₂ u' x y) using 1
      simp [div_eq_inv_mul, mul_sub]
    · obtain ⟨π, o⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := g_preserves_submodule m st _ (Submodule.subset_span ⟨x, n, cast_hom_composition x⟩)
      rw [← hα, map_submodule_by_linear] at this
      convert lie_algebra_galois_descent.1 this π using 1
      exact funext fun j => (LinearMap.congr_fun o _).symm
    have hm := transfer_structure_congruence.eigenvalue_polynomial_evaluation.ad_intertwining_map _ (hα ▸ (exists_special_unit_in_adjoin m).1)
    have y : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
    refine ⟨hm, fun _ => galois_descent_framework.adjoint_action_invariant_subspace.valuation_comap_le (invertible_map (Rat.castHom ℝ) hm) ((rat_det_mul α β).symm.trans ((congrArg map_to_real_x o).trans coe_matrix_one))
      (f.p_lifts_to_ring.1.mem _ (b.1.choose_spec.2.1.2 _ y)) (Set.mem_of_eq_of_mem ?_ (f.p_lifts_to_ring.1.mem _ (a.1.choose_spec.2.1.2 _ y)))⟩
    have : unit_conjugate (map_to_real_x α *ᵥ z) = unit_conjugate z := (mat_vec_mul_commutes_real_embedding _ _).trans ((congrArg (· *ᵥ unit_conjugate z) ((Matrix.ext fun _ _ => Complex.ofReal_ratCast _).trans hα)).trans
      (sub_eq_zero.1 (gv_minus_v_in_submodule (W' := ⊥) m (by simp) _ fun x n => by
        obtain ⟨x, rfl⟩ := height_range_card f ▸ n
        have := congrArg (·.map Complex.ofRealHom) f.p_lifts_to_ring.1.exists_commute.1
        simp only [Matrix.map_mul, map_to_real_x, map_map, Function.comp_def, map_intCast, Rat.cast_intCast, Matrix.map_zero _ (map_zero _)] at this
        erw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ad_complex_lifts_real, this, zero_mulVec, neg_zero]; rfl)))
    change map_to_real_x α *ᵥ (_ *ᵥ map_to_real_x t *ᵥ _ + z) = _ *ᵥ map_to_real_x s *ᵥ _ + z
    rw [mulVec_add, show map_to_real_x α *ᵥ z = z from funext fun j => Complex.ofReal_injective (congrFun this j), mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← rat_det_mul, ← rat_det_mul, ← rat_det_mul, w]
  refine ⟨_, fin.image (Function.invFunOn cs {α | power_equivalence_condition D₁ r 3 α}), fun s a => ⟨_, ⟨_, ⟨s, a, rfl⟩, rfl⟩, ?_⟩⟩
  obtain ⟨b, u⟩ := Function.invFunOn_pos (f := cs) (s := {α | power_equivalence_condition D₁ r 3 α}) ⟨s, a, rfl⟩
  obtain ⟨α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := key _ _ a b u.symm
  obtain ⟨β, bound_iterated, k_leq_R_bound, -, -, le_two_pow_T⟩ := key _ _ b a u
  have inv_apply_2 : α * β = 1 := map_injective (Rat.castHom ℂ).injective (by
    simp only [Matrix.map_mul, a1, bound_iterated, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (i _ b), mul_nonsing_inv _ (i _ a)])
  have i_component_plus := mul_eq_one_comm.1 inv_apply_2
  obtain ⟨-, c2, abs_le_one_cases⟩ := dense_subfield_structure_def.rational_congruence_approximation_galois_valuation_ring_structure M0 (a1 ▸ a2)
  obtain ⟨j, ⟨A, abs_le_one_cases, main_result_step_three⟩, -, -, D4_vec_mul_injective⟩ := (abs_le_one_cases.and (dense_subfield_structure_def.rational_congruence_approximation_galois_valuation_ring_structure M0 (bound_iterated ▸ k_leq_R_bound)).2.2).exists
  exact ⟨b, α, ⟨⟨⟨j, pow_pos p.pos j, ackermann_bound_by_A _ inv_apply_2, β, le_two_pow_T _ i_component_plus, i_component_plus, inv_apply_2, fun x y => ⟨main_result_step_three x y, D4_vec_mul_injective y x⟩⟩, j, A, abs_le_one_cases⟩, a_le_t_minus_invR_times_J_with_Q, c2⟩, a3⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.X
