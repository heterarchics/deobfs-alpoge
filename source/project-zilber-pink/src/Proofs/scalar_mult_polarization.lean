import Proofs.lie_representation_classification
import Proofs.bilinear_form_lattice_realization
import Proofs.bilinear_form_preservation_2
import Proofs.galois_descent_theta_functions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
open almost_complex_lattice_automorphic.matrix_factorization_inductive (algebraic_conditions algebraic_structure_data_centralizer_adjoin_approximation entries_in_ring digit_weighted_with_piecewise_gamma linear_map_lift trace_sequence good_tuple_structure_polynomial_representation_and_determinant_solvers main_structure_valuation_subgroup_factorization theta_function_properties_trace_identities_and_valuation_bounds bounded_norm_at_origin_property)
open almost_complex_lattice_automorphic.W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {D : data_bundle_almost_complex_lattice_automorphic} {J : vec_2 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : fixed_weight_structure → ι → ℤ}
  {𝔪 : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)} {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι} {σ τ : fixed_weight_structure} {x y : vec_2 D.n ℂ} {X Y : algebraic_structure_data_centralizer_adjoin_approximation ι}

section
variable {n m : ℕ} (t : Matrix (Fin m) (Fin n) ℚ)
theorem commutes_with_scalar_mult_polarization_weight_structure_2 (v : vec_2 n ℚ) : le_pow_base_bound (t *ᵥ v) = map_ofReal_formula t *ᵥ le_pow_base_bound v := funext fun i => by simp [le_pow_base_bound, map_ofReal_formula, mulVec, dotProduct]
theorem map_mulVec_2 (v : vec_2 n ℝ) : unit_conjugate (integrality_conditions_main t v) = map_ofReal_formula t *ᵥ unit_conjugate v := funext fun i => by simp [unit_conjugate, integrality_conditions_main, map_ofReal_formula, mulVec, dotProduct]
theorem S_commutes_with_scalar_mult (σ : fixed_weight_structure) (v : vec_2 n ℂ) : S σ (map_ofReal_formula t *ᵥ v) = map_ofReal_formula t *ᵥ S σ v :=
  (s_matrix_compat σ v _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _))
theorem preserves_polarization_weight_structure (v : vec_2 n ℚ) : monotone_predicate_le E (le_pow_base_bound v) := fun _ => SubfieldClass.ratCast_mem E _
theorem linear_map_extension_from_reals {V : Type} [AddCommGroup V] [Module ℂ V] {f g : vec_2 n ℂ →ₗ[ℂ] V} (a : ∀ v, f (le_pow_base_bound v) = g (le_pow_base_bound v)) (v : vec_2 n ℂ) :
    f v = g v := LinearMap.congr_fun ((Pi.basisFun ℂ _).ext fun j => by rw [Pi.basisFun_apply, ← one_integral_extension_automorphism, a]) v
theorem bilinear_form_weight_equivariance {ω : sq_matrix D.n ℚ} (a : ω ∈ commutant_of_lie_element D) (x y : vec_2 D.n ℂ) : map_ofReal_formula ω *ᵥ B D.L x y = B D.L x (map_ofReal_formula ω *ᵥ y) :=
  linear_map_extension_from_reals (f := (map_ofReal_formula ω).mulVecLin ∘ₗ (B D.L).flip y) (g := (B D.L).flip (map_ofReal_formula ω *ᵥ y)) (fun u =>
    linear_map_extension_from_reals (f := (map_ofReal_formula ω).mulVecLin ∘ₗ B D.L (le_pow_base_bound u)) (g := B D.L (le_pow_base_bound u) ∘ₗ (map_ofReal_formula ω).mulVecLin) (fun v => by
      simp only [LinearMap.comp_apply, mulVecLin_apply, ← commutes_with_scalar_mult_polarization_weight_structure_2, ← rational_ad_mul_compat_complex, mulVec_mulVec, a u]) y) x
theorem fixing_group (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (cm : matrix_entrywise_bounded_analytic E) {c : ℂ} (a : ∀ σ : fixed_weight_structure, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E :=
  have := cm.1
  matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.group_action_fixes_z a2 (K := E.toSubfield) (Module.finBasis ℚ E).equivFun.injective.countable a
end
theorem centralizer_zero (s : theta_function_properties_trace_identities_and_valuation_bounds 𝔪) (a : X ∈ 𝔪) (c : main_structure_valuation_subgroup_factorization 𝔪 X) : X = 0 := by
  refine Submodule.span_singleton_eq_bot.1 ((s.min (ℂ ∙ X) ((Submodule.span_singleton_le_iff_mem _ _).2 a) fun Y b Z d => ?_).resolve_right
    fun e => s.ne.elim fun Y b => b.2 fun Z d => ?_)
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 d
    rw [mul_smul_comm, smul_mul_assoc, c Y b, sub_self]; exact zero_mem _
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 (e.ge b.1)
    rw [mul_smul_comm, smul_mul_assoc, c Z d]
variable (E ρ) in
def morphism_data_spectral_diophantine_framework : Submodule ℂ (vec_2 D.n ℂ) := ⨅ (σ : fixed_weight_structure) (_ : ¬ transcendental_witness E σ (.refl ℂ)), (LinearMap.ker ρ).comap (S σ)
theorem mem_annihilator_submodule_iff : x ∈ morphism_data_spectral_diophantine_framework E ρ ↔ ∀ σ, transcendental_witness E σ (.refl ℂ) ∨ ρ (S σ x) = 0 := by
  simp only [morphism_data_spectral_diophantine_framework, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]
theorem annihilator_submodule_closed_under_S (p : transcendental_witness E τ (.refl ℂ)) (a : x ∈ morphism_data_spectral_diophantine_framework E ρ) : S τ x ∈ morphism_data_spectral_diophantine_framework E ρ := mem_annihilator_submodule_iff.2 fun σ =>
  (mem_annihilator_submodule_iff.1 a (τ.trans σ)).imp_left fun q u v w => (congrArg σ (p u v w)).symm.trans (q u v w)
theorem in_E : transcendental_witness E matrix_conjugate (.refl ℂ) := fun _ _ => id

variable (R : algebraic_conditions D J E h ν 𝔪 ρ)
include R
theorem rho_of_bracket (x y : vec_2 D.n ℂ) : ρ (B D.L x y) = ρ x * ρ y - ρ y * ρ x := R.lie x y
theorem exists_ring_hom_R_to_H (a : ∀ σ, ρ (S σ x) = ρ (S σ y)) : x = y :=
  sub_eq_zero.1 (R.inj _ fun σ => show ρ (S σ (x - y)) = 0 by rw [map_sub, map_sub, a, sub_self])
theorem anti_schur_for_representation (x : vec_2 D.n ℂ) : (ρ x)ᴴ * diagonal h + diagonal h * ρ (S matrix_conjugate x) = 0 := R.ad_L_anticommutes_with x
theorem diagonal_h_left_cancellative (a : diagonal h * X = diagonal h * Y) : X = Y := Matrix.ext fun p q =>
  mul_left_cancel₀ (R.mem.2.2.2 p).2.2 (by rw [← diagonal_mul, a, diagonal_mul])
theorem rho_shift_from_conjugate_relation (a : (ρ x)ᴴ * diagonal h + diagonal h * Y = 0) : ρ (S matrix_conjugate x) = Y :=
  diagonal_h_left_cancellative R (add_left_cancel ((anti_schur_for_representation R x).trans a.symm))
theorem rho_of_bracket_symm_action (σ : fixed_weight_structure) (x : vec_2 D.n ℂ) : ρ (S σ.symm (B D.L (unit_conjugate J) x)) =
    σ.symm I • (ρ (S σ.symm x) * digit_weighted_with_piecewise_gamma (ν σ) - digit_weighted_with_piecewise_gamma (ν σ) * ρ (S σ.symm x)) := by rw [s_preserves_b]; exact R.eigenvalue_equation_for_P_e σ _
omit R in
theorem rho_linear_expansion (x : vec_2 D.n ℂ) (p q : ι) : ρ x p q = ∑ k, x k * ρ (Pi.single k 1) p q := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
theorem E_implies (a : monotone_predicate_le E x) : entries_in_ring E (ρ x) := fun p q => by
  rw [rho_linear_expansion]; exact sum_mem fun k _ => mul_mem (a k) (R.matrix_eq_entrywise k p q)
theorem rho_S_of_fixed_sigma (a : ∀ y ∈ E, σ y = y) (x : vec_2 D.n ℂ) : ρ (S σ x) = (ρ x).map σ := Matrix.ext fun p q => by
  rw [map_apply, rho_linear_expansion, rho_linear_expansion x, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, a _ (R.matrix_eq_entrywise k p q)]; rfl
theorem rho_zero_implies_shifted_zero (p : transcendental_witness E σ (.refl ℂ)) (a : ρ x = 0) : ρ (S σ x) = 0 := by
  rcases p.symm.iterate_R_ge_two R.mem.2.1 with k | k
  · rw [rho_S_of_fixed_sigma R k, a, Matrix.map_zero _ (map_zero σ)]
  · rw [← s_conj_involution (S σ x)]
    refine rho_shift_from_conjugate_relation R ?_
    rw [s_composition, rho_S_of_fixed_sigma R (σ := σ.trans matrix_conjugate) fun y b => (congrArg star (k y b)).trans (star_star y), a, Matrix.map_zero _ (map_zero _)]
    simp
theorem rho_injective_on_annihilator (a : x ∈ morphism_data_spectral_diophantine_framework E ρ) (b : y ∈ morphism_data_spectral_diophantine_framework E ρ) (e : ρ x = ρ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ =>
  (mem_annihilator_submodule_iff.1 (sub_mem a b) σ).elim (fun p => rho_zero_implies_shifted_zero R p (by rw [map_sub, e, sub_self])) id)
theorem annihilator_submodule_closed_under_bracket (x : vec_2 D.n ℂ) (a : y ∈ morphism_data_spectral_diophantine_framework E ρ) : B D.L x y ∈ morphism_data_spectral_diophantine_framework E ρ := mem_annihilator_submodule_iff.2 fun σ => (mem_annihilator_submodule_iff.1 a σ).imp_right fun z => by
  rw [s_preserves_b, rho_of_bracket R, z]; simp
theorem rho_surjective_on_m (a : X ∈ 𝔪) : ∃ x ∈ morphism_data_spectral_diophantine_framework E ρ, ρ x = X := (R.lift X a).imp fun _ b => ⟨mem_annihilator_submodule_iff.2 b.2, b.1⟩
theorem rho_nonzero_on_v : ∃ v, ρ (le_pow_base_bound v) ≠ 0 := not_forall.1 fun z => R.mem.2.2.1.ne.elim fun X a => a.2 fun Y _ => by
  obtain ⟨x, -, rfl⟩ := rho_surjective_on_m R a.1
  rw [linear_map_extension_from_reals (g := 0) z]; simp
theorem finite_transversal_decomposition : ∃ T : Finset fixed_weight_structure, ∀ τ, ∃ σ ∈ T, transcendental_witness E (σ.trans τ) (.refl ℂ) ∧ ∀ u : fixed_weight_structure → vec_2 D.n ℂ, (∀ σ, u σ ∈ morphism_data_spectral_diophantine_framework E ρ) →
    ρ (S τ (∑ σ ∈ T, S σ (u σ))) = ρ (S (σ.trans τ) (u σ)) := by
  obtain ⟨θ, h_lift_indep, -, lift_component, h_alg_indep_2, T, T1, iterated_tower_bounds⟩ := index_to_variable R.mem.2.1
  refine ⟨T, fun τ => (T1 τ.symm).imp fun σ a => ⟨a.1, h_alg_indep_2 _ _ (τ.eq_symm_apply.1 a.2), fun u b => ?_⟩⟩
  simp only [map_sum, s_composition]
  exact Finset.sum_eq_single_of_mem σ a.1 fun σ' c d => (mem_annihilator_submodule_iff.1 (b σ') (σ'.trans τ)).resolve_left fun p =>
    d (iterated_tower_bounds σ' c σ a.1 ((τ.eq_symm_apply.2 (p θ h_lift_indep lift_component)).trans a.2.symm))
theorem self_adjoint_element_realizes_action {ω : sq_matrix D.n ℚ} (a : ω ∈ commutant_of_lie_element D) : ∃ f ∈ E, star f = f ∧ ∀ x, ρ (map_ofReal_formula ω *ᵥ x) = f • ρ x := by
  obtain ⟨v, boolean_component_weight⟩ := rho_nonzero_on_v R
  obtain ⟨f, y, one_le_y_x, y2⟩ : ∃ (f : ℂ) (y : _), ρ y ≠ 0 ∧ ρ (map_ofReal_formula ω *ᵥ y - f • y) = 0 := by
    by_contra! c
    refine boolean_component_weight (((Module.End.iSup_maxGenEigenspace_eq_top (map_ofReal_formula ω).mulVecLin).ge.trans (iSup_le (a := LinearMap.ker ρ) fun f y b => ?_))
      (Submodule.mem_top (x := le_pow_base_bound v)))
    replace b := (Module.End.mem_maxGenEigenspace _ _ _).1 b
    obtain ⟨k, b⟩ := b
    induction k generalizing y with
    | zero => rw [show y = 0 from b]; exact zero_mem _
    | succ k ih => exact by_contra fun z => c f y z (ih (map_ofReal_formula ω *ᵥ y - f • y) (by rw [pow_succ] at b; exact b))
  let g := ρ ∘ₗ ((map_ofReal_formula ω).mulVecLin - f • .id)
  have hg : ∀ x, g x = ρ (map_ofReal_formula ω *ᵥ x - f • x) := fun _ => rfl
  have block_count_with_ceil : ∀ x y, g (B D.L x y) = ρ x * g y - g y * ρ x := fun x y => by rw [hg, hg, bilinear_form_weight_equivariance a, ← map_smul, ← map_sub, rho_of_bracket R]
  have e := (R.mem.2.2.1.min ((LinearMap.ker g).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X b => by
    obtain ⟨x, -, rfl⟩ := rho_surjective_on_m R b
    rintro _ ⟨y, c, rfl⟩
    exact ⟨_, (block_count_with_ceil x y).trans (by rw [show g y = 0 from c]; simp), rho_of_bracket R x y⟩).resolve_left fun z => one_le_y_x (z.le ⟨y, y2, rfl⟩)
  have k : ∀ x, ρ (map_ofReal_formula ω *ᵥ x) = f • ρ x := fun x => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← hg]
    refine centralizer_zero R.mem.2.2.1 (R.ran _) fun Y b => ?_
    obtain ⟨y, c, rfl⟩ := e.ge b
    rw [eq_comm, ← sub_eq_zero, ← block_count_with_ceil, b_antisymmetric, map_neg, block_count_with_ceil, show g y = 0 from c]; simp
  obtain ⟨p, q, d⟩ : ∃ p q, ρ (le_pow_base_bound v) p q ≠ 0 := by_contra fun z => boolean_component_weight (Matrix.ext fun p q => by_contra fun d => z ⟨p, q, d⟩)
  refine ⟨f, ?_, smul_left_injective ℂ boolean_component_weight ?_, k⟩
  · rw [(eq_div_iff d).2 (congrFun (congrFun (k (le_pow_base_bound v)) p) q).symm, ← commutes_with_scalar_mult_polarization_weight_structure_2]
    exact div_mem (E_implies R (preserves_polarization_weight_structure _) p q) (E_implies R (preserves_polarization_weight_structure _) p q)
  · have := rho_zero_implies_shifted_zero R in_E (x := map_ofReal_formula ω *ᵥ le_pow_base_bound v - f • le_pow_base_bound v) (by rw [map_sub, map_smul, k, sub_self])
    rw [map_sub, S_commutes_with_scalar_mult, s_smul_compat, conjugate_rational_is_id, map_sub, map_smul, k, sub_eq_zero] at this
    exact this.symm
variable (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3)
include a2
theorem range_implies (a : x ∈ morphism_data_spectral_diophantine_framework E ρ) (b : entries_in_ring E (ρ x)) : monotone_predicate_le E x := fun k => fixing_group a2 R.mem.2.1 fun σ c => congrFun
  (rho_injective_on_annihilator R (annihilator_submodule_closed_under_S (fun u v _ => c u v) a) a ((rho_S_of_fixed_sigma R c x).trans (Matrix.ext fun p q => c _ (b p q)))) k
theorem lift_maximal_ideal_element (a : X ∈ 𝔪) (b : entries_in_ring E X) (c : Xᴴ * diagonal h + diagonal h * X = 0) : ∃ v, ρ (le_pow_base_bound v) = X := by
  obtain ⟨x, x1, rfl⟩ := rho_surjective_on_m R a
  obtain ⟨T, hT⟩ := finite_transversal_decomposition R
  have k : ∀ τ, ρ (S τ (∑ σ ∈ T, S σ x)) = ρ x := fun τ => by
    obtain ⟨σ, -, p, e⟩ := hT τ
    rw [e _ fun _ => x1]
    rcases p.symm.iterate_R_ge_two R.mem.2.1 with k | k
    exacts [congrArg ρ ((range_implies R a2 x1 b).congr k), (congrArg ρ ((range_implies R a2 x1 b).conj k)).trans (rho_shift_from_conjugate_relation R c)]
  choose q hq using fun i => galois_fixed_by_valuation_approximation a2 (c := (∑ σ ∈ T, S σ x) i) fun τ => congrFun
    (exists_ring_hom_R_to_H R (x := S τ _) fun σ => (k (τ.trans σ)).trans (k σ).symm) i
  exact ⟨q, (congrArg ρ (funext hq)).trans (k (.refl ℂ))⟩
theorem galois_equiv_realized_by_integral_element (Φ : algebraic_structure_data_centralizer_adjoin_approximation ι →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι) (a : ∀ v, Φ (ρ (le_pow_base_bound v)) ∈ 𝔪 ∧ entries_in_ring E (Φ (ρ (le_pow_base_bound v))) ∧
    (Φ (ρ (le_pow_base_bound v)))ᴴ * diagonal h + diagonal h * Φ (ρ (le_pow_base_bound v)) = 0) : ∃ t : sq_matrix D.n ℚ, ∀ x, ρ (map_ofReal_formula t *ᵥ x) = Φ (ρ x) := by
  choose w hw using fun j => lift_maximal_ideal_element R a2 (a (Pi.single j 1)).1 (a _).2.1 (a _).2.2
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := ρ ∘ₗ (map_ofReal_formula _).mulVecLin) (g := Φ ∘ₗ ρ) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one, ← one_integral_extension_automorphism, ← hw]; rfl
theorem self_adjoint_in_E_is_integral {f : ℂ} (a : f ∈ E) (b : star f = f) : ∃ ω ∈ commutant_of_lie_element D, ∀ x, ρ (map_ofReal_formula ω *ᵥ x) = f • ρ x := by
  obtain ⟨ω, e⟩ := galois_equiv_realized_by_integral_element R a2 (f • .id) fun v => by
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    refine ⟨𝔪.smul_mem _ (R.ran _), fun p q => mul_mem a (E_implies R (preserves_polarization_weight_structure v) p q), ?_⟩
    have := anti_schur_for_representation R (le_pow_base_bound v)
    rw [conjugate_rational_is_id] at this
    rw [conjTranspose_smul, b, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_zero]
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
  exact ⟨ω, fun z => ext_iff_mulVec.2 fun v => map_q_matrix_injective (exists_ring_hom_R_to_H R fun σ => by
    simp only [← mulVec_mulVec, rational_ad_mul_compat_complex, commutes_with_scalar_mult_polarization_weight_structure_2 ω, S_commutes_with_scalar_mult, s_preserves_b, e, rho_of_bracket R, smul_sub, mul_smul_comm, smul_mul_assoc]), e⟩
omit R
theorem exists_commute : bounded_norm_at_origin_property := fun _ _ _ _ _ _ _ _ _ _ R => ⟨fun _ a b => ⟨let ⟨x, c, d⟩ := rho_surjective_on_m R a; ⟨x, d, range_implies R a2 c (by rwa [d]),
  mem_annihilator_submodule_iff.1 c⟩, lift_maximal_ideal_element R a2 a b⟩, fun _ => self_adjoint_element_realizes_action R, fun _ => self_adjoint_in_E_is_integral R a2⟩

end almost_complex_lattice_automorphic.LT.A
