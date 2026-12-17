import Proofs.toroidal_closure_pairing
import Proofs.commutant_map_preservation
import Proofs.padic_closure_density
import Proofs.padic_algcl_frobenius
import Proofs.galois_ring_automorphism
import Proofs.galois_descent_theta_functions
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix Polynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A IntermediateField

theorem fixed_field_membership (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {c : ℂ} (h : ∀ σ : fixed_weight_structure, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K :=
  matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.group_action_fixes_z (matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) (K := K.toSubfield) (Module.finBasis ℚ K).equivFun.injective.countable h
theorem linear_map_preserves_set {n : ℕ} {U : nat_le_mul_class n} {x} (σ : fixed_weight_structure) (h : x ∈ cons_bit U) : S σ x ∈ cons_bit U :=
  lie_algebra_galois_descent.2 fun φ => lie_algebra_galois_descent.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap)
theorem existence_of_integral_eigenvalue {D : data_bundle_almost_complex_lattice_automorphic} {E} (p : Top.main_hypothesis_bundle_derivation_property_equivalence D E) (q : alternating_bilinear_trace_nondegenerate D.L.c) : ∃ θ : ℂ, IsIntegral ℚ θ ∧
    (∀ b ∈ E, star b = b → ∃ s : ℚ[X], aeval θ s = b) ∧ ∃ ω : sq_matrix D.n ℚ, (∀ x, ω * ad D.L ℚ x = ad D.L ℚ x * ω) ∧
      aeval ω (minpoly ℚ θ) = 0 ∧ ∀ (μ : ℂ) v, v ≠ 0 → ω.map (algebraMap ℚ ℂ) *ᵥ v = μ • v → ∃ σ : fixed_weight_structure, σ θ = μ := by
  obtain ⟨θ, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, -⟩ := index_to_variable p.cm
  have it : IsIntegral ℚ θ := t2.tower_top
  refine ⟨θ, it, fun b bound_iterated k_leq_R_bound => ?_, ?_⟩
  · have := adjoin.finiteDimensional it
    exact (Algebra.adjoin_singleton_eq_range_aeval ℚ θ).le ((adjoin_simple_toSubalgebra_of_isAlgebraic it.isAlgebraic).le
      (fixed_field_membership ℚ⟮θ⟯ fun σ a => opaque_implication_3 σ (.refl ℂ) (a θ (mem_adjoin_simple_self ℚ θ)) b bound_iterated k_leq_R_bound))
  let T : ℂ → Set (vec_2 D.n ℂ) := fun μ => {v | ∃ j σ, ∃ x ∈ vanishing_propagation D.L (p.P j).e (p.P j).f, σ θ = μ ∧ v = S σ x}
  have z : ∀ i j, i ≠ j → ∀ x ∈ cons_bit (p.U i), ∀ y ∈ cons_bit (p.U j), D_action_on_c_via_phi D.L.c ℂ x *ᵥ y = 0 := fun i j n x a y b =>
    mulvec_zero_extends_to_ex (fun y r => q.swap_flag (mulvec_zero_extends_to_ex (fun x s => by rw [← map_ad_map, bounded_of_succ]; exact mem_iff_ad_zero.1 (p.sum.2 i j n s) y r)
      (mem_ex_iff_linear_map_composition.2 (lie_algebra_galois_descent.1 a)))) (mem_ex_iff_linear_map_composition.2 (lie_algebra_galois_descent.1 b))
  have m : ∀ j σ, ∀ x ∈ vanishing_propagation D.L (p.P j).e (p.P j).f, S σ x ∈ Submodule.span ℂ (⋃ μ, T μ) := fun j σ x a =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨_, j, σ, x, a, rfl, rfl⟩)
  have sub : Lie.Sub D.L (Submodule.span ℂ (⋃ μ, T μ)) := fun x a y b =>
    (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap ((B D.L).flip y))).2 (fun x a' =>
      (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap (B D.L x))).2 (fun y b' => by
        obtain ⟨_, i, σ, x, a, -, rfl⟩ := Set.mem_iUnion.1 a'
        obtain ⟨_, j, ρ, y, b, -, rfl⟩ := Set.mem_iUnion.1 b'
        change B D.L (S σ x) (S ρ y) ∈ Submodule.span ℂ (⋃ μ, T μ)
        rcases eq_or_ne i j with rfl | n
        · rw [← s_symm_inverse_left ρ (S σ x), ← s_preserves_b]
          exact m i ρ _ (witt_ideal _ (linear_map_preserves_set _ (linear_map_preserves_set _ (span_le_subalgebra _ a))) b)
        · exact (congrArg (· ∈ _) (z i j n _ (linear_map_preserves_set _ (span_le_subalgebra _ a)) _ (linear_map_preserves_set _ (span_le_subalgebra _ b)))).mpr (zero_mem _)) b) a
  obtain ⟨ω, P, P', d, e, f, g, c⟩ := q.exists_commute T (top_unique fun v _ => ex_plus_one_le_2n_plus_51 (K := ℚ) (U := ⊤) (W := .span ℂ (⋃ μ, T μ)) (fun x _ =>
    (iSup_le fun j x a => gen (p.P j) sub (fun σ i => m j σ _ (e_i_in_minimal_lie_sub i)) (lie_algebra_galois_descent.2 (mem_ex_iff_linear_map_composition.1 (extend_scalars_mem a))) : ⨆ j, p.U j ≤
      ((Submodule.span ℂ (⋃ μ, T μ)).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)) (p.sum.1.ge trivial))
      (mem_ex_iff_linear_map_composition.2 fun _ => trivial)) (by
    rintro _ _ n _ ⟨i, σ, x, a, rfl, rfl⟩ _ ⟨j, ρ, y, b, rfl, rfl⟩
    rcases eq_or_ne i j with rfl | n'
    · exact (three_way_shifted_sum (p.P i)).mapped_G_satisfies_condition (p.opaque_composition_claim i).1 (fun r => n (r θ t1 sum_bounded_by_next_growth)) a b
    · exact z i j n' _ (linear_map_preserves_set _ (span_le_subalgebra _ a)) _ (linear_map_preserves_set _ (span_le_subalgebra _ b)))
  have r : ∀ τ : fixed_weight_structure, ω.map τ = ω := fun τ => mat_eq_from_col_agreement (P := P.map τ) (P' := P'.map τ) (by rw [← Matrix.map_mul, e]; simp) fun i => by
    obtain ⟨j, σ, x, a, b, s⟩ := f i
    exact (s_matrix_compat τ _ ω).symm.trans ((congrArg _ (g _ _ (f i))).trans ((s_smul_compat τ _ _).trans
      (g _ _ ⟨j, σ.trans τ, x, a, congrArg τ b, congrArg (S τ) s⟩).symm))
  choose w hw using fun i j => mem_bot.1 (fixed_field_membership ⊥ fun τ _ => congrFun₂ (r τ) i j)
  obtain rfl : (of w).map (algebraMap ℚ ℂ) = ω := Matrix.ext hw
  have h := (matrix_diag_iff_eigenvector _ _ _).2 fun i => g _ _ (f i)
  have u := @Matrix.map_injective (Fin D.n) (Fin D.n) _ _ _ (algebraMap ℚ ℂ).injective
  refine ⟨of w, fun x => u (Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)), u ((aeval_map_ring_homomorphism _ _ _).trans
    (((aeval_diag_poly_vanishing e h).2 fun i => ?_).trans (Matrix.map_zero _ (map_zero _)).symm)), fun μ v a b => ?_⟩
  · exact map_ad_map (c := D.L.c) (algebraMap ℚ ℂ) x ▸ c _
  · obtain ⟨j, σ, x, a, b, s⟩ := f i
    rw [eval_map_algebraMap, ← b]
    exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom θ _).trans (by rw [minpoly.aeval, map_zero])
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (show P' *ᵥ v ≠ 0 from fun s => a (by rw [← one_mulVec v, ← e, ← mulVec_mulVec, s, mulVec_zero]))
    obtain ⟨j, σ, x, -, s, -⟩ := f i
    exact ⟨σ, s.trans (co e h b hi)⟩
theorem padic_embedding_into_complex (r : ℕ) [Fact r.Prime] : ∃ j : PadicAlgCl r →+* ℂ, ∀ σ : fixed_weight_structure, ∃ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν ∧ ν r < 1 ∧
    ∀ a, ν (σ.symm.toRingHom.comp j a) = ‖a‖ := by
  obtain ⟨j⟩ := diophantine_valuation_approximation.ultrametric_frobenius_embedding.lift_map_ring_equiv_compat r
  refine ⟨j.symm.toRingHom.comp (diophantine_valuation_approximation.ultrametric_frobenius_embedding.co r), fun σ => ⟨(NormedField.toAbsoluteValue ℂ_[r]).comp (f := (σ.trans j).toRingHom)
    (σ.trans j).injective, fun a b => (congrArg norm (map_add (σ.trans j) a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ((congrArg norm ((map_natCast (σ.trans j) r).trans (map_natCast (diophantine_valuation_approximation.ultrametric_frobenius_embedding.co r) r).symm)).trans (diophantine_valuation_approximation.ultrametric_frobenius_embedding.padic_algcl_coe_norm_eq r _)).trans_lt ?_,
    fun a => (congrArg norm ((σ.trans j).apply_symm_apply (diophantine_valuation_approximation.ultrametric_frobenius_embedding.co r a))).trans (diophantine_valuation_approximation.ultrametric_frobenius_embedding.padic_algcl_coe_norm_eq r a)⟩⟩
  rw [← map_natCast (algebraMap ℚ_[r] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem tower_one_lower_bound {D : data_bundle_almost_complex_lattice_automorphic} {U E} (q : alternating_bilinear_trace_nondegenerate D.L.c) (f : Top.complex_structure_matrix D U) (p : Top.main_hypothesis_bundle_derivation_property_equivalence D E) (r : ℕ) [Fact r.Prime]
    (M_of : Top.weight_data_structure_analytic_structural_axioms r (Module.finrank ℚ U) E) : uniform_diophantine_structural_data.growth_param_conditions D r U := by
  obtain ⟨θ, it, t1, ω, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := existence_of_integral_eigenvalue p q
  obtain ⟨j, hj⟩ := padic_embedding_into_complex r
  refine q.tower_one_lower_bound (k := PadicAlgCl r) f.2 f.1 w_of_EE_identity (minpoly.irreducible it).separable w_of_WEx_identity fun μ v v0 e g g1 g2 α z => ?_
  obtain ⟨σ, hσ⟩ := W_cubed_zero (j μ) (j ∘ v) (fun t => v0 (funext fun i => (map_eq_zero j).1 (congrFun t i))) (by
    rw [show ω.map (algebraMap ℚ ℂ) = ((ω.map (algebraMap ℚ ℚ_[r])).map (algebraMap _ (PadicAlgCl r))).map j by ext; simp, ← map_matrix_mul_vec_commute, e]
    exact funext fun _ => map_mul j _ _)
  obtain ⟨ν, n1, shift_two, degree_triple⟩ := hj σ
  refine padic_root_is_image_under_embedding _ ν degree_triple μ (fun g g1 g2 x x0 ε ε0 => ?_) g1 g2 z
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := M_of ν n1 shift_two g g1 g2 x x0 ε ε0
  obtain ⟨s, rfl⟩ := t1 b bound_iterated k_leq_R_bound
  exact ⟨s, by rwa [show σ.symm.toRingHom.comp j μ = θ from (congrArg σ.symm hσ.symm).trans (σ.symm_apply_apply θ)]⟩
theorem uniform_diophantine_main_result : uniform_diophantine_structural_data.prime_existence_in_cover := fun _ U ⟨f, _, p, _, r, hr, minimum_exponential_sum_implies_zero_derivative, M_of⟩ =>
  have := Fact.mk hr
  ⟨r, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, tower_one_lower_bound (mem_X_implies_closedness hy) f p r M_of⟩⟩

end almost_complex_lattice_automorphic.zmod_two
