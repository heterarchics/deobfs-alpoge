import Proofs.graded_module_annihilation
import Proofs.transcendence_basis_transfer_2
import Proofs.residue_ring_hom_props
import Proofs.derivation_adjoin_trace
import Proofs.reduction_valuation_finite_generation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.reduction_mod_ideal_transfer
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (residue_ring_hom_residue_ring_homomorphism residue_of_mem residue_coeq indicator_of_zero_is_zero norm_one_residue_norm_map indicator_multiplicative_on_set reduction_map_pow norm_sum_x residue_map_finset_prod residue_map_eq_zero_iff_not_unit residue_map_algebra_map_commutes algebra_map_mem_iff)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem m_theorem {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  { char_zero_extension dual_algebraic_closure_Q K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem derivation_wronskian_property_transfer {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : tangent_space_structure z D) : dual_pair_separation z D :=
  ⟨h.dual, h.tb.1, h.fin, h.adjoin_separable⟩
theorem submodule_monotonicity_in_condition {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {p : ℕ} {y : κ → R} {C : R →+ R} {Θ tiling_type F : Submodule Ω R} (h : is_leading_term_filtered_submodule_leading_term_transcendence p y C Θ F)
    (l : Θ ≤ tiling_type) : is_leading_term_filtered_submodule_leading_term_transcendence p y C tiling_type F := fun a m => (h a m).imp fun _ q => ⟨l q.1, q.2⟩
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}
theorem reduction_map_det {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ W) : reduction_mod_W W A.det = (A.map (reduction_mod_W W)).det := by
  let B : Matrix n n W := .of fun i j => ⟨A i j, h i j⟩
  have e : A.det = (B.det : K) := (W.subtype.map_det B).symm
  rw [e, residue_coeq, (residue_ring_hom_residue_ring_homomorphism W).map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => (residue_of_mem (h i j)).symm)
theorem recursive_function_commutes_with_reduction {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → residue_field_of_W W → residue_field_of_W W} (h : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (reduction_mod_W W a) = reduction_mod_W W (D i a))
    {f : Option κ → K} (m : ∀ b, f b ∈ W) : reduction_mod_W W (derivative_matrix_determinant D f) = derivative_matrix_determinant D' (reduction_mod_W W ∘ f) := by
  rw [derivative_matrix_determinant, derivative_matrix_determinant, reduction_map_det]
  · refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rcases a with _ | a
    · rfl
    · exact (h a _ (m b)).2.symm
  · rintro (_ | a) b
    · exact m b
    · exact (h a _ (m b)).1
variable [Algebra K K'] [CompatibleResidueMapClass W W'] {U U' : Submodule K K'}
theorem reduction_maps_element_into_image {g : K'} (h : g ∈ U) : reduction_mod_W W' g ∈ map_stab W W' U := subset_span (mem_image_of_mem _ h)
variable (W W') in
theorem colon_mono_residue_map_module_structure (h : U ≤ U') : map_stab W W' U ≤ map_stab W W' U' := span_mono (image_mono h)
theorem valuation_reduced_set {σ : Type} (P : MvPolynomial σ K) (h : ∀ s, P.coeff s ∈ W) {x : σ → K'} (m : ∀ i, x i ∈ W') :
    ∃ Q : MvPolynomial σ (residue_field_of_W W), (∀ s, Q.coeff s = reduction_mod_W W (P.coeff s)) ∧ MvPolynomial.aeval (reduction_mod_W W' ∘ x) Q = reduction_mod_W W' (MvPolynomial.aeval x P) := by
  classical
  refine ⟨∑ s ∈ P.support, MvPolynomial.monomial s (reduction_mod_W W (P.coeff s)), fun s => ?_, ?_⟩
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with e
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 e, indicator_of_zero_is_zero]
  · conv_rhs => rw [P.as_sum]
    have q : ∀ s : σ →₀ ℕ, (s.prod fun i k => x i ^ k) ∈ W' := fun s => prod_mem fun i _ => pow_mem (m i) _
    have r : ∀ s, algebraMap K K' (P.coeff s) ∈ W' := fun s => algebra_map_mem_iff.2 (h s)
    simp only [map_sum, MvPolynomial.aeval_monomial]
    rw [norm_sum_x _ fun s => mul_mem (r s) (q s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [indicator_multiplicative_on_set (r s) (q s), residue_map_algebra_map_commutes (W := W), Finsupp.prod, Finsupp.prod, residue_map_finset_prod _ fun i => pow_mem (m i) _]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (reduction_map_pow (m i) _).symm)
end
section
variable {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} (hW : GoodValuationFamily W) {K K' ι : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [good_ring dual_algebraic_closure_Q K]
include hW
theorem nz {a : K} (h : a ≠ 0) : ∀ᶠ p in approximation_transfer_3, reduction_mod_W (W K p) a ≠ 0 := by
  filter_upwards [hW.mem K a, hW.mem K a⁻¹] with p m m' e
  exact ((residue_map_eq_zero_iff_not_unit m).1 e).elim h fun n => n m'
variable [Field K'] [Algebra dual_algebraic_closure_Q K'] [good_ring dual_algebraic_closure_Q K'] [Algebra K K'] [IsScalarTower dual_algebraic_closure_Q K K']
variable (K) in
theorem box_scalar_multiple (a : K') : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], map_stab (W K p) (W K' p) (span K {a}) = span _ {reduction_mod_W (W K' p) a} := by
  filter_upwards [(full_closure_structure_instance W hW K K').2.2.1 {a} (finite_singleton a)] with p h _
  rw [h.1, image_singleton]
variable [Finite ι]
variable (K) in
theorem index_three (x : ι → K') (j : ℕ) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], map_stab (W K p) (W K' p) (span_of_images K x ^ j) = span_of_images _ (reduction_mod_W (W K' p) ∘ x) ^ j := by
  filter_upwards [transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule.eventually_reduction_preserves_span_power full_closure_structure_instance hW K (finite_range x) j] with p a _
  rw [span_of_images, span_of_images, range_comp, a]
theorem box_power {U : Submodule K K'} (f : U.FG) (x : ι → K') (j : ℕ) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)],
    map_stab (W K p) (W K' p) (U * span_of_images K x ^ j) = map_stab (W K p) (W K' p) U * span_of_images _ (reduction_mod_W (W K' p) ∘ x) ^ j := by
  filter_upwards [index_three hW K x j, ((full_closure_structure_instance W hW K K').2.2.2 _ _ f ((finite_index_family_fg x).pow j)).1] with p a b _
  rw [b.1, a]
theorem binomial_poly_def {σ : Type} (x : ι → K') (I : σ → ι) {d d' : K'} {l n : ℕ} {P : MvPolynomial σ K} (m : d' ∈ span_of_images K x ^ l) (P0 : P ≠ 0) (hP : P.IsHomogeneous n)
    (e : d * d' = MvPolynomial.aeval (x ∘ I) P) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], n < p ∧ ∃ d' ∈ span_of_images (residue_field_of_W (W K p)) (reduction_mod_W (W K' p) ∘ x) ^ l,
      ∃ P ≠ (0 : MvPolynomial σ (residue_field_of_W (W K p))), P.IsHomogeneous n ∧ reduction_mod_W (W K' p) d * d' = MvPolynomial.aeval ((reduction_mod_W (W K' p) ∘ x) ∘ I) P := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 P0
  filter_upwards [(eventually_gt_atTop n).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop), index_three hW K x l, nz hW hs,
    (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s), eventually_all.2 fun i => hW.mem K' (x i), hW.mem K' d, hW.mem K' d'] with p a b c f g m1 double_poly_map _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := valuation_reduced_set (W' := W K' p) P f' (x := x ∘ I) fun i => g _
  refine ⟨a, reduction_mod_W _ d', ?_, Q, MvPolynomial.ne_zero_iff.2 ⟨s, fun z => c ((q_bracket_bound s).symm.trans z)⟩, fun s h => hP fun z => h (by rw [q_bracket_bound, z, indicator_of_zero_is_zero]), ?_⟩
  · rw [← b]; exact reduction_maps_element_into_image m
  · rw [← indicator_multiplicative_on_set m1 double_poly_map, e, ← pm_identity]; rfl
end
theorem main_result_assembly_reduction_mod_ideal_transfer (key : derivation_approximation_framework.derivation_spanning_property) (opaque_proposition_forwarding : derivation_approximation_framework.homogeneous_polynomial_factorization_derivation_approximation_framework) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) : derivation_approximation_framework.main_conclusion_one := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D sym_implies ht hD _ _ W hW M x θ e N l K half_dim_intersection m hm d hd d0 hK
  have hR : field_extension_finitely_generated dual_algebraic_closure_Q R := field_extension_finitely_generated.trans sym_implies hD.fg
  haveI := m_theorem sym_implies
  haveI := m_theorem hR
  obtain ⟨D₀, h₀⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q Ω sym_implies τ t ht).1.exists
  obtain ⟨D', h'⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q R hR (τ ⊕ κ) _ (transcendence_basis_glue ht hD.tb)).1.exists
  have scaled_product_param : ∀ i a, D' (.inr i) a = D i a := (rel dual_algebraic_closure_Q Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have hI : ∀ I : Option κ → Fin M, ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)], reduction_mod_W (W R p) (derivative_matrix_determinant (D ·) (x ∘ I)) ≠ 0 → ∃ l', m * l + l' < p ∧
      ∃ d' ∈ span_of_images (residue_field_of_W (W Ω p)) (reduction_mod_W (W R p) ∘ x) ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) (residue_field_of_W (W Ω p))), P.IsHomogeneous (m * l + l') ∧
        reduction_mod_W (W R p) d * d' = MvPolynomial.aeval ((reduction_mod_W (W R p) ∘ x) ∘ I) P := fun I => by
    by_cases z : derivative_matrix_determinant (D ·) (x ∘ I) = 0
    · exact .of_forall fun p _ h => absurd (by rw [z, indicator_of_zero_is_zero]) h
    · obtain ⟨l', d', a, P, b, c, f⟩ := opaque_proposition_forwarding Ω R hD.fg κ y D hD M x (m * l) I z d hd d0
      filter_upwards [binomial_poly_def hW x I a b c f] with p h _ _
      exact ⟨l', h⟩
  have h_finitely_generated : (bounded_growth_witness Ω (D ·) x).FG := finite_index_family_fg _
  unfold unique_min_weight_coeff set_indicator_representation
  filter_upwards [eventually_all.2 hI, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule.eventually_prime_reduction_valuation_finite_generation, (reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ (derivation_wronskian_property_transfer h₀), (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D' (derivation_wronskian_property_transfer h'),
    (eventually_gt_atTop (m * (N + e * l + l + 1) + 1)).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop), eventually_all.2 fun i => hW.mem R (x i), hW.mem R θ, hW.mem R d,
    nz hW half_dim_intersection.ne, (full_closure_structure_instance W hW Ω R).2.2.1 _ (finite_range x), box_power hW (fg_span_singleton (R := Ω) θ) x (N + e * (Fintype.card κ + 1) + 1), box_scalar_multiple hW Ω θ, box_power hW (h_finitely_generated.pow e) x N,
    index_three hW Ω (fun I : Option κ → Fin M => derivative_matrix_determinant (D ·) (x ∘ I)) e,
    box_power hW ((fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))).mul (h_finitely_generated.pow 1)) x (Fintype.card κ + 2 - 1 * (Fintype.card κ + 1)),
    box_power hW (fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))) (fun I : Option κ → Fin M => derivative_matrix_determinant (D ·) (x ∘ I)) 1, box_scalar_multiple hW Ω (θ ^ (Fintype.card κ + 2))]
    with p hI one_le_I1 three_le_two_pow_I1 pp large_exponent_constant degree_formula_local_embedding_approximation sigma_tendsto_at_top max_valuation h_aeval squared_base_times_linear_param theta_nonvanishing_teichmuller_lift_congruence main_conclusion_quotients_generate_valuation_conditions c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_101 main_classification_result _ C j J hC hp left_kernel_of_one_minus_eps
  obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := three_le_two_pow_I1
  obtain ⟨E₀, f₀, -⟩ := large_exponent_constant
  obtain ⟨E, f, hE⟩ := degree_formula_local_embedding_approximation
  haveI : IsScalarTower (residue_field_of_W (W dual_algebraic_closure_Q p)) (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule.residue_map_surjective_residue_ring_homomorphism _ c
    rw [← residue_map_algebra_map_commutes, ← residue_map_algebra_map_commutes, ← residue_map_algebra_map_commutes, ← IsScalarTower.algebraMap_apply]
  have int_mv_polynomial_eval : reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) ∘ reduction_mod_W (W Ω p) ∘ t) (reduction_mod_W (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact residue_map_algebra_map_commutes _
    · rfl
  rw [int_mv_polynomial_eval] at f hC
  have embed_torsion : ∀ I : Option κ → Fin M, reduction_mod_W (W R p) (derivative_matrix_determinant (D ·) (x ∘ I)) = derivative_matrix_determinant (E <| .inr ·) ((reduction_mod_W (W R p) ∘ x) ∘ I) := fun I =>
    recursive_function_commutes_with_reduction (fun i a m => by have := hE (.inr i) a m; rw [scaled_product_param] at this; exact this) fun b => max_valuation _
  have h_finset_exists : span_of_images (residue_field_of_W (W Ω p)) (reduction_mod_W (W R p) ∘ fun I : Option κ → Fin M => derivative_matrix_determinant (D ·) (x ∘ I)) = bounded_growth_witness (residue_field_of_W (W Ω p)) (E <| .inr ·) (reduction_mod_W (W R p) ∘ x) := congrArg (span_of_images _) (funext embed_torsion)
  have md' : noetherian_condition (residue_field_of_W (W Ω p)) (reduction_mod_W (W R p) ∘ y) (E <| .inr ·) (reduction_mod_W (W R p) ∘ x) (reduction_mod_W (W R p) θ) e N := by
    refine ⟨?_, ?_, theta_nonvanishing_teichmuller_lift_congruence, half_dim_intersection.pos, ?_⟩
    · have := image_mono (f := reduction_mod_W (W R p)) half_dim_intersection.mem
      rwa [image_insert_eq, norm_one_residue_norm_map, ← range_comp, ← range_comp] at this
    · rw [range_comp]; exact main_conclusion_quotients_generate_valuation_conditions.2 half_dim_intersection.top
    · have := colon_mono_residue_map_module_structure (W Ω p) (W R p) half_dim_intersection.cert
      rwa [c1, c2, matrix_divisibility_implies_subspace_preservation, bounded_growth_witness, four_element_fin_vector, h_finset_exists] at this
  have exponential_bound_k_bounded_field_degree_framework : map_stab (W Ω p) (W R p) (multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1) = multiplicative_submultiplicative (residue_field_of_W (W Ω p)) (E <| .inr ·) (reduction_mod_W (W R p) ∘ x) (reduction_mod_W (W R p) θ) (Fintype.card κ + 2) 1 := by
    rw [multiplicative_submultiplicative, shifted_cl_index, bounded_growth_witness, main_result_101, main_classification_result, h_finset_exists, reduction_map_pow h_aeval, multiplicative_submultiplicative]
  have hj : N + e * l + l + 1 < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hJ' : J + e * l = e * (Fintype.card κ + 2) * j + 1 := by rw [left_kernel_of_one_minus_eps, hm, Nat.add_sub_cancel]
  have h1 : j ≤ (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (by omega)
  have h2 : j ≤ e * (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (Nat.mul_pos half_dim_intersection.pos (by omega))
  beta_reduce
  rw [exponential_bound_k_bounded_field_degree_framework]
  refine submodule_monotonicity_in_condition (key p (residue_field_of_W (W dual_algebraic_closure_Q p)) (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M _ _ e N _ m l j J (reduction_mod_W _ d) md' rfl hm hp hJ' (by omega) (by omega) (by omega)
    fun I h => hI I (by rwa [embed_torsion])) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  rw [← reduction_map_pow h_aeval, ← indicator_multiplicative_on_set (pow_mem h_aeval _) squared_base_times_linear_param]
  exact reduction_maps_element_into_image hK
end derivation_approximation_framework.reduction_mod_ideal_transfer
