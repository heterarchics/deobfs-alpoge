import Proofs.vanishing_bound_witnesses
import Proofs.lie_algebra_weight_decomposition
import Proofs.denominator_idempotent_extension

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix almost_complex_lattice_automorphic.L LieModule LieAlgebra
open almost_complex_lattice_automorphic Polynomial
theorem bounded_degree_property_weight_decomposition_proximity (D : data_bundle_almost_complex_lattice_automorphic) (hS : W.irreducibility_and_nonzero D) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.implication_via_conjunction_W D (2 * D.n ^ 2 + 1) := by
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, center_eq_comap, h_admissible_4⟩, ⟨hhom, ⟨N, cone_hypothesis, h_clearable_product⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (transpose_relation D.L ℚ).det ≠ 0 := M_nonsingular D.mem
  have h_det_ne_zero_6 : (transpose_relation D.L ℂ).det ≠ 0 := M_nonsingular D.mem
  obtain ⟨valuation_bound_submodule_2, differentiability_of_matrix_determinant, A, -, hA, -⟩ := h_clearable_product
  have hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers D.L δ 𝔱 := ⟨hk, hhom.1, differentiability_of_matrix_determinant, h_admissible_4, center_eq_comap, hsep, hreg, hn⟩
  have hxp : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := finite_generation_bound.span_implies h_admissible_4 hadm.2.2
  have hu : ∀ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := finite_generation_bound.left_eigenvector_exists δ hl
    exact finite_generation_bound.dim_of_span_image hs x hxp hfix cons_le_sum_pairs boolean_component_weight
  have hy : finite_generation_bound.good_element_structure_graded_factorization_step D.L δ 𝔱 := ⟨hs, h_det_ne_zero_6, hu⟩
  obtain ⟨r, hr0, r_le_bound, h_obtain_3⟩ := finite_generation_bound.lift_zmod_equidistribution_approximation hA valuation_bound_submodule_2 hsep hn hu
  have total_coeff_degree : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => finite_generation_bound.root_in_adjoin_of_minpoly μ h
  have hst : ∀ i, (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map star =
      finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i)) := by
    intro i
    rw [show (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map star =
      (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, finite_generation_bound.primitive_matrix_map hs _ (finite_generation_bound.lam_mem_conj_roots i),
      finite_generation_bound.lam_star_pair_eq_star hy]
    rfl
  refine ⟨finite_generation_bound.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos valuation_bound_submodule_2 hr0, finite_generation_bound.monotone_sub hy D.mem⟩, fun i => ?_, ?_⟩, total_coeff_degree, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((finite_generation_bound.closure_transfer_across_spans δ).card * (finite_generation_bound.closure_transfer_across_spans δ).card) := by exact_mod_cast r_le_bound
    have hd : (finite_generation_bound.closure_transfer_across_spans δ).card ≤ D.n := by rw [finite_generation_bound.roots_card_eq_minpoly_degree δ hsep]; exact     total_coeff_degree
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((finite_generation_bound.closure_transfer_across_spans δ).card * (finite_generation_bound.closure_transfer_across_spans δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨finite_generation_bound.primitive_root_in_adjoin _, fun p j => ?_, fun p j => finite_generation_bound.matrix_entry_in_subfield _ hK (finite_generation_bound.lam_mem_conj_roots i) p j, fun j => finite_generation_bound.z_entry_in_subfield _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_norm_bound_23 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_norm_bound_23.mul (h_obtain_3 _ (finite_generation_bound.lam_mem_conj_roots i) p j)
    · have hσ : σ (finite_generation_bound.lam δ i) ∈ finite_generation_bound.zero_block_matrix δ := by
        refine Finset.mem_erase.2 ⟨fun h => finite_generation_bound.lam_ne_one i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact finite_generation_bound.ring_hom_preserves_conj_roots σ.toRingHom (finite_generation_bound.lam_mem_conj_roots i)
      obtain ⟨j, hj⟩ := finite_generation_bound.lam_surjective hσ
      refine ⟨j, ?_⟩
      show (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map σ = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ j)
      rw [finite_generation_bound.primitive_matrix_map hs σ (finite_generation_bound.lam_mem_conj_roots i), ← hj]
  · intro c a ha hz
    exact finite_generation_bound.to_onnf_abbrev (finite_generation_bound.R hy) D.mem (fun i => finite_generation_bound.star_pair_involution hy i) hst _ (fun i p j => finite_generation_bound.matrix_entry_in_subfield _ hK (finite_generation_bound.lam_mem_conj_roots i) p j) c a ha hz
  · intro χ hχ
    rw [finite_generation_bound.minpoly_rootset_eq_conjugate_multiset, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (finite_generation_bound.N_times_eigenvalue_integral hA hχ)
end almost_complex_lattice_automorphic.weight_decomposition_proximity
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix NumberField
open E (vector_field_and_frame_conditions)
open W (irreducibility_and_nonzero theta_functoriality)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
theorem determinant_bounded_degree_bound (hA : matrix_quadratic_form_bounds.F.structural_axioms) (hB : totally_real_idempotent_decomposition) : ∀ D, irreducibility_and_nonzero D → ∀ f, ∃ c ≤ ((transpose_relation D.L ℤ).det.natAbs + 1) * (D.n * f + 1), fast_growing_bounds_algebraic.galois_descent_iterated_bounds.implication_via_conjunction_W_n D f c := by
  classical
  refine fun D h_remaining_16 f => ⟨((transpose_relation D.L ℤ).det.natAbs + 1) * (D.n * f + 1), le_rfl, fun F _ ε tr hf select_index_from_sum id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : sq_matrix D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, select_index_from_sum i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, quarter_min, dt, ci⟩, one, e1, e2, log_house, om, kl, bounded_of_succ⟩ := hB F D ε h_remaining_16
    (fun y => matrix_eq_of_map_eq (algebraMap F ℂ) (by rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, good_filter, hε])) (matrix_eq_of_map_eq (algebraMap F ℂ) (by rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, id])) (fun z => ε0 (by rw [z, zero_ring_subsingleton]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (map_mulVecLin_commutes (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← factorial_power_bound_inductive_growth_and_conjugacy_bounds] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, matrix_eq_of_map_eq (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have matrix_right_inverse : (transpose_relation D₁.L ℂ).det ≠ 0 := almost_complex_lattice_automorphic.L.M_nonsingular D₁.mem
  obtain ⟨J, insert_erase_image, h_wronskian_commute⟩ : ∃ J, matrix_entries_in_field_weight_decomposition_proximity F J ∧ transpose_relation D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * transpose_relation D.L ℂ :=
    ⟨((transpose_relation D₁.L F)⁻¹ * (Pᵀ * transpose_relation D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← map_special_matrix_preserved (algebraMap F ℂ), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, mul_nonsing_inv_cancel_left _ _ (almost_complex_lattice_automorphic.L.M_nonsingular D₁.mem).isUnit, factorial_power_bound_inductive_growth_and_conjugacy_bounds, map_special_matrix_preserved]; rfl⟩
  have fintype_instance : matrix_entries_in_field_weight_decomposition_proximity F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := eq_of_forall_mul_equiv matrix_right_inverse <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← map_special_matrix_preserved (x τ), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, h_wronskian_commute, ← map_special_matrix_preserved (algebraMap F ℂ), ← transpose_map, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : fixed_weight_structure) : ∃! τ, τ ∈ Finset.univ.image x ∧ is_vanishing_on_set F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have corrected_q_module_map : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (transpose_relation D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← map_special_matrix_preserved (algebraMap F ℂ), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (bounded_of_succ i k).map (algebraMap F ℂ).toIntAlgHom
  have epsilon_param (z) (m : z ∈ F) : ∃ ω ∈ exists_commute D₁.L ℚ, P.map (algebraMap F ℂ) * map_ofReal_formula ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show map_ofReal_formula ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, h.2]; rfl⟩
  replace log_house := lattice_preserved_under_map (algebraMap F ℂ) log_house
  replace e1 := (factorial_power_bound_inductive_growth_and_conjugacy_bounds (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * matrix_int_cast ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, factorial_power_bound_inductive_growth_and_conjugacy_bounds]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have j_sigma_mul_epsilon_sigma : J * ε' = J := (adjoint_transfer_identity matrix_right_inverse h_wronskian_commute (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (transpose_commutes_with_weight_space hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using adjoint_transfer_identity matrix_right_inverse h_wronskian_commute (log_house y) ((almost_complex_lattice_automorphic.L.ad_transpose_anti_commute y).trans (mul_neg _ _).symm) ((almost_complex_lattice_automorphic.L.ad_transpose_anti_commute _).trans (mul_neg _ _).symm)
  have or (σ : fixed_weight_structure) (n : ¬ is_vanishing_on_set F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := epsilon_param z m
    have p : map_ofReal_formula ω * J = z • J := by
      simpa using adjoint_transfer_identity matrix_right_inverse h_wronskian_commute (A := map_ofReal_formula ω) (A' := map_ofReal_formula ω) (B := z • 1) (B' := z • 1) (by simpa using e) (transpose_commutes_with_weight_space (map_mulVecLin_commutes (Rat.castHom ℂ) c)) (by simp)
    have p' : map_ofReal_formula ω * J.map σ = σ z • J.map σ := by
      rw [← reduction_idempotent σ, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have pair_element : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * matrix_int_cast ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', equiv_symm_approximation_and_galois_equivariance e⟩), Matrix.zero_mul], ← map_invariant_under_equiv (module_tensor_product insert_erase_image fintype_instance) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, j_sigma_mul_epsilon_sigma] at this
  have b_jacobi_identity : J * J' ∈ exists_commute D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, log_house, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have h_main_implication : J * J' * J = J := by rw [Matrix.mul_assoc, pair_element, j_sigma_mul_epsilon_sigma]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [log_house, mulVec_mulVec, pair_element, ad_mulVec_eq_mul_ad hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, pair_element, ad_mulVec_eq_mul_ad hε, ← Matrix.mul_assoc, j_sigma_mul_epsilon_sigma]
  have z0 (D : data_bundle_almost_complex_lattice_automorphic) : 0 < (transpose_relation D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => almost_complex_lattice_automorphic.L.M_nonsingular (R := ℚ) D.mem
    ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (transpose_relation D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (transpose_relation D₁.L ℤ).det.natAbs * ((discr F).natAbs * (transpose_relation D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨quarter_min.1, quarter_min.2.1, quarter_min.2.2.1, quarter_min.2.2.2.1, quarter_min.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), quarter_min.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨pair_element, j_sigma_mul_epsilon_sigma, e1, by rw [Matrix.mul_assoc, e2, j_sigma_mul_epsilon_sigma], b_jacobi_identity, fun ω c => ?_, fun y => ?_⟩, insert_erase_image, fintype_instance,
      divisibility_preserves ?_ (integral_entries_implies_det_divisibility (L := D₁.L) (d := discr F) fun i j => ?_), divisibility_preserves ?_ (integral_entries_implies_det_divisibility corrected_q_module_map), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (transpose_relation D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← h_main_implication, ← Matrix.mul_assoc, orthogonal_symmetry D₁ c b_jacobi_identity, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, j_sigma_mul_epsilon_sigma]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← ad_mulVec_eq_mul_ad b_jacobi_identity, mulVec_mulVec, h_main_implication]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [h_wronskian_commute, ← almost_complex_lattice_automorphic.L.ad_trace_form_symmetric, ← transpose_mul]; exact corrected_q_module_map j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
