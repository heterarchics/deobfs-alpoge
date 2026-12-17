import Proofs.homogeneous_ideal_approximation
import Proofs.ackermann_function_growth
import Proofs.valuation_eigenspace_structure
import Proofs.bounded_complex_properties_2
import Proofs.bounded_predicate_tower
import Proofs.matrix_subring_valuation
import Proofs.matrix_exp_frechet_derivative

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.polynomial_function_degree_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.H.matrix_eigenspace_communication Matrix
open Complex hiding exp
open NormedSpace (exp)

variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {a : ℂ} {M M' N : sq_matrix D.n ℂ}

theorem map_matrix_smul (σ : ℂ ≃+* ℂ) (a : ℂ) (M : sq_matrix D.n ℂ) : σ.mapMatrix (a • M) = σ a • σ.mapMatrix M := Matrix.ext fun _ _ => map_mul σ _ _
variable (D y) in
def J (σ : ℂ ≃+* ℂ) : sq_matrix D.n ℂ := ad D.L ℂ (σ ∘ unit_conjugate y)
theorem map_matrix_j_identity (σ : ℂ ≃+* ℂ) : σ.mapMatrix (adjoin_matrix D.L (unit_conjugate y)) = σ I • J D y σ :=
  (map_matrix_smul σ _ _).trans (congrArg (σ I • ·) (map_ad_map σ.toRingHom (unit_conjugate y)))
theorem stabilizes_low_vectors (σ : ℂ ≃+* ℂ) : σ.mapMatrix (D.filter_add_step y) = (2 : ℂ)⁻¹ • (σ I • J D y σ * σ I • J D y σ - σ I • J D y σ) ∧
    σ.mapMatrix (D.pm y) = (2 : ℂ)⁻¹ • (σ I • J D y σ + σ I • J D y σ * σ I • J D y σ) := by
  simp only [via_exponential, pm_via_exponential, p_minus, p_plus, map_matrix_smul, map_sub, map_add, map_mul, map_matrix_j_identity, map_inv₀, map_ofNat, and_self]
theorem map_sigma_decomposition (σ : ℂ ≃+* ℂ) : (filter_mul_step D y a).map σ = σ a • σ.mapMatrix (D.filter_add_step y) + (σ a)⁻¹ • σ.mapMatrix (D.pm y) +
    (1 - σ.mapMatrix (D.filter_add_step y) - σ.mapMatrix (D.pm y)) := by
  show σ.mapMatrix _ = _
  simp only [filter_mul_step, map_matrix_smul, map_sub, map_add, map_one, map_inv₀]
theorem commute_j_implies_commute_projections {σ : ℂ ≃+* ℂ} (h : Commute (J D y σ) M) : Commute (σ.mapMatrix (D.filter_add_step y)) M ∧ Commute (σ.mapMatrix (D.pm y)) M := by
  have := h.smul_left (σ I)
  rw [(stabilizes_low_vectors σ).1, (stabilizes_low_vectors σ).2]
  exact ⟨((this.mul_left this).sub_left this).smul_left _, (this.add_left (this.mul_left this)).smul_left _⟩
theorem span_implies {x : vec_2 D.n ℂ} (h : ∀ σ, J D y σ *ᵥ x = 0) (l : List (ℂ ≃+* ℂ)) :
    (l.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod *ᵥ x = x :=
  List.prod_induction (· *ᵥ x = x) (fun _ _ p q => by rw [← mulVec_mulVec, q, p]) (one_mulVec x) (List.forall_mem_map.2 fun σ _ => by
    simp only [map_sigma_decomposition, (stabilizes_low_vectors σ).1, (stabilizes_low_vectors σ).2, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_zero,
      add_zero, zero_add, one_mulVec])
variable (D y) in
def root_system_parameters (M : sq_matrix D.n ℂ) : Prop := ∃ Z, (∀ N, (∀ σ, Commute N (J D y σ)) → Commute N (ad D.L ℂ Z)) ∧ M = exp (ad D.L ℂ Z)
theorem root_system_parameters.monotone_sub (h : root_system_parameters D y M) (k : ∀ σ, Commute N (J D y σ)) : Commute N M := let ⟨_, p, e⟩ := h; e ▸ commute_exp_of_commute (p N k)
variable (c : D.matrix_entrywise_bounded_analytic y)
include c
theorem j_matrices_commute (σ τ : ℂ ≃+* ℂ) : Commute (J D y σ) (J D y τ) := by
  have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (unit_conjugate y) (σ.trans τ.symm ∘ unit_conjugate y)
  rw [show ad D.L ℂ (unit_conjugate y) *ᵥ _ = 0 from diagonal_orthogonal_to_ring_homomorphism c _, ad_zero_simultaneous_diagonalization_lie] at this
  have := Commute.map (sub_eq_zero.1 this.symm).symm τ.toRingHom.mapMatrix
  rwa [map_ad_map, map_ad_map, show τ.toRingHom ∘ σ.trans τ.symm ∘ unit_conjugate y = σ ∘ unit_conjugate y from funext fun _ => τ.apply_symm_apply _] at this
theorem four_point_cayley_matrix (a0 : a ≠ 0) (σ : ℂ ≃+* ℂ) : root_system_parameters D y ((filter_mul_step D y a).map σ) ∧
    (filter_mul_step D y a).map σ * σ.mapMatrix (D.filter_add_step y) = σ a • σ.mapMatrix (D.filter_add_step y) ∧
    (filter_mul_step D y a).map σ * σ.mapMatrix (D.pm y) = (σ a)⁻¹ • σ.mapMatrix (D.pm y) ∧ (filter_mul_step D y a).map σ *
      (1 - σ.mapMatrix (D.filter_add_step y) - σ.mapMatrix (D.pm y)) = (1 : ℂ) • (1 - σ.mapMatrix (D.filter_add_step y) - σ.mapMatrix (D.pm y)) := by
  have h := congrArg σ.mapMatrix (real_vector_in_range (connectedComponentIn_subset _ _ c.1) : triple_nesting_nilpotent D.L (unit_conjugate y))
  rw [map_mul, map_mul, map_matrix_j_identity] at h
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := uniform_ball h (stabilizes_low_vectors σ).1 (stabilizes_low_vectors σ).2 ((map_ne_zero σ).2 a0)
  rw [map_sigma_decomposition, ← eventually_property_c_at_top]
  exact ⟨⟨-log (σ a) • σ I • σ ∘ unit_conjugate y, fun N k => by rw [ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds]; exact ((k σ).smul_right _).smul_right _,
    by rw [ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds]; rfl⟩, e1, e2, g_inverse_lipschitz⟩
theorem root_system_parameters.is_exp_matrices_commute (h : root_system_parameters D y M) (h' : root_system_parameters D y M') : Commute M M' := h'.monotone_sub fun σ => (h.monotone_sub (j_matrices_commute c σ)).symm
theorem product_is_exp (a0 : a ≠ 0) (l : List (ℂ ≃+* ℂ)) : root_system_parameters D y (l.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod :=
  List.prod_induction (root_system_parameters D y) (fun _ _ ⟨Z, p, e⟩ ⟨Z', p', e'⟩ => ⟨Z + Z', fun N k => ad_additive_adjoint_structure_constants Z Z' ▸ (p N k).add_right (p' N k), by
    rw [e, e', ad_additive_adjoint_structure_constants, exp_add_of_commute _ _ (p' _ fun σ => (p _ (j_matrices_commute c σ)).symm)]⟩)
    ⟨0, fun N _ => by rw [ad_zero_simultaneous_diagonalization_lie]; exact .zero_right _, by rw [ad_zero_simultaneous_diagonalization_lie, NormedSpace.exp_zero]⟩
    (List.forall_mem_map.2 fun σ _ => (four_point_cayley_matrix c a0 σ).1)
theorem root_system_parameters.e_is_idempotent (h : root_system_parameters D y M) (r : M.map (starRingEnd ℂ) = M) : ∃ x, M * M = (exp (ad D.L ℝ x)).map ofReal := by
  obtain ⟨Z, p, e⟩ := h
  have k : (ad D.L ℂ Z).map (starRingEnd ℂ) = ad D.L ℂ (starRingEnd ℂ ∘ Z) := map_ad_map (starRingEnd ℂ) Z
  refine ⟨fun i => 2 * (Z i).re, ?_⟩
  rw [N.exp_derivative_projection.matrix_exp_continuous, ← ad_complex_lifts_real, show unit_conjugate (fun i => 2 * (Z i).re) = Z + starRingEnd ℂ ∘ Z from funext fun i => (add_conj (Z i)).symm,
    ad_additive_adjoint_structure_constants, exp_add_of_commute _ _ (p _ fun σ => ?_).symm, ← k, ← exp_commutes_with_conjugate, ← e, r]
  have := (p _ (j_matrices_commute c (σ.trans starRingAut))).symm.map (starRingEnd ℂ).mapMatrix
  rwa [J, map_ad_map, map_ad_map, show starRingEnd ℂ ∘ σ.trans starRingAut ∘ unit_conjugate y = σ ∘ unit_conjugate y from funext fun _ => star_star _] at this
theorem top (a0 : a ≠ 0) {O : ValuationSubring ℂ} (l : List (ℂ ≃+* ℂ)) (h : ∀ σ ∈ l, O.valuation (σ a) = 1) :
    ∀ x, x ∈ S O (l.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod 1 := by
  induction l with
  | nil => exact fun x => formal_sum_in_subring rfl ((one_mulVec x).trans (one_smul _ _).symm)
  | cons σ l ih =>
    intro x
    replace ih := ih fun τ m => h τ (List.mem_cons_of_mem _ m)
    obtain ⟨p, q⟩ := commute_j_implies_commute_projections ((product_is_exp c a0 l).monotone_sub (j_matrices_commute c σ))
    obtain ⟨-, e1, e2, g_inverse_lipschitz⟩ := four_point_cayley_matrix c a0 σ
    have v := h σ List.mem_cons_self
    have := add_mem (add_mem (commuting_matrix_preserves_valuation_submodule (π := 1) p e1 (by rw [v, map_one]) ih x) (commuting_matrix_preserves_valuation_submodule q e2 (by rw [map_inv₀, v, inv_one, map_one]) ih x))
      (commuting_matrix_preserves_valuation_submodule (((Commute.one_left _).sub_left p).sub_left q) g_inverse_lipschitz rfl ih x)
    rwa [← add_mulVec, ← add_mulVec, sub_sub, add_sub_cancel, one_mulVec] at this
theorem proportional_entries_from {K : vector_field_and_frame_conditions} [FiniteDimensional ℚ K] [IsGalois ℚ K] (scaling_factor_is_one_and_matrix_factorization : I ∈ K) (period_domain_implies_product_expansion : ∀ i, unit_conjugate y i ∈ K) {s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ}
    (hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a) {l : List (K ≃ₐ[ℚ] K)} (l1 : l.Nodup) (choice_q_H_pi_bound : ∀ τ, τ ∈ l) (preserves_mem : a ∈ K) (a0 : a ≠ 0) :
    ∃ g : sq_matrix D.n ℚ, g.map Rat.cast = ((l.map s).map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod := by
  let ι : sq_matrix D.n K →+* sq_matrix D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have submatrix_2 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have height_zero_real : D.embed_right_real y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, period_domain_implies_product_expansion i⟩, map_ad_map _ _⟩
  have matrix_left_inverse : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.filter_add_step y ∈ ι.range := neg_mem (submatrix_2 _ matrix_left_inverse _ (add_mem (submatrix_2 _ scaling_factor_is_one_and_matrix_factorization _ height_zero_real) (pow_mem height_zero_real 2)))
  have r2 : D.pm y ∈ ι.range := submatrix_2 _ matrix_left_inverse _ (sub_mem (submatrix_2 _ scaling_factor_is_one_and_matrix_factorization _ height_zero_real) (pow_mem height_zero_real 2))
  obtain ⟨m, hm⟩ : filter_mul_step D y a ∈ ι.range := add_mem (add_mem (submatrix_2 _ preserves_mem _ r1) (submatrix_2 _ (inv_mem preserves_mem) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (filter_mul_step D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ =>
    Commute.of_map inj (by rw [← e, ← e]; exact (four_point_cayley_matrix c a0 _).1.is_exp_matrices_commute c (four_point_cayley_matrix c a0 _).1)
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (choice_q_H_pi_bound τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, choice_q_H_pi_bound _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  refine ⟨of g, ?_⟩
  rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
    ← List.map_map, ← map_list_prod]
  exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
theorem fiber_norm_scaling (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (gp : matrix_determinant_diophantine_approximation.gl_n_over_l) {K : vector_field_and_frame_conditions} [FiniteDimensional ℚ K] [IsGalois ℚ K] (scaling_factor_is_one_and_matrix_factorization : I ∈ K) (period_domain_implies_product_expansion : ∀ i, unit_conjugate y i ∈ K)
    {O : ValuationSubring ℂ} (preserves_mem : a ∈ K) (a0 : a ≠ 0) (v1 : O.valuation a < 1)
    (v2 : ∀ σ : ℂ ≃+* ℂ, (∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ z : K, σ z = τ z) → O.valuation (σ a) = 1) :
    ∃ (g g' : sq_matrix D.n ℚ) (l : List (ℂ ≃+* ℂ)), l.length ≤ Module.finrank ℚ K ∧
      g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a⁻¹).map σ).prod ∧
      g'.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod ∧ (g * g)⁻¹ = g' * g' ∧ approx_pair_polynomial_approximation_bounds_2 D y (g * g) := by
  classical
  obtain ⟨s, s1, hs⟩ : ∃ s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ, s 1 = .refl ℂ ∧ ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := by
    choose s hs using fun τ : K ≃ₐ[ℚ] K => (property_N K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
      ((algebraMap K ℂ).comp (τ : K →+* K))
    refine ⟨fun τ => if τ = 1 then .refl ℂ else s τ, if_pos rfl, fun τ a => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [by rw [h]; rfl, hs τ a]
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ : ∃ l : List (K ≃ₐ[ℚ] K), (1 :: l).Nodup ∧ ∀ τ, τ ∈ 1 :: l := ⟨(Finset.univ.erase 1).toList,
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, fun τ => by simp [em]⟩
  have i0 := inv_ne_zero a0
  obtain ⟨g, e⟩ := proportional_entries_from c scaling_factor_is_one_and_matrix_factorization period_domain_implies_product_expansion hs l1 choice_q_H_pi_bound (inv_mem preserves_mem) i0
  obtain ⟨g', e'⟩ := proportional_entries_from c scaling_factor_is_one_and_matrix_factorization period_domain_implies_product_expansion hs l1 choice_q_H_pi_bound preserves_mem a0
  have mm : ∀ u w : sq_matrix D.n ℚ, (u * w).map (Rat.cast : ℚ → ℂ) = u.map Rat.cast * w.map Rat.cast := fun _ _ =>
    Matrix.map_mul (f := Rat.castHom ℂ)
  have u : g' * g = 1 := map_injective (Rat.cast_injective (α := ℂ)) ((mm _ _).trans (by
    rw [e, e', transcendence_flatness_framework.matrix_subring_valuation_approximation.list_prod_in_group (fun σ τ => (four_point_cayley_matrix c a0 σ).1.is_exp_matrices_commute c (four_point_cayley_matrix c i0 τ).1) fun σ =>
      (map_mul σ.mapMatrix _ _).symm.trans ((congrArg _ (involutory_ad_unitary c.1 a0).2).trans (map_one _))]
    exact (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have double_submodule_via_product : g' * g' * (g * g) = 1 := by rw [mul_assoc, ← mul_assoc g' g, u, one_mul, u]
  have q : galois_descent_framework.le_pow_base_bound D (g * g) = g.map Rat.cast * g.map Rat.cast := (Matrix.ext fun _ _ => ofReal_ratCast _).trans (mm g g)
  have fx : ∀ x : vec_2 D.n ℝ, (∀ σ, J D y σ *ᵥ unit_conjugate x = 0) → W.integrality_conditions_main (g * g) x = x := fun x h => funext fun i => ofReal_injective
    (congrFun (show unit_conjugate (W.integrality_conditions_main (g * g) x) = unit_conjugate x from (mat_vec_mul_commutes_real_embedding _ x).trans ((congrArg (· *ᵥ unit_conjugate x) q).trans
      (by rw [← mulVec_mulVec, e, span_implies h, span_implies h]))) i)
  obtain ⟨x, hx⟩ := ((congrArg (root_system_parameters D y) e).mpr (product_is_exp c i0 _)).e_is_idempotent c (Matrix.ext fun i j => map_ratCast (starRingEnd ℂ) (g i j))
  have m : W.over_morphism_component_properties (g * g) ∈ W.height_growth_structure D := by
    rw [show W.over_morphism_component_properties (g * g) = exp (ad D.L ℝ x) from map_injective ofReal_injective (q.trans hx)]; exact (gp D).2.1 x
  have submonoid_element_is_nonsingular := ((gp D).2.2.1 _ m).1
  refine ⟨g, g', _, ((List.length_map _).trans_le l1.length_le_card).trans AlgEquiv.card_le, e, e', inv_eq_left_inv double_submodule_via_product,
    ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 double_submodule_via_product))).trans (Fintype.card_fin _), rfl, transfer_structure_congruence.eigenvalue_polynomial_evaluation.ad_intertwining_map (Rat.castHom ℝ) submonoid_element_is_nonsingular.1.2,
      submonoid_element_is_nonsingular.2⟩, fun z h => funext fun i => Rat.cast_injective (α := ℝ) (((Rat.castHom ℝ).map_mulVec _ z i).trans
        (congrFun (fx (int_to_rat_coe z) fun σ => funext fun j => ?_) i))⟩, m, fx y fun σ => ?_, O, a * a, mul_ne_zero a0 a0,
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' v1.le).trans_lt v1), ?_⟩
  · have := σ.toRingHom.map_mulVec (ad D.L ℂ (unit_conjugate y)) (unit_conjugate (int_to_rat_coe z)) j
    rw [show (ad D.L ℂ (unit_conjugate y)).map σ.toRingHom = J D y σ from map_ad_map σ.toRingHom _, show σ.toRingHom ∘ unit_conjugate (int_to_rat_coe z) = unit_conjugate (int_to_rat_coe z) from
      funext fun k => by simp [unit_conjugate, int_to_rat_coe], ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, h y c.1] at this
    exact this.symm.trans (map_zero σ)
  · exact (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (diagonal_orthogonal_to_ring_homomorphism c σ))
  rintro _ ⟨z, rfl⟩
  rw [q]
  refine valuation_submodule_mul_ineq ?_
  rw [e, List.map_cons, List.map_cons, List.prod_cons, s1]
  exact commuting_matrix_preserves_valuation_submodule (commute_j_implies_commute_projections (σ := .refl ℂ) ((product_is_exp c i0 _).monotone_sub (j_matrices_commute c _))).2 (four_point_cayley_matrix c i0 (.refl ℂ)).2.2.1 (congrArg _ (inv_inv a))
    (top c i0 _ (List.forall_mem_map.2 fun τ k => by
      rw [map_inv₀, map_inv₀, v2 _ ⟨τ, fun o => (List.nodup_cons.1 l1).1 (o ▸ k), hs τ⟩, inv_one])) z
omit c

section
open tower_exp_and_integral_bounds K.holds_free_lattice_evaluation
variable {R m : ℕ} {z w : ℂ}
theorem square_plus_three_le_a (R : ℕ) : (R + 3) ^ 2 ≤ A 1 R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (construct_submodule_family R)
theorem factorial_le_a (R : ℕ) : R.factorial ≤ A 1 R := R.factorial_le_pow.trans (((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (construct_submodule_family R))
theorem power_le_a {d : ℕ} (h : m ≤ R) (h' : d ≤ R) : m ^ d ≤ A 1 R := ((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (construct_submodule_family R)
theorem linear_combination_of_evaluations (b : growth_param_conditions R) (e : A 1 R = m) {t : ℤ} (h : vanishing_ideal_cone_geometry R z) (h' : vanishing_ideal_cone_geometry R w) (l : |t| ≤ R) : vanishing_ideal_cone_geometry m (z + t * w) :=
  have o : 2 ≤ R := le_trans (by norm_num) b
  denominator_monotone (bounded_add_tower_exp_and_integral_bounds (denominator_monotone h (R_le_iterated_F 4 R)) (set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer l (one_le_two.trans o)) h' o) (o.trans (R_le_iterated_F 4 R)))
    ((iterated_map_bound_bounded_k (k := 8) b).trans_eq e)
theorem has_transition (b : growth_param_conditions R) (h : vanishing_ideal_cone_geometry R z) : lattice_reindexing_linear_maps R.factorial 1 z := ⟨(pow_one (R.factorial : ℂ)).symm ▸ (bounded_complex_number_property_holds_root_norm_and_integrality R z h).2.2.2.2.1, fun σ =>
  (bounded_complex_number_property_holds_root_norm_and_integrality R _ ((bounded_complex_number_property_holds_root_norm_and_integrality R z h).2.2.2.1 σ)).1.trans (by
    rw [pow_one]; exact_mod_cast Nat.lt_factorial_self (le_trans (by norm_num) b))⟩
theorem integral_i (b : growth_param_conditions R) : vanishing_ideal_cone_geometry R I := ⟨.X ^ 2 + .C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, Polynomial.natDegree_X_pow_add_C.trans_le
  (le_trans (by norm_num) b), fun i => by
    have : 65536 ≤ R := b
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem integral_of (h : coordinate_integrality ℝ R y) (i) : vanishing_ideal_cone_geometry R (unit_conjugate y i) := (h (i, ())).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply ofRealHom.toIntAlgHom _ P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem size (s : bounded_integral_element_bounded_integrality D R) (h : coordinate_integrality ℝ R y) (k : vanishing_ideal_cone_geometry R a) {g : sq_matrix D.n ℚ} {l : List (ℂ ≃+* ℂ)} (n : l.length ≤ R)
    (e : g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod) : neighborhood_structure (A 2 R) (g * g) := fun i j => by
  have b : 65536 ≤ R := s.1
  have f := Nat.self_le_factorial R
  have o : 2 ≤ R.factorial := by omega
  have n' := s.2.1.1.trans f
  have h0 : bounded_integral_matrix R.factorial (1 + 1 + 1) (ad D.L ℂ (unit_conjugate y)) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact .height_sum_le_bounded_arithmetic_instances_3 ((Fintype.card_fin _).trans_le n') fun k => (has_transition b (integral_of h k)).mul (has_transition b (alpha_k_is_integer (s.2.1.2 k i j) (by omega)))
  have h1 : bounded_integral_matrix R.factorial 4 (adjoin_matrix D.L (unit_conjugate y)) := (bounded_integral_matrix.smul (has_transition b (integral_i b)) h0 :)
  have h2 := has_transition b (bounded_complex_number_property_holds_root_norm_and_integrality R _ (alpha_k_is_integer (c := 2) (by rw [abs_two]; omega) (by omega))).2.2.1
  rw [Int.cast_ofNat] at h2
  have p : bounded_integral_matrix R.factorial 15 (D.filter_add_step y) := by rw [via_exponential]; exact (bounded_integral_matrix.smul h2 ((h1.mul n' h1).sub_2 o h1) :)
  have q : bounded_integral_matrix R.factorial 15 (D.pm y) := by rw [pm_via_exponential]; exact (bounded_integral_matrix.smul h2 (h1.add o (h1.mul n' h1)) :)
  have u : bounded_integral_matrix R.factorial 66 (filter_mul_step D y a) := (((bounded_integral_matrix.smul (has_transition b k) p).add o (bounded_integral_matrix.smul (has_transition b (bounded_complex_number_property_holds_root_norm_and_integrality R a k).2.2.1) q)).add o
    ((bounded_integral_matrix.one_2.sub_2 o p).sub_2 o q) :)
  have v := bounded_integral_matrix.height_prod_le n' (f := fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ) (fun σ i j => (u i j).map σ) l
  rw [← e] at v
  replace v := v.mul n' v
  rw [show g.map (Rat.cast : ℚ → ℂ) * g.map Rat.cast = (g * g).map Rat.cast from (Matrix.map_mul (f := Rat.castHom ℂ)).symm] at v
  obtain ⟨t, t1, t2⟩ := lattice_reindexing_linear_maps.proportional_entries_from (q := (g * g) i j) (v i j)
  generalize hk : l.length * (66 + 1) + l.length * (66 + 1) + 1 = d at t1 t2
  have r : d + d ≤ (R + 3) ^ 2 := by nlinarith [Nat.mul_le_mul_right R b]
  have w : R.factorial ^ d * R.factorial ^ d ≤ A 2 R :=
    (pow_add _ _ _).ge.trans ((power_le_a (factorial_le_a R) (r.trans (square_plus_three_le_a R))).trans_eq (tower_additivity 1 1 R))
  generalize A 2 R = B at w
  have w_is_grade_zero : 0 < R.factorial ^ d := by positivity
  refine fast_growing_bounds_algebraic.K.bounded_integral_element_bounds.rational_root_bound (a := (R.factorial ^ d : ℕ)) (b := t) ((Nat.mul_pos w_is_grade_zero w_is_grade_zero).trans_le w) (Int.natCast_ne_zero.2 w_is_grade_zero.ne')
    ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((Nat.le_mul_self _).trans w))) (t2.trans (by exact_mod_cast w)) (by rw [t1]; push_cast; rfl)

theorem result_at_20 : main_theorem_implication_approximation_hypotheses_valuation_definitions := fun property_N gp D R y s ⟨c, h⟩ => by
  have b : ∀ j, growth_param_conditions (A j R) := fun j => le_trans s.1 (bound_A_monotone j R)
  obtain ⟨f, -, ζ, integer_matrix_one, total_scale, power_p_minus_one_in_closure, -, four_vector_interleave⟩ := pair_action_identity R {z | vanishing_ideal_cone_geometry R z} s.1 fun _ m => m
  obtain ⟨_, _⟩ := p_adic_main_theorem f (fun z ⟨P, p0, _, _, p⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, p0, p⟩).isIntegral)
    fun z ⟨P, p0, p1, p2, p⟩ w e => ⟨P, p0, p1, p2, (Polynomial.aeval_map_algebraMap ℚ w P).symm.trans
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z ((Polynomial.aeval_map_algebraMap ℚ z P).trans p)) e)⟩
  have scaling_factor_is_one_and_matrix_factorization := IntermediateField.subset_adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry R z} (integral_i s.1)
  have period_domain_implies_product_expansion := fun i => IntermediateField.subset_adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry R z} (integral_of h i)
  generalize IntermediateField.adjoin ℚ {z : ℂ | vanishing_ideal_cone_geometry R z} = K at *
  have : NumberField K := {}
  have val_D_L : ζ ∈ K := power_p_minus_one_in_closure.le (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have z0 : ζ ≠ 0 := by
    rintro rfl
    rw [← power_p_minus_one_in_closure, IntermediateField.adjoin_zero] at scaling_factor_is_one_and_matrix_factorization
    exact (IntermediateField.mem_bot.1 scaling_factor_is_one_and_matrix_factorization).elim fun q e => by simpa using congrArg im e
  have m1 : 3 * (A 1 R + 1) ≤ (A 2 R).factorial :=
    (le_trans (by nlinarith) ((square_plus_three_le_a _).trans_eq (tower_additivity 1 1 R))).trans (Nat.self_le_factorial _)
  have double_poly_map : (A 2 R).factorial ≤ A 3 R := (factorial_le_a _).trans_eq (tower_additivity 1 2 R)
  have li := fun z (a : vanishing_ideal_cone_geometry (A 2 R) z) => (bounded_complex_number_property_holds_root_norm_and_integrality _ z a).2.2.2.2.1
  generalize (A 2 R).factorial = m at m1 double_poly_map li
  have tail_span : ∀ φ : K →+* ℂ, 1 < ‖φ (1 - m * ⟨ζ, val_D_L⟩)‖ := fun φ => by
    obtain ⟨σ, e⟩ := (property_N K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1 φ
    have := (bounded_complex_number_property_holds_root_norm_and_integrality _ _ ((bounded_complex_number_property_holds_root_norm_and_integrality _ ζ integer_matrix_one).2.2.2.1 σ)).2.1 ((map_ne_zero σ).2 z0)
    have l := norm_sub_norm_le (m * σ ζ) 1
    rw [norm_mul, norm_natCast, norm_one, norm_sub_rev] at l
    rw [map_sub, map_mul, map_one, map_natCast, show φ ⟨ζ, val_D_L⟩ = σ ζ from (e ⟨ζ, val_D_L⟩).symm]
    nlinarith [mul_le_mul_of_nonneg_right (show (3 * ((A 1 R : ℕ) + 1) : ℝ) ≤ m by exact_mod_cast m1) (norm_nonneg (σ ζ))]
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := valuation_subring_from_prime_ideal_valuation_galois_descent tail_span
  have k : vanishing_ideal_cone_geometry (A 4 R) (1 - m * ζ) := by
    simpa [sub_eq_add_neg] using linear_combination_of_evaluations (b 3) (tower_additivity 1 3 R) (t := -m) (alpha_k_is_integer (c := 1) (Int.ofNat_le.2 (le_trans (by norm_num) (b 3)))
      (le_trans (by norm_num) (b 3))) (elem_pred_monotone integer_matrix_one (ackermann_level_ordering (by norm_num) R)) (by simpa using double_poly_map)
  obtain ⟨g, g', l, l1, e, e', u, n⟩ := fiber_norm_scaling c property_N gp scaling_factor_is_one_and_matrix_factorization period_domain_implies_product_expansion (a := 1 - m * ζ) (O := O) (1 - m * ⟨ζ, val_D_L⟩ : K).2
    (norm_pos_iff.1 (one_pos.trans (tail_span (algebraMap K ℂ)))) one_le_I_one fun σ ⟨τ, t1, t2⟩ => by
      have a : vanishing_ideal_cone_geometry (A 2 R) (ζ - σ ζ) := by
        simpa [sub_eq_add_neg] using linear_combination_of_evaluations (b 1) (tower_additivity 1 1 R) (t := -1) integer_matrix_one ((bounded_complex_number_property_holds_root_norm_and_integrality _ ζ integer_matrix_one).2.2.2.1 σ) (Int.ofNat_le.2 (le_trans (by norm_num) (b 1)))
      rw [map_sub, map_mul, map_one, map_natCast]
      exact lift_mul_invariance one_le_I_one (one_le_two_pow_nat _ (isIntegral_natCast m)) (one_le_two_pow_nat _ total_scale) (fun q => t1 (AlgEquiv.coe_algHom_injective
        (IntermediateField.algHom_ext_of_eq_adjoin ℚ power_p_minus_one_in_closure.symm fun x w => Subtype.ext ((t2 _).symm.trans
          (show σ x = x by rw [show x = ζ from w]; exact (sub_eq_zero.1 q).symm))))) (one_le_two_pow_nat _ (li _ a)) (one_le_two_pow_nat _ (li _ (bounded_complex_number_property_holds_root_norm_and_integrality _ _ a).2.2.1))
  have sz := fun a (k : vanishing_ideal_cone_geometry (A 4 R) a) g e => degree_bound_structure_monotone_in_ring (size (contracted_sum_monotone_in_ring s (bound_A_monotone 4 R)) (coordinate_integrality_monotone_in_ring h (bound_A_monotone 4 R)) k (g := g) (l := l)
    (l1.trans (four_vector_interleave.1.trans (ackermann_level_ordering (by norm_num) R))) e) ((tower_additivity 2 4 R).trans_le (ackermann_level_ordering (k := 20) (by norm_num) R))
  exact ⟨g * g, sz _ (bounded_complex_number_property_holds_root_norm_and_integrality _ _ k).2.2.1 g e, u ▸ sz _ k g' e', n⟩
end

end fast_growing_bounds_algebraic.irreducible_triple_structure.polynomial_function_degree_bounds
