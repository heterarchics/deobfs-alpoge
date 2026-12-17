import Proofs.cayley_transform_lie_algebra
import Proofs.anti_commutation_sigma_injectivity
import Proofs.block_diagonal_embedding
import Proofs.cartan_killing_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.M
open Matrix Complex almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top almost_complex_lattice_automorphic.Top.U almost_complex_lattice_automorphic.LT.M.structure_lt_m
open scoped ComplexOrder
variable {n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : filtration_structure_filtration_weight_decomposition} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem existence_of_matrix_algebra_with_centralizer (P : root_data_structure L J E A ⊤) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E) (ad_orthogonality : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ R : structure_lt_m L J E s,
      (∀ x, R.ρ x = 0 ↔ ∀ i, commutator_x L ℂ x (P.e i) = 0 ∧ commutator_x L ℂ x (P.f i) = 0) ∧
        ∀ M, (∀ x, M * R.ρ x = R.ρ x * M) → ∃ w : ℂ, M = w • 1 := by
  have : LieAlgebra.IsKilling ℂ (G L) := membership_implies_lie_property L ℂ left_kernel_of_one_minus_eps
  obtain ⟨ϖ, ⟨w_is_grade_zero, w⟩, iterated_power_tower_bounded_height_finiteness⟩ := ad_orthogonality
  have d := nonsingular_implies_nonzero_det P.eval_shift_hom.1
  have t := P.eval_shift_hom.1.two
  obtain ⟨s, a, zeta_norm_bounds, extract_witness_from_existential_bounded_field_degree_framework⟩ := orbit_pair_finite d w
  have r' := shift_matrices_form_representation t P.eval_shift_hom.1.neg zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework
  have top := bounded_commuting_family.top P left_kernel_of_one_minus_eps cm
  obtain ⟨sf, nat_literal_bound⟩ : _ ∧ projection_pair_data (L := G L) A P.e P.f := bounded_commuting_family.nat_literal_bound P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := nat_literal_bound.lie_rep_extension_with_vanishing d t ne r' shift_matrix_hermitian_eq_transpose top
  have o := (a 0).2 .z
  have ne' : ∀ i, intertwining_data_cone_pullback_descent s i ≠ 0 := fun i => (P.eval_shift_hom.1.con {i | intertwining_data_cone_pullback_descent s i ≠ 0} ((Function.ne_iff.1 w_is_grade_zero).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (shift_matrix_commutator_diagonal t zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have E_in_algebra : ∀ i p q, intertwining_data_cone_pullback_descent s i p q ∈ E := fun i p q => by rw [intertwining_data_cone_pullback_descent, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have scalar_form_under_central_commutation : ∀ M, (∀ x, M * ρ x = ρ x * M) → ∃ w : ℂ, M = w • 1 := fun M u => by
    obtain ⟨e, k⟩ := commutant_diagonal_integer_matrix d t zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework (M := M) fun i => ⟨by rw [← (val i).1]; exact u _, by rw [← (val i).2]; exact u _⟩
    have y : ∀ m (b : weight_lattice_closure A ϖ m), M.diag ⟨m, (a m).2 b⟩ = M.diag ⟨0, o⟩ := fun m b => by
      induction b with
      | z => rfl
      | s m i b ih => exact (k ⟨m, (a m).2 b⟩ i).trans ih
    exact ⟨M.diag ⟨0, o⟩, e.trans ((congrArg diagonal (funext fun m : s => y m ((a m).1 m.2))).trans (smul_one_eq_diagonal _).symm)⟩
  refine ⟨s, ⟨0, o⟩, ⟨ρ, _, lie, ad_trace_zero (L := G L) top lie val z, matrix_entry_in_integral_closure ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (E_in_algebra i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (E_in_algebra i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (bounded_commuting_family.c_i_in_E P cm i))) _, ?_⟩, ad_L_anticommutes_with (star_linear_map L) star_preserves_lie_bracket star_involutive_2 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => ad_trivial_kernel left_kernel_of_one_minus_eps (ext_of_mulVec_single fun l => (bounded_commuting_family.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, fun x => ⟨equiv_extension_pointwise_iff (L := G L) top lie val nat_literal_bound r' d t ne ne', z x⟩, scalar_form_under_central_commutation⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [commutator_x, twisted_discriminant, u, v, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : vec_2 n ℂ) := congrArg (fun w : vec_2 n ℂ => σ ∘ w)
      (equiv_extension_pointwise_iff (L := G L) top lie val nat_literal_bound r' d t ne ne' (b σ.symm) i).1
    rwa [star_commutes_with_ad_mul_vec, star_left_inverse, Q_times_opaque_zero_le_J] at this
  obtain ⟨q, hq⟩ := sup_of_scaled_elements (L := G L) (x := σ.symm ∘ unit_conjugate J) lie val z nat_literal_bound d (shift_matrix_commutator_diagonal t zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(eigenvector_transfer_under_star (P.eigenvalue_equation_for_P_e σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (eigenvector_transfer_under_star (bounded_commuting_family.unit_factor_of_two P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := integer_valued_function_range_two (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (iterated_power_tower_bounded_height_finiteness _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (bounded_commuting_family.reindexed_product_function P left_kernel_of_one_minus_eps cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((bounded_commuting_family.nat_literal_bound P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prod_neg_one_pow, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem structure_lt_m.block_diagonal_reindex_lie_representation_star (R : structure_lt_m L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ R' : structure_lt_m L J E τ, ∀ x, R'.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o ∧ (R'.ρ x = 0 ↔ R.ρ x = 0) := by
  obtain ⟨Φ, d, a, b, c⟩ := block_diagonal_algebra_embedding (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.matrix_eq_entrywise k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, fun x => ⟨d _, a _, fun u => (congrArg Φ u).trans (map_zero Φ)⟩⟩
  · have := congrArg Φ (R.ad_L_anticommutes_with x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.eigenvalue_equation_for_P_e σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem trace_zero_matrix_realization (R : structure_lt_m L J E (Fin (r + 1))) {e : Fin r → vec_2 n ℂ} (h : ∀ i, R.ρ (e i) = single i.castSucc i.succ 1 ∧ e i ∈ R.is_pull_family)
    {B} (t : trace B = 0) : ∃ x ∈ R.is_pull_family, R.ρ x = B := trace_zero_matrix_membership (R.is_pull_family.map R.ρ) (by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
  exact ⟨_, ad_preserves_special_submodule v x, R.lie x y⟩) (fun i => ⟨⟨_, (h i).2, (h i).1⟩, _, R.is_pull_family.smul_mem (-R.h i.succ / R.h i.castSucc)
    (star_preserves_special_submodule (h i).2), Matrix.ext fun p q => mul_left_cancel₀ (R.h_nonzero p) (by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm, R.sc_from_ack, (h i).1, single_apply, single_apply,
        if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, star_one, neg_one_mul, mul_neg, div_mul_cancel₀ _ (R.h_nonzero _), neg_neg, mul_one]
      · simp)⟩) t
theorem ad_invariant_top : lie_algebra_padic_definitions.embedding_with_submodule_structure := fun D E _ _ P cm z ad_orthogonality => by
  obtain ⟨s, a, R₀, proj_second_component, scalar_form_under_central_commutation⟩ := existence_of_matrix_algebra_with_centralizer P D.mem cm ad_orthogonality
  have := a.card_pos
  have := a.to_subtype
  obtain ⟨R, c⟩ := R₀.block_diagonal_reindex_lie_representation_star (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, bound_iterated, -, k_leq_R_bound, P', card_le_two_pow_T, R', -, k, -, e⟩ := R.trace_zero_sl2_subalgebra cm (by omega) z
  have q : ∀ b, ad D'.L ℂ b * lie_algebra_padic_definitions.le_pow_base_bound α = 0 ↔ ∀ x, ad D'.L ℂ b *ᵥ map_int_poly_to_rat ℂ α *ᵥ x = 0 := fun b => ext_iff_mulVec.trans
    (forall_congr' fun x => by rw [zero_mulVec, ← mulVec_mulVec]; rfl)
  have q' : ∀ (σ : ℂ ≃+* ℂ) b, ad D'.L ℂ b * lie_algebra_padic_definitions.le_pow_base_bound α = 0 → ad D'.L ℂ (σ ∘ b) * lie_algebra_padic_definitions.le_pow_base_bound α = 0 := fun σ b u => (q _).2 fun x => by
    rw [← star_left_inverse σ x, ← reindexed_product_function, ← star_commutes_with_ad_mul_vec, (q b).1 u, Q_times_opaque_zero_le_J]
  refine ⟨D', α, bound_iterated, k_leq_R_bound, ⟨⟨1, fun _ => _, fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨card_le_two_pow_T.1, cartan_matrix_positive_definite.1, by omega, card_le_two_pow_T.2⟩⟩⟩, separating_polynomial_existence_for_L P' D'.mem, fun σ =>
    ⟨LinearMap.ker (R'.filter_add_step σ), fun x y u => (R'.respects_commutator σ x y).trans (by rw [LinearMap.mem_ker.1 u, mul_zero, zero_mul, sub_zero]),
    fun x => ?_⟩, fun x u v => R'.inj x fun σ => commute_D_recovered_from_ev _ (fun x => (c x).1) scalar_form_under_central_commutation (fun y => sub_eq_zero.1 ?_) (fun B t w => ?_) (R'.tr _)⟩
  · have y : ∀ w, commutator_x D.L ℂ (σ.symm ∘ x) w = 0 ↔ commutator_x D.L ℂ x (σ ∘ w) = 0 := fun w => ⟨fun u => by
      rw [commutator_x, ← star_left_inverse σ x, ← star_commutes_with_ad_mul_vec, show _ *ᵥ w = 0 from u, Q_times_opaque_zero_le_J], fun u => by rw [commutator_x, ← star_right_inverse σ w, ← star_commutes_with_ad_mul_vec, show _ *ᵥ σ ∘ w = 0 from u, Q_times_opaque_zero_le_J]⟩
    rw [LinearMap.mem_ker, poly_from_coeffs_expand, show σ.symm ∘ (lie_algebra_padic_definitions.le_pow_base_bound α *ᵥ x) = _ from reindexed_product_function σ.symm x, k]
    exact (σ.mapMatrix.map_eq_zero_iff.trans ((c _).2.trans (proj_second_component _))).trans (forall_congr' fun i => and_congr (y _) (y _))
  · rw [← k, ← R'.lie, (q _).1 (q' σ x u), map_zero]
  · obtain ⟨b, m, rfl⟩ := trace_zero_matrix_realization R' e t
    rw [← sub_eq_zero, ← R'.lie, ← star_left_inverse σ b, ← star_commutes_with_ad_mul_vec, show _ *ᵥ σ.symm ∘ b = 0 from v _ (q' _ b ((q b).2 fun y => ?_)), Q_times_opaque_zero_le_J, map_zero]
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    exact rho_injective_on_special_submodule cm (ad_preserves_special_submodule m _) (zero_mem _) (by rw [R'.lie, k, w, sub_self, map_zero])
end almost_complex_lattice_automorphic.LT.M
