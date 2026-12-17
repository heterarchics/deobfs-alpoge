import Proofs.growth_function_iteration
import Proofs.stable_lattice_existence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
open almost_complex_lattice_automorphic.matrix_factorization_inductive (algebraic_conditions algebraic_structure_data_centralizer_adjoin_approximation entries_in_ring digit_weighted_with_piecewise_gamma linear_map_lift trace_sequence good_tuple_structure_polynomial_representation_and_determinant_solvers main_structure_valuation_subgroup_factorization kl_pair_conditions OpSubgroupStructure type_one_condition local_data_structure_p_adic_valuation_galois_2)
open almost_complex_lattice_automorphic.W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
open fast_growing_bounds_algebraic (growth_param_conditions neighborhood_structure vanishing_ideal_cone_geometry)
open fast_growing_bounds_algebraic.basis_existence_decomposition (vector_weight_support TransferData bounded_coefficient_growth bounded_by_power_of_scheme integral_basis_change bounded_quadratic_form_condition_main_reduction_assembly separable_property algebraic_element_preserved_forward height_dot_product height_sub_basis_existence_decomposition matrix_vec_mult_preserves_integer_entries k_leq_R_bound iterate_preserves_bound up diag_bound_mono property_iff)

section
variable {n r : ℕ} {L : structure_alt_jac n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem principal_element_conditions.normed_algebra_instance_from_ultrametric {e f : Fin r → vec_2 n ℂ} {c : Fin r → ℂ} (t : principal_element_conditions L E A e f c) (cm : matrix_entrywise_bounded_analytic E) (eval_shift_hom : finite_type_cartan_matrix A ∧ 0 < r) (F : good_eta_pair L E e f)
    {J : vec_2 n ℝ} {μ : fixed_weight_structure → Fin r → ℤ} (h : ∀ σ i, B L (unit_conjugate J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : nat_le_mul_class n}
    (s : Lie.Sub L (cons_bit U)) (m : ∀ σ i, S σ (e i) ∈ cons_bit U) (g : ∀ W, (∀ σ, ∀ x ∈ vanishing_propagation L e f, S σ x ∈ W) → cons_bit U ≤ W) :
    ∃ P : root_data_structure L J E A U, P.normalization_structure ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  refine ⟨⟨e, f, c, μ, eval_shift_hom, fun i => ⟨t.e0 i, fun k => ⟨t.spectral_sum_mul_e i k, t.auxiliary_complex_matrix_G_result i k⟩, t.property_embedding_monotone_in_R i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.eval_shifted i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => symmetry_maps_minimal_into_sub w.1 (fun i => ⟨w.2 σ i, by
      rw [t.bounded_moment_condition]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W w_of_EE_identity w_of_WEx_identity σ i j => (F σ).elim
    (fun p => minimal_lie_sub_is_least w_of_EE_identity w_of_WEx_identity (minimal_lie_sub_closed_under_B (t.S_sigma_preserves_span_e_f cm p (e_i_in_minimal_lie_sub i)) (e_i_in_minimal_lie_sub j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : transcendental_witness E σ (.refl ℂ)
  · rcases transcendental_witness.iterate_R_ge_two cm p.symm with k | k
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).congr k]; exact t.h_lift_zmod i j
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).conj k, show S matrix_conjugate (S (.refl ℂ) (B L (e i) (f i))) = _ from t.coprimality_of_Z_up i, map_neg, LinearMap.neg_apply,
        t.h_lift_zmod, neg_zero]
  · exact t.mapped_G_satisfies_condition F p (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)) (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub j) (f_i_in_minimal_lie_sub j))
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {J : vec_2 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : fixed_weight_structure → ι → ℤ}
  {𝔪 h_move_result : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)} {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι} {Φ G : ℕ → ℕ} {N : ℕ}
section
variable (R : algebraic_conditions D J E h ν 𝔪 ρ) (ln : bounded_coefficient_growth Φ) (b₀ : growth_param_conditions N) (c₀ : D.n ≤ N) (s₀ : ∀ k, fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds N (ρ (Pi.single k 1)))
include R ln b₀ c₀ s₀
theorem phi_membership_transfer {x : vec_2 D.n ℂ} (a : x ∈ morphism_data_spectral_diophantine_framework E ρ) (v : fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds N (ρ x)) : vector_weight_support (Φ N) x := by
  let M : Matrix ({σ : fixed_weight_structure // σ = .refl ℂ ∨ ¬ transcendental_witness E σ (.refl ℂ)} × ι × ι) (Fin D.n) ℂ :=
    of fun l k => l.1.1.symm (ρ (Pi.single k 1) l.2.1 l.2.2)
  have e : ∀ y l, (M *ᵥ y) l = l.1.1.symm (ρ (S l.1.1 y) l.2.1 l.2.2) := fun y l => by
    rw [rho_linear_expansion, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_comm]
    exact congrArg (· * _) (l.1.1.symm_apply_apply _).symm
  have e2_matrix_product : vector_weight_support N (M *ᵥ x) := fun ⟨⟨σ, p⟩, i, j⟩ => by
    rw [e]
    show vanishing_ideal_cone_geometry N (σ.symm (ρ (S σ x) i j))
    rcases p with rfl | p
    · exact v i j
    · rw [(mem_annihilator_submodule_iff.1 a σ).resolve_left p, Matrix.zero_apply, map_zero]
      exact fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b₀)
  obtain ⟨y, u, t, -⟩ := ((ln N _ _ M _ ⊤ b₀ ((Fintype.card_fin _).trans_le c₀) (fun l k => algebraic_element_preserved_forward l.1.1.symm.toRingHom (s₀ k _ _)) e2_matrix_product).1
    fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  have k : ∀ σ : fixed_weight_structure, σ = .refl ℂ ∨ ¬ transcendental_witness E σ (.refl ℂ) → ρ (S σ y) = ρ (S σ x) := fun σ p => Matrix.ext fun i j =>
    σ.symm.injective ((e y (⟨σ, p⟩, i, j)).symm.trans ((congrFun u _).trans (e x _)))
  exact rho_injective_on_annihilator R (mem_annihilator_submodule_iff.2 fun σ => (em _).imp_right fun p => (k σ (.inr p)).trans ((mem_annihilator_submodule_iff.1 a σ).resolve_left p)) a (k _ (.inl rfl)) ▸ t
theorem exists_symmetric_polarization (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (le : h_move_result ≤ 𝔪) {N₀ : ℕ} (combined_gauge_map : TransferData N₀ E h ν h_move_result) (l : N₀ ≤ N) : ∃ (V : nat_le_mul_class D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : root_data_structure D.L J E A V), P.normalization_structure ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ cons_bit V ↔ ∀ σ, ρ (S σ v) ∈ h_move_result) ∧ (∀ x ∈ morphism_data_spectral_diophantine_framework E ρ, ρ x ∈ h_move_result → x ∈ cons_bit V) ∧
      ∀ i, vector_weight_support (Φ N) (P.e i) ∧ vector_weight_support (Φ N) (P.f i) := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g_at_base, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, ⟨main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication⟩, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := combined_gauge_map
  choose x x1 c0_prime_bound using fun i => rho_surjective_on_m R (le (secondary_hypotheses_implication i).1)
  choose y one_le_y_x y2 using fun i => rho_surjective_on_m R (le (secondary_hypotheses_implication i).2)
  have t : principal_element_conditions D.L E A x y c := ⟨fun i => (existence_bound_lie_auxiliary i).1, fun i z => (existence_bound_lie_auxiliary i).2.1 (by rw [← c0_prime_bound, z, map_zero]),
    fun i => range_implies R a2 (x1 i) (by rw [c0_prime_bound]; exact (existence_bound_lie_auxiliary i).2.2.1), fun i => range_implies R a2 (one_le_y_x i) (by rw [y2]; exact fun p q => (existence_bound_lie_auxiliary i).2.2.1 q p),
    fun i => rho_injective_on_annihilator R (annihilator_submodule_closed_under_S in_E (x1 i)) (Submodule.smul_mem _ _ (one_le_y_x i)) (rho_shift_from_conjugate_relation R (by
      rw [map_smul, c0_prime_bound, y2, mul_smul_comm]; exact (existence_bound_lie_auxiliary i).2.2.2.1)),
    fun i j => rho_injective_on_annihilator R (annihilator_submodule_closed_under_bracket R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [rho_of_bracket R, rho_of_bracket R, map_smul, c0_prime_bound, c0_prime_bound, y2, Int.cast_smul_eq_zsmul]; exact ((existence_bound_lie_auxiliary i).2.2.2.2.2 j).2),
    fun i j d => rho_injective_on_annihilator R (annihilator_submodule_closed_under_bracket R _ (one_le_y_x j)) (zero_mem _) (by rw [rho_of_bracket R, c0_prime_bound, y2, (((existence_bound_lie_auxiliary i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ transcendental_witness E σ (.refl ℂ) → ∀ u ∈ morphism_data_spectral_diophantine_framework E ρ, ∀ v ∈ morphism_data_spectral_diophantine_framework E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    rho_injective_on_annihilator R (annihilator_submodule_closed_under_bracket R _ b) (zero_mem _) (by rw [rho_of_bracket R, (mem_annihilator_submodule_iff.1 a σ).resolve_left p]; simp)
  have block_extract_lower_right : Lie.Sub D.L (h_move_result.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [commutator_x, R.lie]; exact main_hypotheses_implication_lie_lattice_entry_bounds _ a _ b)
  have w_of_EE_identity : vanishing_propagation D.L x y ≤ morphism_data_spectral_diophantine_framework E ρ := minimal_lie_sub_is_least (fun u _ v b => annihilator_submodule_closed_under_bracket R u b) fun i => ⟨x1 i, one_le_y_x i⟩
  have w_of_WEx_identity : vanishing_propagation D.L x y ≤ h_move_result.comap ρ := minimal_lie_sub_is_least block_extract_lower_right fun i => ⟨Submodule.mem_comap.2 (by rw [c0_prime_bound]; exact (secondary_hypotheses_implication i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (secondary_hypotheses_implication i).2)⟩
  have W_cubed_zero : ∀ u ∈ morphism_data_spectral_diophantine_framework E ρ, ρ u ∈ h_move_result → u ∈ vanishing_propagation D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain (a := (vanishing_propagation D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, minimal_lie_sub_closed_under_B a b, rho_of_bracket R u v⟩, fun i => ⟨⟨_, e_i_in_minimal_lie_sub i, c0_prime_bound i⟩, _, f_i_in_minimal_lie_sub i, y2 i⟩⟩ b
    rwa [← rho_injective_on_annihilator R (w_of_EE_identity c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : fixed_weight_structure, (h_move_result.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ h_move_result := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := gcd_in_span_bound a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have W_Ex_zero_if_EE_eigen : ∀ u ∈ vanishing_propagation D.L x y, u ∈ cons_bit V := fun u a => (mv u).2 fun σ => (mem_annihilator_submodule_iff.1 (w_of_EE_identity a) σ).elim (fun p => w_of_WEx_identity (t.S_sigma_preserves_span_e_f cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl, rfl, rfl⟩ := t.normed_algebra_instance_from_ultrametric cm ⟨⟨t.two, fun i j d => (((existence_bound_lie_auxiliary i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, analytic_zeta_polynomial_dependence_result⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (one_le_y_x j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← s_symm_inverse_left σ (unit_conjugate J), ← s_preserves_b, rho_injective_on_annihilator R (annihilator_submodule_closed_under_bracket R (S σ.symm (unit_conjugate J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.eigenvalue_equation_for_P_e σ _).trans (by
        rw [map_smul, c0_prime_bound, (existence_bound_lie_auxiliary i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), s_smul_compat, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => comap_lie_sub_of_symmetry block_extract_lower_right σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => linear_map_preserves_set σ _ (W_Ex_zero_if_EE_eigen _ (e_i_in_minimal_lie_sub i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := finite_transversal_decomposition R
      choose u u1 double_submodule_via_product using fun σ : fixed_weight_structure => rho_surjective_on_m R (R.ran (S σ.symm v))
      rw [exists_ring_hom_R_to_H R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (W_cubed_zero _ (u1 σ) (by rw [double_submodule_via_product]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := rho_zero_implies_shifted_zero R p (x := S σ.symm v - u σ) (by rw [map_sub, double_submodule_via_product, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← s_composition τ σ, s_symm_inverse_left] at this
  exact ⟨V, r, A, P, p1, g2, g1, integer_null_vector_existence_result, mv, fun u a b => W_Ex_zero_if_EE_eigen u (W_cubed_zero u a b), fun i =>
    ⟨phi_membership_transfer R ln b₀ c₀ s₀ (x1 i) (c0_prime_bound i ▸ (g_at_base i).mono l), phi_membership_transfer R ln b₀ c₀ s₀ (one_le_y_x i) (y2 i ▸ fun p q => (g_at_base i).mono l q p)⟩⟩
end

def intertwining_data_cone_pullback_descent (J : vec_2 D.n ℝ) (V : nat_le_mul_class D.n) (H : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D.n) (Fin H.n) ℚ) : Prop := ad D.L ℝ (J - map_to_real_x α *ᵥ H.y₀) * map_to_real_x α = 0 ∧
  Function.Injective (map_ofReal_formula α).mulVec ∧ (∀ x y, map_ofReal_formula α *ᵥ B H.L x y = B D.L (map_ofReal_formula α *ᵥ x) (map_ofReal_formula α *ᵥ y)) ∧
    (∀ y, map_ofReal_formula α *ᵥ B H.L (unit_conjugate H.y₀) y = B D.L (unit_conjugate J) (map_ofReal_formula α *ᵥ y)) ∧ ∀ v, v ∈ cons_bit V ↔ ∃ x, map_ofReal_formula α *ᵥ x = v
section
variable {V : nat_le_mul_class D.n} {H H' : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem int_matrix_cast_identities {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℤ) : complex_exponential_at_rational φ = map_ofReal_formula (φ.map Int.cast) ∧ delta_to_real_matrix φ = map_to_real_x (φ.map Int.cast) :=
  ⟨Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
theorem bounded_approximation_holds_transfer_approximation {r A} (left_kernel_of_one_minus_eps : J ∈ special_mu_set D.L) (P : root_data_structure D.L J E (r := r) A V) : ∃ H α, intertwining_data_cone_pullback_descent J V H α := by
  obtain ⟨m, L', φ, J', h', ⟨-, z, -⟩, k⟩ := lattice_reduction_main_polarization_weight_structure left_kernel_of_one_minus_eps P
  rw [(int_matrix_cast_identities φ).1] at k
  rw [(int_matrix_cast_identities φ).2] at z
  exact ⟨⟨m, L', J', h'⟩, _, z, k⟩
theorem rank_in_subset (inj : Function.Injective (map_ofReal_formula α).mulVec) : α.rank = H.n :=
  (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => map_q_matrix_injective (inj ((commutes_with_scalar_mult_polarization_weight_structure_2 α x).symm.trans
    ((congrArg le_pow_base_bound e).trans (commutes_with_scalar_mult_polarization_weight_structure_2 α y))))).trans (Module.finrank_fin_fun ℚ)
theorem log_house (hm : ∀ x y, map_ofReal_formula α *ᵥ B H.L x y = B D.L (map_ofReal_formula α *ᵥ x) (map_ofReal_formula α *ᵥ y)) (x) : α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α :=
  ext_iff_mulVec.2 fun y => map_q_matrix_injective (by simp only [← mulVec_mulVec, rational_ad_mul_compat_complex, commutes_with_scalar_mult_polarization_weight_structure_2 α, hm])
theorem intertwining_data_cone_pullback_descent.height_range_card (e : intertwining_data_cone_pullback_descent J V H α) : LinearMap.range α.mulVecLin = V := by
  refine Submodule.ext fun x => ⟨fun ⟨y, a⟩ => coe_mem_real_span_iff.1 (maps_into_submodule.1 ((e.2.2.2.2 _).2 ⟨le_pow_base_bound y, (commutes_with_scalar_mult_polarization_weight_structure_2 α y).symm.trans (congrArg le_pow_base_bound a)⟩)),
    fun a => coe_mem_real_span_iff.1 (maps_into_submodule.1 ?_)⟩
  obtain ⟨w, b⟩ := (e.2.2.2.2 _).1 (maps_into_submodule.2 (coe_mem_real_span a))
  rw [← b]
  refine lie_algebra_galois_descent.2 fun f => ⟨f ∘ w, funext fun i => ?_⟩
  show ∑ j, α i j * f (w j) = f (∑ j, (α i j : ℂ) * w j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((congrArg f (Rat.smul_def (α i j) (w j)).symm).trans (f.map_smul _ _)).symm
theorem intertwining_data_cone_pullback_descent.co_exp_ad_eq_xi (e : intertwining_data_cone_pullback_descent J V H α) {β : Matrix (Fin H.n) (Fin H'.n) ℚ} {β' : Matrix (Fin H'.n) (Fin H.n) ℚ} (i : H'.matroid_isomorphism H β) (u : β * β' = 1)
    (v : β' * β = 1) (w : integrality_conditions_main β H'.y₀ = H.y₀) : intertwining_data_cone_pullback_descent J V H' (α * β) := by
  obtain ⟨z, inj, hm, hj, t_is_divisible_by_p⟩ := e
  have mm : ∀ {a b c} (s : Matrix (Fin a) (Fin b) ℚ) (t : Matrix (Fin b) (Fin c) ℚ) x, map_ofReal_formula (s * t) *ᵥ x = map_ofReal_formula s *ᵥ map_ofReal_formula t *ᵥ x := fun s t x =>
    (congrArg (· *ᵥ x) (Top.U.matrix_map_rat_cast_mul (R := ℂ) s t)).trans (mulVec_mulVec _ _ _).symm
  have o : ∀ {a} x, map_ofReal_formula (1 : sq_matrix a ℚ) *ᵥ x = x := fun x => (congrArg (· *ᵥ x) (Top.U.matrix_map_rat_cast_one (R := ℂ))).trans (one_mulVec x)
  have hβ : ∀ x y, map_ofReal_formula β *ᵥ B H'.L x y = B H.L (map_ofReal_formula β *ᵥ x) (map_ofReal_formula β *ᵥ y) := (Top.U.intertwines_ad.bounded_of_le ℂ i.2.2.1).commutator_x
  refine ⟨?_, fun x y k => ?_, fun x y => by rw [mm, mm, mm, hβ, hm], fun y => by rw [mm, mm, hβ, ← map_mulVec_2, w, hj],
    fun x => (t_is_divisible_by_p x).trans ⟨fun ⟨y, k⟩ => ⟨map_ofReal_formula β' *ᵥ y, by rw [← mm, Matrix.mul_assoc, u, Matrix.mul_one, k]⟩, fun ⟨y, k⟩ => ⟨_, (mm _ _ _).symm.trans k⟩⟩⟩
  · rw [rat_det_mul, ← mulVec_mulVec, show map_to_real_x β *ᵥ H'.y₀ = H.y₀ from w, ← Matrix.mul_assoc, z, Matrix.zero_mul]
  · rw [← o x, ← o y, ← v, mm, mm, inj ((mm _ _ _).symm.trans (k.trans (mm _ _ _)))]
end

theorem block_extract_lower_right (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hG : separable_property Φ G) (ln : bounded_coefficient_growth Φ) (pj : bounded_by_power_of_scheme Φ) (trace_zero_sl2_subalgebra : integral_basis_change Φ) : bounded_quadratic_form_condition_main_reduction_assembly G := by
  intro D J E ι _ _ h ν 𝔪 ρ R N h_move_result U t ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound⟩ l combined_gauge_map a i j f_preserves_bound
  have g := hG.1
  have b₀ := s1.1
  have left_kernel_of_one_minus_eps := X_mem_domain_of_L R.mem.1
  obtain ⟨V, r₀, A₀, P, -, -, -, -, mv, p_lifts_to_ring, sp⟩ := exists_symmetric_polarization R ln b₀ s1.2.1.1 iterated_ack_right_bound a2 l.submatrix_2.2.1 combined_gauge_map le_rfl
  obtain ⟨H₀, α₀, e₀⟩ := bounded_approximation_holds_transfer_approximation left_kernel_of_one_minus_eps P
  obtain ⟨H, β, β', φ, i_two_ge_one, -, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound, t1, t2, kappa_injective, -⟩ := trace_zero_sl2_subalgebra D H₀ (Φ^[2] N) α₀ J ((property_iff.1 s1).1.mono (up g N 0 2)) (rank_in_subset e₀.2.1) (log_house e₀.2.2.1)
    (e₀.height_range_card ▸ (pj D _ J E _ _ V P ((property_iff.1 s1).1.mono (up g N 0 1)) R.mem.1 R.mem.2.1 ⟨cancellation_mod_three.mono (up g N 0 1), sp⟩).2.2.1)
    (s2.mono (up g N 0 2)) e₀.1
  obtain ⟨z, inj, hm, hj, t_is_divisible_by_p⟩ := e₀.co_exp_ad_eq_xi i_two_ge_one iterate_three_eq_compose iterate_four_eq_compose choice_cubic_bound
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := int_matrix_cast_identities φ
  rw [kappa_injective] at matrix_right_inverse matrix_left_inverse
  generalize α₀ * β = α at *
  have three_p_pow_j_pos : H.y₀ ∈ affine_set H.L H.y₀ := mem_connectedComponentIn H.mem
  have R' : algebraic_conditions H H.y₀ E h ν h_move_result (ρ ∘ₗ (map_ofReal_formula α).mulVecLin) := ⟨⟨three_p_pow_j_pos, R.mem.2.1, l.submatrix_2.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (rho_of_bracket R _ _), fun k => E_implies R (x := map_ofReal_formula α *ᵥ Pi.single k 1) (by
      rw [← one_integral_extension_automorphism, ← commutes_with_scalar_mult_polarization_weight_structure_2]; exact preserves_polarization_weight_structure _), fun x => by have := anti_schur_for_representation R (map_ofReal_formula α *ᵥ x); rwa [S_commutes_with_scalar_mult] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (S_commutes_with_scalar_mult α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((t_is_divisible_by_p _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := rho_surjective_on_m R (l.submatrix_2.2.1 b)
      obtain ⟨x, rfl⟩ := (t_is_divisible_by_p x).1 (p_lifts_to_ring x c b)
      exact ⟨x, rfl, fun σ => (mem_annihilator_submodule_iff.1 c σ).imp_right (congrArg ρ (S_commutes_with_scalar_mult α σ x)).symm.trans⟩, fun σ x => by
      have := rho_of_bracket_symm_action R σ (map_ofReal_formula α *ᵥ S σ x)
      rwa [← hj, S_commutes_with_scalar_mult, S_commutes_with_scalar_mult, s_preserves_b, s_symm_inverse_right] at this⟩
  have sα : neighborhood_structure (Φ^[3] N) α := kappa_injective ▸ t2.map (Int.castRingHom ℚ)
  have h_vanishing_height : ∀ k, fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (Φ^[4] N) ((ρ ∘ₗ (map_ofReal_formula α).mulVecLin) (Pi.single k 1)) := fun k p q =>
    (rho_linear_expansion (ρ := ρ) (map_ofReal_formula α *ᵥ Pi.single k 1) p q).symm ▸ height_dot_product g (iterate_preserves_bound g b₀ 3) ((Finset.card_fin _).trans_le (s1.2.1.1.trans (up g N 0 3)))
      (fun u => mulVec_single_one (map_ofReal_formula α) k ▸ algebraic_element_preserved_forward (Rat.castHom ℂ) (sα u k)) fun u => (iterated_ack_right_bound u).mono (up g N 0 3) p q
  obtain ⟨V', r, A, P', p1, p2, two_pow_le_ack_three, ⟨σ₀, pow_four_le_two_pow⟩, h_exists_32, -, derivation_expansion⟩ :=
    exists_symmetric_polarization R' ln (iterate_preserves_bound g b₀ 4) (t1.2.1.1.trans (up g N 3 4)) h_vanishing_height a2 le_rfl combined_gauge_map (up g N 0 4)
  obtain rfl : V' = ⊤ := eq_top_iff.2 fun x _ => coe_mem_real_span_iff.1 (maps_into_submodule.1 ((h_exists_32 _).2 fun σ => R'.ran _))
  obtain ⟨q, q0, hq⟩ := growth_factor_growth_sequence_moments P' (φ := φ) (matrix_right_inverse ▸ inj) (matrix_right_inverse ▸ hm)
  rw [matrix_left_inverse] at hq
  have im := at_J0_eq_one left_kernel_of_one_minus_eps H.mem (Φ := map_to_real_x α) (fun x y e => real_embed_injective (inj ((map_mulVec_2 α x).symm.trans ((congrArg unit_conjugate e).trans (map_mulVec_2 α y)))))
    (Top.U.intertwines_ad.bounded_of_le ℝ (log_house hm)) z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) (V := real_span_lie V) fun x =>
    ⟨fun b => ((t_is_divisible_by_p _).1 (maps_into_submodule.2 b)).elim fun w e => (exp_action_on_X (x := w) (inj (by rw [← S_commutes_with_scalar_mult, e, s_fixes_real]))).imp fun y f =>
      real_embed_injective ((map_mulVec_2 α y).trans (by rw [f, e])), fun ⟨y, e⟩ => maps_into_submodule.1 ((t_is_divisible_by_p _).2 ⟨unit_conjugate y, (map_mulVec_2 α y).symm.trans (congrArg unit_conjugate e)⟩)⟩
  have transformed_z := diag_bound_mono (hG.iterate_le_g_r N 3) t1
  have norm_estimate_quadratic_remainder := cancellation_mod_three.mono (hG.iterate_le_g_r N 0)
  have iterated_power_tower_bounded_height_finiteness : ∀ (ω : sq_matrix D.n ℚ) (ω' : sq_matrix H.n ℚ) (f : ℂ), (∀ x, ρ (map_ofReal_formula ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (map_ofReal_formula α *ᵥ map_ofReal_formula ω' *ᵥ x) = f • ρ (map_ofReal_formula α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => map_q_matrix_injective (exists_ring_hom_R_to_H R fun σ => by simp only [← mulVec_mulVec, commutes_with_scalar_mult_polarization_weight_structure_2, S_commutes_with_scalar_mult, b, c])
  have qs : ∀ {k} (q : ℚ) (x : vec_2 k ℂ), map_ofReal_formula (q • 1 : sq_matrix k ℚ) *ᵥ x = (q : ℂ) • x := fun q => linear_map_extension_from_reals (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (commutes_with_scalar_mult_polarization_weight_structure_2 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨H, α, J - integrality_conditions_main α H.y₀, H.y₀, ⟨⟨⟨⟨fun (b : H.y₀ = 0) => pow_four_le_two_pow (funext fun k => ?_), (Top.U.separating_polynomial_existence_for_L P' H.mem).2⟩,
    rank_in_subset inj, fun x => ⟨log_house hm x, by rw [← coe_matrix_vecMul_commute, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (coset_equals R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, transformed_z, fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (hG.iterate_le_g_r N 3) sα,
    vector_weight_support.mono (R := Φ (Φ^[4] N)) (hG.iterate_le_g_r N 5) fun u => height_sub_basis_existence_decomposition g (iterate_preserves_bound g b₀ 4) (s2.mono (up g N 0 4) u) (matrix_vec_mult_preserves_integer_entries g (iterate_preserves_bound g b₀ 3) ((Fintype.card_fin _).trans_le t1.2.1.1)
      (fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.map (Rat.castHom ℝ) sα) (property_iff.1 t1).2 u)⟩, add_sub_cancel _ _, ?_,
    ⟨transformed_z, H.y₀, three_p_pow_j_pos, E, r, A, P', R.mem.2.1, p1, p2, two_pow_le_ack_three, norm_estimate_quadratic_remainder, fun u => (derivation_expansion u).imp (.mono (hG.iterate_le_g_r N 5)) (.mono (hG.iterate_le_g_r N 5))⟩, R',
    transformed_z, (property_iff.1 transformed_z).2, norm_estimate_quadratic_remainder, existence_bound_nat_param.trans (hG.iterate_le_g_r N 0), fun k => (h_vanishing_height k).mono (hG.iterate_le_g_r N 4)⟩
  · refine integer_scalar_injective (x := S σ₀ (P'.e k)) ?_ (s_nonzero_preservation ((three_way_shifted_sum P').e0 k))
    rw [← eigenvalue_equation_for_P_e, show unit_conjugate H.y₀ = 0 from congrArg unit_conjugate b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (t_is_divisible_by_p v).1 b
    exact (t_is_divisible_by_p _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := self_adjoint_element_realizes_action R b
    exact (self_adjoint_in_E_is_integral R' a2 c d).imp fun ω' g => ⟨g.1, iterated_power_tower_bounded_height_finiteness ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := self_adjoint_element_realizes_action R' b
    exact (self_adjoint_in_E_is_integral R a2 c d).imp fun ω' g => ⟨g.1, iterated_power_tower_bounded_height_finiteness ω' ω f g.2 e⟩
  · simpa [mul_apply, transpose_relation, map_to_real_x, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := f_preserves_bound
    obtain ⟨f, c, d, e⟩ := self_adjoint_element_realizes_action R b
    obtain ⟨v, boolean_component_weight⟩ := rho_nonzero_on_v R'
    refine (self_adjoint_in_E_is_integral R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => map_q_matrix_injective (exists_ring_hom_R_to_H R fun σ => ?_))⟩
    have := g.2 (le_pow_base_bound v)
    rw [u, qs, map_smul] at this
    rw [commutes_with_scalar_mult_polarization_weight_structure_2, commutes_with_scalar_mult_polarization_weight_structure_2, S_commutes_with_scalar_mult, S_commutes_with_scalar_mult, e, qs, map_smul, smul_left_injective ℂ boolean_component_weight this]

end almost_complex_lattice_automorphic.LT.A
