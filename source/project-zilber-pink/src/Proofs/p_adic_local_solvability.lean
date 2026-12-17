import Proofs.rational_matrix_lifting
import Proofs.matrix_modular_equivalence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.bounded_prime_existence
open Matrix Finset almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.A Complex
open transfer_structure_congruence (respects_quadratic_scaling reindex_family_via_equiv_structure_transfer_via_reindexing probability_x)
section
variable {n m : ℕ} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {L : structure_alt_jac n} {L' : structure_alt_jac m}
theorem matrix_eq_of_map_linear_eq {a b : vec_2 n R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b :=
  sub_eq_zero.1 (pad_index_with_zeros fun φ => _root_.funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem epsilon_lift_property (φ : R →ₗ[ℚ] ℚ) : φ ∘ (0 : vec_2 n R) = 0 := _root_.funext fun _ => map_zero φ
theorem adjoint_ring_homomorphism_compat (τ : R →+* R') {α : Matrix (Fin m) (Fin n) ℚ} {t t'} (h : ad L' R t' * mod_p_map R α = mod_p_map R α * ad L R t) :
    ad L' R' (τ ∘ t') * mod_p_map R' α = mod_p_map R' α * ad L R' (τ ∘ t) := by
  rw [← good_filter, ← good_filter, ← show (mod_p_map R α).map τ = mod_p_map R' α from Matrix.ext fun _ _ => map_ratCast τ _, ← Matrix.map_mul, h, Matrix.map_mul]
end
def good_matrix_product_closure : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) σ U α y y' (l : ℕ) [Fact l.Prime] (g : sq_matrix D.n ℚ_[l]) (g' : sq_matrix D'.n ℚ_[l]),
  respects_quadratic_scaling D D' U α y y' → has_real_valuation_class C y σ g → has_real_valuation_class C' y' σ g' → ∀ a ∈ closure_transfer_across_spans l U, g *ᵥ a ∈ closure_transfer_across_spans l U ∧ g' *ᵥ mod_p_map _ α *ᵥ a = mod_p_map _ α *ᵥ g *ᵥ a
theorem fixed_point_transfer (l_fixes_vector_c : transfer_structure_congruence.uniform_scaling_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (m0 : transfer_structure_congruence.galois_analytic_division_framework) (k : transfer_structure_congruence.K) (matrix_entry_bound_conjTranspose : transfer_structure_congruence.pair_zmod_function_space) (direct_sum_submodule_correspondence_instance : transfer_structure_congruence.direct_sum_submodule_correspondence) (pc : transfer_structure_congruence.expressible_by_small_circuit) : good_matrix_product_closure := by
  rintro D D' C C' σ U α y y' l _ g g' nat_literal_bound ⟨u, m, t⟩ ⟨u', m', t'⟩ a h
  obtain ⟨E, e, P, perm_cond_apply, fin_sum_inclusion, co⟩ := pc D D' C C'
  obtain ⟨G, to_onnf_abbrev⟩ := (direct_sum_submodule_correspondence_instance D D' E e perm_cond_apply).1 U α
  have c := transfer_structure_congruence.p_adic_density_averaging.stability_under_galois l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose co ((fin_sum_inclusion σ _ _ fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (u' N)).2 ⟨_, _, _, _, _, _, m, m', rfl, rfl,
    fun _ _ _ _ => by simp⟩) ((((direct_sum_submodule_correspondence_instance D D' E e perm_cond_apply).2.2 _ _ G to_onnf_abbrev).2.2 _ _).2 nat_literal_bound)
  have T : subsequence_convergence (fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (u' N)) (reindex_family_via_equiv_structure_transfer_via_reindexing e g g') := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · simpa [reindex_family_via_equiv_structure_transfer_via_reindexing] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j
    · simp [reindex_family_via_equiv_structure_transfer_via_reindexing]
    · simp [reindex_family_via_equiv_structure_transfer_via_reindexing]
    · simpa [reindex_family_via_equiv_structure_transfer_via_reindexing] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t' i) j
  have pp : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) a a', φ ∘ probability_x e a a' = probability_x e (φ ∘ a) (φ ∘ a') := fun φ a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [probability_x]
  have bp : ∀ a a', reindex_family_via_equiv_structure_transfer_via_reindexing e g g' *ᵥ probability_x e a a' = probability_x e (g *ᵥ a) (g' *ᵥ a') := fun a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [reindex_family_via_equiv_structure_transfer_via_reindexing, probability_x, mulVec, dotProduct, ← e.sum_comp]
  have q : ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ (g *ᵥ a) ∈ U ∧ φ ∘ (g' *ᵥ mod_p_map _ α *ᵥ a) = α *ᵥ (φ ∘ (g *ᵥ a)) := fun φ => by
    obtain ⟨x, hx, z⟩ := (to_onnf_abbrev _).1 (span_rational_characterization.1 (T.eval_shift_hom c (probability_x e a (mod_p_map _ α *ᵥ a)) (span_rational_characterization.2 fun φ =>
      (to_onnf_abbrev _).2 ⟨_, span_rational_characterization.1 h φ, by rw [pp, map_mulVec_rational_matrix]⟩)) φ)
    rw [bp, pp] at z
    obtain ⟨rfl, z⟩ := Sum.elim_eq_iff.1 (e.symm.surjective.injective_comp_right z)
    exact ⟨hx, z⟩
  exact ⟨span_rational_characterization.2 fun φ => (q φ).1, matrix_eq_of_map_linear_eq fun φ => (q φ).2.trans (map_mulVec_rational_matrix φ α _).symm⟩
def real_periodicity_property (S : zeta_measure_structure) : Prop := universal_property_over_primes S fun D x k _ _ P => D.matrix_entrywise_bounded_analytic x → bounded_coefficient_condition_bounded_growth_radical x (h_nonzero (S.C D) k x P)
theorem opaque_triple_implication (theta_log_map : p_adic_log_spectrum_bound) (t1 : ring_homomorphism_properties) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (fin : exists_torsion_bound) (h_mu_property : expressible_by_small_shifted_circuit.base_data_existence_prop) (M_of : transfer_structure_congruence.step_2_commutator_property) (en : Top.reduction_existence) (ln : good_matrix_product_closure) {S : zeta_measure_structure}
    (rc : subgroup_intersection_property S) : real_periodicity_property S := by
  intro D x k l _ P h c
  classical
  obtain ⟨D', α, z, U₀, p_lifts_to_ring, ⟨-, E, p, pa, -⟩, -⟩ := en D
  obtain ⟨⟨U, bounded_integrality_implies_subring, wronskian_growth_bound, hU⟩, s1⟩ := M_of D
  have X := c.1
  have X' := p_lifts_to_ring.mem x X
  have e0 : ad D'.L ℝ (map_to_real_x α *ᵥ x + z) * mod_p_map ℝ α = mod_p_map ℝ α * ad D.L ℝ x := by
    rw [ad_additive_adjoint_structure_constants, Matrix.add_mul, show ad D'.L ℝ z * mod_p_map ℝ α = 0 from p_lifts_to_ring.exists_commute.1, add_zero, intertwining_lift p_lifts_to_ring.lie]; rfl
  have lie : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by
    rw [mulVec_mulVec, p_lifts_to_ring.lie, ← mulVec_mulVec]
  obtain ⟨𝔱, mt, -⟩ := torus_extension_existence X (projection_satisfies_relation X).2.2 (trivial_kernel_implies_ordering c.2)
  obtain ⟨hecke_witness, mt', -⟩ := torus_extension_existence X' (U := D'.minimal_sub_object z ⊔ (D.minimal_sub_object x).map α.mulVecLin) (by
    rw [real_span_sup, span_map_eq_map_span, add_comm]
    exact Submodule.add_mem_sup (mem_real_span_sInf.2 fun _ h => h.2) ⟨x, (projection_satisfies_relation X).2.2, rfl⟩) (orthogonal_sup (trivial_kernel_implies_ordering p_lifts_to_ring.exists_commute.2) (by
      rintro _ ⟨a, p, rfl⟩
      refine mem_iff_ad_zero.2 ?_
      rintro _ ⟨b, q, rfl⟩
      exact (lie b a).symm.trans (by rw [mem_iff_ad_zero.1 (trivial_kernel_implies_ordering c.2 p) b q, mulVec_zero])) (sInf_le ⟨subset_of_avoidance_set, toR_mem_span_toR.2 fun φ => mem_iff_ad_zero.2 (by
        rintro _ ⟨a, -, rfl⟩
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, mulVecLin_apply, ← coe_matrix_vecMul_commute, mulVec_mulVec, p_lifts_to_ring.exists_commute.1, zero_mulVec, epsilon_lift_property, neg_zero])⟩))
  generalize map_to_real_x α *ᵥ x + z = x' at X' e0 mt'
  have e1 : ∀ a, ad D'.L ℝ x' *ᵥ int_to_rat_coe (α *ᵥ a) = map_to_real_x α *ᵥ ad D.L ℝ x *ᵥ int_to_rat_coe a := fun a => by
    rw [← coe_matrix_vecMul_commute, mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ _) e0
  obtain ⟨k', h', -⟩ := (h_mu_property D' (S.C D')).2 _ (mt_implies mt')
  obtain ⟨H1, H2⟩ := implies_local_solvability_and_orthogonality (mt_implies mt') (rc D' _ k' l P h' ⟨E, p, pa⟩ (mt_implies mt'))
  have cm : D.exists_commute U ≤ D.exists_commute (D.minimal_sub_object x) := fun a p => ((s1 x X).1 a).2 ((wronskian_growth_bound a).1 p x X)
  have col_dot_symm : ∀ a, ∃ u ∈ U, ∃ c ∈ D.exists_commute U, u + c = a := fun a => Submodule.mem_sup.1 (bounded_integrality_implies_subring.sup_eq_top.ge trivial)
  have height_zero_real : ∀ σ : fixed_weight_structure, ad D'.L ℂ (σ ∘ (I • unit_conjugate x')) * mod_p_map ℂ α = mod_p_map ℂ α * ad D.L ℂ (σ ∘ (I • unit_conjugate x)) := fun σ => adjoint_ring_homomorphism_compat (σ : ℂ →+* ℂ) (by
    rw [ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ (adjoint_ring_homomorphism_compat ofRealHom e0))
  have up : ∀ t' ∈ cons_bit (D'.minimal_sub_object x'), ∃ t ∈ cons_bit (D.minimal_sub_object x), ad D'.L ℂ t' * mod_p_map ℂ α = mod_p_map ℂ α * ad D.L ℂ t := fun t' q => by
    rw [map_compose_law mt'] at q
    induction q using Submodule.span_induction with
    | mem _ h => obtain ⟨σ, rfl⟩ := h; exact ⟨_, map_compose_law mt ▸ Submodule.subset_span ⟨σ, rfl⟩, height_zero_real σ⟩
    | zero => exact ⟨0, zero_mem _, by simp [ad_zero_simultaneous_diagonalization_lie]⟩
    | add _ _ _ _ p q =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := q
      exact ⟨a + b, add_mem a1 bound_iterated, by rw [ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, Matrix.add_mul, Matrix.mul_add, a2, k_leq_R_bound]⟩
    | smul r _ _ p =>
      obtain ⟨a, a1, a2⟩ := p
      exact ⟨r • a, Submodule.smul_mem _ r a1, by rw [ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul, Matrix.mul_smul, a2]⟩
  have proj_second_component : ∀ w, mod_p_map ℂ α *ᵥ w = 0 → w ∈ cons_bit (D.exists_commute U) := fun w q => lie_algebra_galois_descent.2 fun φ => (wronskian_growth_bound _).2 (p_lifts_to_ring.ker _ (by rw [← map_mulVec_rational_matrix, q, epsilon_lift_property]))
  have r1 : ∀ {σ g Y g' Y'}, TransferData (S.C D) x σ g Y → TransferData (S.C D') x' σ g' Y' → ad D'.L ℂ (P.j ∘ Y') * mod_p_map ℂ α = mod_p_map ℂ α * ad D.L ℂ (P.j ∘ Y) ∧
      P.j ∘ Y ∈ cons_bit (D.exists_commute (D.exists_commute U)) := fun {σ g Y g' Y'} r r' => by
    have matrix_right_inverse : ∀ a ∈ D.exists_commute U, ad D.L _ Y *ᵥ smul_linear_map _ a = 0 := fun a p => (digit_weighted_with_piecewise_gamma theta_log_map P r.2).map_complement (r.1.span_implies t1 a (cm p))
    refine ⟨adjoint_ring_homomorphism_compat P.j (ext_evaluation_commutes fun a => ?_), ring_hom_maps_span_to_complex _ (span_rational_characterization.2 fun φ => mem_iff_ad_zero.2 fun a p => by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← linear_form_commutes_adjugate, matrix_right_inverse a p, epsilon_lift_property, neg_zero])⟩
    obtain ⟨u, p, c, q, rfl⟩ := col_dot_symm a
    rw [← mulVec_mulVec, ← mulVec_mulVec, lift_additive_local_solvability_and_orthogonality, mulVec_add, mulVec_add, mulVec_add, matrix_right_inverse c q, add_zero, lift_matvec_compat α c,
      (digit_weighted_with_piecewise_gamma theta_log_map P r'.2).map_complement (r'.1.span_implies t1 _ ((((M_of D').2 x' X').1 _).2 ((e1 c).trans (by rw [(wronskian_growth_bound c).1 q x X, mulVec_zero])))), add_zero]
    exact ((digit_weighted_with_piecewise_gamma theta_log_map P r.2).int (digit_weighted_with_piecewise_gamma theta_log_map P r'.2) (ln D D' _ _ σ U α x x' l g g' ⟨(hU x X).1, X', fun a _ => ⟨fun b _ => lie a b, e1 a⟩⟩ r.1 r'.1)
      (Submodule.subset_span ⟨u, p, rfl⟩)).2
  have h_main_conjunction : h_nonzero (S.C D) k x P ≤ cons_bit (D.minimal_sub_object x) := both theta_log_map P opaque_implication_3 fin h h' fun σ g Y g' Y' r r' q => by
    obtain ⟨t, a, b⟩ := up _ (H1 q)
    obtain ⟨b', d⟩ := r1 r r'
    refine sub_eq_zero.1 (pad_index_with_zeros (v := P.j ∘ Y - t) fun φ => ad_trivial_kernel (L := D.L) D.mem (Matrix.ext_iff_mulVec.2 fun w => ?_)) ▸ a
    obtain ⟨u, p, c, q, rfl⟩ := col_dot_symm w
    have n := lie_algebra_galois_descent.1 (proj_second_component (ad D.L ℂ (P.j ∘ Y - t) *ᵥ smul_linear_map ℂ u) (by
      rw [mulVec_mulVec, ad_subtractive_simultaneous_diagonalization_lie, Matrix.mul_sub, ← b, b', sub_self, zero_mulVec])) φ
    rw [linear_form_commutes_adjugate] at n
    rw [mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie _ c, mem_iff_ad_zero.1 (lie_algebra_galois_descent.1 (sub_mem d (orthogonal_antitone (orthogonal_symmetry cm) a)) φ) c q, neg_zero, add_zero, zero_mulVec]
    refine Submodule.disjoint_def.1 bounded_integrality_implies_subring.disjoint _ ?_ n
    obtain ⟨u', p', c', q', e⟩ := col_dot_symm (φ ∘ (P.j ∘ Y - t))
    rw [← e, ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie c', mem_iff_ad_zero.1 q' u p, neg_zero, add_zero]
    exact (hU x X).1.1.2.1 _ p' _ p
  refine ⟨h_main_conjunction, fun ι _ m w ω a b => ?_⟩
  choose ω' hω using fun i => eigenfunctional_existence (L := D'.L) (mod_p_map ℂ α *ᵥ w i)
  have v1 : ∀ i, m i ≠ 0 → ∀ t ∈ cons_bit (D.minimal_sub_object x), ∀ t', ad D'.L ℂ t' * mod_p_map ℂ α = mod_p_map ℂ α * ad D.L ℂ t →
      ad D'.L ℂ t' *ᵥ mod_p_map ℂ α *ᵥ w i = ω i t • mod_p_map ℂ α *ᵥ w i := fun i n t p t' e => by
    rw [mulVec_mulVec, e, ← mulVec_mulVec, (a i n).2 t p, mulVec_smul]
  have key : ∀ t ∈ cons_bit (D.minimal_sub_object x), ∀ t', ad D'.L ℂ t' * mod_p_map ℂ α = mod_p_map ℂ α * ad D.L ℂ t →
      (∑ i, ((if mod_p_map ℂ α *ᵥ w i = 0 then 0 else m i : ℚ) : ℂ) • ω' i) t' = (∑ i, (m i : ℂ) • ω i) t := fun t p t' e => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases n : m i = 0
    · simp [n]
    split_ifs with s
    · simp [(smul_eq_zero.1 (((a i n).2 t p).symm.trans (ad_orthogonality_under_ordering cm p (proj_second_component _ s)))).resolve_right (a i n).1]
    · simp [hω i s t' _ (v1 i n t p t' e)]
  have := H2 ι _ _ ω' (fun i n => by
    have n := ite_ne_left_iff.1 n
    refine ⟨n.1, fun t' q => ?_⟩
    obtain ⟨t, p, e⟩ := up t' q
    rw [hω i n.1 t' _ (v1 i n.2.symm t p t' e), v1 i n.2.symm t p t' e])
    (both theta_log_map P opaque_implication_3 fin h' h fun σ g' Y' g Y r' r q => (key _ (h_main_conjunction q) _ (r1 r r').1).trans (b q))
  refine (map_compose_law mt).trans_le (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => ?_))
  exact (key _ (map_compose_law mt ▸ Submodule.subset_span ⟨σ, rfl⟩) _ (height_zero_real σ)).symm.trans (this (map_compose_law mt' ▸ Submodule.subset_span ⟨σ, rfl⟩))

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.bounded_prime_existence
