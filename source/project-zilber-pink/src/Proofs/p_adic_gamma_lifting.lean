import Proofs.integral_extn_automorphism
import Proofs.galois_wronskian_integrality
import Proofs.graded_algebra_evaluation
import Proofs.exponential_decay_covering
import Proofs.matrix_reduction_mod
import Proofs.p_adic_matrix_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open arithmetic_galois_representation_data.structure_equiv_lift (local_inclusion_map_is_injective_graded_algebra_evaluation_complex ev_eq_implies_f_eq_f rho_mul_graded_algebra_evaluation_complex ext_iota_commutes rho_invariant mul_reverses_order trace_power_mul_index graded_component_zero_of_algebra_map graded_map_ring_hom_compat graded_map_of_graded_component graded_map_coeff_is_graded)
namespace span_of_bilinear_pair
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ε : m.κ ≃ Fin (C.r 3)} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K}
  {ψ : W.F ≃+* T.F} {σ : ℂ ≃+* ℂ} {y y' x x' : vec_2 D.n ℝ} {u v : ℕ → sq_matrix D.n ℤ} {M : ℕ} {a b : W.F} {z w : ℂ}
theorem conditional_mid (m₀ : C.is_Galois_equivariant_pair σ y y' u) (mk : C.is_Galois_equivariant_pair σ x x' v) (l : chain_threshold_structure M) (c : congruent_mod_n M (v M) (u M)) {L : ℕ} (p : 0 < L) :
    ∃ γ ∈ D.tag_of M, ∃ w, C.is_Galois_equivariant_pair σ (multiplicative_action_instance γ x) x' w ∧ congruent_mod_n L (w L) (u L) := by
  obtain ⟨u', mu, valuation_prime_not_dvd⟩ := action_preserves_membership m₀
  obtain ⟨v', mv, inv_apply_2⟩ := action_preserves_membership mk
  have t := mul_pos l.1 p
  obtain ⟨x₁, w', h_remainder_12, c'⟩ := C_relation_eval_divisibility mu t (l.2.mul_right L) (C.wf _ _ _ _ mk).2.1
  obtain ⟨γ, eta2_over_eta3_cubed, rfl, h_left_kernel_2⟩ := two_relations_factor mv h_remainder_12
  obtain ⟨w, complement_wrt_subalgebra_sup, semiconj_submodule⟩ := action_preserves_membership h_remainder_12
  refine ⟨γ, mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 eta2_over_eta3_cubed).1, congruent_mod_N_iff_map_zmod.2 ?_⟩, w, complement_wrt_subalgebra_sup, congruent_mod_N_iff_map_zmod.2 ?_⟩
  · rw [← mul_one (r M γ.1), ← (inv_apply_2 M l.1).1, ← mul_assoc, ← map_mul, ← congruent_mod_N_iff_map_zmod.1 (h_left_kernel_2 M l.1), congruent_mod_N_iff_map_zmod.1 c,
      congruent_mod_N_iff_map_zmod.1 (teichmuller_downward h_remainder_12 mu t (dvd_mul_right M L) c'), (valuation_prime_not_dvd M l.1).1, map_one]
  · rw [← mul_one (r L (w L)), ← (valuation_prime_not_dvd L p).1, ← mul_assoc, ← congruent_mod_N_iff_map_zmod.1 (teichmuller_downward h_remainder_12 mu t (dvd_mul_left L M) c'), (semiconj_submodule L p).1, one_mul]
theorem uniqueness_matrix_modular_reduction_p_adic (h : W.set_indicator_representation y a z) (h' : W.set_indicator_representation y a w) : z = w := h.2.choose_spec.symm.trans h'.2.choose_spec
theorem aeval_sub_2 (h : W.set_indicator_representation y a z) (h' : W.set_indicator_representation y b w) : W.set_indicator_representation y (a - b) (z - w) := by
  obtain ⟨t, p, rfl⟩ := h
  obtain ⟨-, q, rfl⟩ := h'
  exact ⟨t, sub_mem p q, map_sub (W.ev y) ⟨a, p⟩ ⟨b, q⟩⟩
theorem invariant_characterization : a ∈ W.OpSubgroupStructure M ↔ ∀ γ ∈ D.tag_of M, W.π (map_int_to_rat γ.1) a = a := by
  simp only [arithmetic_data_bundle_integral_extension_automorphism.OpSubgroupStructure, Subring.mem_iInf]
  rfl
theorem mat_inverse_homomorphism (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm
theorem lift {Φ : T.R ≃+* T.R} (h : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ f)) : ∃ Ψ : W.F ≃+* W.F, ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)) := by
  have h' : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ.symm f) := fun j f d => by
    have := congrArg (·.coeff j) (graded_map_ring_hom_compat Φ.toRingHom h (Φ.symm f))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, graded_map_of_graded_component d, Polynomial.coeff_monomial_same,
      Polynomial.coeff_map] at this
    rw [(RingEquiv.symm_apply_eq _).2 this]
    exact graded_map_coeff_is_graded _ j
  refine lift_zmod_equidistribution_approximation (T.φ.comp ψ.toRingHom) (T.ext Φ) (fun a => ?_) fun a => ?_ <;>
    obtain ⟨j, f, g, relation_monotone_zero_level, dg, e⟩ := (T.range_characterization_of_embedding _).1 ⟨ψ a, rfl⟩
  · obtain ⟨b, q⟩ := (T.range_characterization_of_embedding _).2 ⟨j, _, _, h j f relation_monotone_zero_level, h j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ (ψ.symm b)) = T.ext Φ (T.φ (ψ a)) by rw [ψ.apply_symm_apply, q, e, map_div₀, ext_iota_commutes, ext_iota_commutes]⟩
  · obtain ⟨b, q⟩ := (T.range_characterization_of_embedding _).2 ⟨j, _, _, h' j f relation_monotone_zero_level, h' j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ a) = T.ext Φ (T.φ (ψ (ψ.symm b))) by
      rw [ψ.apply_symm_apply, q, e, map_div₀, ext_iota_commutes, ext_iota_commutes, Φ.apply_symm_apply, Φ.apply_symm_apply]⟩
variable (o) in
def scalar_multiple_existence_property (C : D.galois_descent_data_approximation_admissibility) (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (Φ : T.R ≃+* T.R) : Prop := ∀ N (A : Subgroup T.G), 0 < N →
  (∀ g, ∀ γ ∈ D.tag_of N, 1 * o.mat g = map_int_to_rat γ.1 * 1 → g ∈ A) → ∀ x x' v, C.is_Galois_equivariant_pair σ (transpose_2 1 (o.pr x)) (transpose_2 1 (o.pr x')) v →
    congruent_mod_n (3 * N) (v (3 * N)) (u (3 * N)) → ∃ s : ℂˣ, T.projector_pair_structure σ Φ A x (s • x')
variable (drop_prefix_x : auxiliary_data_weight_decomposition_proximity o m ε W ψ)
include drop_prefix_x
theorem invariant_fixed_under (h : a ∈ W.OpSubgroupStructure M) {G : T.G} {γ} (g : γ ∈ D.tag_of M) (e : o.mat G = map_int_to_rat γ.1) :
    T.ext (T.ρ G).toRingEquiv (T.φ (ψ a)) = T.φ (ψ a) := by
  have p := drop_prefix_x.pi G⁻¹ a
  rw [inv_inv, mat_inverse_homomorphism, e, is_unit_inverse, invariant_characterization.1 h _ (inv_mem g)] at p
  exact p.symm
variable {Φ : T.R ≃+* T.R} {Ψ : W.F ≃+* W.F} (m₀ : C.is_Galois_equivariant_pair σ y y' u) (hd : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ f)) (mv : scalar_multiple_existence_property o C σ u Φ)
  (hΨ : ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)))
include m₀ hd mv hΨ
theorem matrix_conjugate (l : chain_threshold_structure M) (h : a ∈ W.OpSubgroupStructure M) : W.compatible_data σ M (u M) a (Ψ a) := fun x x' v z mk c ev => by
  obtain ⟨X, rfl⟩ := o.im.1.ge ev.1
  obtain ⟨X', rfl⟩ := o.im.1.ge (C.wf _ _ _ _ mk).2.1
  obtain ⟨j, f, -, g, -, relation_monotone_zero_level, dg, g_at_base, e1, e2⟩ := (drop_prefix_x.ev X a z).1 ev
  obtain ⟨A₁, one_le_I_one, a1⟩ := T.cocycle_ray_open f
  obtain ⟨A₂, one_le_two_pow_nat, a2⟩ := T.cocycle_ray_open g
  obtain ⟨N, triangular_action_conditions, hN⟩ := (o.op _).1 ((T.up _ one_le_I_one).2.1 _ one_le_two_pow_nat)
  obtain ⟨γ, gl_int_to_matrix_R, w, complement_wrt_subalgebra_sup, matrix_to_complex⟩ := conditional_mid m₀ mk l c (mul_pos three_pos triangular_action_conditions)
  obtain ⟨G, hG⟩ := (o.inj.2 _).2 ⟨1, unit_for gl_int_to_matrix_R⟩
  obtain ⟨t, ht⟩ := mv N ((A₁ ⊓ A₂).comap (MulAut.conj G⁻¹).toMonoidHom) triangular_action_conditions (fun h δ good_dim e => by
    obtain ⟨δ', h_dim_eval, e'⟩ := conjugate_membership (M := N) (unit_for gl_int_to_matrix_R) (δ := δ) (by rwa [one_pow, mul_one])
    rw [one_mul, mul_one] at e
    exact hN (G⁻¹ * h * G⁻¹⁻¹) δ' h_dim_eval (by rw [inv_inv, map_mul, map_mul, e', mat_inverse_homomorphism, hG, e])) (G • X) X' w
      (by rwa [hom_identity_action, hom_identity_action, o.eqv, hG, hom_group_action_equiv]) matrix_to_complex
  have k : ∀ f, (∀ h ∈ A₁ ⊓ A₂, T.ρ h f = f) → T.ev (t • X') (Φ (T.ρ G f)) = σ (T.ev X f) := fun f hf => (ht _ fun h q => by
    conv_rhs => rw [← hf (G⁻¹ * h * G⁻¹⁻¹) q, ← rho_mul_graded_algebra_evaluation_complex, inv_inv, mul_assoc, mul_inv_cancel_left, rho_mul_graded_algebra_evaluation_complex]).trans (by rw [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action])
  have bot : ∀ f, f ∈ T.span_implies ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  rw [(o.im.2 X' (t • X')).2 ⟨t, rfl⟩]
  refine (drop_prefix_x.ev _ _ _).2 ⟨j, Φ (T.ρ G f), bot _, Φ (T.ρ G g), bot _, hd _ _ (rho_invariant relation_monotone_zero_level), hd _ _ (rho_invariant dg), ?_, ?_, ?_⟩
  · rw [k g fun h q => a2 h q.2]
    exact (map_ne_zero σ).2 g_at_base
  · have := congrArg (T.ext (T.ρ G).toRingEquiv) e1
    rw [map_mul, invariant_fixed_under drop_prefix_x h gl_int_to_matrix_R hG, ext_iota_commutes, ext_iota_commutes] at this
    rw [hΨ, ← ext_iota_commutes, ← ext_iota_commutes, ← map_mul]
    exact congrArg _ this
  · rw [k g fun h q => a2 h q.2, k f fun h q => a1 h q.1, ← map_mul, e2]
omit m₀ hd mv hΨ
theorem galois_descent (coefficient_true_branch : galois_analytic_division_framework.morphism_transfer_property) (l : chain_threshold_structure M) (h : a ∈ W.OpSubgroupStructure M) : ∃ A : Finset algebraic_closure_Q_in_C, ∀ {σ : ℂ ≃+* ℂ} {y y' u Φ} {Ψ : W.F ≃+* W.F},
    (∀ c ∈ A, σ c = c) → σ (C.ζ M) = C.ζ M → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) 1 → (∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ f)) → scalar_multiple_existence_property o C σ u Φ →
      (∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a))) → Ψ a = a := by
  classical
  obtain ⟨j, f₀, g₀, relation_monotone_zero_level, dg, e⟩ := (T.range_characterization_of_embedding _).1 ⟨ψ a, rfl⟩
  obtain rfl | g_at_base := eq_or_ne g₀ 0
  · rw [map_zero, div_zero, map_eq_zero, map_eq_zero] at e
    exact ⟨∅, fun _ _ _ _ _ _ _ => by rw [e, map_zero]⟩
  let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D.tag_of M, 1 * o.mat g = map_int_to_rat γ.1 * 1}, fun ⟨γ, p, q⟩ ⟨δ, p', q'⟩ => ⟨γ * δ, mul_mem p p', by
    rw [one_mul, mul_one] at *
    rw [map_mul, q, q', character_mul_homomorphism]⟩⟩, 1, one_mem _, by rw [map_one, Units.val_one, norm_one_integral_extension_automorphism]⟩, fun ⟨γ, p, q⟩ => ⟨γ⁻¹, inv_mem p, by
    rw [one_mul, mul_one] at *
    rw [mat_inverse_homomorphism, q, is_unit_inverse]⟩⟩
  obtain ⟨w, wt⟩ := (C.base M l.1 l.2).1.full
  obtain ⟨b, c, bound_iterated, k_leq_R_bound⟩ := coefficient_true_branch T D D o 1 C 3 m M w ⟨1, positive_d⟩ three_pos dvd_rfl drop_prefix_x.is.1 l.1 l.2 wt A fun _ => Iff.rfl
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wt.1.ne'
  obtain ⟨ι, _, G, ⟨i₀, hi⟩, n⟩ := m.norm (Polynomial.C g₀)
  have n0 := n 0
  simp only [Polynomial.map_C, ← map_prod, Polynomial.coeff_C_zero, Polynomial.C_inj, RingHom.coe_coe] at n0 hi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi] at n0
  have dp : ∀ t : Finset ι, ∃ J, T.cyclic_vector_property_cartan_subalgebra_spectral J (∏ i ∈ t, T.ρ (G i) g₀) := fun t => Finset.prod_induction _ (fun f => ∃ J, T.cyclic_vector_property_cartan_subalgebra_spectral J f)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, mul_reverses_order p q⟩) ⟨0, map_one (algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C T.R) ▸ graded_component_zero_of_algebra_map 1⟩ fun _ _ => ⟨j, rho_invariant dg⟩
  obtain ⟨J, exists_valuation_ratio_hom⟩ := dp (Finset.univ.erase i₀)
  have h0 : ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ (T.ρ _).injective).2 g_at_base
  generalize ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ = h₁ at n0 exists_valuation_ratio_hom h0
  have indicator_vec : ∀ f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.cyclic_vector_property_cartan_subalgebra_spectral (w.succ * (j + J)) (f * h₁ * (g₀ * h₁) ^ w) := fun f p =>
    (show j + J + (j + J) * w = w.succ * (j + J) by rw [Nat.succ_eq_add_one]; ring) ▸ mul_reverses_order (mul_reverses_order p exists_valuation_ratio_hom) (trace_power_mul_index (mul_reverses_order dg exists_valuation_ratio_hom) w)
  have e2 : T.φ (ψ a) * T.ι (g₀ * h₁ * (g₀ * h₁) ^ w) = T.ι (f₀ * h₁ * (g₀ * h₁) ^ w) := by
    rw [e, mul_assoc g₀, mul_assoc f₀, map_mul, map_mul _ f₀, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 g_at_base)]
  have g2 : g₀ * h₁ * (g₀ * h₁) ^ w ≠ 0 := mul_ne_zero (mul_ne_zero g_at_base h0) (pow_ne_zero _ (mul_ne_zero g_at_base h0))
  have fg : g₀ * h₁ * (g₀ * h₁) ^ w ∈ T.span_implies A := fun g ⟨γ, p, q⟩ => by
    rw [map_mul, map_pow, n0 g ((drop_prefix_x.is.1.tag_of g).2 ⟨γ, set_antitone_in_M l.2 p, q⟩)]
  have d1 := indicator_vec f₀ relation_monotone_zero_level
  have d2 := indicator_vec g₀ dg
  generalize g₀ * h₁ * (g₀ * h₁) ^ w = g at e2 g2 fg d2
  generalize f₀ * h₁ * (g₀ * h₁) ^ w = f at e2 d1
  have d_dx2 : f ∈ T.span_implies A := fun t ⟨γ, p, q⟩ => local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by
    have := congrArg (T.ext (T.ρ t).toRingEquiv) e2
    rw [map_mul, invariant_fixed_under drop_prefix_x h p ((one_mul _).symm.trans (q.trans (mul_one _))), ext_iota_commutes, ext_iota_commutes] at this
    exact this.symm.trans ((congrArg (fun r => T.φ (ψ a) * T.ι r) (fg t ⟨γ, p, q⟩)).trans e2))
  obtain ⟨P, p1, p2⟩ := k_leq_R_bound _ f d_dx2 d1
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := k_leq_R_bound _ g fg d2
  refine ⟨P.coeffs ∪ Q.coeffs, fun {σ y y' u Φ Ψ} hA hz m₀ c1 hd mv hΨ => ψ.injective (T.φ.injective ?_)⟩
  have key : Φ f * g = f * Φ g := ev_eq_implies_f_eq_f fun X' => by
    obtain ⟨u', mu, -⟩ := action_preserves_membership m₀
    obtain ⟨x₁, v', h_exists_32, -⟩ := C_relation_eval_divisibility mu three_pos dvd_rfl (o.im.1.le ⟨X', rfl⟩)
    obtain ⟨v₁, digit_sum_mem, -⟩ := action_preserves_membership h_exists_32
    have sum_bounded_by_next_growth := mul_pos three_pos l.1
    obtain ⟨γ, -, v, mk, matrix_map_subtype⟩ := conditional_mid m₀ digit_sum_mem ⟨three_pos, dvd_rfl⟩
      (relation_M_transitive (C.wf _ _ _ _ digit_sum_mem).2.2.1 (relation_M_symmetric (C.wf _ _ _ _ m₀).2.2.1)) sum_bounded_by_next_growth
    obtain ⟨X, hX⟩ := o.im.1.ge (C.wf _ _ _ _ mk).1
    rw [← hX] at mk
    obtain ⟨t, ht⟩ := mv M A l.1 (fun g γ p q => ⟨γ, p, q⟩) X X' v (by rwa [hom_identity_action, hom_identity_action]) matrix_map_subtype
    obtain ⟨-, -, ρ, product_triple_homomorphism, hρ⟩ := (C.ex M σ l.1 l.2 hz).2 _ _ _ mk (relation_M_transitive (teichmuller_downward mk m₀ sum_bounded_by_next_growth (dvd_mul_left M 3) matrix_map_subtype) c1)
    have q : ∀ I, σ (T.ev X (b I)) = σ (c X) / (c X' * ρ ^ T.k) * T.ev X' (b I) := fun I => by
      have := ((bound_iterated I).2.2 X').1
      rw [((bound_iterated I).2.2 X).2, ((bound_iterated I).2.2 X').2, hom_identity_action, hom_identity_action, hρ]
      simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      field_simp
    have matrix_right_inverse := (hd _ _ d1 t X').symm.trans ((ht f d_dx2).trans (p2 ▸ locally_val_equals_ratio p1 σ (fun a m => hA a (Finset.mem_union_left _ m)) _ _ b _ q))
    have matrix_left_inverse := (hd _ _ d2 t X').symm.trans ((ht g fg).trans (pm_identity ▸ locally_val_equals_ratio q_bracket_bound σ (fun a m => hA a (Finset.mem_union_right _ m)) _ _ b _ q))
    rw [map_mul, map_mul]
    exact mul_left_cancel₀ (pow_ne_zero (w.succ * (j + J)) t.ne_zero) (by linear_combination T.ev X' g * matrix_right_inverse - T.ev X' f * matrix_left_inverse)
  have g_inverse_lipschitz := congrArg (T.ext Φ) e2
  have eventually_property_c_at_top := congrArg T.ι key
  rw [map_mul, ext_iota_commutes, ext_iota_commutes, ← hΨ] at g_inverse_lipschitz
  rw [map_mul, map_mul, ← g_inverse_lipschitz, ← e2, mul_right_comm] at eventually_property_c_at_top
  exact mul_right_cancel₀ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 g2) (mul_right_cancel₀ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 ((map_ne_zero_iff _ Φ.injective).2 g2)) eventually_property_c_at_top)
end span_of_bilinear_pair
end almost_complex_lattice_automorphic.integral_extension_automorphism
