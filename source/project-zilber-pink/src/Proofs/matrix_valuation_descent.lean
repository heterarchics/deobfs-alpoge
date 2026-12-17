import Proofs.valuation_ring_properties_2
import Proofs.galois_twist_admissible
import Proofs.eigenbasis_diagonalization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2)
open almost_complex_lattice_automorphic.transfer_structure_congruence (map_int_to_rat congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class)
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions transpose_2)
open complex_matrix_G (theta_submodule descent_data_centralizer_adjoin_approximation)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p M : ℕ} {γ : gl_int D.n} {δ β : sq_matrix D.n ℚ}

theorem inverse_property (γ : gl_int D.n) : map_int_to_rat γ⁻¹.1 * map_int_to_rat γ.1 = 1 ∧ map_int_to_rat γ.1 * map_int_to_rat γ⁻¹.1 = 1 :=
  ⟨by rw [← mul_integral_extension_automorphism_2, Units.inv_mul, norm_one_integral_extension_automorphism], by rw [← mul_integral_extension_automorphism_2, Units.mul_inv, norm_one_integral_extension_automorphism]⟩
theorem from_membership (h : γ ∈ D.tag_of M) : multiplier_structure D D 1 (map_int_to_rat γ.1) := ⟨one_pos, (set_member_has_divisor h).choose_spec.2.1, map_int_to_rat γ⁻¹.1, (set_member_has_divisor (inv_mem h)).choose_spec.2.1,
  (inverse_property γ).1, (inverse_property γ).2, fun i j => by simp⟩
theorem mul_preserves_valuation_integral_closure_convergence (b : β ∈ theta_submodule D p M δ) (h : γ ∈ D.tag_of M) : map_int_to_rat γ.1 * β ∈ theta_submodule D p M δ ∧ β * map_int_to_rat γ.1 ∈ theta_submodule D p M δ := by
  obtain ⟨a, b, d, η, η', c, k, k', e⟩ := b
  have q : Eqv p M (map_int_to_rat γ.1) 1 := norm_one_integral_extension_automorphism (n := D.n) ▸ equiv_implies_eqv (unit_in_set_implies_coprime h)
  exact ⟨⟨one_mul p ▸ eigenbasis_diagonalization_2.mul_integral_extension_automorphism_3 (from_membership h) a, eigenbasis_diagonalization_2.equivalence_product q b, d, η, _, c, k, one_mul d ▸ eigenbasis_diagonalization_2.mul_integral_extension_automorphism_3 (from_membership h) k', by rw [mul_assoc, e, mul_assoc]⟩,
    mul_one p ▸ eigenbasis_diagonalization_2.mul_integral_extension_automorphism_3 a (from_membership h), eigenbasis_diagonalization_2.equivalence_product b q, d, _, η', c, one_mul d ▸ eigenbasis_diagonalization_2.mul_integral_extension_automorphism_3 (from_membership (inv_mem h)) k, k', by
      rw [mul_assoc, ← mul_assoc (map_int_to_rat _), (inverse_property γ).2, one_mul, e]⟩
theorem main_hypothesis_chain_two_unconditional : main_hypothesis_chain_two_valuation_integral_closure_convergence := by
  classical
  intro _ cn D C M T o m M0 block_matrix_type is c 𝔱 tower_one_lower_bound
  refine isUnit'_monotone (cn D c 𝔱 M tower_one_lower_bound M0 block_matrix_type) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (mat_image_characterization is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact mul_preserves_valuation_integral_closure_convergence b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (mat_image_characterization is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem valuation_prod_difference_lt_one {ι : Type} [Fintype ι] {V : ValuationSubring ℂ} {a b : ι → ℂ} (h : ∀ i, a i ∈ V ∧ b i ∈ V ∧ V.valuation (a i - b i) < 1) :
    V.valuation (∏ i, a i - ∏ i, b i) < 1 := by
  have := Finset.prod_induction (s := Finset.univ) (fun i => (a i, b i)) (fun q => q.1 ∈ V ∧ q.2 ∈ V ∧ V.valuation (q.1 - q.2) < 1)
    (fun x y u v => ⟨mul_mem u.1 v.1, mul_mem u.2.1 v.2.1, by
      convert V.valuation.map_add_lt (valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence u.1 v.2.2) (small u.2.2 v.2.1) using 2
      simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩) ⟨one_mem _, one_mem _, by simp⟩ fun i _ => h i
  simpa only [Prod.fst_prod, Prod.snd_prod] using this.2.2
theorem prime_equivalence_condition_unconditional : prime_equivalence_condition := by
  classical
  rintro D C _ T o m - - is rfl p v x x' hp pt
  obtain ⟨a, e, deriv_coefficient_vanishing, -, χ⟩ := is.deriv_coefficient_vanishing
  simp only [hom_identity_action] at deriv_coefficient_vanishing
  have k : ∀ y i, C.θ 3 (o.pr y) i ≠ 0 → ∀ l, T.ev y (m.z l) = T.ev y (m.z (e.symm fun _ => i)) *
      ∏ j, C.θ 3 (o.pr y) (e l j) / C.θ 3 (o.pr y) i := fun y i n l => by
    obtain ⟨s, h⟩ := deriv_coefficient_vanishing y
    simp only [h, Equiv.apply_symm_apply, Finset.prod_div_distrib, mul_assoc]
    rw [mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n)]
  refine ⟨fun ⟨_, u, h⟩ => ?_, fun ⟨i, c, c', h⟩ => ⟨pt, T.ev x (m.z (e.symm fun _ => i)) ^ p / T.ev x' (m.z (e.symm fun _ => i)), fun l => ?_⟩⟩
  · obtain ⟨c, c1, c2⟩ := (main_structure_graded_algebra_evaluation_complex.membership_char_equivalence.1 pt).2
    obtain ⟨l, l1⟩ := main_structure_graded_algebra_evaluation_complex.support_function_set c1
    obtain ⟨i, i0, i_two_ge_one⟩ := scaling v.V (C.θ 3 (o.pr x)) ⟨e l 0, fun z => (unit_mul_mem_iff.1 (c2 l l1)).1 (by
      obtain ⟨s, h⟩ := deriv_coefficient_vanishing x
      rw [h, Finset.prod_eq_zero (Finset.mem_univ 0) z, mul_zero])⟩
    have q := fun l r => additive_weight_support_and_adic_conditions (pt.1 _) (prod_mem fun j _ => i_two_ge_one (e l j)) (k x i i0 l ▸ c2 l r)
    have u1 := Z_satisfies_relation (by rw [map_pow, (q l l1).1, one_pow]) (h (e.symm fun _ => i))
    have inv_gamma_mul_eq_one : C.θ 3 (o.pr x') i ≠ 0 := fun z => (unit_mul_mem_iff.1 u1).1 (by obtain ⟨s, h⟩ := deriv_coefficient_vanishing x'; simp [h, z])
    have f : ∀ j, v.V.valuation (C.θ 3 (o.pr x') j / C.θ 3 (o.pr x') i - (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) ^ p) < 1 := fun j => by
      have := h (e.symm (Fin.cons j fun _ => i))
      rw [k x i i0, k x' i inv_gamma_mul_eq_one] at this
      simp only [Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, div_self i0, div_self inv_gamma_mul_eq_one, Finset.prod_const_one,
        mul_one] at this
      rw [← valuation_mul_unit_left u1]
      convert v.V.valuation.map_sub_lt this (small (h (e.symm fun _ => i)) (pow_mem (i_two_ge_one j) p)) using 2
      ring
    obtain ⟨A, A1, A2⟩ := ((χ c).1 c1).2
    have t : ∀ j ∈ A, v.V.valuation (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) = 1 := fun j r => by
      obtain ⟨l, r', n, rfl⟩ := A2 j r
      have := (q l r').2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)] at this
      exact (additive_weight_support_and_adic_conditions (i_two_ge_one _) (prod_mem fun j _ => i_two_ge_one _) this).1
    exact ⟨i, ⟨pr_maps_into_D_X_representation_galois_scaled_hom x, i0, i_two_ge_one, A, A1, t⟩, ⟨pr_maps_into_D_X_representation_galois_scaled_hom x', inv_gamma_mul_eq_one, fun j => by simpa using add_mem (image_membership_equiv (f j)) (pow_mem (i_two_ge_one j) p), A, A1,
      fun j r => Z_satisfies_relation (by rw [map_pow, t j r, one_pow]) (f j)⟩, f⟩
  obtain ⟨n, n0⟩ := m.zeta_one_nonzero x'
  rw [k x i c.2.1 l, k x' i c'.2.1 l, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul (k x' i c'.2.1 n ▸ n0)), mul_pow, ← mul_sub,
    ← Finset.prod_pow]
  exact valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (pow_mem (pt.1 _) p) (valuation_prod_difference_lt_one fun j => ⟨c'.2.2.1 _, pow_mem (c.2.2.1 _) p, h _⟩)
theorem field_extension_factorization (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) : main_hypothesis_chain_2_valuation_integral_closure_convergence := by
  rintro _ _ poly_size_bound f_preserves_bound derive_transcendence_axioms_from_chain A_factorial_bound nat_literal_bound theta_log_map mk rec fixed_point_neighborhood_convergence S al D c 𝔱 _ T o m tower_one_lower_bound M0 block_matrix_type is rfl
  obtain ⟨x₀, rfl, r⟩ := (f_preserves_bound D _ 3 T o m M0 block_matrix_type is).1 c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1
  obtain ⟨E, ev⟩ := eventually_at_top_implies term_soudpy e2 poly_size_bound f_preserves_bound theta_log_map mk is
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (rec D (S.C D) _ 𝔱 ⟨S⟩ tower_one_lower_bound).1.2 (fixed_point_neighborhood_convergence S al D _ 𝔱 3 T o m tower_one_lower_bound M0 block_matrix_type is))
    (isUnit'_conj (unit_predicate_implies_finite_dim_field_lift ev) (X_in_W_level_set derive_transcendence_axioms_from_chain A_factorial_bound is r (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1).2)) ?_
  rintro p v hp ⟨⟨rc, etale_and_subring⟩, ev, fx⟩ δ x y i ty one_point_to_k integer_matrix_one pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.theta_log_map N j k
  have F' : function_definable v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ one_point_to_k integer_matrix_one
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((coprime_from_set_membership hp ev.two_pow_le_ack_three).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← one_point_to_k] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (equivariance_implies ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (etale_and_subring N j A k l)
  obtain ⟨γ, d, d'⟩ := (mat_image_characterization is).1 b.1
  obtain ⟨γ', f, f'⟩ := (mat_image_characterization is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom hp k)) (pow_pos hp.pos j)
  have integer_matrix_one := Nat.mul_pos three_pos z0
  obtain ⟨y₂, sum_problem_instance_parameters, n₂, c⟩ := (transfer_from_class (S.C D)).tot _ σ _ _ u₀ integer_matrix_one (Dvd.intro _ rfl) n₀ _ (pr_maps_into_D_X_representation_galois_scaled_hom (g • y))
  obtain ⟨β, q, rfl, c'⟩ := two_relations_factor n₂ (pr_action_via_representation d' y ▸ twist_action_mul_inverse n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (mat_eq_implies_membership ev.P ev.i l) _ x₂ sum_problem_instance_parameters n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := mat_image_surjectivity is q
  have e : map_int_to_rat β.1 * o.mat δ * map_int_to_rat γ.1 = map_int_to_rat (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, mul_integral_extension_automorphism_2, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.f_preserves_bound N j A k l (etale_and_subring N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.mapped_G_satisfies_condition] using relation_invariant_under_group_action_representation_galois_scaled_hom L r cg⟩
  rw [pr_action_via_representation r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← hom_composition_action, ← hom_composition_action, e] at sp
  have component_x := relation_right_group_multiplication ev.P ev.i γ d (equiv_trans_approximation_and_galois_equivariance ev.P ev.i (relation_left_multiplication ev.P ev.i β.1 rc) (mul_integral_extension_automorphism_2 β.1 _ ▸ relation_from_congruence ev.P ev.i (relation_M_symmetric
    (relation_M_transitive (c' _ z0) (approx_cong_mul congruent_mod_N_refl (relation_M_transitive (galois_equivariant_pair_implies_approx_sequence n₂ _ _ integer_matrix_one (Dvd.intro_left _ rfl)) (relation_M_transitive (approx_cong_of_dvd (Dvd.intro_left _ rfl) c)
      (relation_M_symmetric (galois_equivariant_pair_implies_approx_sequence n₀ _ _ integer_matrix_one (Dvd.intro_left _ rfl))))))))))
  rw [← mul_integral_extension_automorphism_2, Units.inv_mul_cancel_right, e] at component_x
  exact ⟨_, mul_mem q f, by rwa [← hom_group_action_equiv, ← hom_composition_action], (equivalence_factorization ev.P ev.i hp (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom hp k)) (galois_equivariant_pair_implies_approx_sequence n)).1 component_x⟩
theorem fixes_invariant_elements {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} (h : c ∈ real_span_lie 𝔱) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) : transpose_2 (D' := D) δ c = c :=
  (Submodule.span_le.2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm.trans (congrArg (Rat.cast : ℚ → ℝ) (congrFun (k a r) i))) :
      real_span_lie 𝔱 ≤ LinearMap.eqLocus (δ.map (Rat.cast : ℚ → ℝ)).mulVecLin .id) h
theorem from_S (S : zeta_measure_structure) (al : ∀ S, matrix_degree_bounded.is_valid_section S) : complex_matrix_G.closure_under_operation := fun D C => by
  classical
  simpa only [Function.update_self] using closedness_under_twist (al ⟨Function.update S.C D C⟩) D
theorem spectral_projection_implies_hypothesis_chain_three (to_onnf_abbrev : axiom_set_for_main_theorem) : grand_conjunction := by
  intro n1 hb galois_span extract_witness_from_existential_bounded_field_degree_framework f_preserves_bound theta_log_map iterate_f_bound D C M T o m M0 block_matrix_type is c 𝔱 r tower_one_lower_bound rec ad_scaling_real_extended _ den
  obtain ⟨Δ, -, nat_degree_eq, -⟩ := (theta_log_map D C M T o m M0 block_matrix_type is).1 r M ⊤
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj den (isUnit'_conj (hb D C M T o m M0 block_matrix_type is c 𝔱 tower_one_lower_bound) (galois_span D C M T o m M0 block_matrix_type is c 𝔱 tower_one_lower_bound rec))) (unit_predicate_implies_finite_dim_field_lift (dense_intersection
    (dense_intersection (extract_witness_from_existential_bounded_field_degree_framework D C) (iterate_f_bound D C M T o m M0 block_matrix_type is)) (dense_intersection (f_preserves_bound D C M T o m M0 block_matrix_type is).2 (ab_iff_val_membership (constant_positive_in_set D.n ad_scaling_real_extended.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, galois_span⟩, ⟨extract_witness_from_existential_bounded_field_degree_framework, iterate_f_bound⟩, f_preserves_bound, al⟩ δ x I τ ty one_point_to_k scaling_factor_existence matrix_entry_bound_conjTranspose
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, one_point_to_k, fixes_invariant_elements tower_one_lower_bound.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.zeta_one_nonzero (δ • x)
  obtain ⟨Φ, b⟩ := (to_onnf_abbrev T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois s _ i).symm, ← e]
    exact div_mem (scaling_factor_existence i) (mem_algebraicClosure_iff.2 (by simpa only [rho_ev_commute, inv_inv] using main_structure_graded_algebra_evaluation_complex.ev_is_algebraic_dense_approximation_module_transfer scaling_factor_existence (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p f_preserves_bound.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm matrix_entry_bound_conjTranspose scaling_factor_existence (den Δ x nat_degree_eq one_point_to_k matrix_entry_bound_conjTranspose.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((nat_degree_eq η).1 l).1
  have q := coprime_from_set_membership hp (set_closed_under_pow al j)
  have k := iterate_f_bound extract_witness_from_existential_bounded_field_degree_framework _ q (.inl (set_closed_under_pow al j))
  obtain ⟨η', h', a⟩ := galois_span δ η x _ ty one_point_to_k scaling_factor_existence q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 matrix_entry_bound_conjTranspose.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem relation_B_unique : main_hypothesis_chain_4 := by
  rintro transfer_prop_b nat_log_eval ub fg hb st successor_x derive_transcendence_axioms_from_chain extract_witness_from_existential_bounded_field_degree_framework f_preserves_bound fx nat_literal_bound theta_log_map iterate_f_bound rec bounded_of_succ - S al D c 𝔱 _ T o m tower_one_lower_bound M0 block_matrix_type is rfl
  obtain ⟨x, i, rfl, scaling_factor_existence, z⟩ : ∃ x i, o.pr x = c ∧ m.rational_point_def algebraic_closure_Q_in_C x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (f_preserves_bound D _ 3 T o m M0 block_matrix_type is).1 c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1
    obtain ⟨i, n⟩ := m.zeta_one_nonzero x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (pr_scalar_invariance _ x).trans a, fun l => (main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois _ x l).symm ▸ mul_mem (inv_mem (b i)) (b l),
      (main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois _ x i).trans (inv_mul_cancel₀ n)⟩
  obtain ⟨r, -, ad_scaling_real_extended, minimum_exponential_sum_implies_zero_derivative, den⟩ := fx.2 _ (bounded_of_succ S al D _ 𝔱 3 T o m tower_one_lower_bound M0 block_matrix_type is) 3 M0
  obtain ⟨Δ, -, nat_degree_eq, -⟩ := (theta_log_map D _ 3 T o m M0 block_matrix_type is).1 r 3 ⊤
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (isUnit'_conj den (extract_witness_from_existential_bounded_field_degree_framework D _ 3 T o m M0 block_matrix_type is _ 𝔱 r tower_one_lower_bound (rec D _ _ 𝔱 ⟨S⟩ tower_one_lower_bound) ad_scaling_real_extended minimum_exponential_sum_implies_zero_derivative den))
    (isUnit'_conj (hb D _ 3 T o m M0 block_matrix_type is _ 𝔱 tower_one_lower_bound) (isUnit'_conj (st D (S.C D) _ 𝔱 tower_one_lower_bound) (derive_transcendence_axioms_from_chain S al D _ 𝔱 3 T o m tower_one_lower_bound M0 block_matrix_type is rfl)))) (unit_predicate_implies_finite_dim_field_lift (dense_intersection
    (dense_intersection (closedness_under_twist al D) (iterate_f_bound D _ 3 T o m M0 block_matrix_type is)) (dense_intersection (f_preserves_bound D _ 3 T o m M0 block_matrix_type is).2 (dense_intersection (ab_iff_val_membership (constant_positive_in_set D.n ad_scaling_real_extended.pos))
      (ab_iff_val_membership ((transfer_prop_b T m m).2 x scaling_factor_existence))))))) ?_
  rintro p v hp ⟨⟨⟨den, commutator_x⟩, hb, st, derive_transcendence_axioms_from_chain⟩, ⟨extract_witness_from_existential_bounded_field_degree_framework, iterate_f_bound⟩, f_preserves_bound, al, pt⟩ δ ty
  obtain ⟨I, τ, matrix_entry_bound_conjTranspose⟩ := (nat_log_eval T m v.V p f_preserves_bound.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := commutator_x δ x I τ ty rfl scaling_factor_existence matrix_entry_bound_conjTranspose
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => derive_transcendence_axioms_from_chain δ x y i ty rfl z c.1
    (fg T m v.V p f_preserves_bound.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p f_preserves_bound.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (f_preserves_bound.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x nat_degree_eq rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((nat_degree_eq η).1 l).1
    have := (((iterate_f_bound extract_witness_from_existential_bounded_field_degree_framework _ (coprime_from_set_membership hp (set_closed_under_pow al j)) (.inl (set_closed_under_pow al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).lift_mul_invariance u
    exact unit_p_adic_valuation_lt_one (m.ev_preserves_valuation_on_integral_closure this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, one_point_to_pair_snd⟩ := (f_preserves_bound.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← pr_scalar_invariance t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ one_point_to_pair_snd ((f2 _ one_point_to_pair_snd).1 un)
  obtain ⟨γ, q, e⟩ := (mat_image_characterization is).1 a
  replace successor_x := fun y' => successor_x D _ 3 T o m M0 block_matrix_type is rfl p v _ y' hp one_point_to_pair_snd
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (successor_x _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (mat_image_characterization is).1 (d β l ((successor_x _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
