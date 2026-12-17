import Proofs.proportional_ratio_properties
import Proofs.int_rat_matrix_embedding
import Proofs.exp_submodule_coordinates
import Proofs.coproduct_map_properties
import Proofs.congruence_subgroup_action

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace automorphic_transfer_framework.function_class_existence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Module
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (filtered_module_data)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {σ : ℂ ≃+* ℂ} {T : transfer_structure_transfer_structure_congruence D} {T' : transfer_structure_transfer_structure_congruence D'} {P : transfer_structure_transfer_structure_congruence E}

theorem homomorphism_lift_via_surjection (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {p p' q u v} (pa : Pair T T') (h : D.Hom D' α)
    (on : ∀ x ∈ D'.X, ∃ z ∈ D.X, map_to_real_x α *ᵥ z = x) (trace_zero_sl2_subalgebra : Function.Surjective α.mulVecLin) (m : T.is_Galois_equivariant_pair σ p p' u)
    (m' : T'.is_Galois_equivariant_pair σ (map_to_real_x α *ᵥ p) q v) : ∃ β, D.Hom D' β ∧ ad_mul_vec_swap_right v * mod_p_map α = mod_p_map β * ad_mul_vec_swap_right u ∧ q = map_to_real_x β *ᵥ p' := by
  obtain ⟨U, c, c', t⟩ := (y.M_of D).1
  have hd : ∀ a ∈ D.exists_commute U, ∀ x ∈ D'.X, spectral_sl2_analytic D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := on x q
    exact equiv_preserves_membership_equivalence_block_matrix_properties h.1 ((c' a).1 p z s)
  obtain ⟨β, log_house, rk, li, -, z, r⟩ := index_type_constructor y.m0 y.trace_divisibility_and_approximation adjoint_kernel_and_exponential_coordinate_bounds.agreement_and_evaluation_property_holds_valuation_bound_substitution y.graph pa h m m' c c' t fun a p => ⟨_, membership_implies_relation_equivalence_block_matrix_properties m' (hd a p)⟩
  obtain ⟨-, a', -, wronskian_growth_bound, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, matrix_map_subtype, -⟩ := T'.wf _ _ _ _ m'
  have h_witness_92 : Function.Surjective β.mulVecLin := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (rk.trans (by
    rw [Matrix.rank, LinearMap.range_eq_top.2 trace_zero_sl2_subalgebra, finrank_top])))
  have e : q = map_to_real_x β *ᵥ p' := sub_eq_zero.1 (ad_trivial_kernel D'.mem (matrix_bilinear_form_injective fun s x => by
    rw [show _ *ᵥ x = 0 from ad_real_span_closure (W := ⊥) (fun x _ => ?_) x mem_real_span_top, zero_mulVec]
    obtain ⟨x, rfl⟩ := h_witness_92 x
    obtain ⟨a, p, b, n, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have g : α *ᵥ b = β *ᵥ b := embedding_rat_injective (by
      rw [← (equiv_iff_gen_eq matrix_map_subtype).1 (membership_implies_relation_equivalence_block_matrix_properties m' (hd b n)), ← rat_matrix_mul_vec_embedding, mulVec_mulVec, (equiv_iff_rational_matrix_eq wronskian_growth_bound matrix_map_subtype).1 li, ← mulVec_mulVec,
        (equiv_iff_gen_eq wronskian_growth_bound).1 (membership_implies_relation_equivalence_block_matrix_properties m ((c' b).1 n)), rat_matrix_mul_vec_embedding])
    rw [mulVecLin_apply, mulVec_add, coe_add_2, mulVec_add, show _ *ᵥ int_to_rat_coe _ = 0 from z a p, ad_subtractive_simultaneous_diagonalization_lie,
      sub_mulVec, show _ *ᵥ int_to_rat_coe _ = 0 from equiv_preserves_membership_equivalence_block_matrix_properties log_house ((c' b).1 n p' a'), ← g, show _ *ᵥ int_to_rat_coe _ = 0 from hd b n q b', sub_zero,
      add_zero]
    exact zero_mem _))
  exact ⟨β, (r e).1, (equiv_iff_rational_matrix_eq wronskian_growth_bound matrix_map_subtype).1 li, e⟩

section
variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ} (f : Fin m → Fin n)
theorem matrix_extensionality {A B : algebraic_structure_data_centralizer_adjoin_approximation m n R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := Matrix.toLin'.injective (LinearMap.ext h)
def ite_choice : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ := Matrix.of fun i j => if f i = j then 1 else 0
theorem permutation_matrix_map_action (φ : ℚ →+* S) (z : vec_2 n S) : (ite_choice f).map φ *ᵥ z = z ∘ f := funext fun i => by
  simp [ite_choice, mulVec, dotProduct, apply_ite φ, -eq_ratCast]
end

theorem existence_of_commuting_projection (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (f : Fin D.n → Fin E.n) {p p' q u v} (pa : Pair P T)
    (hb : ∀ x z, (ad E.L ℚ x *ᵥ z) ∘ f = ad D.L ℚ (x ∘ f) *ᵥ (z ∘ f)) (hX : ∀ z ∈ E.X, z ∘ f ∈ D.X)
    (on : ∀ x ∈ D.X, ∃ z ∈ E.X, z ∘ f = x) (trace_zero_sl2_subalgebra : ∀ x : vec_2 D.n ℚ, ∃ z, z ∘ f = x) (m : P.is_Galois_equivariant_pair σ p p' u)
    (m' : T.is_Galois_equivariant_pair σ (p ∘ f) q v) : ∃ β, E.Hom D β ∧ (∀ z, ad_mul_vec_swap_right v *ᵥ (z ∘ f) = mod_p_map β *ᵥ ad_mul_vec_swap_right u *ᵥ z) ∧ q = map_to_real_x β *ᵥ p' := by
  have e1 : ∀ z, ite_choice f *ᵥ z = z ∘ f := permutation_matrix_map_action f (RingHom.id ℚ)
  have e2 : ∀ z, map_to_real_x (ite_choice f) *ᵥ z = z ∘ f := permutation_matrix_map_action f (Rat.castHom ℝ)
  have g_inverse_lipschitz : ∀ z, mod_p_map (ite_choice f) *ᵥ z = z ∘ f := permutation_matrix_map_action f (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2)
  obtain ⟨β, a, b, c⟩ := homomorphism_lift_via_surjection y (α := ite_choice f) pa ⟨fun x => matrix_extensionality fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e1, e1, e1, hb], fun z h => (e2 z).symm ▸ hX z h⟩
    (fun x h => (on x h).imp fun z k => ⟨k.1, (e2 z).trans k.2⟩) (fun x => (trace_zero_sl2_subalgebra x).imp fun z k => (e1 z).trans k) m
    ((e2 p).symm ▸ m')
  exact ⟨β, a, fun z => by rw [← g_inverse_lipschitz, mulVec_mulVec, b, mulVec_mulVec], c⟩

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem coproduct_left_inclusion {α : Type} (x : vec_2 D.n α) (x' : vec_2 D'.n α) : (probability_x e x x' ∘ fun a => e (.inl a)) = x := funext coprod_map_apply_inl
theorem coproduct_right_inclusion {α : Type} (x : vec_2 D.n α) (x' : vec_2 D'.n α) : (probability_x e x x' ∘ fun a => e (.inr a)) = x' := funext coprod_map_apply_inr
theorem coproduct_matrix_factorization (A : algebraic_structure_data_centralizer_adjoin_approximation D.n E.n ℚ) (B : algebraic_structure_data_centralizer_adjoin_approximation D'.n E.n ℚ) : ∃ C : sq_matrix E.n ℚ, ∀ (S : Type) [CommRing S] (φ : ℚ → S) z,
    C.map φ *ᵥ z = probability_x e (A.map φ *ᵥ z) (B.map φ *ᵥ z) :=
  ⟨Matrix.of (probability_x e (R := vec_2 E.n ℚ) A B), fun S _ φ z => funext fun i => by
    show (fun j => φ (probability_x e (R := vec_2 E.n ℚ) A B i j)) ⬝ᵥ z = _
    obtain ⟨a | a, rfl⟩ := e.surjective i
    · exact (congrArg (fun t : vec_2 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (coprod_map_apply_inl a)).trans (coprod_map_apply_inl (e := e) (x := A.map φ *ᵥ z) a).symm
    · exact (congrArg (fun t : vec_2 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (coprod_map_apply_inr a)).trans (coprod_map_apply_inr (e := e) (x' := B.map φ *ᵥ z) a).symm⟩

theorem height_prod_le (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (h : is_product_embedding e) (pa : Pair P T) (pa' : Pair P T') {a a' v b b' v' z u} (m : T.is_Galois_equivariant_pair σ a a' v)
    (m' : T'.is_Galois_equivariant_pair σ b b' v') (n : P.is_Galois_equivariant_pair σ (probability_x e a b) z u) : ∃ w, P.is_Galois_equivariant_pair σ (probability_x e a b) (probability_x e a' b') w := by
  have a0 := (T.wf _ _ _ _ m).1
  have index_three := (T'.wf _ _ _ _ m').1
  obtain ⟨β₁, h1, l1, e1⟩ := existence_of_commuting_projection y (fun a => e (.inl a)) pa (fun x z => by
      obtain ⟨c, d, rfl⟩ := coprod_map_surjective e x
      obtain ⟨c', d', rfl⟩ := coprod_map_surjective e z
      rw [h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, coproduct_left_inclusion, coproduct_left_inclusion, coproduct_left_inclusion]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := coprod_map_surjective e z
      rw [coproduct_left_inclusion]; exact ((h.2.1 c d).1 k).1) (fun x k => ⟨_, (h.2.1 x b).2 ⟨k, index_three⟩, coproduct_left_inclusion _ _⟩) (fun x => ⟨_, coproduct_left_inclusion x 0⟩) n
    ((coproduct_left_inclusion a b).symm ▸ m)
  obtain ⟨β₂, h2, choice_q_H_pi_bound, e2⟩ := existence_of_commuting_projection y (fun a => e (.inr a)) pa' (fun x z => by
      obtain ⟨c, d, rfl⟩ := coprod_map_surjective e x
      obtain ⟨c', d', rfl⟩ := coprod_map_surjective e z
      rw [h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, coproduct_right_inclusion, coproduct_right_inclusion, coproduct_right_inclusion]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := coprod_map_surjective e z
      rw [coproduct_right_inclusion]; exact ((h.2.1 c d).1 k).2) (fun x k => ⟨_, (h.2.1 a x).2 ⟨a0, k⟩, coproduct_right_inclusion _ _⟩) (fun x => ⟨_, coproduct_right_inclusion 0 x⟩) n
    ((coproduct_right_inclusion a b).symm ▸ m')
  obtain ⟨β, st⟩ := coproduct_matrix_factorization (e := e) β₁ β₂
  have s1 : ∀ z, β *ᵥ z = probability_x e (β₁ *ᵥ z) (β₂ *ᵥ z) := st ℚ id
  have s2 : ∀ z, map_to_real_x β *ᵥ z = probability_x e (map_to_real_x β₁ *ᵥ z) (map_to_real_x β₂ *ᵥ z) := st ℝ _
  have cancellation_mod_three : ∀ z, mod_p_map β *ᵥ z = probability_x e (mod_p_map β₁ *ᵥ z) (mod_p_map β₂ *ᵥ z) := st local_data_structure_p_adic_valuation_galois_2 _
  obtain ⟨u', w, n', -⟩ := (y.m0 E P σ _ _ u n).1
  obtain ⟨s, w_of_EE_identity, -⟩ := (y.m0 D T σ _ _ v m).1
  obtain ⟨s', w_of_WEx_identity, -⟩ := (y.m0 D' T' σ _ _ v' m').1
  have tuple_x : ∀ {v : ℕ → sq_matrix D.n ℤ} {v' : ℕ → sq_matrix D'.n ℤ}, approx_sequence v → approx_sequence v' → approx_sequence fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (v N) (v' N) :=
    fun c c' N N' p d => pair_congr_iff.2 ⟨c N N' p d, c' N N' p d⟩
  have k : reindex_family_via_equiv_structure_transfer_via_reindexing e (ad_mul_vec_swap_right v) (ad_mul_vec_swap_right v') = mod_p_map β * ad_mul_vec_swap_right u := matrix_extensionality fun z => by
    obtain ⟨c, d, rfl⟩ := coprod_map_surjective e z
    rw [block_matrix_mul_vec_equivalence_block_matrix_properties, ← mulVec_mulVec, cancellation_mod_three, ← l1, ← choice_q_H_pi_bound, coproduct_left_inclusion, coproduct_right_inclusion]
  have matrix_right_inverse : ad_mul_vec_swap_right (fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (v N) (v' N) * u' N) = mod_p_map β := by rw [approx_to_adic_matrix_mul, pair_limit_commutes, k, mul_assoc, w.i, mul_one]
  have matrix_left_inverse : mod_p_map β * ad_mul_vec_swap_right (fun N => u N * reindex_family_via_equiv_structure_transfer_via_reindexing e (s N) (s' N)) = 1 := by
    rw [approx_to_adic_matrix_mul, ← mul_assoc, ← k, pair_limit_commutes, block_matrix_mul_equivalence_block_matrix_properties, w_of_EE_identity.i, w_of_WEx_identity.i, block_matrix_one]
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun c d f => embedding_rat_injective (by
    rw [← one_mulVec (semiconj_map c), ← one_mulVec (semiconj_map d), ← mul_eq_one_comm.1 matrix_left_inverse, ← mulVec_mulVec, ← mulVec_mulVec, rat_matrix_mul_vec_embedding, rat_matrix_mul_vec_embedding, f])
  have c1 := (tuple_x w_of_EE_identity.c w_of_WEx_identity.c).mul w.symm.c
  obtain ⟨B, rfl⟩ := integral_lift_via_coprime_denominator c1 matrix_right_inverse
  obtain ⟨β', i⟩ := un.exists_left_inv
  obtain ⟨C, rfl⟩ := integral_lift_via_coprime_denominator (w.c.mul (tuple_x w_of_EE_identity.symm.c w_of_WEx_identity.symm.c)) (β := β') (by
    rw [← one_mul (ad_mul_vec_swap_right _), ← rat_matrix_det_one, ← i, rat_matrix_det_mul, mul_assoc, matrix_left_inverse, mul_one])
  have i' : C * B = 1 := norm_injective (by rw [mul_integral_extension_automorphism_2, i]; exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  let γ : gl_int E.n := ⟨B, C, mul_eq_one_comm.1 i', i'⟩
  have log_house : E.Hom E (map_int_to_rat B) := ⟨fun x => matrix_extensionality fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, s1, s1, s1, h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, ad_equiv_rational h1.1, ad_equiv_rational h2.1],
    fun x k => (s2 x).symm ▸ (h.2.1 _ _).2 ⟨h1.2 x k, h2.2 x k⟩⟩
  have idempotent_commutes_with_a : multiplicative_action_instance γ = (map_to_real_x (map_int_to_rat B)).mulVec := (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ).symm
  have g : γ ∈ E.tag_of 3 := Subgroup.subset_closure ⟨⟨fun x => norm_injective (by
      rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, ad_compatibility_int_rational, ad_compatibility_int_rational, embedding_mul_vec]; exact log_house.1 _), by
      rw [idempotent_commutes_with_a]; exact (special_perm_commutes_with_product E E _ ⟨(rank_of_isUnit _ un).trans (Fintype.card_fin _), rfl, log_house⟩).1⟩,
    relation_M_transitive (relation_M_symmetric ((zmod_matrix_equiv_iff c1 (approx_sequence.const B)).2 (matrix_right_inverse.trans (of_real_implies_complex B).symm) 3 three_pos)) (by
      rw [← one_mul (1 : sq_matrix E.n ℤ)]
      exact approx_cong_mul (pair_coprime_to_one (T.wf _ _ _ _ m).2.2.1 (T'.wf _ _ _ _ m').2.2.1) (P.wf _ _ _ _ n').2.2.1)⟩
  have := ((y.m0 E P σ _ _ u n).2.2.1 γ g).1
  rw [idempotent_commutes_with_a, s2, ← e1, ← e2] at this
  exact ⟨_, this⟩

open matrix_quadratic_form_bounds.poly_q in
theorem modular_triple_existence (G : theta_series_lie_algebra.composite_prop_bundle) {g M c 𝒯} (hg : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯) (ad_J_is_idempotent_cubed : 3 ∣ M) (hσ : σ (matrix_quadratic_form_bounds.epsilon_M M) = matrix_quadratic_form_bounds.epsilon_M M) {τ τ' : triplet_structure g}
    (h : filtered_module_data (matrix_quadratic_form_bounds.symm_implies g) (matrix_quadratic_form_bounds.rational_theta_series M) σ τ τ') : ∃ v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 := by
  obtain ⟨t, v, m, k, e, hk⟩ := hg.p_adic_main_theorem σ τ h.1
  have M0 := hg.compatible_structure_canonical_family.1
  have h2 : 0 < 2 * M ^ 2 := by positivity
  have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ k - 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hk.symm.trans hσ)
    have : (M : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
    rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' Complex.two_pi_I_ne_zero] at hn
    refine ⟨n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  have c : matrix_quadratic_form_bounds.approx_mod_integer (2 * M ^ 2) (v (2 * M ^ 2)) 1 := by
    rw [e, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · have := d.mul_right ((1 : Matrix (Fin g) (Fin g) ℤ) i j)
      rwa [sub_mul, one_mul] at this
    all_goals simp [one_apply]
  obtain ⟨κ, kappa_injective, V⟩ := m.val
  have p : valid_params_probabilistic_independence_bounds (matrix_quadratic_form_bounds.rational_theta_series M t) fun i => σ (matrix_quadratic_form_bounds.rational_theta_series M τ i) := ⟨κ, kappa_injective, funext fun i => by
    have := V M _ h2 dvd_rfl fun a => (i a : ℕ)
    rw [theta_integer_shift G.f.cocycle_and_monotonicity_2 t M0 (w := fun a => (i a : ℕ)) fun a => by
      have := Finset.dvd_sum (s := Finset.univ) fun b _ => (c a b).mul_right (i b : ℕ)
      rwa [show ∑ b, _ = ((v (2 * M ^ 2) - 1) *ᵥ fun b => ((i b : ℕ) : ℤ)) a from rfl, sub_mulVec, one_mulVec] at this] at this
    simp only [Int.cast_natCast] at this
    exact this⟩
  obtain ⟨γ, u, rfl⟩ := hg.base.sep t m.tgt τ' h.2.1 (relation_trans_bounded_dependence_structure p h.2.2)
  obtain ⟨ε, c1, c2⟩ := exists_unit_norm_one_equiv_action G.f.gram_det_bounds γ (hg.base.gamma_component_divisibility γ u)
  have d3 : 3 ∣ 2 * M ^ 2 := (ad_J_is_idempotent_cubed.pow two_ne_zero).mul_left 2
  refine ⟨_, c2 t m.tgt ▸ convergence_right_translation G.automorphism_transitivity_and_group_action_torus_fourier_theta_series m ε (.inl (rel_dvd_of_dvd (hg.compatible_structure_canonical_family.2.1.mul_left 2) c1)), ?_⟩
  rw [← one_mul (1 : matrix_quadratic_form_bounds.matrix_over g ℤ)]
  exact matrix_congruence_mul_transitivity (rel_dvd_of_dvd (ad_J_is_idempotent_cubed.mul_left 2) c1) (mod_equiv_trans (m.galois_equivariant_pair_implies_approx_sequence 3 _ h2 d3) (rel_dvd_of_dvd d3 c))

theorem section_property (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (S : zeta_measure_structure) : algebraic_point_property S := by
  refine fun g => theta_series_lie_algebra.chain_threshold_structure.mono (a.b.base_data_prop g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 ad_J_is_idempotent_cubed B => ?_
  obtain ⟨mul_e2_eq_self, al⟩ := (S.C B.D).base M M0 ad_J_is_idempotent_cubed
  obtain ⟨h_q, z0, f_i_nonzero⟩ := algebraic_fixed_point (theta_series_lie_algebra.iff_is_algebraic.1 (theta_series_lie_algebra.reciprocal_even_square_is_algebraic M0)) al
  obtain ⟨ζ, z, f⟩ := algebraic_fixed_point z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := f_i_nonzero σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.galois_equivariance g r M M0 hg.p_adic_main_theorem σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 ad_J_is_idempotent_cubed s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := relation_composition_proportionality_valuation_and_cocycle_theory 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := pairwise_product_proportional_iff (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.spectrum_ncard h.2.1.1) (mul_e2_eq_self.model.ne _ h.2.1.2)
    (relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, eta2_over_eta3_cubed, e'⟩ := (mul_e2_eq_self.sep p c2.2.1 _ h.2.1.2).1 h2
  have coordinate_cell : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, matrix_quadratic_form_bounds.rational_theta_series M (theta_series_lie_algebra.delta_i T) = fun k => theta_series_lie_algebra.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have iterated_power_tower_bounded_height_finiteness : theta_series_lie_algebra.delta_i w = theta_series_lie_algebra.delta_i T := by
    rw [(((a.l.orbit_stabilizer_axioms_2 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair]
  obtain ⟨v, m1, abs_le_one_cases⟩ := modular_triple_existence a.G hg ad_J_is_idempotent_cubed s1 (τ := theta_series_lie_algebra.delta_i x.1) (τ' := theta_series_lie_algebra.delta_i x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine relation_trans_bounded_dependence_structure (y := matrix_quadratic_form_bounds.rational_theta_series M (theta_series_lie_algebra.delta_i T)) ?_ ?_
    · rw [coordinate_cell _ hx.1, coordinate_cell _ c1.2.1]; exact proportional_map _ c1.2.2
    · rw [← iterated_power_tower_bounded_height_finiteness, coordinate_cell _ g2.1, coordinate_cell _ h.2.1.1, e]; exact proportional_map _ ((((a.b.ps_val_galois g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨is_special_set_automorphic_transfer_framework, t1, t2⟩ := y.field_automorphism_transfer_instance g _ _ _ B.pi_single_one_degree_bound
  obtain ⟨u1, double_poly_map, -⟩ := t2 σ _ _ v m1 abs_le_one_cases
  obtain ⟨z', double_submodule_via_product, galois_division_valuation, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.shifted_value x) (maps_into_E_X hx)
  have transfer_integral_closure := ((y.m0 _ (transfer_from_class (S.C B.D)) σ _ _ u m).2.2.1 δ (set_antitone_in_M ad_J_is_idempotent_cubed eta2_over_eta3_cubed)).1
  rw [← e'] at transfer_integral_closure
  exact height_prod_le y B.prod_card_bound (P := transfer_from_class (S.C B.E)) (y.embed_to_r_vector g _ _ _ B.pi_single_one_degree_bound is_special_set_automorphic_transfer_framework t1 _ _) (y.pc _ _ _ (S.C B.D)) double_poly_map transfer_integral_closure galois_division_valuation
end automorphic_transfer_framework.function_class_existence
