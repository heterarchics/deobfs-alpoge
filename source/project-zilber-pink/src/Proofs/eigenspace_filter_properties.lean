import Proofs.matrix_factorization_prop
import Proofs.sc_iterate_growth
import Proofs.eigenbasis_diagonalization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.eigenspace_filter_bilinear_step
open almost_complex_lattice_automorphic Matrix tower_exp_and_integral_bounds K K.P almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.valuation_frobenius_approximation.eigenbasis_diagonalization_2 almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors Submodule
open almost_complex_lattice_automorphic.Lie (root_data_structure commutator_x)
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {F G : Sc} {R n r j : ℕ} {L : structure_alt_jac n} {E E₀ : filtration_structure_filtration_weight_decomposition}

theorem small_nats_distinct_mod_p_private (c : D.exists_commute 𝔱 = 𝔱) (a) : a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 :=
  (SetLike.ext_iff.1 c a).symm.trans (L.mem_iff_ad_zero.trans (forall₂_congr fun b _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]))
theorem sc_eigenspace_property_holds : sc_eigenspace_property := fun D 𝔱 y h c => by
  classical
  have a := small_nats_distinct_mod_p_private c
  obtain ⟨I, _, β, χ, e, s⟩ := bound_n_H h a
  refine ⟨fun x => ⟨fun k => characterization_of_weight_space_by_bilinear a fun t u => (k t u).trans (zero_smul _ _), fun k t u => (bilinear_form_vanishes_on_special_set a (mem_span_iff_x.2 u) k).trans
    (zero_smul ℂ x).symm⟩, fun x _ => eval_in_V_pow β fun j _ => subset_span ⟨fun t => if u : t ∈ 𝔱 then χ ⟨_, mem_span_iff_x.2 u⟩ j else 0, fun t u => by
      simp only [dif_pos u]; exact e ⟨_, mem_span_iff_x.2 u⟩ j⟩, fun l x w d => ⟨fun t u => (ad_L_anticommutes_with (t := int_to_rat_coe t) (connectedComponentIn_subset _ _ h.1)
    (real_embed_injective ((real_embed_preserves_ad _ _).trans ((bilinear_form_vanishes_on_special_set a (maps_into_submodule.2 h.2.2) (mem_span_iff_x.2 u)).trans (funext fun _ => rfl))))).1 d (w t u), fun m x' w' => ?_⟩⟩
  obtain ⟨j, p, q⟩ : ∃ j, β.repr x j ≠ 0 ∧ β j ∉ cons_bit 𝔱 := by
    by_contra! k
    exact m (eval_in_V_pow β k)
  have k : ∀ z, (∀ t ∈ 𝔱, ad D.L ℂ (unit_conjugate (int_to_rat_coe t)) *ᵥ z = l t • z) → ∃ r : ℂ, r • β j = z := fun z b => mem_span_singleton.1
    (eval_in_V_pow β fun i o => by_contra fun v => ((s j).resolve_left q i fun o => v (o ▸ mem_span_singleton_self _)).elim fun t g => g (by
      have f : ∀ (t : cons_bit 𝔱) i, (β.coord i ∘ₗ (B D.L).flip (β i)) t = χ t i := fun t i => by simp [e]
      rw [← f, ← f]
      exact span_le_iff (V := LinearMap.eqLocus _ _).2 (fun u d => (f ⟨_, mem_span_iff_x.2 d⟩ j).trans (((co_gaussian_formula β (e ⟨_, mem_span_iff_x.2 d⟩) (w u d) p).trans
        (co_gaussian_formula β (e ⟨_, mem_span_iff_x.2 d⟩) (b u d) o).symm).trans (f ⟨_, mem_span_iff_x.2 d⟩ i).symm)) t.2))
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (k x w) (k x' w')
  exact ⟨v / u, by rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul d)]⟩

section
variable {s : K.Sc} {x y : ℂ} {v w : vec_2 n ℂ}
theorem up {i : ℕ} (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 i) x) (l : i ≤ j := by omega) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) x := denominator_monotone h (s.up l)
theorem filter_mul_step (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) x) (h' : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) y) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 1)) (x * y) := denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom h h' (iterate_R_ge_two (s.f_preserves_bound j))) (s.approx_star j 4)
theorem filter_add_step (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) x) (h' : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) y) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 1)) (x + y) := denominator_monotone (bounded_add_tower_exp_and_integral_bounds h h' (iterate_R_ge_two (s.f_preserves_bound j))) (s.approx_star j 4)
variable (c : choice_admissibility L (s.tower_10_pow_100 0))
include c
theorem dot_product_eval (h : vector_weight_support (s.tower_10_pow_100 j) v) (h' : vector_weight_support (s.tower_10_pow_100 j) w) : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 2)) (∑ k, v k * w k) :=
  denominator_monotone (bounded_finsum (((Finset.card_fin n).trans_le c.1).trans s.up) fun k _ => filter_mul_step (h k) (h' k)) (s.approx_star _ 4)
theorem property_B_monotone_in_R (h : vector_weight_support (s.tower_10_pow_100 j) v) : theta_function_properties_trace_identities_and_valuation_bounds (s.tower_10_pow_100 (j + 2)) (ad L ℂ v) := fun p q => by
  rw [ad, Matrix.sum_apply]
  exact dot_product_eval c h fun k => up (alpha_k_is_integer (c.2 k p q) (iterate_R_ge_two (s.f_preserves_bound 0)))
theorem filter_bilinear_form_step (h : vector_weight_support (s.tower_10_pow_100 j) v) (h' : vector_weight_support (s.tower_10_pow_100 j) w) : vector_weight_support (s.tower_10_pow_100 (j + 4)) (B L v w) := fun p => dot_product_eval c (property_B_monotone_in_R c h p) fun k => up (h' k)
end
theorem fin (h : separable_property F G) (b : growth_param_conditions R) (j : ℕ) (l : j ≤ 99 := by omega) : (sc_from_growth h.1 b).tower_10_pow_100 j ≤ G R := ((sc_from_growth h.1 b).up l).trans (h.2 R)

theorem sc_property_transfer (h : separable_property F G) (lin : bounded_coefficient_growth F) (zmod_multiplication_identity : lie_bound_existence F) : sc_property G := fun D R 𝔱 y l x E ⟨b, c⟩ a z u m w => by
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  let s := sc_from_growth h.1 b
  have cd : ∀ j, Fintype.card (Fin D.n) ≤ s.tower_10_pow_100 j := fun j => ((Fintype.card_fin _).trans_le c.1).trans (s.up j.zero_le)
  have q : ∀ t, vector_weight_support R t → theta_function_properties_trace_identities_and_valuation_bounds (s.tower_10_pow_100 2) (ad D.L ℂ (unit_conjugate (int_to_rat_coe t))) := fun t v => property_B_monotone_in_R (s := s) (j := 0) c fun k => algebraic_element_preserved_forward (Rat.castHom ℂ) (v k)
  have p : ∀ t ∈ 𝔱, vector_weight_support R t → vanishing_ideal_cone_geometry (s.tower_10_pow_100 3) (l t) := fun t o v => (s.bounded_succ_instance 2).symm ▸ (zmod_multiplication_identity _ _ (s.f_preserves_bound 2) (cd 2)).2 _ _ x (q t v) x0 (w t o).1
  refine ⟨fun t o v => denominator_monotone (p t o v) (fin h b 3), ?_⟩
  let M : Matrix ({t // t ∈ 𝔱 ∧ vector_weight_support R t} × Fin D.n) (Fin D.n) ℂ := of fun i k => ad D.L ℂ (unit_conjugate (int_to_rat_coe i.1.1)) i.2 k +
    l i.1.1 * (if i.2 = k then -1 else 0 : ℤ)
  have e : ∀ v, M *ᵥ v = 0 ↔ ∀ t ∈ 𝔱, vector_weight_support R t → ad D.L ℂ (unit_conjugate (int_to_rat_coe t)) *ᵥ v = l t • v := fun v => by
    simp [M, funext_iff, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_neg_eq_zero]
  obtain ⟨v, ⟨v1, v2, v3⟩, v0⟩ : ∃ v ∈ {y | M *ᵥ y = 0 ∧ vector_weight_support (F (s.tower_10_pow_100 5)) y ∧ ∀ j, y j ∈ E}, v ≠ 0 := by
    by_contra! k
    exact x0 ((span_eq_bot.2 k).le (((lin _ _ _ M 0 E (s.f_preserves_bound 5) (cd 5) (fun i k => filter_add_step (up (q _ i.1.2.2 _ _)) (filter_mul_step (p _ i.1.2.1 i.1.2.2)
      (alpha_k_is_integer (by split_ifs <;> simp [iterate_R_ge_two (s.f_preserves_bound 3) (k := 1)]) (iterate_R_ge_two (s.f_preserves_bound 3))))) fun _ => zero_bounded_tower_exp_and_integral_bounds (iterate_R_ge_two (s.f_preserves_bound 5))).1 fun i => ⟨zero_mem _,
      fun k => add_mem (ad_entry_in_set (fun _ => SubfieldClass.ratCast_mem E _) _ _) (mul_mem (w _ i.1.2.1).2 (intCast_mem E _))⟩).1 x
      ((e x).2 fun t o _ => (w t o).1)))
  have k : ∀ t ∈ span ℚ {x ∈ 𝔱 | vector_weight_support R x}, ∃ c : ℂ, B D.L (rational_to_complex_matrix_embedding _ t) x = c • x ∧ B D.L (rational_to_complex_matrix_embedding _ t) v = c • v := fun t o => by
    induction o using span_induction with
    | mem t o => exact ⟨_, embedding_equals_composition_map t ▸ (w t o.1).1, embedding_equals_composition_map t ▸ (e v).1 v1 t o.1 o.2⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ f g =>
      obtain ⟨⟨c, f⟩, d, g⟩ := And.intro f g
      exact ⟨c + d, by simp [f, g, add_smul]⟩
    | smul d _ _ f =>
      obtain ⟨c, f⟩ := f
      exact ⟨d * c, by simp only [map_smul, ← Rat.cast_smul_eq_qsmul ℂ d (rational_to_complex_matrix_embedding _ _), LinearMap.smul_apply, f, smul_smul, and_self]⟩
  obtain ⟨d, rfl⟩ := ((sc_eigenspace_property_holds D 𝔱 y a z).2.2 l x (fun t o => (w t o).1) x0).2 m v fun t o => by
    obtain ⟨c, f, g⟩ := k t (u o)
    rw [embedding_equals_composition_map] at f g
    exact smul_left_injective ℂ x0 (f.symm.trans (w t o).1) ▸ g
  exact ⟨d, left_ne_zero_of_smul v0, fun i => denominator_monotone (v2 i) ((s.bounded_succ_instance 5).ge.trans (fin h b 6)), v3⟩

theorem scaling {J U} {A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r} (P : root_data_structure L J E A U) {s : Fin r → ℂ} (s0 : ∀ i, s i ≠ 0)
    (m : ∀ i k, (s i • P.e i) k ∈ E₀ ∧ ((s i)⁻¹ • P.f i) k ∈ E₀) :
    ∃ P' : root_data_structure L J E₀ A U, P'.μ = P.μ ∧ ∀ i, P'.e i = s i • P.e i ∧ P'.f i = (s i)⁻¹ • P.f i := by
  have b : ∀ (c d : ℂ) x y, commutator_x L ℂ (c • x) (d • y) = (c * d) • commutator_x L ℂ x y := fun c d x y => by
    rw [commutator_x, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul, commutator_x]
  have h : ∀ i, commutator_x L ℂ (s i • P.e i) ((s i)⁻¹ • P.f i) = commutator_x L ℂ (P.e i) (P.f i) := fun i => by
    rw [b, mul_inv_cancel₀ (s0 i), one_smul]
  refine ⟨⟨fun i => s i • P.e i, fun i => (s i)⁻¹ • P.f i, fun i => star (s i) * P.c i * s i, P.μ, P.eval_shift_hom, fun i =>
    ⟨smul_ne_zero (s0 i) (P.mem i).1, m i, ?_⟩, fun i k => ⟨?_, fun d => ?_⟩, fun σ i => ?_, fun σ i k => ?_, ?_,
    fun W a u σ i k => ?_⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [star_smul, (P.mem i).2.2, mul_smul, smul_inv_smul₀ (s0 i), mul_smul]
  · rw [h, commutator_x, mulVec_smul, smul_comm (A i k)]; exact congrArg _ (P.rel i k).1
  · rw [b, (P.rel i k).2 d, smul_zero]
  · rw [tensor_product_smul_compat, commutator_x, mulVec_smul, smul_comm _ (σ _)]; exact congrArg _ (P.eigenvalue_equation_for_P_e σ i)
  · rw [h, h, P.tor]
  · simpa only [tensor_product_smul_compat, fun (W : Submodule ℂ (vec_2 n ℂ)) (σ : fixed_weight_structure) i => W.smul_mem_iff (x := σ ∘ P.e i) ((map_ne_zero σ).2 (s0 i))]
      using P.gen
  · rw [tensor_product_smul_compat, b]
    exact W.smul_mem _ (P.witt_ideal W a (fun i => ⟨(W.smul_mem_iff (s0 i)).1 (u i).1, (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (u i).2⟩) σ i k)

theorem rep (h : separable_property F G) (nat_literal_bound : sc_property F) : existence_axiom G := fun D R J E r A U P 𝔱 E₀ c a z u v w => by
  let s := sc_from_growth h.1 c.1
  have t := three_way_shifted_sum P
  have : ∀ i, ∃ d : ℂ, d ≠ 0 ∧ ∀ k, (vanishing_ideal_cone_geometry (G R) ((d • P.e i) k) ∧ vanishing_ideal_cone_geometry (G R) ((d⁻¹ • P.f i) k)) ∧ (d • P.e i) k ∈ E₀ ∧ (d⁻¹ • P.f i) k ∈ E₀ :=
    fun i => by
    choose! l l1 choice_q_H_pi_bound using fun a m => w a m i
    obtain ⟨r1, -, r2⟩ := sc_eigenspace_property_holds D 𝔱 J a z
    have m_divisible_by_three : ∀ a ∈ 𝔱, B D.L (unit_conjugate (int_to_rat_coe a)) (P.f i) = -l a • P.f i := fun a m => by
      have := congrArg (S matrix_conjugate) (choice_q_H_pi_bound a m)
      rw [← b_eq_ad_mul_vec, s_preserves_b, s_fixes_real, s_smul_compat, t.property_embedding_monotone_in_R, map_smul, star_aut_is_star, (r2 l _ choice_q_H_pi_bound (t.e0 i)).1 a m, smul_comm (-l a)] at this
      exact smul_right_injective _ (t.c_i_nonzero i) this
    have e0 : P.e i ∉ cons_bit 𝔱 := fun m => smul_ne_zero two_ne_zero (t.e0 i) ((t.ad_B_E_L_identity i).symm.trans (bilinear_form_vanishes_on_special_set (small_nats_distinct_mod_p_private z) ((r1 _).1 fun a m => by
      rw [← b_eq_ad_mul_vec, b_jacobi_identity, m_divisible_by_three a m, b_eq_ad_mul_vec (unit_conjugate _), choice_q_H_pi_bound a m]; simp) m))
    have f_i_nonzero : P.f i ∉ cons_bit 𝔱 := fun m => e0 (by rw [← s_conj_involution (P.e i), t.property_embedding_monotone_in_R]; exact linear_map_preserves_set matrix_conjugate _ (smul_mem _ _ m))
    obtain ⟨-, d, d0, d1, d2⟩ := nat_literal_bound D R 𝔱 J l _ E₀ c a z u e0 fun a m => ⟨choice_q_H_pi_bound a m, l1 a m⟩
    obtain ⟨-, d', h_finrank_nonneg_2, valuation_ring_result_2, n_k_plus_deriv_le_degree_bound⟩ := nat_literal_bound D R 𝔱 J (-l) _ E₀ c a z u f_i_nonzero fun a m => ⟨m_divisible_by_three a m, neg_mem (l1 a m)⟩
    replace d1 : vector_weight_support (s.tower_10_pow_100 1) (d • P.e i) := d1
    replace valuation_ring_result_2 : vector_weight_support (s.tower_10_pow_100 1) (d' • P.f i) := valuation_ring_result_2
    obtain ⟨j, o⟩ := Function.ne_iff.1 (t.e0 i)
    have q : ∀ k, (d⁻¹ • P.f i) k = ((d • P.e i) j + (d • P.e i) j) * (B D.L (B D.L (d • P.e i) (d' • P.f i)) (d • P.e i) j)⁻¹ *
        (d' • P.f i) k := fun k => by
      replace o : P.e i j ≠ 0 := o
      simp only [map_smul, LinearMap.smul_apply, t.ad_B_E_L_identity, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨d, d0, fun k => ⟨⟨denominator_monotone (d1 k) (fin h c.1 1), ?_⟩, d2 k, ?_⟩⟩ <;> rw [q]
    · exact denominator_monotone (filter_mul_step (filter_mul_step (up (filter_add_step (d1 j) (d1 j))) (property_preserved_under_inverse (filter_bilinear_form_step c.2 (filter_bilinear_form_step c.2 d1 valuation_ring_result_2) (fun k => up (d1 k)) j))) (up (valuation_ring_result_2 k)))
        (fin h c.1 _)
    · exact mul_mem (mul_mem (add_mem (d2 j) (d2 j)) (inv_mem (monotone_predicate_le.commutator_x (monotone_predicate_le.commutator_x d2 n_k_plus_deriv_le_degree_bound) d2 j))) (n_k_plus_deriv_le_degree_bound k)
  choose d d0 d1 using this
  obtain ⟨P', p, q⟩ := scaling P d0 fun i k => (d1 i k).2
  exact ⟨P', ⟨le_trans v (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, denominator_monotone a.2 (fin h c.1 0)⟩), fun i =>
    ⟨(q i).1 ▸ fun k => (d1 i k).1.1, (q i).2 ▸ fun k => (d1 i k).1.2⟩⟩, p, fun i => ⟨_, (q i).1, by
      rw [(q i).2, smul_inv_smul₀ (d0 i)]⟩⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition.eigenspace_filter_bilinear_step
