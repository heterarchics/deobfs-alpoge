import Proofs.integrality_algebraic_bounds
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.algebraic_integrality_bounds_2
open Matrix Finset NumberField IntermediateField Polynomial galois_valuation_matrix_polynomial p_adic_norm_denominator_and_twist_reduction matrix_valuation_torsion analytic_matrix_implicit_function
open Module (finrank)
open E (vector_field_and_frame_conditions)
open lie_adjugation_intertwining (is_integer_matrix_integer_matrix_properties)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
set_option maxHeartbeats 800000 in
theorem nonzero_basepoint_reduction_transfer [fast_growing_bounds_algebraic.T.Sc] [fast_growing_bounds_algebraic.T.has_bound_predicate data_bundle_almost_complex_lattice_automorphic] [h_structure] (exists_root_at_places : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.existence_of_reduction) (faithfulness_of_pairing : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.idempotent_decomposition_bound) (psi : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.extension_step_statement) (map_int_poly_to_rat : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.galois_finite_fiber_bound) (gcd_in_span_bound : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.subfield_integral_element) (pl : uniform_bounded_prime_existence) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.existence_of_main_setup := by
  intro D D' h_remaining_16
  obtain ⟨c₁, exists_root_at_places⟩ := exists_root_at_places D h_remaining_16
  obtain ⟨c₂, faithfulness_of_pairing⟩ := faithfulness_of_pairing D
  obtain ⟨c₃, H₀, F₀, g₀, f₀, t₀, psi⟩ := psi D D'
  have i₀ := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level g₀.1
  have i₁ := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level five_is_in_ring.1
  obtain ⟨c₄, map_int_poly_to_rat⟩ := map_int_poly_to_rat
  obtain ⟨d, hd⟩ : ∃ d, d = (D.n + 1) ^ D.n := ⟨_, rfl⟩
  have shift_monotone_2 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level hd.le
  obtain ⟨d', hd'⟩ : ∃ x, x = d * finrank ℚ ℚ⟮Complex.I⟯ * finrank ℚ F₀ := ⟨_, rfl⟩
  have h_shift_le_12 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level hd'.le
  refine ⟨D.n + D'.n + 2 + d' * d + d' * c₄, fun c hc f => ?_⟩
  obtain ⟨H', F', g', f', hf, t', map_int_poly_to_rat⟩ := map_int_poly_to_rat f
  have i₂ := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level g'.1
  have := adjoin.finiteDimensional (K := ℚ) imaginary_unit_is_integral.tower_top
  obtain ⟨H, h_integrable_7, -, hH⟩ : ∃ H, H ≤ 5 * (H₀ * H' + (H₀ + H')) + (5 + (H₀ * H' + (H₀ + H'))) ∧ TransferData H _ :=
    ⟨_, le_rfl, five_is_in_ring.height_sup_le_bounded_arithmetic_instances_3 (g₀.height_sup_le_bounded_arithmetic_instances_3 g')⟩
  replace h_integrable_7 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level h_integrable_7
  obtain ⟨h_witness_32, gcd_in_span_bound⟩ := gcd_in_span_bound (d' * finrank ℚ F')
  obtain ⟨k, hk⟩ : ∃ x, x = (2 * c).factorial * (transpose_relation D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have shift_le_relation_2 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level hk.le
  obtain ⟨k', hk'⟩ : ∃ x, x = (2 * c).factorial * (transpose_relation D'.L ℤ).det.natAbs := ⟨_, rfl⟩
  have shift_le_monotone_3 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level hk'.le
  obtain ⟨a₁, h₁⟩ : ∃ x, x = (c₁ + (H + 2) + 1) * h_witness_32 := ⟨_, rfl⟩
  have monotone_zero_level := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level h₁.le
  obtain ⟨a₂, h₂⟩ : ∃ x, x = c₁ + (c₁ + 1 + 1) * c₂ + (c₃ + 3) + k + k' + 5 + (a₁ + a₁ + 1) := ⟨_, rfl⟩
  have h_shift_le_11 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level h₂.le
  refine ⟨(d' + 1) * finrank ℚ F', a₂ * 11, fun P => ?_⟩
  by_cases hP : P.natDegree ≤ D.n
  swap
  · exact ⟨F', ⟨⟩, Nat.le_mul_of_pos_left _ d'.succ_pos, hf, fun y U t E x 𝔱 δ e h =>
      let ⟨_, _, _, _, o, _⟩ := exists_root_at_places y U t E x 𝔱 δ h; (hP (e ▸ o)).elim⟩
  obtain ⟨polynomial_expression_quadratic_form_packing_bounds, subtype_mem_t⟩ := root_set_adjoin_bound hP
  obtain ⟨L, hL⟩ : ∃ L : vector_field_and_frame_conditions, L = adjoin ℚ (P.rootSet ℂ) ⊔ ℚ⟮Complex.I⟯ ⊔ F₀ := ⟨_, rfl⟩
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have continuous_linear_map_pi_proj : finrank ℚ L ≤ d' := hL ▸ hd' ▸ (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul_right _ (hd ▸ subtype_mem_t))))
  have fr : FiniteDimensional ℚ ↥(L ⊓ replace_form) := .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left)
  have finrank_sup_le_2 := (finrank_sup_le L F').trans (Nat.mul_le_mul_right _ continuous_linear_map_pi_proj)
  have inf_sup_le_sup : L ⊓ replace_form ⊔ F' ≤ L ⊔ F' := sup_le_sup_right inf_le_left _
  have abs_norm_prod_eq_one : NumberField ↥(L ⊓ replace_form ⊔ F') := ⟨⟩
  have h_number_field : NumberField ↥(L ⊔ F') := ⟨⟩
  have place_ideal : NumberField ↥(L ⊔ (L ⊓ replace_form ⊔ F')) := ⟨⟩
  refine ⟨L ⊓ replace_form ⊔ F', abs_norm_prod_eq_one, ((finrank_le_of_le_right inf_sup_le_sup).trans finrank_sup_le_2).trans (Nat.mul_le_mul_right _ d'.le_succ),
    hf.trans (finrank_le_of_le_right le_sup_right), fun y U t E x 𝔱 δ eisenstein_e2 tr => ?_⟩
  subst eisenstein_e2
  obtain ⟨R, q₁, b₁, scaling_factor_existence, -, hχ⟩ := exists_root_at_places y U t E x 𝔱 δ tr
  have linear_poly_t : adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ L := hL ▸ le_sup_left.trans le_sup_left
  have iterated_shift_composition : ∀ (K : vector_field_and_frame_conditions) [NumberField K], K ≤ L ⊔ F' → (discr K).natAbs ≤ (E + 2) ^ a₁ := fun K _ l =>
    (gcd_in_span_bound _ K {z ∈ L ⊔ F' | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (q₁ + H : ℕ)} _ finrank_sup_le_2 (le_antisymm (by
      have e : L ⊔ F' = adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ⊔ (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F')) := by rw [hL, sup_assoc, sup_assoc]
      refine e.trans_le (sup_le (adjoin_le_iff.2 fun χ m => ?_) (hH.trans (adjoin.mono _ _ _ fun z m =>
        ⟨(le_sup_right.trans e.ge) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩)))
      rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 scaling_factor_existence.pt.2.1.ne') χ]
      refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (subset_adjoin _ _ ⟨mul_mem (_root_.natCast_mem _ _) ((linear_poly_t.trans le_sup_left)
        (subset_adjoin _ _ m)), (hχ χ m).1, fun σ => ?_⟩)
      rw [map_mul, map_natCast, norm_mul, (hχ (σ χ) (rootSet_mapsTo σ.toRingHom.toRatAlgHom m)).2, mul_one, Complex.norm_natCast]
      exact Nat.cast_le.2 (by omega)) (adjoin_le_iff.2 fun z m => m.1)) l fun z m => m.2).trans
        (h₁ ▸ two_pow_q_leq_C ((add_assoc q₁ H 2).trans_le (sum_bounded_by_pow (W := E + 2) (by omega) b₁ (le_A_V_K (by omega) (H + 2)))) _)
  refine ⟨(iterated_shift_composition _ inf_sup_le_sup).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun y' U' B β e e' ψ p p' x' hecke_witness δ' N gp ex ⟨M', m', h_single_index⟩
    iterated_power_tower_bounded_height_finiteness pp h_idempotent_5 abs_le_one_cases ⟨g, g1, g_at_base, j, to_onnf_abbrev⟩ group_action_jet_inverse_transfer ⟨g', modular_existence_of_good_triple, h_g_exists_2, j', full_step_window_eq⟩ ir hN => ?_⟩
  obtain ⟨R', q₂, b₂, norm_of_matrix_mul_vec, height_bound_transfer_abstract, -⟩ := exists_root_at_places y U t E x' hecke_witness δ' group_action_jet_inverse_transfer
  obtain ⟨sl, eL, twisted_eval_hom, ε, μ, w, q₃, b₃, determinant_nat_abs⟩ := faithfulness_of_pairing y U t B E q₁ e x 𝔱 δ R _ gp iterated_power_tower_bounded_height_finiteness.fac.1 tr scaling_factor_existence
  obtain ⟨sl', -, -, _, _, _, _, -, h_faithfulness⟩ := faithfulness_of_pairing y U t B E q₂ e x' hecke_witness δ' R' _ gp iterated_power_tower_bounded_height_finiteness.fac.1 group_action_jet_inverse_transfer norm_of_matrix_mul_vec
  obtain ⟨M, m, bounded_of_succ⟩ := gp.energy_minus_max_def.2
  obtain ⟨embed_to_r_vector, h_bound_45, smul_zero_is_zero⟩ := psi y y' U U' β e e' ψ M M' gp.energy_minus_max_def.1.1 ex.1 iterated_power_tower_bounded_height_finiteness bounded_of_succ h_single_index
  obtain ⟨c0, main_bounded_result, h_smul_zero⟩ := smul_zero_is_zero _ R sl
  obtain ⟨l, hl⟩ : ∃ l, l = [q₁, q₂, q₃, c₃ * M ^ 2, c₃ * M' ^ 2 * g, c₃ * M' ^ 2 * g', k, k', 5, p * p',
    (discr ↥(L ⊓ replace_form ⊔ F')).natAbs + (discr ↥(L ⊔ (L ⊓ replace_form ⊔ F'))).natAbs] := ⟨_, rfl⟩
  have iterate_f_bound : ∀ D : data_bundle_almost_complex_lattice_automorphic, 0 < (2 * c).factorial * (transpose_relation D.L ℤ).det.natAbs := fun D => mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2
    fun z => almost_complex_lattice_automorphic.L.M_nonsingular (R := ℚ) D.mem (by rw [← pure_shimura_bounds_composite_structure.map_special_matrix_preserved (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have q0 : 0 < l.prod := List.prod_pos (by
    have := bounded_of_succ.1
    have := h_single_index.1
    simp only [hl, List.forall_mem_cons]
    exact ⟨scaling_factor_existence.pt.2.1, norm_of_matrix_mul_vec.pt.2.1, determinant_nat_abs.ww.2.2.2.1, by positivity, by positivity, by positivity, hk ▸ iterate_f_bound D, hk' ▸ iterate_f_bound D', by omega,
      mul_pos pp.pos h_idempotent_5.pos, Nat.add_pos_left (Int.natAbs_pos.2 (discr_ne_zero _)) _, by simp⟩)
  have dvd_map : ∀ a ∈ l, a ∣ l.prod := fun a => List.dvd_prod
  generalize hq : l.prod = q at q0 dvd_map
  simp only [hl, List.forall_mem_cons] at dvd_map
  obtain ⟨v1, v2, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6, colon_bound_2, colon_bound, h_triple_bound, v10, concat_five_vectors, -⟩ := dvd_map
  have supported_by_K_only : Lie.matrix_entrywise_bounded_analytic L := hL ▸ lie_algebra_of_join (lie_ideal_adjoin_I scaling_factor_existence.pt.2.2) ⟨f₀, t₀⟩
  have eK : matrix_entries_in_field_weight_decomposition_proximity (L ⊓ replace_form) e := fun a b => ⟨linear_poly_t (eL a b), congrFun₂ twisted_eval_hom a b⟩
  have iK : ∀ {a b : Type} (A : Matrix a b ℂ), (∀ σ : ℂ ≃+* ℂ, is_vanishing_on_set F₀ σ (.refl ℂ) → e.map σ = e → A.map σ = A) →
      matrix_entries_in_field_weight_decomposition_proximity (L ⊓ (L ⊓ replace_form ⊔ F')) A := fun A h a b => (le_inf inf_le_left le_sup_left : L ⊓ replace_form ≤ L ⊓ (L ⊓ replace_form ⊔ F')) (fixed_by_all_equiv_implies_in_field fun σ component_x => congrFun₂ (h σ (fun z o => component_x z
    ⟨(hL ▸ le_sup_right : F₀ ≤ L) o, (t₀ z o σ).2⟩) (ext fun a b => component_x _ (eK a b))) a b)
  have map_sigma_eq : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ε * ε.map σ = ε := fun σ o => by
    obtain ⟨z, hz⟩ := determinant_nat_abs.fa.2.2.2 _ (pure_shimura_bounds_composite_structure.map_mulVecLin_commutes σ determinant_nat_abs.fa.2.2.1)
    have := congrArg (· * e) hz
    simp only [mul_assoc, smul_mul_assoc, show ε.map σ * e = e by rw [← o, ← Matrix.map_mul, determinant_nat_abs.fa.2.1], determinant_nat_abs.fa.2.1] at this
    rw [hz, ← smul_left_injective ℂ (fun z => determinant_nat_abs.mu.2.2.2.1 (by rw [z, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
  have pi : ∀ (T : Submodule ℂ _) (R : weight_space_structure D.L T) i, R.π i * R.π i = R.π i := fun T R i => pure_shimura_bounds_composite_structure.eigenvector_separation fun y => by
    obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [← mulVec_mulVec, ← o, mulVec_smul, (R.existence_of_commuting_projection i).2.1]
  refine ⟨q, hq ▸ (List.prod_le_pow_card l ((B + E + p + p' + 2) ^ a₂) ?_).trans_eq (by rw [hl, pow_mul]; rfl),
    ⟨⟨δ, δ', R, R', L, _, ε, μ, w, (3 + 4 * Complex.I) / 5, ⟨h_remaining_16, gp.energy_minus_max_def.1.1, iterated_power_tower_bounded_height_finiteness, pp, h_idempotent_5, abs_le_one_cases, v10, ir, hN⟩,
    ⟨⟨⟨scaling_factor_existence.pt.1, q0, supported_by_K_only⟩, fun i => let ⟨a, b, c, d, e⟩ := scaling_factor_existence.pr i; ⟨a, zmultiples_of_dvd b v1, fun x y => linear_poly_t (c x y), fun x => linear_poly_t (d x), e⟩,
      fun c a m z => ⟨(scaling_factor_existence.to_onnf_abbrev c a m z).1, fun j => linear_poly_t ((scaling_factor_existence.to_onnf_abbrev c a m z).2 j)⟩⟩, ⟨⟨norm_of_matrix_mul_vec.pt.1, q0, norm_of_matrix_mul_vec.pt.2.2⟩, fun i =>
      ⟨(norm_of_matrix_mul_vec.pr i).1, zmultiples_of_dvd (norm_of_matrix_mul_vec.pr i).2.1 v2, (norm_of_matrix_mul_vec.pr i).2.2⟩, norm_of_matrix_mul_vec.to_onnf_abbrev⟩, (finrank_sup_le _ _).trans
        ((Nat.mul_le_mul continuous_linear_map_pi_proj (hd ▸ (root_set_adjoin_bound height_bound_transfer_abstract).2)).trans (by omega))⟩,
    ⟨⟨determinant_nat_abs.fa, determinant_nat_abs.mu, let ⟨a, b, c, _, e, f, g⟩ := determinant_nat_abs.ww; ⟨a, b, c, q0, zmultiples_of_dvd e v3, zmultiples_of_dvd f v3, g⟩⟩, h_faithfulness.mu.2.2.2.2.2, embed_to_r_vector, sl, sl',
      zmultiples_of_dvd main_bounded_result bound_g_by_beta_J⟩, fun v o => ?_, ⟨⟨inferInstance, fun z m σ => ⟨equiv_preserves_join (L := L ⊓ replace_form) (σ := σ) (fun z m => ⟨(supported_by_K_only.2.2 σ z m.1).1,
        (supported_by_K_only.2.2 σ z m.1).2.symm.trans (congrArg σ m.2)⟩) (fun z m => (t' z m σ).1) z m,
      sup_le (c := replace_form) inf_le_right (fun z m => (t' z m σ).2) m⟩⟩, fun z m o => (le_sup_left : L ⊓ replace_form ≤ _) ⟨m, o⟩, iK e fun _ _ => id,
      iK ε fun σ _ o => ?_, iK ψ h_bound_45, fun l v => ?_, abs_norm_prod_eq_one, place_ideal, Nat.le_of_dvd q0 concat_five_vectors⟩, ?_, by
        simp only [star_div₀, star_add, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        linear_combination (-16 / 25) * Complex.I_mul_I, ?_, fun _ o _ => gauss_integer_not_root_of_unity o⟩⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
    have matrix_determinant_diophantine_approximation : 2 ≤ W := by omega
    have up : ∀ {x a}, x ≤ W ^ a → a ≤ a₂ → x ≤ W ^ a₂ := fun h o => h.trans (Nat.pow_le_pow_right (by omega) o)
    have sub_zero_one : ∀ {x a}, x ≤ (E + 2) ^ a → x ≤ W ^ a := fun h => h.trans (Nat.pow_le_pow_left (by omega) _)
    have triple_product_of_t_minus_one_is_zero : ∀ {x y}, x ≤ W → y ≤ W → c₃ * x ^ 2 * y ≤ W ^ a₂ := fun h o => up (a := c₃ + 2 + 1) (by
      rw [pow_succ W, pow_add W]; exact Nat.mul_le_mul (Nat.mul_le_mul (le_A_V_K matrix_determinant_diophantine_approximation _) (Nat.pow_le_pow_left h 2)) o) (by omega)
    simp only [hl, List.forall_mem_cons, ← hW]
    exact ⟨up (sub_zero_one b₁) (by omega), up (sub_zero_one b₂) (by omega), up (b₃.trans (two_pow_q_leq_C ((by omega : B + q₁ + 2 ≤ q₁ + W).trans
      (sum_bounded_by_pow matrix_determinant_diophantine_approximation (sub_zero_one b₁) (pow_one W).ge)) _)) (by omega), mul_one (c₃ * _) ▸ triple_product_of_t_minus_one_is_zero (by omega) (by omega), triple_product_of_t_minus_one_is_zero (by omega) (by omega),
      triple_product_of_t_minus_one_is_zero (by omega) (by omega), up (le_A_V_K matrix_determinant_diophantine_approximation _) (by omega), up (le_A_V_K matrix_determinant_diophantine_approximation _) (by omega), up (le_A_V_K matrix_determinant_diophantine_approximation _) (by omega),
      up (a := 2) ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq W).symm) (by omega), up (sum_bounded_by_pow matrix_determinant_diophantine_approximation (sub_zero_one (iterated_shift_composition _ inf_sup_le_sup))
        (sub_zero_one (iterated_shift_composition _ (sup_le le_sup_left inf_sup_le_sup)))) (by omega), by simp⟩
  · have n1 : ∀ a : ℕ, v.ν a ≤ 1 := fun a => (pl 2).2.1 v _ (isIntegral_natCast a)
    replace o : v.ν p * v.ν p' = 1 := (map_mul _ _ _).symm.trans o
    exact ⟨⟨valuation_factorial_determinant_bound pl v D q0 (by omega) (hk ▸ colon_bound_2), valuation_factorial_determinant_bound pl v D' q0 (by omega) (hk' ▸ colon_bound)⟩, ⟨embed_to_r_vector, sl, sl'⟩,
      valuation_bound_of_mapped_matrix v pl q0 (.refl ℂ) (zmultiples_of_dvd main_bounded_result bound_g_by_beta_J), valuation_bound_of_mapped_matrix v pl q0 (.refl ℂ) (zmultiples_of_dvd h_smul_zero ((dvd_mul_right _ _).trans height_one_spectrum_at_five)),
      fun i => valuation_bound_of_mapped_matrix v pl q0 (.refl ℂ) (zmultiples_of_dvd (scaling_factor_existence.pr i).2.1 v1), fun i => valuation_bound_of_mapped_matrix v pl q0 (.refl ℂ) (zmultiples_of_dvd (norm_of_matrix_mul_vec.pr i).2.1 v2),
      fun i => h_mu_property pl v q0 height_one_spectrum_at_five ((n1 p).antisymm (o.ge.trans (mul_le_of_le_one_right (v.ν.nonneg _) (n1 p')))) embed_to_r_vector.2.1.1 embed_to_r_vector.2.2.2.1 h_smul_zero
        (to_onnf_abbrev _ (scaling_factor_existence.pr i).1 (pi _ R i)), fun i => h_mu_property pl v q0 v6 ((n1 p').antisymm (o.ge.trans (mul_le_of_le_one_left (v.ν.nonneg _)
          (n1 p)))) embed_to_r_vector.2.1.1 embed_to_r_vector.2.2.2.1 h_smul_zero (full_step_window_eq _ (norm_of_matrix_mul_vec.pr i).1 (pi _ R' i))⟩
  · have := congrArg (·.map σ) (map_sigma_eq σ.symm (ext fun a b => σ.symm_apply_eq.2 (congrFun₂ o a b).symm))
    simp only [Matrix.map_mul, Matrix.map_map, show ⇑σ ∘ ⇑σ.symm = id from funext σ.apply_symm_apply, Matrix.map_id] at this
    rw [← this, padic_centralizer_bound.commutativity_in_padic_centralizer_bound D.mem (pure_shimura_bounds_composite_structure.map_mulVecLin_commutes σ determinant_nat_abs.fa.2.2.1) determinant_nat_abs.fa.2.2.1, map_sigma_eq σ o]
  · obtain ⟨s, s1, s2⟩ := few_optimal_unfold L
    obtain ⟨s', s1', s2'⟩ := map_int_poly_to_rat l v
    classical
    refine ⟨(s ×ˢ s').image fun a => Classical.epsilon fun σ => is_vanishing_on_set L σ a.1 ∧ is_vanishing_on_set F' σ a.2, card_image_le.trans ((card_product _ _).trans_le
      ((Nat.mul_le_mul (s1.trans continuous_linear_map_pi_proj) s1').trans (by omega))), fun σ col_dot_symm => ?_⟩
    obtain ⟨τ, m, a⟩ := s2 σ
    obtain ⟨τ', m', a'⟩ := s2' σ col_dot_symm
    have := Classical.epsilon_spec (p := fun σ => is_vanishing_on_set L σ τ ∧ is_vanishing_on_set F' σ τ') ⟨σ, a, a'⟩
    exact ⟨_, mem_image_of_mem _ (mk_mem_product m m'), semilinear_sup (fun z o => (a z o.1).trans (this.1 z o.1).symm)
      fun z o => (a' z o).trans (this.2 z o).symm⟩
  · exact div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) ((hL ▸ le_sup_right.trans le_sup_left : _ ≤ L)
      (mem_adjoin_simple_self _ _)))) (ofNat_mem _ _)
  · obtain ⟨z, rfl⟩ := h_triple_bound
    convert (isIntegral_natCast z).mul ((isIntegral_natCast 3).add ((isIntegral_natCast 4).mul imaginary_unit_is_integral)) using 1
    push_cast; ring
end almost_complex_lattice_automorphic.weight_decomposition_proximity.algebraic_integrality_bounds_2
