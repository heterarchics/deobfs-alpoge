import Proofs.galois_conjugate_embedding
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order IsLocalRing
open frobenius_lift_framework (graded_structure)
open filtration_structure_module_map_teichmuller_2 (bounded_degree_condition_witness_weighted_valuation main_arithmetic_geometry_results ex strict_weight_vanishing)
variable {n l : ℕ} {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {μ : Fin l → ℤ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {g u : sq_matrix n R} {Z : vec_2 n R}
theorem iff_nonneg : strict_weight_vanishing H μ g ↔ g ∈ approx_condition_A H R (differential_matrix_data μ) := forall₂_congr fun i j => imp_congr_left (by
  rw [← sub_neg, ← sub_dotProduct]; exact not_le.symm)
theorem ex_base_change (φ : R →+* R') (h : IsUnit (2 : R)) : φ.mapMatrix (ex H Z) = ex H fun i => φ (Z i) := by
  have h' : IsUnit (2 : R') := map_ofNat φ 2 ▸ h.map φ
  rw [ex, ex, map_add, map_add, map_one, differential_order.map_ad_map, ← differential_order.map_ad_map, ← map_pow, ← show φ (Ring.inverse 2) = Ring.inverse 2 from
    h'.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ h', ← map_ofNat φ 2, ← map_mul, Ring.mul_inverse_cancel _ h, map_one])]
  exact congrArg _ (Matrix.ext fun _ _ => map_mul φ _ _)
theorem ad_in_dot_neg_one (h : main_arithmetic_geometry_results H μ Λ Z) : ad H.L R Z ∈ approx_condition_A H R {v | v ⬝ᵥ μ = -1} := ad_vanishing_in_weight_support fun i f => by_contra fun z => f (h i z).1
theorem product_in_dot_level_set {A B : sq_matrix n R} {a b : ℤ} (h : A ∈ approx_condition_A H R {v | v ⬝ᵥ μ = a}) (k : B ∈ approx_condition_A H R {v | v ⬝ᵥ μ = b}) :
    A * B ∈ approx_condition_A H R {v | v ⬝ᵥ μ = a + b} := weight_support_mul h k fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)
theorem exists_Z_repr_u (γ : hypothesis_structure_nonzero_weights H R) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : u ∈ p_adic_field_data H Λ ⊤ (-μ)) : ∃ Z, main_arithmetic_geometry_results H μ Λ Z ∧ u = ex H Z := by
  refine induction_on_U (P := fun u => ∃ Z, main_arithmetic_geometry_results H μ Λ Z ∧ u = ex H Z) ⟨0, fun _ z => (z rfl).elim, by simp [ex, ad_zero_simultaneous_diagonalization_lie]⟩
    (fun i _ b a _ => ⟨a • Pi.single i 1, fun j z => ?_, by rw [ex, ad_smul_linear_bilinear_symplectic_bounds, smul_pow, smul_smul, x]⟩) ?_ h
  · obtain rfl : j = i := by_contra fun f => z (by simp [f])
    exact ⟨by have := b.2; have := abs_le.1 (c j); rw [dotProduct_neg] at *; omega, b.1⟩
  rintro _ _ ⟨Z, a, rfl⟩ ⟨Z', b, rfl⟩
  refine ⟨Z + Z', fun i z => (em (Z i = 0)).elim (fun f => b i fun f' => z (by simp [f, f'])) (a i), ?_⟩
  have t : ∀ {M : sq_matrix n R}, M ∈ approx_condition_A H R {v | v ⬝ᵥ μ = -1 + -1 + -1} → M = 0 := fun k => Matrix.ext fun i j => k i j fun f => by
    have := abs_le.1 (c i)
    have := abs_le.1 (c j)
    rw [Set.mem_setOf, sub_dotProduct] at f
    omega
  have t1 := t (product_in_dot_level_set (product_in_dot_level_set (ad_in_dot_neg_one a) (ad_in_dot_neg_one b)) (ad_in_dot_neg_one b))
  have t2 := t (product_in_dot_level_set (product_in_dot_level_set (ad_in_dot_neg_one a) (ad_in_dot_neg_one a)) (ad_in_dot_neg_one b))
  have cm := ad_antisymmetry_lie_algebra_adjoint_properties (L := H.L) Z Z'
  rw [show ad H.L R Z *ᵥ Z' = 0 from funext fun i => mulVec_composite_vanishing (S' := {v | v ⬝ᵥ μ = -1}) (S'' := {v | v ⬝ᵥ μ = -1 + -1}) (ad_in_dot_neg_one a)
    (fun j f => by_contra fun z => f (b j z).1) (fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)) i fun f => by
      have := abs_le.1 (c i)
      rw [Set.mem_setOf] at f
      omega, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at cm
  have := Ring.mul_inverse_cancel _ γ.two
  simp only [ex, ad_additive_adjoint_structure_constants, sq, mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← mul_assoc, t1, t2, ← cm,
    zero_mul, smul_zero, smul_add]
  linear_combination (norm := module) (-this) • (ad H.L R Z * ad H.L R Z')
theorem map_preserves_special_vectors_and_weights (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ def_root_group_frobenius H Λ ⊤) : g.map φ ∈ def_root_group_frobenius H Λ ⊤ :=
  let ⟨a, w, b, c⟩ := h; ⟨group_map_ring_hom_preserves_membership φ h2 (fun _ _ => trivial) a, w, fun i j f => (congrArg φ (b i j f)).trans φ.map_zero, c⟩
end
theorem field_embedding_preserves_T {K F : Type} [Field K] [Field F] (γ : conjunction_prop_special_vectors_and_weights H K) (ι : K →+* F) {g : sq_matrix n K} (h : g.map ι ∈ T H ⊤) : g ∈ T H ⊤ :=
  mem_G_implies_mem_T (all_ones_satisfies_weight_condition (Λ := ⊤) γ.d.constant_direction_field) (main_height_and_denominator_result γ ι (differential_order.torus_in_group_G h))
theorem low : filtration_structure_module_map_teichmuller_2.lub_bound_property := fun n l H σ => σ.parameterized_level_map.imp fun c h => ⟨h.1, fun Λ μ b F _ O v d ok k matrix_right_inverse matrix_left_inverse => by
  have γ : conjunction_prop_special_vectors_and_weights H O.toSubring := ⟨(h.2 c le_rfl _ ok.lift_mul_invariance).1, (h.2 c le_rfl _ ok.lift_mul_invariance).2⟩
  have δ := (γ.map (residue _)).d.tohypothesis_structure_nonzero_weights
  obtain ⟨M, m, rfl⟩ := differential_order.G_over_A_lifts_to_top γ.d.two matrix_right_inverse
  obtain ⟨M', m', e⟩ := G_has_inverses γ.d.tohypothesis_structure_nonzero_weights m
  have s : (residue _).mapMatrix M ∈ approx_condition_A H _ (differential_matrix_data μ) := iff_nonneg.1 fun i j f => (residue_eq_zero_iff _).2 ((residue_zero_iff_valuation_lt_one_etale_ring_hom d _).2 (by
    have := matrix_left_inverse i j f
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this))
  obtain ⟨u, u1, u', double_submodule_via_product, y, one_le_y_x, rfl⟩ := γ.x.at_2 γ.d (ν := μ) m' ((isUnit_map_iff (residue _) _).1 (IsUnit.of_mul_eq_one
    (lead H μ ((residue _).mapMatrix M)) (by
      rw [lead_map_commutes, ← lead_mul_of_cone_membership (.inr (nonneg_stabilizer_decomposition s).2), ← map_mul, mul_eq_one_comm.1 e, map_one, lead_one_eq_one])))
  have cn : ∀ {y u : sq_matrix n O.toSubring}, y ∈ G H (weight_ker_subgroup Λ μ) ⊤ → u ∈ p_adic_field_data H Λ ⊤ μ → y ∈ approx_condition_A H _ (differential_matrix_data μ) ∧ u ∈ approx_condition_A H _ (differential_matrix_data μ) :=
    fun p q => ⟨weight_support_monotone (G_subset p) fun _ f => f.2.ge, γ.d.tohypothesis_structure_nonzero_weights.mem_unipotent_of_mem_congruous q⟩
  obtain ⟨z, integer_matrix_one, total_scale⟩ := U_has_inverses γ.d.tohypothesis_structure_nonzero_weights u1
  obtain ⟨z', power_p_minus_one_in_closure, four_vector_interleave⟩ := U_has_inverses γ.d.tohypothesis_structure_nonzero_weights double_submodule_via_product
  obtain ⟨y', y2, h_zero_set_cover⟩ := G_has_inverses γ.d.tohypothesis_structure_nonzero_weights one_le_y_x
  have f : (residue _).mapMatrix z = 1 := sub_eq_zero.1 (projection_zero_index (S := differential_matrix_data μ) (sub_mem (by
      rw [← left_inv_eq_right_inv (show y * u' * M * u = 1 from mul_eq_one_comm.1 (by
        rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e])) total_scale, map_mul]
      exact weight_support_mul (fun i j f => (congrArg (residue _) (weight_support_mul (cn one_le_y_x double_submodule_via_product).1 (cn one_le_y_x double_submodule_via_product).2 (fun _ p _ q => add_mem p q) i j f)).trans
        (map_zero _)) s fun _ p _ q => add_mem p q) (diagonal_mem_unipotent_submonoid (zero_mem (differential_matrix_data μ)) _))
    ((graded_piece_characterization δ).1 (unit_group_map_ring_hom_preserves_membership _ γ.d.two integer_matrix_one)).2 fun v p q => by
      have : 0 ≤ v ⬝ᵥ μ := p
      have := q.2
      rw [dotProduct_neg] at this
      omega)
  obtain ⟨Z, a, rfl⟩ := exists_Z_repr_u γ.d.tohypothesis_structure_nonzero_weights b u1
  have lo : ∀ {R : Type} [CommRing R] (φ : O.toSubring →+* R), main_arithmetic_geometry_results H μ Λ fun i => φ (Z i) := fun φ i z =>
    a i fun f => z ((congrArg φ f).trans φ.map_zero)
  refine ⟨_, lo O.toSubring.subtype, fun i => ?_, ?_⟩
  · have := congrArg (residue _).mapMatrix total_scale
    rw [map_mul, f, mul_one, map_one, ex_base_change _ γ.d.two, ex, add_assoc, add_eq_left, sq] at this
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    exact (residue_zero_iff_valuation_lt_one_etale_ring_hom d _).1 ((residue_eq_zero_iff _).1 (congrFun (δ.inj (projection_zero_index (ad_in_dot_neg_one (lo _)) ((eq_neg_of_add_eq_zero_left this).symm ▸
      neg_mem (Submodule.smul_mem _ _ (product_in_dot_level_set (ad_in_dot_neg_one (lo _)) (ad_in_dot_neg_one (lo _))))) fun v p q => by
        rw [Set.mem_setOf] at p q
        omega)) i))
  rw [← ex_base_change _ γ.d.two, ← map_mul, left_inv_eq_right_inv (show M * ex H Z * (y * u') = 1 by
    rw [mul_assoc, ← mul_assoc _ y, e]) (product_of_inverses h_zero_set_cover four_vector_interleave)]
  exact fun i j f => congrArg Subtype.val (iff_nonneg.2 (weight_support_mul (cn y2 power_p_minus_one_in_closure).2 (cn y2 power_p_minus_one_in_closure).1 fun _ p _ q => add_mem p q) i j f)⟩

theorem lift_preserves_property_probabilistic_independence_bounds : filtration_structure_module_map_teichmuller_2.final_implication_chain_p_adic_valuation_galois_2 := fun ext _ fiber_norm_scaling lo co s => by
  have σ := s.hH.1
  obtain ⟨ε, c1, ε0, fiber_norm_scaling⟩ := fiber_norm_scaling s
  obtain ⟨c2, -, lo⟩ := lo _ _ _ σ
  obtain ⟨abs_le_one_cases, -, co⟩ := co _ _ _ σ
  obtain ⟨c0, -, h0⟩ := σ.parameterized_level_map
  obtain ⟨d, hd⟩ : ∃ d, d = s.s.N.factorial * ε.factorial := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ by positivity
  obtain ⟨c, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ : ∃ c, d ∣ c ∧ 2 * d ≤ c ∧ c0 + c1 + c2 + abs_le_one_cases + 2 * ε < c :=
    ⟨d * (c0 + c1 + c2 + abs_le_one_cases + 2 * ε + 2), dvd_mul_right _ _, by nlinarith, by nlinarith⟩
  refine ⟨c, by omega, fun p e twisted_eval_hom hp Λ b ϱ B weighted_assignment_eval tor it extract_witness_from_existential_bounded_field_degree_framework => ?_⟩
  obtain ⟨F, E, over_preserves_membership⟩ := ext p e ε ε0 (by omega)
  obtain ⟨t, t1, bound_3, height_zero_real, r, sz, nn⟩ := fiber_norm_scaling p e twisted_eval_hom (by omega) F E over_preserves_membership Λ ϱ B tor extract_witness_from_existential_bounded_field_degree_framework
  subst twisted_eval_hom
  obtain ⟨w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := over_preserves_membership.base
  have pr := E.laurent_quotient_is_power_series.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => distance_bound_for_approximants_probabilistic_independence_bounds E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : conjunction_prop_special_vectors_and_weights e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have gamma_inv_map := (unit_inverse_in_group E γ).d.tohypothesis_structure_nonzero_weights
  have set_matrix_gamma := (isomorphism_property_F E γ).d.tohypothesis_structure_nonzero_weights
  have iso_property := isomorphism_property_O E γ
  have h_monomial_map := (isomorphism_property_F E γ).map F.subtype
  have φ := monic_polynomial_eval E.laurent_quotient_is_power_series.2.1
  have inverse_right_mul_eq_one : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have cc : ∀ g, e.C g = (g.map E.ι).map F.subtype := fun g => Matrix.ext fun _ _ => (w_is_grade_zero _).symm
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := inverse_in_group_G set_matrix_gamma height_zero_real
  obtain ⟨t', -, t2⟩ := differential_order.T_has_inverses t1
  have bounded_of_succ : ∀ j, e.is_toroidal_homomorphism ϱ j → (bound_3⁻¹ * j.map E.ι * bound_3).map F.subtype = ϱ⁻¹ * e.C j * ϱ := fun j a => by
    rw [Matrix.map_mul, Matrix.map_mul, left_inv_eq_right_inv (map_one_eq_one_congruence_adic_lifting F.subtype minimum_exponential_sum_implies_zero_derivative) (r.symm ▸ product_of_inverses
      (inverse_in_group_G h_monomial_map.d.tohypothesis_structure_nonzero_weights tor.1).2.1 t2), r, ← cc, ← mul_assoc, mul_assoc t', mul_assoc t', mul_assoc t', T_H_A_commutative a.2 t1,
      lift_factorization_existence (mul_eq_one_comm.1 t2)]
  have formal_derivative_coeffwise : ∀ j, e.is_toroidal_homomorphism ϱ j → bound_3⁻¹ * j.map E.ι * bound_3 ∈ T e.H ⊤ := fun j a => field_embedding_preserves_T (isomorphism_property_F E γ) F.subtype ((bounded_of_succ j a).symm ▸ a.2)
  have cone_membership_divisibility : ∀ j, e.is_toroidal_homomorphism ϱ j → j ∈ G e.H Λ ⊤ := fun j a => main_height_and_denominator_result (unit_inverse_in_group E γ) E.ι (by
    have := mul_mem (mul_mem height_zero_real (differential_order.torus_in_group_G (formal_derivative_coeffwise j a))) r1
    rwa [mul_assoc bound_3⁻¹, lift_factorization_existence r2, mul_assoc _ bound_3, r2, mul_one] at this)
  have bs : b.map E.σ = b := W_cubed_zero.symm ▸ it.1
  obtain ⟨h, h1, ⟨k, matrix_right_inverse, matrix_left_inverse⟩, s1, s2, cancellation_mod_three, w, n1, y, one_le_y_x, y2, h_zero_set_cover⟩ := co Λ p ε _ _ E e.μ b bound_3 (by omega) inverse_right_mul_eq_one (by
    have := weighted_assignment_eval.2
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one, ← w_of_EE_identity, ← w_of_WEx_identity] at this) bs height_zero_real (formal_derivative_coeffwise b it) nn
  obtain ⟨h2, h3, h4⟩ := inverse_in_group_G gamma_inv_map h1
  have pp : ∀ j, e.is_toroidal_homomorphism ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → filtration_structure_module_map_teichmuller_2.poly_q E.O E.v (bound_3⁻¹ * j.map E.ι * bound_3) := by
    intro j a q i i'
    obtain ⟨δ, f⟩ := torus_element_is_diagonal (formal_derivative_coeffwise j a)
    replace q : e.v.ν (δ i - 1 : F) < 1 := by simpa [← bounded_of_succ j a, f] using q i
    rw [f, ← diagonal_one, diagonal_sub, diagonal_apply]
    split_ifs
    · rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
      refine (residue_zero_iff_valuation_lt_one_etale_ring_hom E.laurent_quotient_is_power_series.2.1 ⟨_, (W_Ex_zero_if_EE_eigen _).2 q.le⟩).1 fun z => z.exists_right_inv.elim fun x z => ?_
      have : e.v.ν ((δ i - 1 : F) * (x.1 : F)) = e.v.ν 1 := congrArg (fun a : E.O => e.v.ν a.1) z
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) q ((W_Ex_zero_if_EE_eigen _).1 x.2)).ne this
    · simp
  refine ⟨h, ⟨h1, k, w_of_EE_identity ▸ matrix_right_inverse, 1, one_mem _, by rw [mul_one, ← w_of_WEx_identity, ← W_cubed_zero, matrix_left_inverse]⟩, fun i j => ?_, fun j a q =>
    ⟨_, w_of_EE_identity ▸ G_monotone_in_Lambda le_top (s2 j (cone_membership_divisibility j a) (pp j a q)), by rw [mul_assoc, lift_factorization_existence h3]⟩, ⟨d * (p ^ d - 1),
      Nat.mul_pos d0 (Nat.sub_pos_of_lt (Nat.one_lt_pow d0.ne' pr.one_lt)), (Nat.mul_le_mul (Nat.lt_pow_self pr.one_lt).le
        (Nat.sub_le _ _)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right pr.pos (by omega)),
      mul_dvd_mul (bound_iterated.mul_right _) ((dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun i => (p ^ i - 1) ^ c)
        (Finset.mem_Icc.2 ⟨d0, by omega⟩))), _, w_of_EE_identity ▸ G_monotone_in_Lambda le_top cancellation_mod_three, by rw [lift_factorization_existence h3, W_cubed_zero, hd]⟩,
    map_power_in_t h_monomial_map e.v.σ tor.1 (tor.2.2 _ fun a => (e.v.fr a).1) ((hd ▸ dvd_mul_right _ _ : _ ∣ d).trans bound_iterated), fun N => ?_⟩
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show c1 * B + 1 ≤ c * (B + 1) by nlinarith)
    have := mem_matrix_iff_entrywise.1 (smem_smul_mem_smem (pow_mem (natCast_mem E.O.toSubring p) q) (mul_mem (mem_matrix_iff_entrywise (M := (p : F) ^ (c1 * B) • bound_3).2 sz)
      (mem_matrix_iff_entrywise (M := (p : F) • (bound_3⁻¹ * h.map E.ι)).2 s1))) i j
    rw [smul_mul_smul_comm, lift_factorization_existence r2, smul_smul, ← pow_succ, ← pow_add, add_comm, ← hq] at this
    rw [← w_of_EE_identity, ← E.int, map_mul, map_pow, map_natCast]
    exact this
  have over_spec_of : ∀ a ∈ E.O.toSubring, (E.s : F →+* F) a ∈ E.O.toSubring := fun a => (E.iso a).1.2
  have e2_matrix_product : ∀ a : F, E.s (a / E.v) = E.s a / E.v := fun a => by rw [map_div₀, E.p_adic_main_theorem.2.1]
  obtain ⟨g1, ⟨k, matrix_right_inverse, matrix_left_inverse⟩, w, n1, y, one_le_y_x, y2, q, q_bracket_bound, pm_identity⟩ : e.iterated_twist b N h ∈ G e.H Λ ⊤ ∧ (∃ k ∈ G e.H Λ E.W.toSubring,
      b * (e.iterated_twist b N h).map E.σ = e.iterated_twist b N h * (k * e.H.nat_poly_bound_growth_bound_predicates e.μ E.ϖ)) ∧ ∃ w ∈ def_root_group_frobenius e.H Λ ⊤, ∃ y ∈ G e.H Λ E.O.toSubring,
      filtration_structure_module_map_teichmuller_2.poly_q E.O E.v y ∧ ∃ q, strict_weight_vanishing e.H e.μ q ∧ (e.iterated_twist b N h).map E.ι * y = bound_3 * w * q := by
    induction N with
    | zero => exact ⟨h1, ⟨k, matrix_right_inverse, by rw [← matrix_left_inverse, mul_assoc]; exact (lift_factorization_existence h3 _).symm⟩, w, (isomorphism_property_F E γ).d.normal_subgroup_in_torus n1, y, one_le_y_x, y2, _, h_zero_set_cover, by
        rw [mul_assoc _⁻¹]; exact (lift_factorization_existence (inverse_in_group_G set_matrix_gamma (mul_mem height_zero_real n1.1)).2.1 _).symm⟩
    | succ N ih =>
      obtain ⟨g1, ⟨k, matrix_right_inverse, matrix_left_inverse⟩, w, n1, y, one_le_y_x, y2, q, q_bracket_bound, pm_identity⟩ := ih
      rw [filtration_structure_module_map_teichmuller_2.Loc.iterated_twist, ← W_cubed_zero]
      refine ⟨mul_mem (cone_membership_divisibility b it) (group_map_ring_hom_preserves_membership (E.σ : e.K →+* e.K) gamma_inv_map.two (fun _ _ => trivial) g1),
        ⟨k.map E.σ, group_map_ring_hom_preserves_membership (E.σ : e.K →+* e.K) gamma_inv_map.two (sigma_mem_W_iff E) matrix_right_inverse, by
          rw [mul_assoc, ← ideal_fixed_by_sigma, ← Matrix.map_mul, ← Matrix.map_mul, ← matrix_left_inverse]⟩, _, def_root_group_frobenius.mul (def_root_group_frobenius.mul (def_root_group_frobenius.tor (formal_derivative_coeffwise b it))
          ((isomorphism_property_F E γ).d.normal_subgroup_in_torus ⟨G_monotone_in_A le_top (nn _ (.inl rfl)).1, (nn _ (.inl rfl)).2⟩)) (map_preserves_special_vectors_and_weights (E.s : F →+* F) set_matrix_gamma.two n1),
        y.map E.s, group_map_ring_hom_preserves_membership _ set_matrix_gamma.two over_spec_of one_le_y_x, fun i j => ?_, q.map E.s, fun i j f => (congrArg E.s (q_bracket_bound i j f)).trans (map_zero _), ?_⟩
      · have := (E.iso _).1.2 (y2 i j)
        rwa [e2_matrix_product, Matrix.sub_apply, map_sub, show E.s ((1 : sq_matrix _ F) i j) = _ from
          matrix_eq_entrywise (Matrix.map_one E.s (map_zero _) (map_one _)) i j] at this
      · rw [Matrix.map_mul, algebraic_element, mul_assoc, ← Matrix.map_mul, pm_identity]
        simp only [Matrix.map_mul, mul_assoc, lift_factorization_existence r2, RingHom.coe_coe]
  generalize e.iterated_twist b N h = g at *
  have shift_two := def_root_group_frobenius.mul (def_root_group_frobenius.tor t1) (map_preserves_special_vectors_and_weights F.subtype set_matrix_gamma.two n1)
  refine ⟨_, def_root_group_frobenius.N h_monomial_map.d.tohypothesis_structure_nonzero_weights shift_two, ?_⟩
  rintro _ a ⟨z, integer_matrix_one, rfl⟩ ⟨z', total_scale, power_p_minus_one_in_closure⟩
  rw [← w_of_EE_identity] at integer_matrix_one total_scale
  obtain ⟨g2, -, eta2_over_eta3_cubed⟩ := inverse_in_group_G gamma_inv_map g1
  obtain ⟨unit_shift_lemma, -, pair_four_eq_neg_2⟩ := inverse_in_group_G gamma_inv_map matrix_right_inverse
  obtain ⟨def_delta_weighted_term, h_self_of_nhds_2, h_pred⟩ := inverse_in_group_G set_matrix_gamma one_le_y_x
  have four_vector_interleave := group_preservation_W_to_O E γ (γ.d.int (lift_factorization_existence eta2_over_eta3_cubed z ▸ mul_mem g2 a) (differential_order.G_entries_in_A γ.d.two integer_matrix_one))
  have convexity_bound : e.H.nat_poly_bound_growth_bound_predicates e.μ E.ϖ * z.map E.σ * e.H.nat_poly_bound_growth_bound_predicates (-e.μ) E.ϖ = k⁻¹ * z * z' := by
    rw [← mul_one (_ * z'), ← mul_inverse_eq_one (H := e.H) e.μ E.ϖ, ← mul_assoc, mul_assoc _ z', w_of_WEx_identity, ← power_p_minus_one_in_closure, ← w_of_WEx_identity, ← W_cubed_zero, Matrix.map_mul,
      Matrix.mul_inv_rev, mul_assoc _ b, ← mul_assoc b, matrix_left_inverse]
    simp only [mul_assoc, lift_factorization_existence eta2_over_eta3_cubed, lift_factorization_existence pair_four_eq_neg_2, lift_factorization_existence (inverse_in_group_G gamma_inv_map integer_matrix_one).2.1]
  obtain ⟨Z, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := lo Λ e.μ inverse_right_mul_eq_one F E.O E.v E.laurent_quotient_is_power_series.2.1 ((unit_has_inverse_in_subring ((u c2 (by omega)).map (E_ring_hom_W_to_O E))).imp fun _ f =>
    ⟨f.1, by simpa [mul_comm] using f.2⟩) _ (mul_mem def_delta_weighted_term four_vector_interleave) fun i j f => by
      have a1 := mem_matrix_iff_entrywise.1 ((iff_congruent_mod_v.1 y2).matrix_conjugate (mem_G_implies_smem iso_property def_delta_weighted_term) (mem_G_implies_smem iso_property four_vector_interleave)) i j
      have a2 := (E.int _).2 (mul_mem (differential_order.G_entries_in_A γ.d.two (convexity_bound ▸ mul_mem (mul_mem (G_monotone_in_Lambda le_top unit_shift_lemma) integer_matrix_one) total_scale) i j)
        (((monic_polynomial_eval E.laurent_quotient_is_power_series.1).pow (-1 - (e.H.wt i ⬝ᵥ e.μ + e.H.wt j ⬝ᵥ -e.μ))).2 (by rw [dotProduct_neg]; omega)))
      rw [diag_conjugation_entrywise, mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel, map_mul, uniformizer_power_embedding, map_apply, ← E.p_adic_main_theorem.1] at a2
      replace a2 := mul_mem a2 ((φ.pow (ε - 1)).2 (by omega))
      rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, show (ε : ℤ) * -1 + (ε - 1) = -1 by ring, _root_.zpow_neg_one,
        Units.val_inv_eq_inv_val, ← div_eq_mul_inv, ← e2_matrix_product] at a2
      convert sub_mem ((E.iso _).1.1 a2) a1 using 1
      rw [h_pred, one_mul, mul_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Units.val_inv_eq_inv_val, map_apply]
      ring
  refine ⟨fun i => F.subtype (Z i), fun i f => l1 i fun z => f ((congrArg _ z).trans (map_zero _)), fun i => ?_, ?_⟩
  · have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
    have : e.v.ν (F.subtype (Z i / E.v)) ≤ 1 := (W_Ex_zero_if_EE_eigen _).1 (choice_q_H_pi_bound i)
    rw [map_div₀, map_div₀, div_le_one v0] at this
    refine (pow_le_pow_left₀ (e.v.ν.nonneg _) this c).trans ((pow_le_pow_of_le_one v0.le ((W_Ex_zero_if_EE_eigen _).1 φ.mem)
      (show ε ≤ c by omega)).trans_eq ?_)
    rw [← map_pow, ← map_pow, E.laurent_quotient_is_power_series.2.2.2.1, map_natCast, e.v.hp.2]
  rw [← mul_assoc ϱ, ← r, ← Matrix.map_mul, inv_eq_right_inv (map_one_eq_one_congruence_adic_lifting F.subtype (inverse_in_group_G set_matrix_gamma (mul_mem height_zero_real n1.1)).2.1), cc,
    ← ex_base_change _ set_matrix_gamma.two, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_mul (f := E.ι),
    ← lift_factorization_existence h_self_of_nhds_2 (z.map _), ← mul_assoc (g.map _), pm_identity, mul_assoc _ q, lift_factorization_existence (inverse_in_group_G set_matrix_gamma (mul_mem height_zero_real n1.1)).2.2, mul_assoc]
  exact fun i j f => (congrArg F.subtype (iff_nonneg.2 (weight_support_mul (iff_nonneg.1 q_bracket_bound) (iff_nonneg.1 m_divisible_by_three) fun _ p _ q => add_mem p q) i j f)).trans
    (map_zero _)
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
