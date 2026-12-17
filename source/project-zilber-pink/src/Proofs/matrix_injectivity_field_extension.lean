import Proofs.boundedness_transfer_matrix

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.separable_minpoly_eigenbounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Finset fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open almost_complex_lattice_automorphic.Top.U hiding theta_function_properties_trace_identities_and_valuation_bounds
open almost_complex_lattice_automorphic.W (integrality_conditions_main)
variable {F G : Sc} {R n m k : ℕ}
theorem span_element_scaling (x : vec_2 n ℚ) : ∃ (d : ℚ) (z : vec_2 n ℤ), d ≠ 0 ∧ cast_vec_int_to_rat z = d • x := by
  obtain ⟨⟨d, p⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z e using h
  exact ⟨d, z, Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero p), funext fun i => (e i).trans (zsmul_eq_mul _ _)⟩
theorem integer_cast_bound_at_level (φ : Matrix (Fin n) (Fin m) ℤ) (z : vec_2 m ℤ) : cast_vec_int_to_rat (φ *ᵥ z) = φ.map (Int.cast : ℤ → ℚ) *ᵥ cast_vec_int_to_rat z :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec φ z i
theorem ad_compat_cast (L : structure_alt_jac n) (x : vec_2 n ℤ) : ad L ℚ (cast_vec_int_to_rat x) = (ad L ℤ x).map (Int.cast : ℤ → ℚ) :=
  Matrix.ext fun _ _ => by
    simp only [ad, cast_vec_int_to_rat, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem inj {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] {φ : Matrix (Fin n) (Fin m) S} (h : φ.rank = m) :
    LinearMap.ker φ.mulVecLin = ⊥ := by
  have := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← rank, h, Module.finrank_fin_fun] at this
  exact Submodule.finrank_eq_zero.1 (by omega)
theorem complement_mul_mu {φ : Matrix (Fin n) (Fin m) ℚ} (h : LinearMap.ker φ.mulVecLin = ⊥) : ∃ ψ : Matrix (Fin m) (Fin n) ℚ, ψ * φ = 1 :=
  (φ.mulVecLin.exists_leftInverse_of_injective h).elim fun ψ e => ⟨LinearMap.toMatrix' ψ, ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e _⟩
theorem bounded_factorial_instance {φ : Matrix (Fin n) (Fin m) ℚ} {χ : Matrix (Fin n) (Fin k) ℚ} {ψ : Matrix (Fin m) (Fin n) ℚ} (e : ψ * φ = 1)
    (h : ∀ i, ∃ y, φ *ᵥ y = χ *ᵥ Pi.single i 1) :
    φ * (ψ * χ) = χ := ext_of_mulVec_single fun i => (h i).elim fun y q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← q, mulVec_mulVec y, e, one_mulVec]
theorem field_extension_implies_property_g (l : bounded_coefficient_growth F) (h : separable_property F G) (at_5 : separable_element F) : integral_basis_change G := by
  intro D H R φ y s h_is_root_2 log_house trace_zero_sl2_subalgebra witt_trunc_lift e
  have g := h.1
  have b := s.1
  obtain ⟨m, χ, h_multilinear_2, h_tau_bound_2, hχ⟩ := ((at_5 D R _ ⊥ s).2.2.2 trace_zero_sl2_subalgebra).2.2.2.2.2
  obtain ⟨ψ, a⟩ := complement_mul_mu (inj h_is_root_2)
  obtain ⟨ω, a'⟩ : ∃ ω : Matrix (Fin m) (Fin D.n) ℚ, ω * χ.map (Int.cast : ℤ → ℚ) = 1 := complement_mul_mu (LinearMap.ker_eq_bot'.2 fun x q => by
    obtain ⟨d, z, d0, p⟩ := span_element_scaling x
    obtain rfl := LinearMap.ker_eq_bot'.1 (inj h_multilinear_2) z (funext fun i => Int.cast_eq_zero.1 (congrFun
      ((integer_cast_bound_at_level χ z).trans (show _ = (0 : vec_2 _ ℚ) by rw [p, mulVec_smul]; exact smul_eq_zero_of_right d q)) i))
    exact (smul_eq_zero_iff_right d0).1 (p.symm.trans (funext fun _ => Int.cast_zero)))
  have c1 : ∀ i, cast_vec_int_to_rat (Pi.single i 1 : vec_2 m ℤ) = Pi.single i 1 := fun i => funext fun j => by simp [cast_vec_int_to_rat, Pi.single_apply]
  have f1 : φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = χ.map (Int.cast : ℤ → ℚ) := bounded_factorial_instance a fun i => by rw [← c1, ← integer_cast_bound_at_level]; exact (hχ _).2 ⟨_, rfl⟩
  have f2 : χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = φ := bounded_factorial_instance a' fun i => by
    obtain ⟨d, z, d0, p⟩ := span_element_scaling (φ *ᵥ Pi.single i 1)
    obtain ⟨w, rfl⟩ := (hχ z).1 ⟨d • Pi.single i 1, (mulVec_smul _ _ _).trans p.symm⟩
    exact ⟨d⁻¹ • cast_vec_int_to_rat w, by rw [mulVec_smul, ← integer_cast_bound_at_level, p, inv_smul_smul₀ d0]⟩
  have a1 : ψ * χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = 1 := by rw [Matrix.mul_assoc, f2, a]
  have a2 : ω * φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = 1 := by rw [Matrix.mul_assoc, f1, a']
  generalize ψ * χ.map (Int.cast : ℤ → ℚ) = β at f1 a1 a2
  have w : ∀ i, φ *ᵥ β *ᵥ Pi.single i 1 = cast_vec_int_to_rat (χ *ᵥ Pi.single i 1) := fun i => by rw [mulVec_mulVec, f1, integer_cast_bound_at_level, c1]
  have twist_unit : ∀ i k j, ∃ z : ℤ, (z : ℚ) = ((ω * φ) *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := fun i k j => by
    have q : φ *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1 = cast_vec_int_to_rat (ad D.L ℤ (χ *ᵥ Pi.single i 1) *ᵥ χ *ᵥ Pi.single j 1) := by
      rw [intertwines_ad.commutator_x log_house, w, w, integer_cast_bound_at_level (ad _ _ _), ad_compat_cast]
    obtain ⟨z, u⟩ := (hχ _).1 ⟨_, q⟩
    exact ⟨z k, by rw [← mulVec_mulVec, q, u, integer_cast_bound_at_level, mulVec_mulVec, a', one_mulVec]; rfl⟩
  obtain ⟨L, p, i_two_ge_one, inv_gamma_mul_eq_one, y0_in_domain_X, -, -⟩ := epsilon_ratio_multiplicative H a1 a2 twist_unit
  have right_mul_end : m ≤ R := (rank_in_subset a').2.trans s.2.1
  have lq : intertwines_ad L D.L (φ * β) := intertwines_ad.mul (L' := H.L) i_two_ge_one.2.2.1 log_house
  have lc : intertwines_ad L D.L (map_int_poly_to_rat ℂ (φ * β)) := lq.bounded_of_le ℂ
  have sc : theta_function_properties_trace_identities_and_valuation_bounds (F R) (map_int_poly_to_rat ℂ (φ * β)) := by rw [f1]; exact (h_tau_bound_2.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ)
  have nR : Fintype.card (Fin D.n) ≤ F^[2] R := compose_single (s.2.1.trans (up g R 0 2))
  have u : ∀ w w', vector_weight_support (F R) w' → map_int_poly_to_rat ℂ (φ * β) * ad L ℂ w = ad D.L ℂ w' * map_int_poly_to_rat ℂ (φ * β) → theta_function_properties_trace_identities_and_valuation_bounds (F^[4] R) (ad L ℂ w) := fun w w' o q i j =>
    relation_B_unique (F := F) l (iterate_preserves_bound g b 3) (right_mul_end.trans (up g R 0 3)) (x := (ad L ℂ w · j)) (Function.LeftInverse.injective (g := (map_int_poly_to_rat ℂ ω).mulVec) fun z => by
      rw [mulVec_mulVec, ← matrix_map_rat_cast_mul, f1, a', matrix_map_rat_cast_one, one_mulVec]) (sc.mono (up g R 1 3)) (fun t => (congrArg (vanishing_ideal_cone_geometry _) (congrFun (congrFun q t) j)).mpr
        (strong_pred_mul_left (F := F) g (iterate_preserves_bound g b 2) nR (adjoint_mult_preserves_integrality (F := F) g (s.mono (r_le_f_r g R)) o) (sc.mono (up g R 1 2)) t j)) i
  have sl : bounded_by_s_class (F^[4] R) L := ⟨iterate_preserves_bound g b _, right_mul_end.trans (up g R 0 4), fun i k j => height_int_abs_bound (height_of_map_injective (Int.castRingHom ℂ) Int.cast_injective (by
    simpa [ad, Pi.single_apply] using u (Pi.single i 1) _ (by rw [mulVec_single_one]; exact fun t => sc t i) (lc _) k j))⟩
  have r : map_int_poly_to_rat ℝ (φ * β) * ad L ℝ (map_to_real_x (ω * φ) *ᵥ H.y₀) = ad D.L ℝ y * map_int_poly_to_rat ℝ (φ * β) := by
    rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, sub_eq_zero] at e
    rw [lq.bounded_of_le ℝ, matrix_map_rat_cast_mul, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * map_int_poly_to_rat ℝ β) ((congrArg (fun v => ad D.L ℝ (map_int_poly_to_rat ℝ φ *ᵥ v) * map_int_poly_to_rat ℝ φ) y0_in_domain_X).trans e.symm)
  have r' : map_int_poly_to_rat ℂ (φ * β) * ad L ℂ (unit_conjugate (map_to_real_x (ω * φ) *ᵥ H.y₀)) = ad D.L ℂ (unit_conjugate y) * map_int_poly_to_rat ℂ (φ * β) := by
    rw [ad_complex_lifts_real, ad_complex_lifts_real, show map_int_poly_to_rat ℂ (φ * β) = (map_int_poly_to_rat ℝ (φ * β)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [map_int_poly_to_rat]]
    exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map Complex.ofRealHom) r).trans Matrix.map_mul)
  have h_sym_replace : vector_weight_support (G R) (unit_conjugate (map_to_real_x (ω * φ) *ᵥ H.y₀)) := (analytic_continuation_on_ad l sl p (u _ _ (vector_weight_support.mono (r_le_f_r g R) fun t => algebraic_element_preserved_forward Complex.ofRealHom (witt_trunc_lift t)) r')).mono
    (h.iterate_le_g_r R 5)
  have sd : bounded_integral_element_bounded_integrality ⟨m, L, _, p⟩ (G R) := property_iff.2 ⟨sl.mono (h.iterate_le_g_r R 4), fun i => height_of_map_injective Complex.ofRealHom Complex.ofReal_injective (h_sym_replace i)⟩
  exact ⟨⟨m, L, _, p⟩, β, ω * φ, χ, i_two_ge_one, inv_gamma_mul_eq_one, a1, a2, y0_in_domain_X, sd, h_tau_bound_2.mono (h.iterate_le_g_r R 1), f1.symm, hχ⟩
theorem field_extension_implies_property_g2 (h : separable_property F G) : product_lattice_decomposition G := by
  intro R m H b hm s
  have g := h.1
  obtain ⟨D, ι, π, d⟩ := exists_partition_of_unity_for_function H
  let e := (finSigmaFinEquiv (n := fun j => (H j).n)).symm
  obtain ⟨β, β', e1, e2⟩ : ∃ (β : Matrix _ _ ℚ) (β' : Matrix _ _ ℚ), (∀ x a, β x a = ι (e a).1 x (e a).2) ∧ ∀ a x, β' a x = π (e a).1 (e a).2 x :=
    ⟨of _, of _, fun _ _ => rfl, fun _ _ => rfl⟩
  have o : ∀ i j k l, (π i * ι j) k l = if (⟨i, k⟩ : Σ j, Fin (H j).n) = ⟨j, l⟩ then 1 else 0 := fun i j k l => by
    obtain rfl | q := eq_or_ne j i
    · simp [(d.submatrix_2 j).one, one_apply]
    · rw [d.weight_equiv_negation i j q, if_neg fun u => q (congrArg Sigma.fst u).symm]; rfl
  have a : β * β' = 1 := d.sum ▸ Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, Matrix.sum_apply]
    exact (e.sum_comp fun p => ι p.1 x p.2 * π p.1 p.2 y).trans (Fintype.sum_sigma _)
  have a' : β' * β = 1 := Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, one_apply, ← e.injective.eq_iff]; exact o _ _ _ _
  have z : ∀ P : ℚ → Prop, P 0 → P 1 → ∀ j x k, P ((β' * ι j) x k) ∧ P ((π j * β) k x) := fun P p q j x k => by
    simp only [mul_apply, e1, e2]
    constructor <;> rw [← mul_apply, o] <;> split_ifs <;> assumption
  have c : ∀ i k j, (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k =
      (β' * ι (e i).1 * ((H (e i).1).L.c (e i).2).map (Int.cast : ℤ → ℚ) * (π (e i).1 * β) : Matrix _ _ ℚ) k j := fun i k j => by
    rw [show β *ᵥ Pi.single i 1 = ι (e i).1 *ᵥ Pi.single (e i).2 1 from funext fun x => by simp [e1], (d.submatrix_2 _).inc,
      show ad (H (e i).1).L ℚ (Pi.single (e i).2 1) = ((H (e i).1).L.c (e i).2).map Int.cast by simp [ad, Pi.single_apply],
      mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    simp only [Matrix.mul_assoc]; rfl
  have gamma_in_level3_implies := z (· ∈ (Int.castRingHom ℚ).range) (zero_mem _) (one_mem _)
  have span_inclusion := z (vanishing_ideal_cone_geometry R) (zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)) (limit_coordinate_one b)
  obtain ⟨L, p, -, -, y, t, hc⟩ := epsilon_ratio_multiplicative D a a' fun i k j => by
    rw [c, mul_apply]
    refine (Int.castRingHom ℚ).mem_range.1 (sum_mem fun u _ => mul_mem ?_ (gamma_in_level3_implies _ _ _).2)
    rw [mul_apply]
    exact sum_mem fun v _ => mul_mem (gamma_in_level3_implies _ _ _).1 ((Int.castRingHom ℚ).mem_range_self _)
  refine ⟨⟨_, L, _, p⟩, fun j => β' * ι j, fun j => π j * β, ⟨fun j => ⟨?_, fun x => ?_, t.existence_of_commuting_projection.mul (d.submatrix_2 j).existence_of_commuting_projection⟩, ?_, fun i j q => ?_,
    fun j => ?_⟩, diag_bound_mono (h.iterate_le_g_r R 2) (property_iff.2 ⟨⟨iterate_preserves_bound g b _, ?_, fun i k j => map_int_to_rat ((hc i k j).trans (c i k j)) ?_⟩, fun i => ?_⟩),
    fun j => ⟨fun x k => denominator_monotone (span_inclusion j x k).1 (h.iterate_le_g_r R 0), fun k x => denominator_monotone (span_inclusion j x k).2 (h.iterate_le_g_r R 0)⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, (d.submatrix_2 j).one]
  · simp only [← mulVec_mulVec, t.inc, (d.submatrix_2 j).inc, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, d.sum, Matrix.one_mul, Matrix.mul_one, a']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, d.weight_equiv_negation i j q]
  · exact (congrArg (· *ᵥ _) (matrix_map_rat_cast_mul (R := ℝ) _ _)).trans ((mulVec_mulVec _ _ _).symm.trans ((congrArg _ y).trans (d.y0_in_domain_X j)))
  · exact (Finset.sum_le_card_nsmul _ _ R fun j _ => (s j).2.1.1).trans ((matrix_mul_span_mem (compose_single hm) le_rfl).trans ((iterate_le_f_r g b (k := 1)).trans (up g R 1 2)))
  · exact strong_pred_mul_left (F := F) g (f_preserves_bound g b) (compose_single ((s _).2.1.1.trans (r_le_f_r g R))) (strong_pred_mul_left g b (compose_single (s _).2.1.1) (fun x k => (span_inclusion _ x k).1)
      fun u v => alpha_k_is_integer ((s _).2.1.2 _ u v) (k_leq_R_bound b)) (fun k x => denominator_monotone (span_inclusion _ x k).2 (r_le_f_r g R)) k j
  · have : (map_to_real_x β' *ᵥ D.y₀) i = (H (e i).1).y₀ (e i).2 := by
      rw [← d.y0_in_domain_X (e i).1]; simp only [mulVec, dotProduct, map_to_real_x, map_apply, e2]
    exact (congrArg (vanishing_ideal_cone_geometry _) this).mpr (denominator_monotone ((property_iff.1 (s _)).2 _) (up g R 0 2))
end fast_growing_bounds_algebraic.basis_existence_decomposition.separable_minpoly_eigenbounds
