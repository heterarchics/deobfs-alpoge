import Proofs.pseudoinverse_valuation_extension
import Proofs.lie_algebra_intertwining_2

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.separable_minpoly_eigenbounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Finset fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open almost_complex_lattice_automorphic.Top.U hiding theta_function_properties_trace_identities_and_valuation_bounds
open almost_complex_lattice_automorphic.W (integrality_conditions_main)
section
open Complex almost_complex_lattice_automorphic.Lie
theorem pair_preserved_under_map : equivariant_basis_transfer := by
  rintro n m L L' α J J' E r A U P h left_kernel_of_one_minus_eps ne _ rfl
  have b : ∀ x y, commutator_x L' ℂ (map_int_poly_to_rat ℂ α *ᵥ x) (map_int_poly_to_rat ℂ α *ᵥ y) = map_int_poly_to_rat ℂ α *ᵥ commutator_x L ℂ x y := fun x y => ((intertwines_ad.bounded_of_le ℂ h).commutator_x x y).symm
  have j : ∀ y, commutator_x L' ℂ (unit_conjugate J') (map_int_poly_to_rat ℂ α *ᵥ y) = map_int_poly_to_rat ℂ α *ᵥ commutator_x L ℂ (unit_conjugate J) y := fun y => by
    have q : map_int_poly_to_rat ℂ α = (map_to_real_x α).map ofRealHom := Matrix.ext fun _ _ => by simp [map_int_poly_to_rat, map_to_real_x]
    have := congrArg (fun M => M.map ofRealHom) left_kernel_of_one_minus_eps
    simp only [Matrix.map_mul, ← q] at this
    rw [commutator_x, commutator_x, mulVec_mulVec, mulVec_mulVec, ad_complex_lifts_real, ad_complex_lifts_real]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : vec_2 n ℂ, (∀ k, v k ∈ E) → ∀ k, (map_int_poly_to_rat ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (map_int_poly_to_rat ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => map_int_poly_to_rat ℂ α *ᵥ P.e i, fun i => map_int_poly_to_rat ℂ α *ᵥ P.f i, P.c, P.μ, P.eval_shift_hom, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · rw [approx_star, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [reindexed_product_function, j, P.eigenvalue_equation_for_P_e, mulVec_smul]
  · rw [b, b, reindexed_product_function, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (span_membership_via_generators (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (reindexed_product_function σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (reindexed_product_function σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [reindexed_product_function, b]
    exact P.witt_ideal _ (c W a) u σ k l
  · simp only [reindexed_product_function, b, a k l, mulVec_zero, and_self]
end
variable {F G : Sc} {R n m k : ℕ} {σ τ : Type}
theorem rank_in_subset {β : Matrix (Fin n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin n) ℚ} (b : β' * β = 1) : β.rank = m ∧ m ≤ n :=
  have := β.rank_le_width.antisymm (((Fintype.card_fin m).ge.trans ((congrArg rank b).trans rank_one).ge).trans (rank_mul_le_right β' β))
  ⟨this, this.ge.trans β.rank_le_height⟩
theorem epsilon_ratio_multiplicative (D : data_bundle_almost_complex_lattice_automorphic) {β : Matrix (Fin D.n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin D.n) ℚ} (a : β * β' = 1) (b : β' * β = 1)
    (h : ∀ i k j, ∃ z : ℤ, (z : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k) :
    ∃ (L : structure_alt_jac m) (p : _), data_bundle_almost_complex_lattice_automorphic.matroid_isomorphism ⟨m, L, map_to_real_x β' *ᵥ D.y₀, p⟩ D β ∧ D.matroid_isomorphism ⟨m, L, _, p⟩ β' ∧ integrality_conditions_main β (map_to_real_x β' *ᵥ D.y₀) = D.y₀ ∧
      Top.U.theta_function_properties_trace_identities_and_valuation_bounds L D.L β' β ∧ ∀ i k j, (L.c i k j : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := by
  choose c hc using h
  let Φ : vec_2 m ℚ →ₗ[ℚ] sq_matrix m ℚ := ⟨⟨fun x => β' * ad D.L ℚ (β *ᵥ x) * β, fun x y => by
    rw [mulVec_add, ad_additive_adjoint_structure_constants, Matrix.mul_add, Matrix.add_mul]⟩, fun t x => by
      simp only [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
  let P := (Int.castRingHom ℚ).mapMatrix (m := Fin m)
  have p : ∀ i, P (of (c i)) = Φ (Pi.single i 1) := fun i => Matrix.ext fun k j => (hc i k j).trans (by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl)
  have s : ∀ x : vec_2 m ℚ, ∑ i, x i • P (of (c i)) = β' * ad D.L ℚ (β *ᵥ x) * β := fun x => by
    simp only [p, ← map_smul, ← map_sum]; exact congrArg Φ (pi_eq_sum_univ' x).symm
  have p' : ∀ i, P (of (c i)) = β' * ad D.L ℚ (β *ᵥ Pi.single i 1) * β := p
  have u : ∀ w, β *ᵥ β' *ᵥ w = w := fun w => by rw [mulVec_mulVec, a, one_mulVec]
  obtain ⟨L, rfl⟩ : ∃ L : structure_alt_jac m, L.c = c := ⟨⟨fun i => of (c i), fun i j k => Int.cast_injective (α := ℚ) (by
    rw [of_apply, of_apply, Int.cast_neg, hc, hc, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, Pi.neg_apply]), fun i j =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective (by
        change P _ = P _
        simp only [map_sub, map_mul, map_sum, map_zsmul, of_apply, ← Int.cast_smul_eq_zsmul ℚ, hc]
        rw [s, u, ad_antisymmetry_lie_algebra_adjoint_properties, p', p']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul])⟩, rfl⟩
  replace s : ∀ x, ad L ℚ x = β' * ad D.L ℚ (β *ᵥ x) * β := s
  have s1 : Top.U.theta_function_properties_trace_identities_and_valuation_bounds D.L L β β' := ⟨b, fun x => by simp only [s, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul, Matrix.mul_one],
    fun x => by rw [s, u, Matrix.mul_assoc _ β, a, Matrix.mul_one]⟩
  have s2 : Top.U.theta_function_properties_trace_identities_and_valuation_bounds L D.L β' β := ⟨a, fun x => by rw [s, u], s1.log_house⟩
  have e : map_to_real_x β *ᵥ map_to_real_x β' *ᵥ D.y₀ = D.y₀ := (s2.bounded_of_le ℝ).iInf_mem_x _
  have d := (rank_in_subset b).2.antisymm (rank_in_subset a).2
  have q := (s1.bounded_of_le ℝ).scaled_y0 D.mem
  exact ⟨L, q, ⟨(rank_in_subset b).1, d, Top.U.theta_function_properties_trace_identities_and_valuation_bounds.hom (D := ⟨m, L, _, q⟩) s2 e⟩, ⟨(rank_in_subset a).1, d.symm, Top.U.theta_function_properties_trace_identities_and_valuation_bounds.hom (F := ⟨m, L, _, q⟩) s1 rfl⟩, e, s2, hc⟩
theorem map_int_to_rat {z : ℤ} {x : ℚ} (e : (z : ℚ) = x) (h : vanishing_ideal_cone_geometry R x) : |z| ≤ R := height_int_abs_bound (height_of_map_injective (Int.castRingHom ℚ) Int.cast_injective (e.symm ▸ h :))
theorem compose_single (h : n ≤ R) : Fintype.card (Fin n) ≤ R := (Fintype.card_fin n).trans_le h
variable (l : bounded_coefficient_growth F) (b : growth_param_conditions R) (c : n ≤ R)
include l b c
theorem co {J : vec_2 n ℚ →ₗ[ℚ] τ → ℂ} (i : Function.Injective J) (h : ∀ a, vector_weight_support R (J (Pi.single a 1))) {x} (s : vector_weight_support R (J x)) : vector_weight_support (F R) x := by
  have e : ∀ x : vec_2 n ℚ, (of fun t a => J (Pi.single a 1) t) *ᵥ (fun a => (x a : ℂ)) = J x := fun x => funext fun t => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  obtain ⟨y, p, q⟩ := (l R _ τ _ _ ⊤ b (compose_single c) (fun t a => h a t) s).2 x (e x)
  exact i ((e y).symm.trans p) ▸ q
theorem relation_B_unique {M : Matrix τ (Fin n) ℂ} (i : Function.Injective M.mulVec) (h : theta_function_properties_trace_identities_and_valuation_bounds R M) {x} (s : vector_weight_support R (M *ᵥ x)) : vector_weight_support (F R) x :=
  let ⟨_, p, q, _⟩ := ((l R _ τ M _ ⊤ b (compose_single c) h s).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  i p ▸ q
omit b c
theorem analytic_continuation_on_ad {L : structure_alt_jac n} (s : bounded_by_s_class R L) {J} (p : J ∈ special_mu_set L) {w} (h : theta_function_properties_trace_identities_and_valuation_bounds R (ad L ℂ w)) : vector_weight_support (F R) w := by
  have e : ∀ w (t : Fin n × Fin n), ((of fun (t : Fin n × Fin n) i => (L.c i t.1 t.2 : ℂ)) *ᵥ w) t = ad L ℂ w t.1 t.2 := fun w t => by
    simp [mulVec, dotProduct, ad, Matrix.sum_apply, mul_comm]
  exact relation_B_unique l s.1 s.2.1 (fun x y q => ad_L_injective_char_zero p (Matrix.ext fun i j => (e x (i, j)).symm.trans ((congrFun q _).trans (e y (i, j)))))
    (fun t i => alpha_k_is_integer (s.2.2 _ _ _) (k_leq_R_bound s.1)) fun t => (e w t).symm ▸ h _ _
theorem rel (h : separable_property F G) (bs : frame_rank_factorization F) : definable_lattice_transfer G := by
  intro D R k N j v b hk hN nat_log_eval commutator_x sp submatrix_2 Λ
  have g := h.1
  let J : vec_2 D.n ℚ →ₗ[ℚ] Fin k × Fin k → ℂ := LinearMap.pi fun p => entryLinearMap ℚ ℂ p.1 p.2 ∘ₗ j
  have insert_erase_image : Function.Injective J := fun x y e => nat_log_eval (Matrix.ext fun p q => congrFun e (p, q))
  obtain ⟨m, hm, B, filter_bilinear_form_step⟩ := bs (F R) _ (J '' Set.range v) (f_preserves_bound g b) ((Fintype.card_prod _ _).trans_le ((matrix_mul_span_mem (compose_single hk) (compose_single hk)).trans
    (iterate_le_f_r g b (k := 1)))) (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ p; exact denominator_monotone (submatrix_2 a _ _) (r_le_f_r g R))
  have generator_Lambda_formula : Submodule.span ℤ (J '' Set.range v) = Λ.map (J.restrictScalars ℤ) := Submodule.span_image (J.restrictScalars ℤ)
  choose u u1 double_submodule_via_product using fun i => generator_Lambda_formula.le (B i).2
  have derivation_expansion : ∀ x ∈ Λ, ∃ z : vec_2 m ℤ, x = ∑ i, (z i : ℚ) • u i := fun x p => ⟨B.repr ⟨J x, generator_Lambda_formula.ge ⟨x, p, rfl⟩⟩, insert_erase_image (by
    have := congrArg Subtype.val (B.sum_repr ⟨J x, generator_Lambda_formula.ge ⟨x, p, rfl⟩⟩)
    rw [AddSubmonoidClass.coe_finset_sum] at this
    rw [map_sum]
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul]; exact congrArg (B.repr _ i • ·) (double_submodule_via_product i).symm))⟩
  have li : LinearIndependent ℚ u := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (.of_comp (J.restrictScalars ℤ)
    ((funext double_submodule_via_product : _ ∘ u = Submodule.subtype _ ∘ B) ▸ B.linearIndependent.map' _ (Submodule.ker_subtype _)))
  let C := (Module.Basis.mk li (sp.trans (Submodule.span_le.2 fun x p => (derivation_expansion x (Submodule.subset_span p)).elim fun z e =>
    e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))).equivFun
  obtain ⟨β, β', a, a', eβ⟩ : ∃ (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), β * β' = 1 ∧ β' * β = 1 ∧
      ∀ z, β *ᵥ z = ∑ i, z i • u i :=
    ⟨LinearMap.toMatrix' C.symm.toLinearMap, LinearMap.toMatrix' C.toLinearMap, by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp, fun z => by simp [C, LinearMap.toMatrix'_mulVec]⟩
  have e1 : ∀ i, β *ᵥ Pi.single i 1 = u i := fun i => by simp [eβ, Pi.single_apply]
  have key : ∀ (t : ℕ) (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), 2 ≤ t → β * β' = 1 → β' * β = 1 →
      (∀ i, theta_function_properties_trace_identities_and_valuation_bounds (F^[t] R) (j (β *ᵥ Pi.single i 1))) →
      (∀ x, theta_function_properties_trace_identities_and_valuation_bounds (F (F (F^[t] R))) (j x) → vector_weight_support (F^[3 + t] R) (β' *ᵥ x)) ∧
        ∀ i i', vector_weight_support (F^[3 + t] R) (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) := fun t β β' o a a' s => by
    have c := iterate_preserves_bound g b t
    have w := (r_le_f_r g (F^[t] R)).trans (r_le_f_r g _)
    have kt := compose_single (hk.trans (up g R 0 t))
    rw [Function.iterate_add_apply]
    refine (and_iff_left_of_imp fun q i i' => q _ fun p p' => ?_).2 fun x q => co (F := F) l (f_preserves_bound g (f_preserves_bound g c)) (hm.trans ((up g R 2 t).trans w))
      (J := J ∘ₗ β.mulVecLin) (insert_erase_image.comp (Function.LeftInverse.injective (g := β'.mulVec) fun z => by
        rw [mulVecLin_apply, mulVec_mulVec, a', one_mulVec])) (fun i p => denominator_monotone (s i _ _) w) fun p => ?_
    · rw [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, a, one_mulVec]; exact q _ _
    · rw [commutator_x]; exact height_sub_basis_existence_decomposition g (f_preserves_bound g c) (strong_pred_mul_left g c kt (s i) (s i') p p') (strong_pred_mul_left g c kt (s i') (s i) p p')
  have s0 : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds (F^[2] R) (j (β *ᵥ Pi.single i 1)) := fun i p q => by
    rw [e1]; exact (congrArg (vanishing_ideal_cone_geometry _) (congrFun (double_submodule_via_product i) (p, q))).mpr (filter_bilinear_form_step i (p, q))
  obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d : ℕ, d ≠ 0 ∧ d ≤ F^[6] R ∧ (∀ i k i', ∃ z : ℤ, (z : ℚ) = d *
      (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) k) ∧ ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → d = 1) := by
    by_cases q : ∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ
    · refine ⟨1, one_ne_zero, k_leq_R_bound (iterate_preserves_bound g b 6), fun i k i' => ?_, fun _ => rfl⟩
      obtain ⟨z, e⟩ := derivation_expansion _ (q _ (u1 i) _ (u1 i'))
      exact ⟨z k, by rw [e1, e1, e, ← eβ, mulVec_mulVec, a', one_mulVec, Nat.cast_one, one_mul]⟩
    · refine ⟨_, (F^[5] R).factorial_ne_zero, (factorial_le_tower_exp _).trans (iterate_le_f_r (F := F) g (iterate_preserves_bound g b 5) (k := 1)), fun i k i' => ?_, fun p => absurd p q⟩
      have := (key 2 β β' le_rfl a a' s0).2 i i' k
      generalize (β' *ᵥ _) k = x at this
      obtain ⟨t, e⟩ := Nat.dvd_factorial x.den_pos ((K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (algebraic_element_preserved_forward (Rat.castHom ℂ) this)).2.2.2.2.2.2 x rfl).1
      exact ⟨t * x.num, by rw [e]; push_cast; rw [← x.den_mul_eq_num]; ring⟩
  have D4_vec_mul_injective : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0
  have a1 : (d : ℚ) • β * ((d : ℚ)⁻¹ • β') = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ D4_vec_mul_injective, a]
  have a2 : (d : ℚ)⁻¹ • β' * ((d : ℚ) • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ D4_vec_mul_injective, a']
  have s1 : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds (F^[7] R) (j (((d : ℚ) • β) *ᵥ Pi.single i 1)) := fun i p q => by
    rw [smul_mulVec, map_smul, Matrix.smul_apply, Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
    exact height_mul_basis_existence_decomposition (F := F) g (iterate_preserves_bound g b 6) (alpha_k_is_integer ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 d1)) (k_leq_R_bound (iterate_preserves_bound g b 6))) (denominator_monotone (s0 i p q) (up g R 2 6))
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := key 7 _ _ (by omega) a1 a2 s1
  obtain ⟨L, p, i_two_ge_one, inv_gamma_mul_eq_one, y, -, hc⟩ := epsilon_ratio_multiplicative D a1 a2 fun i k i' => by
    simpa only [smul_mulVec, ad_smul_linear_bilinear_symplectic_bounds, mulVec_smul, inv_smul_smul₀ D4_vec_mul_injective, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ D4_vec_mul_injective,
      mul_inv_cancel_left₀ D4_vec_mul_injective] using d2 i k i'
  refine ⟨_, _, _, i_two_ge_one, inv_gamma_mul_eq_one, a1, y, bounded_by_s_class.mono (h.iterate_le_g_r R 10) ⟨iterate_preserves_bound g b _, hm.trans (up g R 2 10), fun i k i' => map_int_to_rat (hc i k i') (matrix_left_inverse i i' k)⟩,
    fun x q => (matrix_right_inverse x (q.mono (up g R 0 9))).mono (h.iterate_le_g_r R 10), fun i => (s1 i).mono (h.iterate_le_g_r R 7), fun q x => ?_⟩
  simp only [d3 q, Nat.cast_one, one_smul, eβ]
  exact ⟨derivation_expansion x, fun ⟨z, e⟩ => e ▸ sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℚ (z i) (u i)).symm ▸ Λ.smul_mem _ (u1 i)⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition.separable_minpoly_eigenbounds
