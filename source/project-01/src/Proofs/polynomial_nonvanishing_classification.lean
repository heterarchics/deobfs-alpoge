import Proofs.diophantine_implication_chains

set_option autoImplicit false
noncomputable section
open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.D.gram_matrix_determinant
variable {s N n d a b : ℕ} {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
theorem coeff_lift_surjective {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : column_degree_d_exponent_finset s N d → A) : map f (reconstruct_from_coefficients_ideal_saturation_main_theorems x) = reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => f (x α) := by
  simp only [reconstruct_from_coefficients_ideal_saturation_main_theorems, map_sum, map_monomial]
theorem ring_hom_commutes_with_aeval_auxiliary_constructions {ι : Type} (f : K →+* Ω) (y : ι → K) (P : MvPolynomial ι ℚ) : aeval (fun i => f (y i)) P = f (aeval y P) := (comp_aeval_apply y f.toRatAlgHom P).symm
attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem sqrt_2 (pointwise_subset_of_family_eq : polynomial_action_properties) (gg : fraction_ring_transfer) (x : column_degree_d_exponent_finset s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (alg_closed_val_extension_root : ¬ good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems x)) :
    ∃ u : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x u ≠ 0 ∧ ∀ y : column_degree_d_exponent_finset s N d → Ω, weight_data_structure_analytic_structural_axioms x y → aeval y u ≠ 0 → ¬ good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems y) := by
  let f : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →+* K := (aeval x : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K (reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => Ideal.Quotient.mk _ (X α))
    ((pointwise_subset_of_family_eq s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun y h ne p => alg_closed_val_extension_root ?_⟩
  have r := hu Ω (Ideal.Quotient.lift _ (aeval y : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →ₐ[ℚ] Ω).toRingHom fun P m => h P m) ne (by
    rw [coeff_lift_surjective]
    exact (congrArg (fun t => good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [coeff_lift_surjective] at r
  exact (congrArg (fun t => good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem index_type_constructor [IsAlgClosed Ω] (o : base_hypotheses_bundle) (loc : transcendence_criterion_statement) (orbit_action : compactness_like_property_main_implication_chain_4) (act : rational_parametrization_with_matrix_identity) (fib : bounded_gl_orbit_property) (a0 : 0 < a) (equiv_fin_to_finsupp : vanishing_to_gl_transform a b) (f : K →+* Ω) (T : Finset K)
    (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ c : Finset (approximate_eigen_valuation s N Ω), ∀ F : approximate_eigen_valuation s N K, valuation_scaled_gl_equivalence n d a b T F → ∃ h : GL (Fin N) Ω, matrix_substitution_polynomial h.val (map f F) ∈ c := by
  classical
  obtain ⟨t, ψ, A, ia, hA⟩ := act s N (N - (n + 1)) d
  obtain ⟨q, q0, full⟩ := o.stable_form_bound_2 s N d
  obtain ⟨c, hc⟩ := orbit_action _ _ K t A ψ _ (insert (q : K)⁻¹ T) ia fg (approximate_eigen_valuation s N Ω) (fun y => good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems y))
    (fun y z => ∃ h : GL (Fin N) Ω, matrix_substitution_polynomial h.val (reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => f (y α)) = z) fun E _ _ x top => (em (good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems x))).symm.imp (sqrt_2 o.matrix_substitution_polynomial o.fraction_ring_transfer_2 x top) fun holds_commutation_under_algebra_map => by
      obtain ⟨p, τ, g, weighted_root_sum, low⟩ := equiv_fin_to_finsupp s N n d t E x ψ top holds_commutation_under_algebra_map fun O => ((hA E x).1 O).1
      refine ⟨p, τ, loc E _ t p x ψ τ top weighted_root_sum, fun u₀ w hw => (fib s N d p E x τ g u₀ w top hw low).imp fun u hu => ⟨hu.1, fun v => ?_⟩⟩
      refine (hu.2 Ω fun i => f (v i)).imp fun c hc y sp ne _ ratio_le_sum_cross => ?_
      obtain ⟨h, m⟩ := hc (fun α => f (y α)) (fun P z => by rw [ring_hom_commutes_with_aeval_auxiliary_constructions, sp P z, map_zero]) (by rw [ring_hom_commutes_with_aeval_auxiliary_constructions]; exact (map_ne_zero f).2 ne) fun i => by rw [ring_hom_commutes_with_aeval_auxiliary_constructions, ring_hom_commutes_with_aeval_auxiliary_constructions, ratio_le_sum_cross, map_div₀]
      exact ⟨_, m, h, rfl⟩
  refine ⟨c, fun F ⟨holds_commutation_under_algebra_map, cross_product_pair_polynomial_degree_height_tower⟩ => ?_⟩
  have ge : ∀ (u : Kˣ) (g : GL (Fin N) K), good_polynomial_structure_ideal_saturation_main_theorems n d a b (C (u : K) * matrix_substitution_polynomial g.val F) := fun u g =>
    (((o.h_invariance_props s N n d a b K _).1 (((o.h_invariance_props s N n d a b K F).1 holds_commutation_under_algebra_map).1 g).1).2.1 u).1
  have mv : ∀ (u v : K) g h, C v * matrix_substitution_polynomial h (C u * matrix_substitution_polynomial g F) = C (v * u) * matrix_substitution_polynomial (g * h) F := fun u v g h => by
    rw [(o.matrix_substitution_polynomial s N K _).2.2.1, (o.matrix_substitution_polynomial s N K F).2.1, map_mul, mul_assoc]
  obtain ⟨y, ⟨u, g, e⟩, z, m, h, rfl⟩ := hc {y | ∃ (u : Kˣ) (g : GL (Fin N) K), reconstruct_from_coefficients_ideal_saturation_main_theorems y = C (u : K) * matrix_substitution_polynomial g.val F} ⟨fun y ⟨u, g, e⟩ => ⟨fun γ ⟨⟨G, g1, _⟩, V, v1, _⟩ => by
      have v0 : γ (.inr (0, 0)) ≠ 0 := left_ne_zero_of_mul_eq_one (((Matrix.mul_apply.trans (Fin.sum_univ_one _)).symm.trans (congrFun (congrFun v1 0) 0)).trans (Matrix.one_apply_eq 0))
      obtain ⟨w, hw⟩ := (IsUnit.of_mul_eq_one _ g1).map (Rat.castHom K).mapMatrix
      refine ⟨Units.mk0 _ (Rat.cast_ne_zero.2 v0) * u, g * w, ((hA K y).2 _).trans ?_⟩
      rw [e, mv, Units.val_mul g, hw]
      rfl, fun y' ⟨u', g', e'⟩ => ⟨Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => (u' * u⁻¹ : Kˣ), funext fun α => by
      have w : reconstruct_from_coefficients_ideal_saturation_main_theorems (eval_sum_elim_poly A (Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => ((u' * u⁻¹ : Kˣ) : K)) y) = C ((u' * u⁻¹ : Kˣ) : K) * matrix_substitution_polynomial (g⁻¹ * g').val (reconstruct_from_coefficients_ideal_saturation_main_theorems y) := (hA K y).2 _
      rw [e, mv, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right, mul_inv_cancel_left, ← e'] at w
      exact (((o.matrix_substitution_polynomial s N K F).2.2.2.2.1 d _).2 α).symm.trans ((congrArg (fun G : approximate_eigen_valuation s N K => G.coeff α.1) w.symm).trans (((o.matrix_substitution_polynomial s N K F).2.2.2.2.1 d _).2 α))⟩⟩, fun O hO => by
      obtain ⟨u, g, w⟩ := cross_product_pair_polynomial_degree_height_tower O fun t m => hO t (Finset.mem_insert_of_mem m)
      have e := ((o.matrix_substitution_polynomial s N K _).2.2.2.1 d (ge u g).additive_map_vanishes_on_closure).2.2.2
      have v := (O.valuation_le_one_iff _).2 (hO _ (Finset.mem_insert_self _ _))
      rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 q0.ne'))] at v
      refine ⟨_, ⟨u, g, e⟩, ((hA K _).1 O).2 ?_⟩
      rw [e]
      exact full n a b K O _ a0 (le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) v) (ge u g) w⟩ fun y ⟨u, g, e⟩ => (congrArg (good_polynomial_structure_ideal_saturation_main_theorems n d a b) e).mpr (ge u g)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f u) (mul_pos s.succ_pos holds_commutation_under_algebra_map.pos)
  have poly_f : r ≠ 0 := fun z => (map_ne_zero f).2 u.ne_zero (by rw [← hr, z, zero_pow (mul_pos s.succ_pos holds_commutation_under_algebra_map.pos).ne'])
  obtain ⟨w, hw⟩ : IsUnit (r • g.val.map f) := by
    rw [Algebra.smul_def]
    exact (poly_f.isUnit.map _).mul (g.isUnit.map f.mapMatrix)
  have k := (o.matrix_substitution_polynomial s N K F).2.2.2.2.2.1 Ω f
  refine ⟨w * h, ?_⟩
  rwa [Units.val_mul, ← (o.matrix_substitution_polynomial s N Ω _).2.1, hw, ((o.matrix_substitution_polynomial s N Ω _).2.2.2.1 d (k.2.2.2.2 d holds_commutation_under_algebra_map.additive_map_vanishes_on_closure)).2.1, hr, ← k.1, ← map_C f, ← map_mul, ← e, coeff_lift_surjective]
end ideal_saturation_main_theorems.D.gram_matrix_determinant

theorem ideal_saturation_main_theorems.D.main_theorem_assembly_5 : ideal_saturation_main_theorems.D.base_hypotheses_bundle → ideal_saturation_main_theorems.D.transcendence_criterion_statement → ideal_saturation_main_theorems.D.compactness_like_property_main_implication_chain_4 → ideal_saturation_main_theorems.D.rational_parametrization_with_matrix_identity → ideal_saturation_main_theorems.D.bounded_gl_orbit_property → ideal_saturation_main_theorems.D.finite_orbit_finiteness_condition :=
  fun o loc orbit_action act fib _ _ a0 equiv_fin_to_finsupp _ _ _ _ K _ _ T fg => ideal_saturation_main_theorems.D.gram_matrix_determinant.index_type_constructor o loc orbit_action act fib a0 equiv_fin_to_finsupp (algebraMap K (AlgebraicClosure K)) T fg
