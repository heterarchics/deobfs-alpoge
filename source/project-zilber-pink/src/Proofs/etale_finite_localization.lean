import Proofs.eigenvalue_projection

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.span_of_pair
open almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism Subring
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open arithmetic_galois_representation_data.structure_equiv_lift (local_inclusion_map_is_injective_graded_algebra_evaluation_complex ext_iota_commutes rho_ev_commute rho_mul_graded_algebra_evaluation_complex rho_inv mul_reverses_order trace_power_mul_index rho_invariant graded_component_zero_of_algebra_map graded_map_coeff_is_graded graded_map_of_graded_component graded_map_eval_one injective_eventually ev_eq_implies_f_eq_f symplectic_structure)
open evaluation_subspace (Val)
open measurable_bounded_measurable_bounded_integrability (filtration_pair)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ε : m.κ ≃ Fin (C.r 3)} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : vec_2 D.n ℝ}

section
open TensorProduct
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] {f : A →+* B} {g : A' →+* B'} (p : A →+* A') (q : B →+* B')
  (c : g.comp p = q.comp f) (ex : ∀ (X : Type) [CommRing X] (u : A' →+* X) (v : B →+* X), u.comp p = v.comp f →
    ∃ w : B' →+* X, w.comp g = u ∧ w.comp q = v) (un : ∀ w : B' →+* B', w.comp g = g → w.comp q = q → w = .id _)
include c ex un
theorem push (h : f.Etale ∧ f.Finite) : g.Etale ∧ g.Finite := by
  let := f.toAlgebra; let := p.toAlgebra; let := g.toAlgebra; let := (g.comp p).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : Algebra.Etale A B := h.1
  have : Module.Finite A B := h.2
  let l : A' ⊗[A] B →ₐ[A'] B' := Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨q, fun a => (RingHom.congr_fun c a).symm⟩ fun _ _ => .all _ _
  have e : ∀ a b, l (a ⊗ₜ b) = g a * q b := fun _ _ => rfl
  obtain ⟨w, a, b⟩ := ex (A' ⊗[A] B) _ _ Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  replace a : ∀ x, w (g x) = x ⊗ₜ 1 := RingHom.congr_fun a
  replace b : ∀ x, w (q x) = 1 ⊗ₜ x := RingHom.congr_fun b
  let E : A' ⊗[A] B ≃ₐ[A'] B' := .ofBijective l ⟨Function.LeftInverse.injective (g := w) fun x => x.inductionOn (motive := fun x => w (l x) = x)
    (fun x y => by simp [e, a, b]) fun x y r s => by rw [map_add, map_add, r, s], Function.RightInverse.surjective (g := w)
    (RingHom.congr_fun (un (l.toRingHom.comp w) (RingHom.ext fun x => by simp [e, a]) (RingHom.ext fun x => by simp [e, b])))⟩
  exact ⟨Algebra.Etale.of_equiv E, Module.Finite.equiv E.toLinearEquiv⟩
theorem localization_away_etale_finite {a : A} (i : IsUnit (p a)) (h : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) :
    g.Etale ∧ g.Finite := by
  have i' : IsUnit (q (f a)) := (RingHom.congr_fun c a : g _ = q _) ▸ i.map g
  have r : (Localization.awayMap f a).comp (algebraMap _ _) = (algebraMap _ _).comp f := RingHom.ext (cell_lifting_data.T.away_map_commutes_with_algebra_map f a)
  have r1 := IsLocalization.Away.lift_comp (S := Localization.Away a) a i
  have r2 := IsLocalization.Away.lift_comp (S := Localization.Away (f a)) (f a) i'
  refine push (IsLocalization.Away.lift a i) (IsLocalization.Away.lift (f a) i') (IsLocalization.ringHom_ext (.powers a) ?_)
    (fun X _ u v k => ?_) (fun w u v => un w u (by rw [← r2, ← RingHom.comp_assoc, v])) h
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, r, r1, ← RingHom.comp_assoc, r2, c]
  · obtain ⟨w, b, b'⟩ := ex X u (v.comp (algebraMap _ _)) (by rw [RingHom.comp_assoc, ← r, ← RingHom.comp_assoc, ← k, RingHom.comp_assoc, r1])
    exact ⟨w, b, IsLocalization.ringHom_ext (.powers (f a)) (by rw [RingHom.comp_assoc, r2, b'])⟩
omit c ex un
theorem subring_inclusion_etale_finite {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} (p : A →+* Z) (q : B →+* Y) (sp : Function.Surjective p)
    (sq : Function.Surjective q) (map_to_V : Z ≤ Y) (c : ∀ a, (q (f a)).1 = p a) (ker : ∀ (X : Type) [CommRing X] (w : B →+* X),
      (∀ a, p a = 1 → w (f a) = 1) → RingHom.ker q ≤ RingHom.ker w) (hz : h ∈ Z) (n : h ≠ 0) (e : S = alpha_mul_w_zero Z h hz) (e' : S' = alpha_mul_w_zero Y h (map_to_V hz))
    (l : S ≤ S') (span_inclusion : Z ≤ S) (hu : IsUnit (inclusion span_inclusion ⟨h, hz⟩)) {a : A} (i : IsUnit (((inclusion span_inclusion).comp p) a))
    (E : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) : (inclusion l).Etale ∧ (inclusion l).Finite := by
  have Y_sum_component : Y ≤ S' := e' ▸ subring_le_integral_closure_integral_extension_automorphism _
  let := (inclusion span_inclusion).toAlgebra
  let := (inclusion Y_sum_component).toAlgebra
  have := localization_eq_implies_le hz n e span_inclusion
  have := localization_eq_implies_le _ n e' Y_sum_component
  refine localization_away_etale_finite _ ((inclusion Y_sum_component).comp q) (RingHom.ext fun a => Subtype.ext (c a).symm) (fun X _ u w r => ?_) (fun w _ r =>
    IsLocalization.ringHom_ext (.powers (⟨h, map_to_V hz⟩ : Y)) (RingHom.ext (sq.forall.2 (RingHom.congr_fun r)))) i E
  replace r : ∀ a, u (inclusion span_inclusion (p a)) = w (f a) := RingHom.congr_fun r
  have k := ker X w fun a k => by rw [← r, k, map_one, map_one]
  obtain ⟨w₀, e₀⟩ : ∃ w₀ : Y →+* X, ∀ b, w₀ (q b) = w b := ⟨q.liftOfSurjective sq ⟨w, k⟩, q.liftOfRightInverse_comp_apply _ _ ⟨w, k⟩⟩
  have e₁ : ∀ a, w₀ (inclusion map_to_V a) = u (inclusion span_inclusion a) := sp.forall.2 fun a => by
    rw [r, ← e₀]; exact congrArg w₀ (Subtype.ext (c a).symm)
  obtain ⟨w₁, r'⟩ := localization_ring_hom_extension_integral_extension_automorphism (map_to_V hz) n e' Y_sum_component w₀ ((e₁ ⟨_, hz⟩ : w₀ ⟨_, map_to_V hz⟩ = _).symm ▸ hu.map u)
  exact ⟨w₁, IsLocalization.ringHom_ext (.powers (⟨h, hz⟩ : Z)) (RingHom.ext fun a => (RingHom.congr_fun r' (inclusion map_to_V a)).trans (e₁ a)),
    RingHom.ext fun b => (RingHom.congr_fun r' (q b)).trans (e₀ b)⟩
theorem subring_inclusion_etale_finite_variant {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} {P Q : Subring A} (e : A →+* F) (le : P ≤ Q)
    (p : ∀ a, a ∈ Z ↔ ∃ b ∈ P, e b = a) (q : ∀ a, a ∈ Y ↔ ∃ b ∈ Q, e b = a) (map_to_V : Z ≤ Y) (ker : ∀ (X : Type) [CommRing X] (w : Q →+* X),
      (∀ a k, e a = 1 → w ⟨a, le k⟩ = 1) → ∀ b : Q, e b = 0 → w b = 0) (hz : h ∈ Z) (n : h ≠ 0) (r : S = alpha_mul_w_zero Z h hz)
    (r' : S' = alpha_mul_w_zero Y h (map_to_V hz)) (l : S ≤ S') (u : P →+* S) (v : ∀ a, (u a).1 = e a) {a : P} (i : IsUnit (u a))
    (E : (Localization.awayMap (inclusion le) a).Etale ∧ (Localization.awayMap (inclusion le) a).Finite) :
    (inclusion l).Etale ∧ (inclusion l).Finite :=
  subring_inclusion_etale_finite (e.restrict P Z fun a k => (p _).2 ⟨a, k, rfl⟩) (e.restrict Q Y fun a k => (q _).2 ⟨a, k, rfl⟩)
    (fun a => let ⟨b, k, w⟩ := (p _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) (fun a => let ⟨b, k, w⟩ := (q _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) map_to_V
    (fun _ => rfl) (fun X _ w k b c => ker X w (fun a c c' => k ⟨a, c⟩ (Subtype.ext c')) b (congrArg Subtype.val c)) hz n r r' l
    (r ▸ subring_le_integral_closure_integral_extension_automorphism _) (.of_mul_eq_one ⟨_, r ▸ inverse_in_integral_closure hz⟩ (Subtype.ext (mul_inv_cancel₀ n))) ((congrArg IsUnit (Subtype.ext (v a))).mp i) E
end
open MvPolynomial NumberField
theorem valuation_ring_hom_membership (h : ∀ (a : 𝓞 K) (c : algebraic_closure_Q_in_C), c.1 = (a : K) → W.κ a = algebraMap _ _ c) (a : 𝓞 K) : W.κ a ∈ ring_hom_agreement_on_vanishing_elements W.F V.toSubring := by
  have k : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  obtain ⟨w, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (k.tower_top (A := V))
  rw [h a ⟨_, mem_algebraicClosure_iff'.2 k.tower_top⟩ rfl]
  exact coeq_mem_span ((congrArg (· ∈ V) r).mp w.2)
theorem commute_inverse {N : ℕ} (n : V.valuation N = 1) : (N : W.F)⁻¹ ∈ ring_hom_agreement_on_vanishing_elements W.F V.toSubring :=
  ⟨(N : algebraic_closure_Q_in_C)⁻¹, (V.valuation_le_one_iff _).1 (by simp [n]), by simp⟩
theorem eval_monomial_eq (c : m.κ →₀ ℕ) : (∏ l ∈ c.support, (⟨_, m.z_in_A_V_K V l⟩ : m.A V ⊤) ^ c l).1 = m.monomial_two_var c := by simp; rfl
theorem ring_hom_kernel_vanishing (h : valuation_ratio_condition_valuation_dependent_determinant ψ (m.z (ε.symm i)) e) {X : Type} [CommRing X] (w : m.B V A →+* X) (k) (r : w ⟨m.z (ε.symm i), k⟩ = 1)
    (b : m.B V A) (u : e b = 0) : w b = 0 := by
  obtain ⟨N, b', d, r'⟩ := of_constant_weight (fun _ => arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal) ⟨_, k⟩ (m.integer_matrix_one _) b
  obtain rfl : b' = 0 := Subtype.ext (local_inclusion_map_is_injective_graded_algebra_evaluation_complex (((h.iff d).2 ((r' _ (e.comp (Subring.subtype _)) (h.one_2 (m.integer_matrix_one _))).trans u)).symm.trans (by simp)))
  rw [← r' _ w r, map_zero]
theorem etale_and_subring (t : auxiliary_data_weight_decomposition_proximity o m ε W ψ) {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (fin : weight_decomposition_data (main_axioms_valuation_subring_equivalence.fin (W := W) (H := H) (N := N)))
    (gen : weight_decomposition_data (main_axioms_valuation_subring_equivalence.gen (W := W) (H := H) (N := N))) (v : chain_threshold_structure M) (n : V.valuation N = 1) (L : filtration_pair (D' := D) o 1 M A) (E : m.frame_structure_pade_approximation_main V A) :
    W.frame_structure_pade_approximation_main V.toSubring M := fun j => by
  obtain ⟨g1, g2, -, T₀, hT, dvd_map⟩ := gen j
  obtain ⟨le, E⟩ := E
  have sl : ∀ {S}, W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
    intro S
    rw [g1, closure_le]
    simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  have s0 := sl.1 le_rfl
  generalize W.i j = i at *
  have dvd_map : ∀ l, l = i ∨ l ∈ T₀ → X l ∣ W.U j := fun l k => k.elim (fun k => k ▸ (dvd_mul_right _ _).trans dvd_map) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans dvd_map
  obtain ⟨e, h⟩ := unit_sum_mod_p (i := i) t fun k => let ⟨_, u⟩ := dvd_map _ (.inl rfl); g2 (by simp [arithmetic_data_bundle_integral_extension_automorphism.h, u, k])
  have cast_vec_int_to_rat : ring_hom_agreement_on_vanishing_elements W.F V.toSubring ≤ W.Z V.toSubring i := le_sup_left
  have val_D_L : ∀ a, W.κ a ∈ W.Z V.toSubring i := fun a => cast_vec_int_to_rat (valuation_ring_hom_membership fin.2.2.2 a)
  have hz : W.h i j 1 ∈ W.Z V.toSubring i := eval2_mv_poly_in_S val_D_L f_i_l_in_Z_O_i _
  have map_to_V : W.Z V.toSubring i ≤ W.B V.toSubring M i := fun a u => let ⟨_, f, p, _, r⟩ := Z_element_has_preimage t h u; r ▸ e_maps_integral_closure_B_into_B t h v L f (le p)
  have span_inclusion : W.Z V.toSubring i ≤ W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F V.toSubring := Z_O_i_le_S le_sup_right fun l => le_sup_left (a := W.S j) (s0.1.2 l)
  have property_B_monotone_in_R : W.S j ≤ alpha_mul_w_zero _ _ hz := sl.2 ⟨⟨fun a => subring_le_integral_closure_integral_extension_automorphism _ (val_D_L a), fun l => subring_le_integral_closure_integral_extension_automorphism _ (f_i_l_in_Z_O_i l)⟩,
    subring_le_integral_closure_integral_extension_automorphism _ (cast_vec_int_to_rat (commute_inverse n)), inverse_in_integral_closure _⟩
  have e1 := le_antisymm (sup_le property_B_monotone_in_R (cast_vec_int_to_rat.trans (subring_le_integral_closure_integral_extension_automorphism hz))) (localization_le_of_inverse_in _ g2 span_inclusion (le_sup_left (a := W.S j) s0.2.2))
  have e2 := le_antisymm (sup_le (fun _ k => (property_B_monotone_in_R k).imp fun _ => @map_to_V _) (subring_le_integral_closure_integral_extension_automorphism (map_to_V hz)))
    (localization_le_of_inverse_in _ g2 le_sup_right (le_sup_left (a := W.S j) s0.2.2))
  obtain ⟨p, term_soudpy⟩ : ∃ p : m.A V ⊤ →+* ↥(W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F V.toSubring), ∀ a, (p a).1 = e a :=
    ⟨e.restrict _ _ fun a k => span_inclusion (e_maps_integral_closure_into_Z t h a k), fun _ => rfl⟩
  obtain ⟨c, k, u⟩ := Z_F_family t hT i (m.A V ⊤).subtype Subtype.val_injective (⟨_, m.z_in_A_V_K V ·⟩) (fun _ => rfl) p fun l k => by
    obtain ⟨P, r⟩ := dvd_map l k
    refine .of_mul_eq_one ⟨_, mul_mem (span_inclusion (eval2_mv_poly_in_S val_D_L f_i_l_in_Z_O_i P)) (le_sup_left (a := W.S j) s0.2.2)⟩ (Subtype.ext ?_)
    rw [Subring.coe_mul, term_soudpy, e_of_z_symm_eq_f t h, ← mul_assoc, Subring.coe_one, mul_inv_eq_one₀ g2, arithmetic_data_bundle_integral_extension_automorphism.h, r, eval₂_mul, eval₂_X]; rfl
  refine ⟨sup_le_sup_left (cast_vec_int_to_rat.trans map_to_V) _, subring_inclusion_etale_finite_variant e le
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := Z_element_has_preimage t h k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ e_maps_integral_closure_into_Z t h f b⟩)
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := B_element_has_preimage t h v L k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ e_maps_integral_closure_B_into_B t h v L f b⟩) map_to_V
    (fun X _ w r => ring_hom_kernel_vanishing h w _ (r _ (m.z_in_A_V_K V _) (h.one_2 (m.integer_matrix_one _)))) hz g2 e1 e2 _ p term_soudpy ?_ (E c k _ (eval_monomial_eq c))⟩
  rw [map_prod]
  exact IsUnit.prod_iff.2 fun l k => by rw [map_pow]; exact (u l k).pow _
theorem a_le_t_minus_invR_times_J_general : coeff_map_ideal_image := fun _ _ _ _ _ o _ _ _ _ _ H N t fin gen =>
  ⟨fun M v => let ⟨_, L⟩ := exists_subgroup_for_N o M; etale_and_subring (V := ⊤) (H := H) t fin gen v (((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1
    (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 fin.2.2.1.ne'))))) L (set_A_satisfies_good_parameters t.is.1 v L).top_A,
    fun _ _ _ => etale_and_subring (H := H) t fin gen⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.span_of_pair
