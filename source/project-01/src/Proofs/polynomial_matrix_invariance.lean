import Proofs.diophantine_axiom_framework

set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems
namespace polynomial_structure_invariance

theorem semilinear_map_rank_bound {K L M M' J : Type} [Field K] [Field L] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module L M']
    [Fintype J] (φ : K →+* L) (f : M →+ M') (hf : ∀ (a : K) x, f (a • x) = φ a • f x) (G : J → M) :
    Module.finrank L (Submodule.span L (Set.range fun j => f (G j))) ≤
      Module.finrank K (Submodule.span K (Set.range G)) := by
  haveI : FiniteDimensional K (Submodule.span K (Set.range G)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range G)
  let b := Module.finBasis K (Submodule.span K (Set.range G))
  haveI : FiniteDimensional L (Submodule.span L (Set.range fun i => f (b i : M))) :=
    FiniteDimensional.span_of_finite L (Set.finite_range _)
  have h1 : Submodule.span L (Set.range fun j => f (G j)) ≤ Submodule.span L (Set.range fun i => f (b i : M)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have e := congrArg (fun v : Submodule.span K (Set.range G) => f (v : M))
      (b.sum_repr ⟨G j, Submodule.subset_span ⟨j, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, hf] at e
    show f (G j) ∈ Submodule.span L (Set.range fun i => f (b i : M))
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := finrank_range_le_card (R := L) (fun i => f (b i : M))
  rw [Fintype.card_fin] at h2
  exact (Submodule.finrank_mono h1).trans h2

theorem gen_commutes_with_ring_map (k : diophantine_full_statement_extends_hypotheses) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : approximate_eigen_valuation s N A) :
    logHeight_sum_bound d (map φ F) = span_2 φ (logHeight_sum_bound d F) := by
  obtain ⟨e, -, he⟩ := (k.logHeight_sum_bound s N d).1
  funext β
  ext α
  rw [he, span_2, coeff_map, coeff_map, he]

theorem det_scalar_mul (k : diophantine_full_statement_extends_hypotheses) {s N d : ℕ} {A : Type} [CommRing A] (u : A) (F : approximate_eigen_valuation s N A) (β : index_data_structure s N d) :
    logHeight_sum_bound d (C u * F) β = u • logHeight_sum_bound d F β := by
  obtain ⟨e, -, he⟩ := (k.logHeight_sum_bound s N d).1
  ext α
  rw [he, coeff_C_mul, coeff_smul, he, smul_eq_mul]

theorem gen_well_defined_on_span {N : ℕ} {A J J' : Type} [CommRing A] {G : J → exponential_map_posdef N A} {G' : J' → exponential_map_posdef N A}
    (h : Submodule.span A (Set.range G) = Submodule.span A (Set.range G')) : gen G = gen G' := by
  unfold gen Ideal.span
  rw [← Submodule.span_span_of_tower A (exponential_map_posdef N A) (Set.range G), h, Submodule.span_span_of_tower]

theorem rename_commutes_with_gl_action {s N : ℕ} {A : Type} [CommRing A] (g : Matrix (Fin N) (Fin N) A) (π : Equiv.Perm (Fin (s + 1)))
    (F : approximate_eigen_valuation s N A) : rename (Prod.map π id) (matrix_substitution_polynomial g F) = matrix_substitution_polynomial g (rename (Prod.map π id) F) := by
  have : (rename (Prod.map π id) : approximate_eigen_valuation s N A →ₐ[A] approximate_eigen_valuation s N A).comp
      (aeval (fun q : tree_node_tree_pullback_submodule s N => ∑ j, C (g q.2 j) * X (q.1, j))) =
      (aeval (fun q : tree_node_tree_pullback_submodule s N => (∑ j, C (g q.2 j) * X (q.1, j) : approximate_eigen_valuation s N A))).comp (rename (Prod.map π id)) := by
    apply MvPolynomial.algHom_ext
    intro q
    simp [Prod.map]
  exact DFunLike.congr_fun this F

theorem implies_top_condition (k : diophantine_full_statement_extends_hypotheses) {s N n d a b : ℕ} {K : Type} [Field K] {F : approximate_eigen_valuation s N K} (h : good_polynomial_structure_ideal_saturation_main_theorems n d a b F) :
    ramification_condition_ramification_uniformization (N - (n + 1)) d ⊤ F := by
  let ψ : K →+* ↥(⊤ : ValuationSubring K) :=
    (RingHom.id K).codRestrict (⊤ : ValuationSubring K) fun x => ValuationSubring.mem_top x
  obtain ⟨I, hI⟩ := h.trans
  refine ⟨map ψ F, ?_, ?_, I, ?_⟩
  · rw [map_map]
    exact map_id F
  · rw [gen_commutes_with_ring_map k]
    refine (((k.gen N K _ (logHeight_sum_bound d F)).2.2.2 _ ψ).2.2.1 _).1 fun E _ φ x hx => ?_
    obtain ⟨ι, κ, q, -, hq⟩ := h.nice.1.2.1 E φ x hx
    rw [eval₂_mul] at hq
    exact ⟨ι, κ, right_ne_zero_of_mul hq⟩
  · rw [((k.matrix_substitution_polynomial s N K F).2.2.2.2.2.1 _ ψ).2.2.1 I]
    have := (IsUnit.mk0 _ hI).map ψ
    rwa [ψ.map_det] at this

theorem gl_invariance_polynomial_structure_invariance (k : diophantine_full_statement_extends_hypotheses) (gl_integral_lift : valuation_GL_invariance) {s N n d a b : ℕ} {K : Type} [Field K] {F : approximate_eigen_valuation s N K}
    (h : good_polynomial_structure_ideal_saturation_main_theorems n d a b F) (g : GL (Fin N) K) :
    good_polynomial_structure_ideal_saturation_main_theorems n d a b (matrix_substitution_polynomial g.val F) ∧ witt_ideal d (matrix_substitution_polynomial g.val F) = move g (witt_ideal d F) := by
  have hs := ((k.logHeight_sum_bound s N d).2 K F h.additive_map_vanishes_on_closure).2.1 g
  refine ⟨⟨h.pos, ?_, ((k.matrix_substitution_polynomial s N K F).2.2.2.1 d h.additive_map_vanishes_on_closure).1 _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h0
    apply h.ne
    have e := (k.matrix_substitution_polynomial s N K F).2.1 g.val (g⁻¹).val
    rw [h0, Units.mul_inv, (k.matrix_substitution_polynomial s N K F).1] at e
    rw [← e]
    exact map_zero _
  · intro π
    rw [rename_commutes_with_gl_action, h.alt, Units.smul_def, Units.smul_def]
    exact map_zsmul (aeval _) _ _
  · rw [hs]
    refine le_trans ?_ h.rank
    exact semilinear_map_rank_bound (RingHom.id K)
      (aeval (fun i => (∑ j, C (g.val i j) * X j : exponential_map_posdef N K)) : exponential_map_posdef N K →ₐ[K] exponential_map_posdef N K).toRingHom.toAddMonoidHom
      (fun a x => map_smul (aeval (fun i => (∑ j, C (g.val i j) * X j : exponential_map_posdef N K)) : exponential_map_posdef N K →ₐ[K] exponential_map_posdef N K) a x) (logHeight_sum_bound d F)
  · exact (k.nice N n d a b K _ (logHeight_sum_bound d F) h.nice).2 _ g hs
  · obtain ⟨F₀, h0, -, I, hI⟩ := gl_integral_lift s N _ d K ⊤ F g h.additive_map_vanishes_on_closure
      (fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) (implies_top_condition k h)
    refine ⟨I, ?_⟩
    rw [← h0, ((k.matrix_substitution_polynomial s N _ F₀).2.2.2.2.2.1 _ _).2.2.1 I]
    have := hI.map (⊤ : ValuationSubring K).subtype
    rw [RingHom.map_det] at this
    exact this.ne_zero
  · unfold witt_ideal
    rw [gen_well_defined_on_span hs, (k.move N K (gen (logHeight_sum_bound d F)) g).2.2.2.2.1, (k.move N K (gen (logHeight_sum_bound d F)) g).2.2.2.1]

theorem scalar_invariance_polynomial_structure_invariance (k : diophantine_full_statement_extends_hypotheses) {s N n d a b : ℕ} {K : Type} [Field K] {F : approximate_eigen_valuation s N K} (h : good_polynomial_structure_ideal_saturation_main_theorems n d a b F) (u : Kˣ) :
    good_polynomial_structure_ideal_saturation_main_theorems n d a b (C (u : K) * F) ∧ witt_ideal d (C (u : K) * F) = witt_ideal d F := by
  have hs : Submodule.span K (Set.range (logHeight_sum_bound d (C (u : K) * F))) = Submodule.span K (Set.range (logHeight_sum_bound d F)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨β, rfl⟩
    · rw [det_scalar_mul k]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
    · have e : logHeight_sum_bound d F β = (u : K)⁻¹ • logHeight_sum_bound d (C (u : K) * F) β := by
        rw [det_scalar_mul k, smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  refine ⟨⟨h.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (fun h0 => u.ne_zero (C_injective _ _ (h0.trans C_0.symm))) h.ne
  · rw [C_mul']
    exact support_smul.trans h.additive_map_vanishes_on_closure
  · intro π
    rw [map_mul, rename_C, h.alt, Units.smul_def, Units.smul_def, mul_smul_comm]
  · rw [hs]
    exact h.rank
  · refine (k.nice N n d a b K _ (logHeight_sum_bound d F) h.nice).2 _ 1 ?_
    rw [hs]
    congr 2
    funext β
    exact ((k.subst N K _).1).symm
  · obtain ⟨I, hI⟩ := h.trans
    refine ⟨I, ?_⟩
    have e : jacobian_coefficient_matrix I (C (u : K) * F) = (u : K) • jacobian_coefficient_matrix I F := by
      ext q r
      simp only [jacobian_coefficient_matrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pderiv_C_mul]
      rw [← coeff_C_mul, Finset.mul_sum]
      exact congrArg (fun f : approximate_eigen_valuation s N K => f.coeff (I q))
        (Finset.sum_congr rfl fun l _ => mul_left_comm (X (l, r.2) : approximate_eigen_valuation s N K) _ _)
    rw [e, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) hI
  · unfold witt_ideal
    rw [gen_well_defined_on_span hs]

theorem field_extension_polynomial_structure_invariance (k : diophantine_full_statement_extends_hypotheses) {s N n d a b : ℕ} {K L : Type} [Field K] [Field L] {F : approximate_eigen_valuation s N K} (h : good_polynomial_structure_ideal_saturation_main_theorems n d a b F)
    (φ : K →+* L) : good_polynomial_structure_ideal_saturation_main_theorems n d a b (map φ F) := by
  refine ⟨h.pos, ?_, ((k.matrix_substitution_polynomial s N K F).2.2.2.2.2.1 _ φ).2.2.2.2 d h.additive_map_vanishes_on_closure, ?_, ?_, ?_, ?_⟩
  · intro h0
    exact h.ne (map_injective φ φ.injective (h0.trans (map_zero _).symm))
  · intro π
    rw [← map_rename, h.alt, Units.smul_def, Units.smul_def, map_zsmul]
  · rw [gen_commutes_with_ring_map k]
    refine le_trans ?_ h.rank
    exact semilinear_map_rank_bound φ (map φ : exponential_map_posdef N K →+* exponential_map_posdef N L).toAddMonoidHom (fun a x => by
      show map φ (a • x) = φ a • map φ x
      rw [← C_mul', ← C_mul', map_mul, map_C]) (logHeight_sum_bound d F)
  · rw [gen_commutes_with_ring_map k]
    exact (k.nice N n d a b K _ (logHeight_sum_bound d F) h.nice).1 L φ
  · obtain ⟨I, hI⟩ := h.trans
    refine ⟨I, ?_⟩
    rw [((k.matrix_substitution_polynomial s N K F).2.2.2.2.2.1 _ φ).2.2.1 I]
    have := (IsUnit.mk0 _ hI).map φ
    rw [φ.map_det] at this
    exact this.ne_zero

end polynomial_structure_invariance

open polynomial_structure_invariance in
theorem main_theorem_type_signature_ideal_saturation_main_theorems : diophantine_full_statement_extends_hypotheses → valuation_GL_invariance → fraction_ring_transfer → invariance_properties := by
  intro k gl_integral_lift gg s N n d a b K _ _ F
  refine ⟨fun h => ⟨gl_invariance_polynomial_structure_invariance k gl_integral_lift h, scalar_invariance_polynomial_structure_invariance k h, implies_top_condition k h⟩, fun L _ φ => ⟨fun h => ?_, fun h => field_extension_polynomial_structure_invariance k h φ⟩⟩
  have hm : support_bounded_by_degree_ideal_saturation_main_theorems d F := by
    have := h.additive_map_vanishes_on_closure
    unfold support_bounded_by_degree_ideal_saturation_main_theorems at this ⊢
    rwa [support_map_of_injective F φ.injective] at this
  obtain ⟨u, hu, hφ⟩ := gg s N n d a b K K F hm
  have := hφ L φ (fun h0 => hu (φ.injective (h0.trans (map_zero φ).symm))) h
  have e : map (algebraMap K K) F = F := map_id F
  rwa [e] at this

end ideal_saturation_main_theorems
