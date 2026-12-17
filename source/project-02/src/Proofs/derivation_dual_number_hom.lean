import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



open CategoryTheory AlgebraicGeometry geometric_setup_field_extension_valuation

def derivation_to_dual_number_ring_hom_scheme_function_field_main_construction {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B]
    [Algebra A k] [Algebra B k] [IsScalarTower A B k] (d : Derivation A B k) :
    B →+* DualNumber k where
  toFun b := TrivSqZeroExt.inl (algebraMap B k b) + TrivSqZeroExt.inr (d b)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (by simp) ?_
    rw [DualNumber.snd_mul]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

def dual_number_hom_to_derivation_scheme_function_field_main_construction {E R k : Type} [Field E] [CommRing R] [Field k] [Algebra E R]
    [Algebra R k] [Algebra E k] [IsScalarTower E R k] (μ : R →ₐ[E] DualNumber k)
    (h : ∀ r, (μ r).fst = algebraMap R k r) : Derivation E R k where
  toFun r := (μ r).snd
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (μ (x * y)).snd = x • (μ y).snd + y • (μ x).snd
    rw [map_mul, DualNumber.snd_mul, h, h, Algebra.smul_def, Algebra.smul_def]
    ring

theorem implicit_function_slope_condition_on_integral_scheme (G : main_structure) (rank : frobenius_energy_measure) (tangent : trivial_square_zero_spec)
    (function_field_stalk_valuation : valuation_ring_axioms_integral_scheme) (main_result_279 : evaluation_at_maximal_ideal) (restrict : iterative_approximation_estimates)
    (affine_open_finite_gen_2 : affine_open_subalgebra_finite_gen)
    (h_subalgebra_smooth : open_set_characterization) (iterated_three : local_ring_hom_extension_property) (Φ : geometric_setup_field_extension_valuation) (E : Type) [Field E]
    [CharZero E] (φ : Φ.pullback_context E) (z : φ.C.X) : Φ.slope_condition (φ.i z) := by
  obtain ⟨χ, hy⟩ := Φ.elim_2 (φ.i z)
  rw [(h_subalgebra_smooth Φ).2.2 χ _ hy]
  by_contra hns
  push Not at hns
  have hgen : derivative_region φ.q = φ.i (genericPoint φ.C.X) := (restrict φ.C.X Φ.X φ.i).1
  have h_mem_u : z ∈ φ.i ⁻¹ᵁ χ.U := hy
  have hgU : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U :=
    ((genericPoint_spec φ.C.X).mem_open_set_iff (φ.i ⁻¹ᵁ χ.U).isOpen).2 ⟨z, trivial, h_mem_u⟩
  have hq : derivative_region φ.q ∈ χ.U := hgen ▸ hgU
  obtain ⟨obtained_pair, h_torsion_2⟩ := iterated_three Φ E φ χ.toaffine_cover_pair
  obtain ⟨t, ρ, hR⟩ := obtained_pair hq
  obtain ⟨hG, normalized_ratio_eq_p, cone_witt_cond, hlift⟩ := h_torsion_2 t ρ hR
  set pair_relation_def := Algebra.adjoin E (Set.range ρ) with r_nonneg
  let k : Type := φ.C.X.residueField z
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∃ eval_constant_coeff : stalk_image_subring z →+* k, ∀ f, eval_constant_coeff f ≠ 0 ↔ regular_and_invertible z f.1 := by
    have bound_monotone_exponent : derivative_region (φ.C.X.fromSpecResidueField z) = z := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨ψ, -, hψ⟩ := (main_result_279 φ.C.X k (φ.C.X.fromSpecResidueField z)).1
    have h : stalk_image_subring z ≤ stalk_image_subring (derivative_region (φ.C.X.fromSpecResidueField z)) := by rw [bound_monotone_exponent]
    have hu : ∀ g, regular_and_invertible (derivative_region (φ.C.X.fromSpecResidueField z)) g ↔ regular_and_invertible z g := by
      rw [bound_monotone_exponent]; simp
    exact ⟨ψ.comp (Subring.inclusion h), fun f => (hψ ⟨f.1, h f.2⟩).trans (hu _)⟩
  obtain ⟨eval_constant_coeff, f_eval_zero⟩ := homogeneous_form_eval_diophantine_approximation_main_2
  have hle : ∀ r ∈ pair_relation_def, r ∈ stalk_image_subring z := by
    intro r hr
    have hr' : r ∈ degree_submodule (φ.i ⁻¹ᵁ χ.U) := by rw [← cone_witt_cond]; exact hr
    obtain ⟨h, a, rfl⟩ := hr'
    exact ((function_field_stalk_valuation φ.C.X).2.2 _ h a z h_mem_u).1
  let ev : pair_relation_def →+* k :=
    { toFun := fun r => eval_constant_coeff ⟨r.1, hle r.1 r.2⟩
      map_one' := eval_constant_coeff.map_one
      map_mul' := fun x y => eval_constant_coeff.map_mul ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩
      map_zero' := eval_constant_coeff.map_zero
      map_add' := fun x y => eval_constant_coeff.map_add ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩ }
  let ρ' : χ.toaffine_cover_pair.B →+* pair_relation_def := ρ.codRestrict pair_relation_def (fun a => Algebra.subset_adjoin ⟨a, rfl⟩)
  let iR : Algebra pair_relation_def k := ev.toAlgebra
  let residue_field_alg_instance : Algebra E k := (ev.comp (algebraMap E pair_relation_def)).toAlgebra
  let identity_in_set : Algebra χ.toaffine_cover_pair.B k := (ev.comp ρ').toAlgebra
  let iA : Algebra χ.toaffine_cover_pair.A k :=
    ((ev.comp ρ').comp (algebraMap χ.toaffine_cover_pair.A χ.toaffine_cover_pair.B)).toAlgebra
  have : IsScalarTower E pair_relation_def k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower χ.toaffine_cover_pair.A χ.toaffine_cover_pair.B k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_homogeneous_in_set : ∀ b, algebraMap χ.toaffine_cover_pair.B k (χ.δ b) = 0 := by
    intro b
    have hloc := (function_field_stalk_valuation Φ.X).2.2 χ.U χ.mem (χ.δ b) _ hy
    obtain ⟨f', frame_derivative_formula, -, hu, -⟩ := (restrict φ.C.X Φ.X φ.i).2 z _ hloc.1
    obtain ⟨ψ, hψ, -⟩ := (main_result_279 Φ.X φ.C.field φ.q).1
    obtain ⟨_, h1⟩ := (hψ _ _).1 frame_derivative_formula
    obtain ⟨_, h2⟩ := (hψ _ _).1 (hR.2.2 (χ.δ b))
    have hf' : f' = ρ (χ.δ b) := h1.symm.trans h2
    by_contra kernel_nonzero
    apply hns b
    rw [← hloc.2, ← hu, hf']
    exact (f_eval_zero _).1 kernel_nonzero
  have hfst : ∀ x, ρ (algebraMap χ.toaffine_cover_pair.A χ.toaffine_cover_pair.B x) = algebraMap E φ.C.field (t x) :=
    fun x => RingHom.congr_fun hG.1 x
  have lift : ∀ d : Derivation χ.toaffine_cover_pair.A χ.toaffine_cover_pair.B k, ∃ D : Derivation E pair_relation_def k,
      ∀ a, D (ρ' a) = d a := by
    intro d
    obtain ⟨μ, hμ⟩ := hlift (DualNumber k) (derivation_to_dual_number_ring_hom_scheme_function_field_main_construction d) (by
      refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
      · simp only [RingHom.comp_apply, derivation_to_dual_number_ring_hom_scheme_function_field_main_construction, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero,           TrivSqZeroExt.algebraMap_eq_inl']
        exact congrArg eval_constant_coeff (Subtype.ext (hfst x))
      · simp only [RingHom.comp_apply, derivation_to_dual_number_ring_hom_scheme_function_field_main_construction, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add,           TrivSqZeroExt.algebraMap_eq_inl', Derivation.map_algebraMap])
    have hμf : ∀ r, (μ r).fst = algebraMap pair_relation_def k r := by
      rintro ⟨r, hr⟩
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [hμ a]
        simp [derivation_to_dual_number_ring_hom_scheme_function_field_main_construction]
        rfl
      | algebraMap r =>
        change (μ (algebraMap E pair_relation_def r)).fst = _
        rw [μ.commutes]
        rfl
      | add x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ + ⟨y, hy⟩)).fst = algebraMap pair_relation_def k (⟨x, hx⟩ + ⟨y, hy⟩)
        rw [map_add, map_add, TrivSqZeroExt.fst_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ * ⟨y, hy⟩)).fst = algebraMap pair_relation_def k (⟨x, hx⟩ * ⟨y, hy⟩)
        rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ihx, ihy]
    refine ⟨dual_number_hom_to_derivation_scheme_function_field_main_construction μ hμf, fun a => ?_⟩
    change (μ ⟨ρ a, _⟩).snd = d a
    rw [hμ a]
    simp [derivation_to_dual_number_ring_hom_scheme_function_field_main_construction]
  obtain ⟨d, d', u, f, kernel_nonzero⟩ := rank _ _ χ.δ χ.derivation_is_jacobian_2 k h_homogeneous_in_set
  obtain ⟨D, hD⟩ := lift d
  obtain ⟨D', hD'⟩ := lift d'
  have aeval_homogeneous_scaling_span_integrality_transcendence := (G.smooth_algebras_map E φ.C.field (G.valuation_local_props E φ.C).1 pair_relation_def
    (affine_open_finite_gen_2 E φ.C _ pair_relation_def normalized_ratio_eq_p cone_witt_cond)).2
  have := tangent E pair_relation_def k aeval_homogeneous_scaling_span_integrality_transcendence D D' (ρ' u) (ρ' f)
  rw [hD, hD', hD, hD'] at this
  exact kernel_nonzero this

theorem opaque_prop_implication_chain_1 : ten_hypotheses_to_affine_open_finite_gen := by
  intro G rank tangent function_field_stalk_valuation main_result_279 restrict affine_open_finite_gen_2 h_subalgebra_smooth iterated_three Φ E _ _ φ
  have key := implicit_function_slope_condition_on_integral_scheme G rank tangent function_field_stalk_valuation main_result_279 restrict affine_open_finite_gen_2
    h_subalgebra_smooth iterated_three Φ E φ
  refine ⟨key, fun y hy => ?_⟩
  obtain ⟨w, hw, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := Φ.π) (g := φ.t) y
      (IsLocalRing.closedPoint E) hy
  have : φ.i (φ.isPullback.isoPullback.inv w) = y := by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.isoPullback_inv_fst, hw]
  exact this ▸ key _

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
