import Mathlib
import Proofs.local_field_compatibility

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Polynomial

section h_section_24
variable {p : ℕ} [Fact p.Prime]

def absolute_value_from_norm_on_intermediate_field {K' : Subfield ℂ_[p]} (L : IntermediateField K' ℂ_[p]) : AbsoluteValue L ℝ where
  toFun z := ‖(z : ℂ_[p])‖
  map_mul' a b := norm_mul _ _
  nonneg' _ := norm_nonneg _
  eq_zero' a := by
    constructor
    · intro h; exact Subtype.ext (norm_eq_zero.1 h)
    · rintro rfl; simp
  add_le' a b := norm_add_le _ _

theorem norm_equals_spectral_value (K' : Subfield ℂ_[p]) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed (K' : Set ℂ_[p]))
    (hnt : ∃ x : K', x ≠ 0 ∧ ‖x‖ ≠ 1) (w : ℂ_[p]) (hw : IsAlgebraic K' w) :
    ‖w‖ = spectralValue (minpoly K' w) := by
  letI : NontriviallyNormedField K' := NontriviallyNormedField.ofNormNeOne hnt
  haveI : CompleteSpace K' := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.completeSpace_coe
  set L := algebraicClosure K' ℂ_[p]
  have h_witness_22 : w ∈ L := mem_algebraicClosure_iff.2 hw
  have := spectralNorm_unique_field_norm_ext (K := K') (L := L) (f := absolute_value_from_norm_on_intermediate_field L) (fun x => rfl) ⟨w, h_witness_22⟩
  rw [show absolute_value_from_norm_on_intermediate_field L ⟨w, h_witness_22⟩ = ‖w‖ from rfl] at this
  rw [this, spectralNorm, IntermediateField.minpoly_eq]

end h_section_24

section section_name_62
variable {p : ℕ} [Fact p.Prime] (e : Loc p)

omit [Fact p.Prime] in
theorem valuation_sub_le_max_p_adic_valuation_galois_2_3 (v : frobenius_lift_framework.rule_entry p) (a b : ℂ) : v.ν (a - b) ≤ max (v.ν a) (v.ν b) := by
  have := v.le_add_dup a (-b)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at this

theorem image_subfield_is_closed (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) :
    IsClosed ((e.K.map j.toRingHom : Subfield ℂ_[p]) : Set ℂ_[p]) := by
  apply isClosed_of_closure_subset
  intro w hw
  rw [Metric.mem_closure_iff] at hw
  have hK : j.symm w ∈ e.K := by
    refine (e.hK.2 _).2 fun ε hε => ?_
    obtain ⟨k, hk, hwk⟩ := hw (ε) hε
    obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.1 hk
    obtain ⟨b, hb, hab⟩ := (e.hK.2 a).1 ha ε hε
    refine ⟨b, hb, ?_⟩
    have e1 : j.symm w - b = (j.symm w - a) + (a - b) := by ring
    rw [e1]
    refine lt_of_le_of_lt (e.v.le_add_dup _ _) (max_lt ?_ hab)
    rw [hj, map_sub, RingEquiv.apply_symm_apply, ← dist_eq_norm]
    exact hwk
  exact Subfield.mem_map.2 ⟨_, hK, j.apply_symm_apply w⟩

end section_name_62

section h_section_45
variable {p : ℕ} [Fact p.Prime] (e : Loc p)

def ring_equiv_to_image_subfield (j : ℂ ≃+* ℂ_[p]) : e.K →+* (e.K.map j.toRingHom : Subfield ℂ_[p]) :=
  (j.toRingHom.comp e.K.subtype).codRestrict _ fun a => Subfield.mem_map.2 ⟨a, a.2, rfl⟩

theorem ring_equiv_to_image_is_bijective (j : ℂ ≃+* ℂ_[p]) : Function.Bijective (ring_equiv_to_image_subfield e j) := by
  constructor
  · intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext (j.injective this)
  · rintro ⟨w, hw⟩
    obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.1 hw
    exact ⟨⟨a, ha⟩, rfl⟩

theorem valuation_invariant_under_conjugate_roots (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) (z z' : ℂ)
    (hz : IsIntegral e.K z) (hz' : aeval z' (minpoly e.K z) = 0) : e.v.ν z' = e.v.ν z := by
  set K' := e.K.map j.toRingHom
  let alg_equiv_of_bijective : e.K ≃+* K' := RingEquiv.ofBijective (ring_equiv_to_image_subfield e j) (ring_equiv_to_image_is_bijective e j)
  set P' := (minpoly e.K z).map (ring_equiv_to_image_subfield e j)
  have hirr : Irreducible P' := by
    have h2 : P' = Polynomial.mapEquiv alg_equiv_of_bijective (minpoly e.K z) := rfl
    rw [h2]; exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv alg_equiv_of_bijective)).2 (minpoly.irreducible hz)
  have h_nat_degree_bound_3 : P'.Monic := (minpoly.monic hz).map _
  have hcomp : (algebraMap K' ℂ_[p]).comp (ring_equiv_to_image_subfield e j) = j.toRingHom.comp (algebraMap e.K ℂ) := by
    ext a; rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ u : ℂ, aeval u (minpoly e.K z) = 0 → aeval (j u) P' = 0 := fun u hu => by
    rw [aeval_def, eval₂_map, hcomp]
    have := Polynomial.hom_eval₂ (minpoly e.K z) (algebraMap e.K ℂ) j.toRingHom u
    rw [← aeval_def, hu, map_zero] at this
    exact this.symm
  have h1 : P' = minpoly K' (j z) :=
    minpoly.eq_of_irreducible_of_monic hirr (homogeneous_form_eval_diophantine_approximation_main_2 z (minpoly.aeval _ _)) h_nat_degree_bound_3
  have h2 : P' = minpoly K' (j z') := minpoly.eq_of_irreducible_of_monic hirr (homogeneous_form_eval_diophantine_approximation_main_2 z' hz') h_nat_degree_bound_3
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn : ‖ring_equiv_to_image_subfield e j (p : e.K)‖ = (p : ℝ)⁻¹ := by
    show ‖j ((p : e.K) : ℂ)‖ = _
    rw [← hj]; push_cast; exact e.v.hp.2
  have hnt : ∃ x : K', x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    refine ⟨ring_equiv_to_image_subfield e j (p : e.K), fun h => ?_, ?_⟩
    · rw [h, norm_zero] at hn
      exact (inv_pos.2 (by linarith : (0:ℝ) < p)).ne' hn.symm
    · rw [hn]; exact (inv_lt_one_of_one_lt₀ hp1).ne
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation := image_subfield_is_closed e j hj
  have halg : ∀ u, aeval u (minpoly e.K z) = 0 → IsAlgebraic K' (j u) :=
    fun u hu => ⟨P', h_nat_degree_bound_3.ne_zero, homogeneous_form_eval_diophantine_approximation_main_2 u hu⟩
  rw [hj, hj, norm_equals_spectral_value K' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hnt _ (halg z' hz'), norm_equals_spectral_value K' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hnt _ (halg z (minpoly.aeval _ _)),
    ← h1, ← h2]

omit [Fact p.Prime] in
theorem exists_automorphism_mapping_roots (F : IntermediateField e.K ℂ) (x y : ℂ) (hx : IsAlgebraic F x)
    (hy : aeval y (minpoly F x) = 0) :
    ∃ σ : algebraicClosure F ℂ ≃ₐ[F] algebraicClosure F ℂ, ∃ h_extra_41 : x ∈ algebraicClosure F ℂ,
      ∃ is_step_fn : y ∈ algebraicClosure F ℂ, σ ⟨x, h_extra_41⟩ = ⟨y, is_step_fn⟩ := by
  have hxi : IsIntegral F x := hx.isIntegral
  have hyA : IsAlgebraic F y := ⟨minpoly F x, minpoly.ne_zero hxi, hy⟩
  have h_extra_41 : x ∈ algebraicClosure F ℂ := mem_algebraicClosure_iff.2 hx
  have is_step_fn : y ∈ algebraicClosure F ℂ := mem_algebraicClosure_iff.2 hyA
  have hmp : minpoly F x = minpoly F y :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hxi) hy (minpoly.monic hxi)
  have h_prod_pos_2 : minpoly F (⟨x, h_extra_41⟩ : algebraicClosure F ℂ) = minpoly F (⟨y, is_step_fn⟩ : algebraicClosure F ℂ) := by
    rw [IntermediateField.minpoly_eq, IntermediateField.minpoly_eq]; exact hmp
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (algebraicClosure F ℂ)).1 h_prod_pos_2
  have hσ' : σ ⟨y, is_step_fn⟩ = ⟨x, h_extra_41⟩ := hσ
  exact ⟨σ.symm, h_extra_41, is_step_fn, by rw [← hσ', AlgEquiv.symm_apply_apply]⟩

omit [Fact p.Prime] in
theorem aeval_invariant_under_galois_aut (F : IntermediateField e.K ℂ) (σ : algebraicClosure F ℂ ≃ₐ[F] algebraicClosure F ℂ)
    (z : algebraicClosure F ℂ) (P : e.K[X]) (hP : aeval (z : ℂ) P = 0) :
    aeval ((σ z : algebraicClosure F ℂ) : ℂ) P = 0 := by
  have hgen : ∀ (φ : algebraicClosure F ℂ →+* ℂ), (∀ k : e.K, φ (algebraMap e.K _ k) = k) →
      ∀ u : algebraicClosure F ℂ, φ (aeval u P) = aeval (φ u) P := by
    intro φ hφ u
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext k; exact hφ k
  have h1 : ((aeval z P : algebraicClosure F ℂ) : ℂ) = aeval (z : ℂ) P :=
    hgen (algebraicClosure F ℂ).val.toRingHom (fun k => rfl) z
  rw [hP] at h1
  have h0 : aeval z P = 0 := Subtype.ext h1
  have h2 : ((σ (aeval z P) : algebraicClosure F ℂ) : ℂ) = aeval ((σ z : algebraicClosure F ℂ) : ℂ) P :=
    hgen ((algebraicClosure F ℂ).val.toRingHom.comp σ.toRingHom) (fun k => by
      show ((σ (algebraMap e.K _ k) : algebraicClosure F ℂ) : ℂ) = k
      rw [IsScalarTower.algebraMap_apply e.K F (algebraicClosure F ℂ), σ.commutes]; rfl) z
  rw [← h2, h0, map_zero]; rfl

end h_section_45

section section_scope_27
variable {p : ℕ} [Fact p.Prime] (e : Loc p)

theorem valuation_invariant_under_galois_aut (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) (F : IntermediateField e.K ℂ)
    (hF : Algebra.IsAlgebraic e.K F) (σ : algebraicClosure F ℂ ≃ₐ[F] algebraicClosure F ℂ)
    (z : algebraicClosure F ℂ) : e.v.ν ((σ z : algebraicClosure F ℂ) : ℂ) = e.v.ν (z : ℂ) := by
  haveI := hF
  have h_factorization_3 : IsAlgebraic F (z : ℂ) := mem_algebraicClosure_iff.1 z.2
  have z_in_closed_ball : IsAlgebraic e.K (z : ℂ) := IsAlgebraic.restrictScalars (R := e.K) h_factorization_3
  exact valuation_invariant_under_conjugate_roots e j hj _ _ z_in_closed_ball.isIntegral (aeval_invariant_under_galois_aut e F σ z _ (minpoly.aeval _ _))

theorem algebraic_closure_dense_under_j (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) (F : IntermediateField e.K ℂ)
    (w : ℂ_[p]) (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ algebraicClosure F ℂ, ‖w - j z‖ < ε := by
  obtain ⟨t, ht⟩ := (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))) w ε hε
  set cc : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  set combined_map_first_component : ℚ_[p] →+* ℂ_[p] := cc.comp (algebraMap ℚ_[p] (PadicAlgCl p))
  have h_combined_map_isometry : ∀ c : ℚ_[p], ‖combined_map_first_component c‖ = ‖c‖ := fun c => by
    show ‖cc (algebraMap ℚ_[p] (PadicAlgCl p) c)‖ = ‖c‖
    rw [show ‖cc (algebraMap ℚ_[p] (PadicAlgCl p) c)‖ = ‖algebraMap ℚ_[p] (PadicAlgCl p) c‖ from
      UniformSpace.Completion.norm_coe _]
    exact spectralNorm_extends c
  have hmem : ∀ c : ℚ_[p], j.symm (combined_map_first_component c) ∈ e.K := fun c => by
    refine (e.hK.2 _).2 fun δ hδ => ?_
    obtain ⟨r, hr⟩ := Padic.rat_dense p c hδ
    refine ⟨(r : ℂ), SubfieldClass.ratCast_mem _ r, ?_⟩
    rw [hj, map_sub, RingEquiv.apply_symm_apply, map_ratCast, ← map_ratCast combined_map_first_component r, ← map_sub, h_combined_map_isometry]
    exact hr
  set ψ : ℚ_[p] →+* e.K := (j.symm.toRingHom.comp combined_map_first_component).codRestrict e.K hmem
  have hint : IsIntegral ℚ_[p] t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  set P := minpoly ℚ_[p] t
  set z := j.symm (cc t)
  have hcomp : (algebraMap e.K ℂ).comp ψ = j.symm.toRingHom.comp combined_map_first_component := by ext c; rfl
  have norm_nonneg_z : aeval z (P.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    have h1 := Polynomial.hom_eval₂ P combined_map_first_component j.symm.toRingHom (cc t)
    have h2 := Polynomial.hom_eval₂ P (algebraMap ℚ_[p] (PadicAlgCl p)) cc t
    rw [← aeval_def, minpoly.aeval, map_zero] at h2
    rw [← h2] at h1
    rw [map_zero] at h1
    exact h1.symm
  have z_in_closed_ball : IsAlgebraic e.K z := ⟨P.map ψ, ((minpoly.monic hint).map ψ).ne_zero, norm_nonneg_z⟩
  have h_factorization_3 : IsAlgebraic F z := IsAlgebraic.tower_top (L := F) z_in_closed_ball
  refine ⟨z, mem_algebraicClosure_iff.2 h_factorization_3, ?_⟩
  rw [RingEquiv.apply_symm_apply, ← dist_eq_norm]
  exact ht

end section_scope_27

section h_section_40
variable {p : ℕ} [Fact p.Prime] (e : Loc p)

def subfield_ring_equiv_via_j (j : ℂ ≃+* ℂ_[p]) (M : Subfield ℂ) : (M.map j.toRingHom : Subfield ℂ_[p]) ≃+* M where
  toFun w := ⟨j.symm w, by
    obtain ⟨a, ha, h⟩ := Subfield.mem_map.1 w.2
    rw [← h]; simpa using ha⟩
  invFun z := ⟨j z, Subfield.mem_map.2 ⟨z, z.2, rfl⟩⟩
  left_inv w := Subtype.ext (j.apply_symm_apply _)
  right_inv z := Subtype.ext (j.symm_apply_apply _)
  map_mul' a b := Subtype.ext (map_mul j.symm _ _)
  map_add' a b := Subtype.ext (map_add j.symm _ _)

theorem extend_galois_aut_to_automorphism (j : ℂ ≃+* ℂ_[p]) (hj : ∀ a, e.v.ν a = ‖j a‖) (F : IntermediateField e.K ℂ)
    (hF : Algebra.IsAlgebraic e.K F) (σ : algebraicClosure F ℂ ≃ₐ[F] algebraicClosure F ℂ) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a, e.v.ν (τ a) = e.v.ν a) ∧
      ∀ z : algebraicClosure F ℂ, τ z = ((σ z : algebraicClosure F ℂ) : ℂ) := by
  let M : IntermediateField F ℂ := algebraicClosure F ℂ
  set M' : Subfield ℂ_[p] := M.toSubfield.map j.toRingHom
  set eqv := subfield_ring_equiv_via_j j M.toSubfield
  let f : (M ≃ₐ[F] M) → (M' →+* ℂ_[p]) := fun g =>
    j.toRingHom.comp (M.toSubfield.subtype.comp ((g.toRingEquiv.toRingHom).comp eqv.toRingHom))
  have h_f_eq_j : ∀ g w, f g w = j ((g (eqv w) : M) : ℂ) := fun g w => rfl
  have hnorm : ∀ g w, ‖f g w‖ = ‖w‖ := fun g w => by
    rw [h_f_eq_j, ← hj, valuation_invariant_under_galois_aut e j hj F hF g, hj]
    show ‖j (j.symm (w : ℂ_[p]))‖ = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  have hiso : ∀ g, Isometry (f g) := fun g => Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm]
  have neg_units_bounded : IsUniformInducing (M'.subtype : M' → ℂ_[p]) := isUniformEmbedding_subtype_val.isUniformInducing
  have height_data_distance : DenseRange (M'.subtype : M' → ℂ_[p]) := by
    rw [Metric.denseRange_iff]
    intro w ε hε
    obtain ⟨z, hz, h⟩ := algebraic_closure_dense_under_j e j hj F w ε hε
    exact ⟨⟨j z, Subfield.mem_map.2 ⟨z, hz, rfl⟩⟩, by rw [dist_eq_norm]; exact h⟩
  let E : (M ≃ₐ[F] M) → (ℂ_[p] →+* ℂ_[p]) := fun g =>
    IsDenseInducing.extendRingHom neg_units_bounded height_data_distance (hiso g).uniformContinuous
  have hE : ∀ g (w : M'), E g (w : ℂ_[p]) = f g w := fun g w =>
    (neg_units_bounded.isDenseInducing height_data_distance).extend_eq (hiso g).uniformContinuous.continuous w
  have h_special_derivation : ∀ g, Continuous (E g) := fun g =>
    (uniformContinuous_uniformly_extend neg_units_bounded height_data_distance (hiso g).uniformContinuous).continuous
  have he_exists : ∀ g (z : M), E g (j z) = j ((g z : M) : ℂ) := fun g z => by
    have := hE g (eqv.symm z)
    rw [h_f_eq_j, RingEquiv.apply_symm_apply] at this
    exact this
  have h_sym : ∀ g w, ‖E g w‖ = ‖w‖ := fun g w =>
    DenseRange.induction_on height_data_distance w (isClosed_eq (continuous_norm.comp (h_special_derivation g)) continuous_norm)
      fun a => by rw [show (M'.subtype a : ℂ_[p]) = (a : ℂ_[p]) from rfl, hE, hnorm]; rfl
  have hinv : ∀ (g h : M ≃ₐ[F] M), (∀ z, h (g z) = z) → ∀ w, E h (E g w) = w := fun g h hgh w =>
    DenseRange.induction_on height_data_distance w (isClosed_eq ((h_special_derivation h).comp (h_special_derivation g)) continuous_id) fun a => by
      show E h (E g (a : ℂ_[p])) = (a : ℂ_[p])
      have ha : (a : ℂ_[p]) = j ((eqv a : M) : ℂ) := (j.apply_symm_apply _).symm
      rw [ha, he_exists, he_exists, hgh]
  have hl : ∀ a, j.symm (E σ.symm (j (j.symm (E σ (j a))))) = a := fun a => by
    rw [RingEquiv.apply_symm_apply, hinv σ σ.symm (fun z => σ.symm_apply_apply z), RingEquiv.symm_apply_apply]
  have hr : ∀ a, j.symm (E σ (j (j.symm (E σ.symm (j a))))) = a := fun a => by
    rw [RingEquiv.apply_symm_apply, hinv σ.symm σ (fun z => σ.apply_symm_apply z), RingEquiv.symm_apply_apply]
  have hmul : ∀ a b, j.symm (E σ (j (a * b))) = j.symm (E σ (j a)) * j.symm (E σ (j b)) := fun a b => by
    simp only [map_mul]
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b, j.symm (E σ (j (a + b))) = j.symm (E σ (j a)) + j.symm (E σ (j b)) := fun a b => by
    simp only [map_add]
  let τ : ℂ ≃+* ℂ :=
    { toFun := fun a => j.symm (E σ (j a))
      invFun := fun a => j.symm (E σ.symm (j a))
      left_inv := hl
      right_inv := hr
      map_mul' := hmul
      map_add' := bound_add_diophantine_approximation_bounds_7 }
  refine ⟨τ, fun a => ?_, fun z => ?_⟩
  · show e.v.ν (j.symm (E σ (j a))) = e.v.ν a
    rw [hj, RingEquiv.apply_symm_apply, h_sym, ← hj]
  · show j.symm (E σ (j z)) = _
    rw [he_exists]
    exact j.symm_apply_apply _

end h_section_40

theorem galois_discrete_valuation_ring_theorem : torus_fourier_theta_series := by
  intro p e F x y hF hx hy
  obtain ⟨h_point_map_additive, j, hj⟩ := e.cp
  obtain ⟨σ, h_extra_41, is_step_fn, hσ⟩ := exists_automorphism_mapping_roots e F x y hx hy
  obtain ⟨τ, hτ, h_nonvanish⟩ := extend_galois_aut_to_automorphism e j hj F hF σ
  refine ⟨τ, hτ, fun a ha => ?_, ?_⟩
  · have h1 := h_nonvanish (algebraMap F (algebraicClosure F ℂ) ⟨a, ha⟩)
    rw [σ.commutes] at h1
    have h2 : ((algebraMap F (algebraicClosure F ℂ) ⟨a, ha⟩ : algebraicClosure F ℂ) : ℂ) = a := rfl
    rw [h2] at h1
    exact h1
  · have h1 := h_nonvanish ⟨x, h_extra_41⟩
    rw [hσ] at h1
    exact h1

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
