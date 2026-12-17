module
public import Proofs.valuation_residue_subring

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace valuation_subring_residue_2
open IsLocalRing valuation_residue_field
open scoped NNReal

section cone_analytic_normalization
variable {K : Type} [Field K] (u : Valuation K ℝ≥0)

theorem content_scalable_factorization {σ : Type} (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ (c : K) (Q : MvPolynomial σ u.valuationSubring), c ≠ 0 ∧
      P = MvPolynomial.C c * Q.map u.valuationSubring.subtype ∧ ∃ d, u (Q.coeff d : K) = 1 := by
  classical
  have kernel_nonzero : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hP (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, h₀, hmax⟩ := P.support.exists_max_image (fun d => u (P.coeff d)) kernel_nonzero
  set c := P.coeff d₀ with h_c_def_4
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 h₀
  have hpos : 0 < u c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff u).2 hc0)
  have hle : ∀ d, u (P.coeff d) ≤ u c := fun d => by
    by_cases hd : P.coeff d = 0
    · simp [hd]
    · exact hmax d (MvPolynomial.mem_support_iff.2 hd)
  have hmem : MvPolynomial.C c⁻¹ * P ∈ Set.range (MvPolynomial.map u.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    show u ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ hpos).2 (hle d)
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨c, Q, hc0, ?_, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ K => p.coeff d₀) hQ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← h_c_def_4] at this
    change u (u.valuationSubring.subtype (Q.coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end cone_analytic_normalization

section Tower
variable {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0)

def valuation_subring_ring_hom_valuation_subring_residue_2 : (v.comap (algebraMap E F)).valuationSubring →+* v.valuationSubring :=
  ((algebraMap E F).comp (v.comap (algebraMap E F)).valuationSubring.subtype).codRestrict
    v.valuationSubring fun a => by
      show v (algebraMap E F (a : E)) ≤ 1
      exact a.2

theorem valuation_subring_hom_coercion (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v a : v.valuationSubring) : F) = algebraMap E F a := rfl

instance : IsLocalHom (valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v) := ⟨fun a ha => by
  rw [valuation_residue_field.is_unit_subring_iff] at ha ⊢
  exact ha⟩

def residue_subfield_closure : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v)).fieldRange

theorem residue_field_subfield_membership {y : ResidueField v.valuationSubring} :
    y ∈ residue_subfield_closure (E := E) v ↔ ∃ a, residue _ (valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v a) = y := by
  rw [residue_subfield_closure, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def residue_map_from_comap_valuation : (v.comap (algebraMap E F)).valuationSubring →+* residue_subfield_closure (E := E) v :=
  (ResidueField.map (valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v)).rangeRestrictField.comp (residue _)

theorem residue_map_coercion (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((residue_map_from_comap_valuation (E := E) v a : residue_subfield_closure (E := E) v) : ResidueField v.valuationSubring) = residue _ (valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v a) :=
  ResidueField.map_residue _ _

theorem residue_ring_hom_eq_zero_iff (a : (v.comap (algebraMap E F)).valuationSubring) :
    residue_map_from_comap_valuation (E := E) v a = 0 ↔ v (algebraMap E F a) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, residue_map_coercion, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, valuation_subring_hom_coercion]

theorem algebraic_independence_lift {ι : Type} (y : ι → F) (hy : ∀ i, v (y i) ≤ 1)
    (h : AlgebraicIndependent (residue_subfield_closure (E := E) v) fun i => residue v.valuationSubring ⟨y i, hy i⟩) :
    AlgebraicIndependent E y := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra kernel_nonzero
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := content_scalable_factorization (v.comap (algebraMap E F)) P kernel_nonzero
  let y' : ι → v.valuationSubring := fun i => ⟨y i, hy i⟩
  have hcoe : ((MvPolynomial.eval₂ (valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v) y' Q : v.valuationSubring) : F) =
      MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v) y' Q
  have hres : residue _ (MvPolynomial.eval₂ (valuation_subring_ring_hom_valuation_subring_residue_2 (E := E) v) y' Q) =
      MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (residue_map_from_comap_valuation (E := E) v)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have h0 : MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) = 0 := by
    rw [hPQ, map_mul, MvPolynomial.aeval_C] at hP
    exact (mul_eq_zero.1 hP).resolve_left ((map_ne_zero (algebraMap E F)).2 hc0)
  have h1 : MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (residue_map_from_comap_valuation (E := E) v)) = 0 := by
    rw [← hres, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, hcoe, h0, map_zero]
    exact zero_lt_one
  have h2 := congrArg (fun p : MvPolynomial ι (residue_subfield_closure (E := E) v) => p.coeff d) ((algebraicIndependent_iff.1 h) _ h1)
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [residue_ring_hom_eq_zero_iff] at h2
  exact (ne_of_lt h2) hd

end Tower

theorem algebraic_independence_implies_transcendence_basis {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ} {y : Fin n → K}
    (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q y) : IsTranscendenceBasis dual_algebraic_closure_Q y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem evaluation_on_constants {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {s : ultrametric_data} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : kahler_metric_condition s.v v T) (c : dual_algebraic_closure_Q) : v (algebraMap dual_algebraic_closure_Q F c) = s.v c := by
  classical
  have h := hG (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases h0 : c = 0
  · simp [h0]
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
  · rw [MvPolynomial.coeff_C]
    split_ifs <;> simp
  · simp [MvPolynomial.mem_support_iff, h0]
  · simp

theorem valuation_of_elements_bounded {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {s : ultrametric_data} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : kahler_metric_condition s.v v T) (i : Fin G) : v (T i) ≤ 1 := by
  classical
  have h := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h
  rw [h]
  refine Finset.sup_le fun d _ => ?_
  rw [MvPolynomial.coeff_X']
  split_ifs <;> simp

end valuation_subring_residue_2

open valuation_subring_residue_2 valuation_residue_field IsLocalRing in
public theorem dual_implication_main_result_dual_space_heights_2 : dual_implication_e := by
  intro h_witness_97 E F _ _ _ _ _ _ s v g G x T hx hT hG
  classical
  have hc : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c := evaluation_on_constants hG
  have analytic_approx_2 : ∀ i, v (T i) ≤ 1 := valuation_of_elements_bounded hG
  have h_log_le_sub_one_3 : residue_subfield s v hc ≤ residue_subfield_closure (E := E) v := by
    intro y hy
    obtain ⟨c, rfl⟩ := (residue_subfield_membership s v hc).1 hy
    refine (residue_field_subfield_membership v).2 ⟨⟨algebraMap dual_algebraic_closure_Q E c, ?_⟩, ?_⟩
    · show v (algebraMap E F (algebraMap dual_algebraic_closure_Q E c)) ≤ 1
      rw [← IsScalarTower.algebraMap_apply, hc]
      exact c.2
    · congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply dual_algebraic_closure_Q E F c).symm
  set k := residue_subfield s v hc
  set K := residue_subfield_closure (E := E) v
  letI : Algebra k K := (Subfield.inclusion h_log_le_sub_one_3).toAlgebra
  haveI : IsScalarTower k K (ResidueField v.valuationSubring) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : Algebra.trdeg dual_algebraic_closure_Q E = g := by
    rw [← (algebraic_independence_implies_transcendence_basis hx).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hF : Algebra.trdeg dual_algebraic_closure_Q F = G := by
    rw [← (algebraic_independence_implies_transcendence_basis hT).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hEF : (g : Cardinal) + Algebra.trdeg E F = G := by
    rw [← hE, ← hF]; exact trdeg_add_eq dual_algebraic_closure_Q E (A := F)
  have hκ : (G : Cardinal) ≤ Algebra.trdeg k (ResidueField v.valuationSubring) := by
    simpa using (good_condition_of_alg_indep s v hc T analytic_approx_2 hG).cardinalMk_le_trdeg
  have h_trdeg_le_trdeg : Algebra.trdeg K (ResidueField v.valuationSubring) ≤ Algebra.trdeg E F := by
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K (ResidueField v.valuationSubring)
    rw [← hS.cardinalMk_eq_trdeg]
    choose a ha using fun z : S => residue_surjective (z : ResidueField v.valuationSubring)
    have hind := algebraic_independence_lift (E := E) v (fun z => ((a z : v.valuationSubring) : F))
      (fun z => (a z).2) (by convert hS.1 using 1; funext z; exact ha z)
    exact hind.cardinalMk_le_trdeg
  have height_sum_bound_root_of_unity_height := trdeg_add_eq k K (A := ResidueField v.valuationSubring)
  have hg : (g : Cardinal) ≤ Algebra.trdeg k K := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hlt.trans ((Cardinal.natCast_lt_aleph0 (n := g))))
    have hfin : Algebra.trdeg E F < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_add_self.trans hEF.le) ((Cardinal.natCast_lt_aleph0 (n := G)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
    obtain ⟨m', hm'⟩ := Cardinal.lt_aleph0.1 (h_trdeg_le_trdeg.trans_lt hfin)
    rw [hm] at hEF h_trdeg_le_trdeg
    rw [hm'] at h_trdeg_le_trdeg height_sum_bound_root_of_unity_height
    rw [hn] at hlt height_sum_bound_root_of_unity_height
    rw [← height_sum_bound_root_of_unity_height] at hκ
    norm_cast at hEF h_trdeg_le_trdeg hlt hκ
    omega
  obtain ⟨S', hS'⟩ := exists_isTranscendenceBasis k K
  rw [← hS'.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hg
  obtain ⟨f⟩ := hg
  have hz : AlgebraicIndependent k fun i => ((f i : S') : K) := hS'.1.comp f f.injective
  choose a ha using fun i => (residue_field_subfield_membership (E := E) v).1 (f i : S').1.2
  set T' : Fin g → E := fun i => ((a i : (v.comap (algebraMap E F)).valuationSubring) : E)
  have valuation_bound_12 : ∀ i, v ((algebraMap E F ∘ T') i) ≤ 1 := fun i => (a i).2
  have hres : AlgebraicIndependent k (residue_tuple v (algebraMap E F ∘ T') valuation_bound_12) := by
    have := hz.map' (f := IsScalarTower.toAlgHom k K (ResidueField v.valuationSubring)) Subtype.val_injective
    convert this using 1
    funext i
    exact ha i
  have h_option_equiv_eq := alg_indep_of_good_tuple s v hc _ valuation_bound_12 hres
  have hGE : kahler_metric_condition s.v (v.comap (algebraMap E F)) T' := fun P => by
    rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
    exact h_option_equiv_eq P
  have hind : AlgebraicIndependent dual_algebraic_closure_Q T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h0 := hGE P
    rw [hP, map_zero] at h0
    by_contra kernel_nonzero
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 kernel_nonzero
    have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h0] at hle
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le'))
  exact ⟨T', ((h_witness_97 dual_algebraic_closure_Q E g x).2.2 hx).2.1 T' hind, hGE⟩

end bounded_height_framework_2.gaussian_theta_transformations.Dual
