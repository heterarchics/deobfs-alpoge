module
public import Proofs.valuation_residue_field

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual IsLocalRing Polynomial modular_ring_type valuation_residue_field
open scoped NNReal

namespace independence_valuation_transfer
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q Ω]
  (s : ultrametric_data) (w : Valuation Ω ℝ≥0) (a : F →ₐ[dual_algebraic_closure_Q] Ω) (b : E →ₐ[dual_algebraic_closure_Q] Ω)

theorem is_algebraic_scalar_tower {k K Y : Type} [Field k] [Field K] [Field Y] [Algebra k K] [Algebra K Y]
    [Algebra k Y] [IsScalarTower k K Y] (S : Set Y) {y : Y} (h : IsAlgebraic (Algebra.adjoin k S) y) :
    IsAlgebraic (Algebra.adjoin K S) y := by
  have hle : Algebra.adjoin k S ≤ (Algebra.adjoin K S).restrictScalars k :=
    Algebra.adjoin_le fun z hz => (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin hz)
  let φ : Algebra.adjoin k S →+* Algebra.adjoin K S :=
    { toFun := fun z => ⟨z, (Subalgebra.mem_restrictScalars k).1 (hle z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (Algebra.adjoin k S) (Algebra.adjoin K S) := φ.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k S) (Algebra.adjoin K S) Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.extendScalars fun z z' hz => Subtype.ext (show (z : Y) = z' from congrArg Subtype.val hz)

theorem algebraic_independence_transfer_algebraic_independence_scalar_tower {K Y : Type} [Field K] [Field Y] [Algebra K Y] {g : ℕ}
    (u t : Fin g → Y) (hu : AlgebraicIndependent K u)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range t)) (u i)) : AlgebraicIndependent K t := by
  set M := AlgebraicIndependent.matroid K Y
  have hI : M.Indep (Set.range u) :=
    AlgebraicIndependent.matroid_indep_iff.2 ((algebraicIndependent_subtype_range hu.injective).2 hu)
  have h_forall_i_2 : Set.range u ⊆ M.closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact halg i
  have h3 : (Set.range u).encard ≤ M.eRk (Set.range t) := by
    rw [← Matroid.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset h_forall_i_2
  have hu' : (Set.range u).encard = (Set.univ : Set (Fin g)).encard := by
    rw [← Set.image_univ]
    exact hu.injective.encard_image _
  have ht' : (Set.univ.image t).encard ≤ (Set.univ : Set (Fin g)).encard := Set.encard_image_le _ _
  rw [Set.image_univ] at ht'
  have h4 := M.eRk_le_encard (Set.range t)
  have hfin : (Set.univ : Set (Fin g)).encard ≠ ⊤ := Set.encard_ne_top_iff.2 Set.finite_univ
  have heq : (Set.range t).encard = (Set.univ : Set (Fin g)).encard := le_antisymm ht' (hu' ▸ h3.trans h4)
  have hrk : M.eRk (Set.range t) = (Set.range t).encard := le_antisymm h4 (heq ▸ hu' ▸ h3)
  have hS : M.Indep (Set.range t) := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t)).2 hrk
  have hinj : Function.Injective t := by
    rw [← Set.injOn_univ]
    refine Set.Finite.injOn_of_encard_image_eq Set.finite_univ ?_
    rw [Set.image_univ]
    exact heq
  exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1 hS)

theorem opaque_relation_transfer (h_mem_ideal_3 : adjoin_linear_independence_valuation) (hW : valuation_extends_value_group s w) (g : ℕ) (T : Fin g → F)
    (hch : exists_trivializing_tuple s g (edge_point w a)) (hG : approximation_property_comap b w (a ∘ T)) : independent_pair_structure s w a b := by
  obtain ⟨theta_shifted_by_characteristic, h_continuous_4⟩ := hch
  have hcF := algebra_map_valuation_compatibility_valuation_subring_residue_field s w a hW
  have h_ce_upper := algebra_map_valuation_compatibility_valuation_subring_residue_field s w b hW
  letI residue_field_alg_inst : Algebra (residue_field_of_valuation_subring_valuation_subring_residue_field s) (ResidueField (edge_point w a).valuationSubring) := residue_field_map_algebra_instance s (edge_point w a) hcF
  letI h_algebra_instance_2 : Algebra (residue_field_of_valuation_subring_valuation_subring_residue_field s) (ResidueField w.valuationSubring) := residue_field_map_algebra_instance s w hW.1
  letI residue_field_alg_instance : Algebra (ResidueField (edge_point w b).valuationSubring) (ResidueField w.valuationSubring) :=
    residue_field_comap_algebra w (b : E →+* Ω)
  letI iK : Algebra (residue_field_of_valuation_subring_valuation_subring_residue_field s) (ResidueField (edge_point w b).valuationSubring) := residue_field_map_algebra_instance s (edge_point w b) h_ce_upper
  haveI : IsScalarTower (residue_field_of_valuation_subring_valuation_subring_residue_field s) (ResidueField (edge_point w b).valuationSubring)
      (ResidueField w.valuationSubring) := IsScalarTower.of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    change residue _ (valuation_ring_inclusion_valuation_residue_field s w hW.1 c) = residue _ (valuation_subring_map w (b : E →+* Ω) (valuation_ring_inclusion_valuation_residue_field s (edge_point w b) h_ce_upper c))
    congr 1
    exact Subtype.ext (b.commutes c).symm
  haveI := residue_field_is_algebraically_closed s
  let a' : ResidueField (edge_point w a).valuationSubring →ₐ[residue_field_of_valuation_subring_valuation_subring_residue_field s] ResidueField w.valuationSubring :=
    { ResidueField.map (valuation_subring_map w (a : F →+* Ω)) with
      commutes' := fun c => by
        obtain ⟨c, rfl⟩ := residue_surjective c
        change residue _ (valuation_subring_map w (a : F →+* Ω) (valuation_ring_inclusion_valuation_residue_field s (edge_point w a) hcF c)) = residue _ (valuation_ring_inclusion_valuation_residue_field s w hW.1 c)
        congr 1
        exact Subtype.ext (a.commutes c) }
  have ha' : ∀ (y : F) (hy : edge_point w a y ≤ 1), a' (residue _ ⟨y, hy⟩) = residue _ ⟨a y, hy⟩ :=
    fun y hy => ResidueField.map_residue _ _
  have h_edge_point_bound : ∀ i, edge_point w a (theta_shifted_by_characteristic i) ≤ 1 := h_continuous_4.frame.mem
  set matrix_product_identity_implication := residue_tuple (edge_point w a) theta_shifted_by_characteristic h_edge_point_bound
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin (residue_field_of_valuation_subring_valuation_subring_residue_field s) (Set.range matrix_product_identity_implication))
      (ResidueField (edge_point w a).valuationSubring) := ⟨fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective y
    obtain ⟨q, hq, h0, h1⟩ := h_continuous_4.coordinate_field_transcendental_separable x hx
    exact residue_field_extension_separable s (edge_point w a) hcF theta_shifted_by_characteristic h_edge_point_bound h_continuous_4.gauss_norm hx q
      (fun i => (Subfield.closure_le (t := (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range theta_shifted_by_characteristic)).toSubfield).2
        (IntermediateField.subset_adjoin dual_algebraic_closure_Q _) (hq i).1)) (fun i => (hq i).2) h0 h1⟩
  have last_component_3 : ∀ i, w (a (T i)) ≤ 1 := fun i => by
    letI := (b : E →+* Ω).toAlgebra
    have h := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simp at h
    exact h.le
  have hind := comap_generating_set_valuation_preservation w (b : E →+* Ω) (a ∘ T) last_component_3 hG
  have h_shifted_bound : ∀ i, w ((a ∘ theta_shifted_by_characteristic) i) ≤ 1 := h_edge_point_bound
  have h_subring_cond : valuation_subring_condition_Frame s.v w (a ∘ theta_shifted_by_characteristic) := fun P => by
    have h := h_continuous_4.gauss_norm P
    change w (a (MvPolynomial.aeval theta_shifted_by_characteristic P)) = _ at h
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h
  have hres : residue_tuple w (a ∘ theta_shifted_by_characteristic) h_shifted_bound = a' ∘ matrix_product_identity_implication := funext fun j => (ha' (theta_shifted_by_characteristic j) (h_edge_point_bound j)).symm
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin (ResidueField (edge_point w b).valuationSubring)
      (Set.range (a' ∘ matrix_product_identity_implication))) (residue_tuple w (a ∘ T) last_component_3 i) := fun i => by
    obtain ⟨q, hq, h0, h1⟩ := h_continuous_4.coordinate_field_transcendental_separable (T i) (last_component_3 i)
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (Set.range theta_shifted_by_characteristic) ≤
        (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (a ∘ theta_shifted_by_characteristic))).toSubfield.comap (a : F →+* Ω) :=
      Subfield.closure_le.2 fun _ ⟨j, hj⟩ => hj ▸ IntermediateField.subset_adjoin dual_algebraic_closure_Q _ ⟨j, rfl⟩
    have he : ∀ p : F[X], (p.map (a : F →+* Ω)).eval (a (T i)) = a (p.eval (T i)) := fun p => by
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_hom (a : F →+* Ω) (T i)
    have hs := residue_field_extension_separable s w hW.1 (a ∘ theta_shifted_by_characteristic) h_shifted_bound h_subring_cond (x := a (T i)) (last_component_3 i) (q.map (a : F →+* Ω))
      (fun j => by rw [Polynomial.coeff_map]; exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (hq j).1) (fun j => by rw [Polynomial.coeff_map]; exact (hq j).2)
      (by rw [he]; exact h0) (by rw [Polynomial.derivative_map, he]; exact h1)
    rw [hres] at hs
    exact is_algebraic_scalar_tower (k := residue_field_of_valuation_subring_valuation_subring_residue_field s) _
      ((IntermediateField.isAlgebraic_adjoin_iff).1 hs.isIntegral.isAlgebraic)
  have alg_indep_composed : AlgebraicIndependent (ResidueField (edge_point w b).valuationSubring) (a' ∘ matrix_product_identity_implication) :=
    algebraic_independence_transfer_algebraic_independence_scalar_tower _ _ hind halg
  have hdis := h_mem_ideal_3 (residue_field_of_valuation_subring_valuation_subring_residue_field s) (ResidueField (edge_point w a).valuationSubring) (ResidueField (edge_point w b).valuationSubring)
    (ResidueField w.valuationSubring) a' g matrix_product_identity_implication hsep alg_indep_composed
  refine implies_valuation_subring_residue_field s w a b hW fun n x h1 hli => ?_
  have h2 := hdis n (residue_tuple (edge_point w a) x h1) hli
  convert h2 using 1
  exact funext fun i => (ha' (x i) (h1 i)).symm

end independence_valuation_transfer

public theorem main_correlation_independence_result : implication_from_correlation_to_independence_preservation := by
  intro _ h_mem_ideal_3 F E Ω _ _ _ _ _ _ a b s w hW g T hch hG
  exact independence_valuation_transfer.opaque_relation_transfer s w a b h_mem_ideal_3 hW g T hch hG

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
