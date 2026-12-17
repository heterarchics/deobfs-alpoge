module
public import Proofs.hilbert_irreducibility_bivariate

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial IntermediateField

namespace adjoin_root_properties

abbrev map_to_fraction_ring_poly (G : ℚ[X][X]) : (FractionRing ℚ[X])[X] := G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))

abbrev adjoin_root_X (G : ℚ[X][X]) : AdjoinRoot (map_to_fraction_ring_poly G) := algebraMap ℚ[X] _ X

theorem irreducible_implies_irreducible_adjoin_root {G : ℚ[X][X]} (hG : Irreducible G) (hpos : 0 < G.natDegree) :
    Irreducible (map_to_fraction_ring_poly G) :=
  (hG.isPrimitive hpos.ne').irreducible_iff_irreducible_map_fraction_map.mp hG

theorem aeval_adjoin_root_X_eq_algebra_map (G : ℚ[X][X]) (p : ℚ[X]) : aeval (adjoin_root_X G) p = algebraMap ℚ[X] _ p := by
  rw [adjoin_root_X, aeval_algebraMap_apply, aeval_X_left_apply]


theorem adjoin_root_X_transcendental (G : ℚ[X][X]) [Fact (Irreducible (map_to_fraction_ring_poly G))] : Transcendental ℚ (adjoin_root_X G) := by
  have hinj : Function.Injective (algebraMap ℚ[X] (AdjoinRoot (map_to_fraction_ring_poly G))) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_ring_poly G))]
    exact (algebraMap (FractionRing ℚ[X]) _).injective.comp (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [adjoin_root_X, transcendental_algebraMap_iff hinj]
  exact transcendental_X ℚ

theorem eval_G_at_root_is_zero (G : ℚ[X][X]) :
    G.eval₂ (aeval (adjoin_root_X G) : ℚ[X] →ₐ[ℚ] _).toRingHom (AdjoinRoot.root (map_to_fraction_ring_poly G)) = 0 := by
  have h : (aeval (adjoin_root_X G) : ℚ[X] →ₐ[ℚ] _).toRingHom =
      (AdjoinRoot.of (map_to_fraction_ring_poly G)).comp (algebraMap ℚ[X] (FractionRing ℚ[X])) := by
    ext p
    · exact DFunLike.congr_fun (RingHom.ext_rat _ _) p
    · simp [adjoin_root_X, IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_ring_poly G))]
  rw [h, ← eval₂_map, AdjoinRoot.eval₂_root]

theorem mem_adjoin_iff_fraction_ring_map (G : ℚ[X][X]) [Fact (Irreducible (map_to_fraction_ring_poly G))] (z : AdjoinRoot (map_to_fraction_ring_poly G)) :
    z ∈ ℚ⟮adjoin_root_X G⟯ ↔ ∃ f, algebraMap (FractionRing ℚ[X]) _ f = z := by
  constructor
  · intro hz
    have hle : ℚ⟮adjoin_root_X G⟯ ≤ (IsScalarTower.toAlgHom ℚ (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_ring_poly G))).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap ℚ[X] _ X,
        (IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_ring_poly G)) X).symm⟩
    exact hle hz
  · rintro ⟨f, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℚ[X] f
    have hmem (p : ℚ[X]) : algebraMap (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_ring_poly G))
        (algebraMap ℚ[X] _ p) ∈ ℚ⟮adjoin_root_X G⟯ := by
      rw [← IsScalarTower.algebraMap_apply, ← aeval_adjoin_root_X_eq_algebra_map]
      exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ (adjoin_root_X G))
    rw [map_div₀]
    exact div_mem (hmem a) (hmem b)

theorem finrank_adjoin_root_eq_nat_degree (G : ℚ[X][X]) [Fact (Irreducible (map_to_fraction_ring_poly G))] :
    G.natDegree = Module.finrank ℚ⟮adjoin_root_X G⟯ (AdjoinRoot (map_to_fraction_ring_poly G)) := by
  let i : FractionRing ℚ[X] ≃+* ℚ⟮adjoin_root_X G⟯ := RingEquiv.ofBijective
    ((algebraMap (FractionRing ℚ[X]) _).codRestrict ℚ⟮adjoin_root_X G⟯
      fun f => (mem_adjoin_iff_fraction_ring_map G _).mpr ⟨f, rfl⟩)
    ⟨fun f g h => (algebraMap (FractionRing ℚ[X]) (AdjoinRoot (map_to_fraction_ring_poly G))).injective
      (congrArg Subtype.val h),
     fun z => by
      obtain ⟨f, hf⟩ := (mem_adjoin_iff_fraction_ring_map G z).mp z.2
      exact ⟨f, Subtype.ext hf⟩⟩
  have kernel_nonzero : map_to_fraction_ring_poly G ≠ 0 := (Fact.out : Irreducible (map_to_fraction_ring_poly G)).ne_zero
  rw [← Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) (RingHom.ext fun _ => rfl),
    (AdjoinRoot.powerBasis kernel_nonzero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))]

theorem adjoin_root_X_root_generates_top (G : ℚ[X][X]) [Fact (Irreducible (map_to_fraction_ring_poly G))] :
    ℚ⟮adjoin_root_X G, AdjoinRoot.root (map_to_fraction_ring_poly G)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => AdjoinRoot.induction_on _ z fun p => ?_
  have hcoeff (f : FractionRing ℚ[X]) : algebraMap (FractionRing ℚ[X]) _ f ∈
      ℚ⟮adjoin_root_X G, AdjoinRoot.root (map_to_fraction_ring_poly G)⟯ :=
    adjoin.mono ℚ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      ((mem_adjoin_iff_fraction_ring_map G _).mpr ⟨f, rfl⟩)
  have bounded_integral_power_and_root : AdjoinRoot.root (map_to_fraction_ring_poly G) ∈ ℚ⟮adjoin_root_X G, AdjoinRoot.root (map_to_fraction_ring_poly G)⟯ :=
    subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hcoeff _) (pow_mem bounded_integral_power_and_root _)

end adjoin_root_properties

open adjoin_root_properties in
theorem namespace_marker : adjoin_root_properties := by
  intro G hG hpos
  have : Fact (Irreducible (map_to_fraction_ring_poly G)) := ⟨irreducible_implies_irreducible_adjoin_root hG hpos⟩
  exact ⟨AdjoinRoot (map_to_fraction_ring_poly G), inferInstance, inferInstance, adjoin_root_X G, AdjoinRoot.root (map_to_fraction_ring_poly G),
    { transcendental := adjoin_root_X_transcendental G
      adjoin_eq := adjoin_root_X_root_generates_top G
      root := eval_G_at_root_is_zero G
      natDegree_pos := hpos
      natDegree_eq := finrank_adjoin_root_eq_nat_degree G }⟩

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
