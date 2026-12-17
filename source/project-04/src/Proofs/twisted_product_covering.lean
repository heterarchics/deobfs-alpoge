import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology Bundle

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {B G F : Type} [TopologicalSpace B] [Group G] [MulAction G F]

private def twisted_product_type (_K : B → B → G) (F : Type) : Type := B × F

private def twisted_product_nhds (K : B → B → G) (p : twisted_product_type K F) : Filter (twisted_product_type K F) :=
  map (fun x' => ((x', K (p : B × F).1 x' • (p : B × F).2) : B × F)) (𝓝 (p : B × F).1)

@[instance_reducible]
private def twisted_product_topological_space (K : B → B → G) : TopologicalSpace (twisted_product_type K F) :=
  TopologicalSpace.mkOfNhds (twisted_product_nhds K)

attribute [local instance] twisted_product_topological_space

private theorem twisted_product_nhds_formula {K : B → B → G} (hK : cone_ring_condition K) (x : B) (f : F) :
    @nhds (twisted_product_type K F) _ (x, f) = map (fun x' => ((x', K x x' • f) : B × F)) (𝓝 x) := by
  refine TopologicalSpace.nhds_mkOfNhds _ _ ?_ ?_
  · rintro ⟨y, g⟩ s hs
    have h := mem_of_mem_nhds (show (fun y' => ((y', K y y' • g) : B × F)) ⁻¹' s ∈ 𝓝 y from hs)
    change ((y, K y y • g) : B × F) ∈ s at h
    rw [hK.1 y, one_smul] at h
    exact h
  · rintro ⟨y, g⟩ s hs
    change _ ∈ 𝓝 y at hs
    change ∀ᶠ y' in 𝓝 y, _ ∈ 𝓝 y'
    filter_upwards [hK.2 y, eventually_eventually_nhds.2 hs] with y' h1 h2
    filter_upwards [h1, h2] with y'' e1 e2
    change ((y'', K y' y'' • K y y' • g) : B × F) ∈ s
    rwa [smul_smul, ← e1]

private def cocycle_coboundary_interior (K : B → B → G) (x : B) : Set B :=
  interior {x' | ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'}

private def twisted_product_trivialization [TopologicalSpace F] [DiscreteTopology F] {K : B → B → G}
    (hK : cone_ring_condition K) (x : B) : Trivialization F (fun p : twisted_product_type K F => (p : B × F).1) where
  toFun p := ((p : B × F).1, (K x (p : B × F).1)⁻¹ • (p : B × F).2)
  invFun q := ((q.1, K x q.1 • q.2) : B × F)
  source := (fun p : twisted_product_type K F => (p : B × F).1) ⁻¹' cocycle_coboundary_interior K x
  target := cocycle_coboundary_interior K x ×ˢ univ
  map_source' _ hp := ⟨hp, trivial⟩
  map_target' _ hq := hq.1
  left_inv' p _ := by
    change (((p : B × F).1, K x (p : B × F).1 • (K x (p : B × F).1)⁻¹ • (p : B × F).2) : B × F) = p
    rw [smul_inv_smul]
    rfl
  right_inv' q _ := by
    change ((q.1, (K x q.1)⁻¹ • K x q.1 • q.2) : B × F) = q
    rw [inv_smul_smul]
  open_source := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro ⟨y, g⟩ hy
    rw [twisted_product_nhds_formula hK]
    exact isOpen_interior.mem_nhds hy
  open_target := isOpen_interior.prod isOpen_univ
  continuousOn_toFun := by
    rintro ⟨y, g⟩ hy
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ᶠ y' in 𝓝 y, K x y' = K y y' * K x y :=
      interior_subset (s := {x' : B | ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'}) hy
    unfold ContinuousAt
    rw [twisted_product_nhds_formula hK]
    refine tendsto_map'_iff.2 ?_
    refine (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := (K x y)⁻¹ • g))).congr' ?_
    filter_upwards [h1] with y' e
    change ((y', (K x y)⁻¹ • g) : B × F) = (y', (K x y')⁻¹ • K y y' • g)
    rw [e, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  continuousOn_invFun := by
    rintro ⟨y, g⟩ ⟨hy, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ᶠ y' in 𝓝 y, K x y' = K y y' * K x y :=
      interior_subset (s := {x' : B | ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'}) hy
    have h2 : Tendsto (fun y' => ((y', K x y' • g) : B × F)) (𝓝 y)
        (@nhds (twisted_product_type K F) _ (y, K x y • g)) := by
      rw [twisted_product_nhds_formula hK]
      refine (tendsto_map (f := fun y' => ((y', K y y' • K x y • g) : B × F))).congr' ?_
      filter_upwards [h1] with y' e
      rw [smul_smul, ← e]
    unfold ContinuousAt
    rw [nhds_prod_eq, nhds_discrete F, prod_pure]
    exact tendsto_map'_iff.2 h2
  baseSet := cocycle_coboundary_interior K x
  open_baseSet := isOpen_interior
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

private theorem twisted_product_projection_covering_map {K : B → B → G} (hK : cone_ring_condition K) :
    IsCoveringMap (fun p : twisted_product_type K F => (p : B × F).1) := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  exact IsCoveringMap.mk (fun p : twisted_product_type K F => (p : B × F).1) (fun _ : B => F) (twisted_product_trivialization hK)
    fun x => mem_interior_iff_mem_nhds.2 (hK.2 x)

theorem covering_map_from_cocycle_exists : covering_map_from_cocycle := by
  intro B G F _ _ _ _ K hK
  exact ⟨inferInstanceAs (TopologicalSpace (twisted_product_type K F)), twisted_product_projection_covering_map hK, twisted_product_nhds_formula hK⟩

end bounded_height_framework.height_bound_conjectures_2.Order
