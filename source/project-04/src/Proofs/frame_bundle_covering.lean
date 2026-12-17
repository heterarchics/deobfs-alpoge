import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

section field_structure_main_convergence

variable {B G : Type} [TopologicalSpace B] [Group G]

private def covering_map_from_cocycle_type (_ : covering_map_from_cocycle) (K : B → B → G) (_ : cone_ring_condition K) (F : Type) [MulAction G F] [Nonempty F] :
    Type := B × F

variable (hC : covering_map_from_cocycle) (K : B → B → G) (hK : cone_ring_condition K)

private def covering_map_from_cocycle_type.mk {F : Type} [MulAction G F] [Nonempty F] (x : B) (f : F) : covering_map_from_cocycle_type hC K hK F := (x, f)

@[instance_reducible]
private def topological_space_via_choice (F : Type) [MulAction G F] [Nonempty F] : TopologicalSpace (covering_map_from_cocycle_type hC K hK F) :=
  Classical.choose (hC B G F K hK)

attribute [local instance] topological_space_via_choice

private lemma frame_bundle_projection_is_covering_map (F : Type) [MulAction G F] [Nonempty F] :
    IsCoveringMap (fun p : covering_map_from_cocycle_type hC K hK F => p.1) :=
  (Classical.choose_spec (hC B G F K hK)).1

private lemma frame_bundle_nhds_eq_map {F : Type} [MulAction G F] [Nonempty F] (p : covering_map_from_cocycle_type hC K hK F) :
    𝓝 p = map (fun x => covering_map_from_cocycle_type.mk hC K hK x (K p.1 x • p.2)) (𝓝 p.1) :=
  (Classical.choose_spec (hC B G F K hK)).2 p.1 p.2

private lemma equiv_induced_map_continuous {F F' : Type} [MulAction G F] [Nonempty F] [MulAction G F'] [Nonempty F']
    (h : F → F') (hh : ∀ (g : G) f, h (g • f) = g • h f) :
    Continuous fun p : covering_map_from_cocycle_type hC K hK F => covering_map_from_cocycle_type.mk hC K hK p.1 (h p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  unfold ContinuousAt
  rw [frame_bundle_nhds_eq_map, frame_bundle_nhds_eq_map, tendsto_map'_iff]
  exact tendsto_map.congr fun x => (congrArg (Prod.mk x) (hh _ _)).symm

@[instance_reducible]
private def frame_bundle_right_mul_action : MulAction G (covering_map_from_cocycle_type hC K hK G) where
  smul g p := (p.1, p.2 * g⁻¹)
  one_smul p := by
    show (p.1, p.2 * 1⁻¹) = p
    simp only [inv_one, mul_one]
    rfl
  mul_smul g g' p := by
    show (p.1, p.2 * (g * g')⁻¹) = (p.1, p.2 * g'⁻¹ * g⁻¹)
    simp [mul_inv_rev, mul_assoc]

attribute [local instance] frame_bundle_right_mul_action

end field_structure_main_convergence

private abbrev injective_tuple_type (n : ℕ) : Type := {y : complex_vector_main_multivariable_approximation n // Function.Injective y}

private lemma injective_config_is_open (n : ℕ) : IsOpen {y : complex_vector_main_multivariable_approximation n | Function.Injective y} := by
  have h : {y : complex_vector_main_multivariable_approximation n | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

attribute [local instance] topological_space_via_choice frame_bundle_right_mul_action

variable {n : ℕ} (hC : covering_map_from_cocycle) (B : cohomological_data n) (K : injective_tuple_type n → injective_tuple_type n → B.G)
  (hK : cone_ring_condition K)

private def quotient_covering_space_instance (j : ℕ) : covering_space_data n where
  E := covering_map_from_cocycle_type hC K hK (B.G ⧸ B.N j)
  q p := p.1.1
  deg := (B.N j).index
  deg_pos := Nat.pos_of_ne_zero (B.residual.1 j).2.index_ne_zero
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (injective_config_is_open n) (fun p => p.1.2)
    (frame_bundle_projection_is_covering_map hC K hK _)
  card y hy := by
    have := (B.residual.1 j).2
    have h : (fun p : covering_map_from_cocycle_type hC K hK (B.G ⧸ B.N j) => p.1.1) ⁻¹' {y} =
        range (fun f : B.G ⧸ B.N j => covering_map_from_cocycle_type.mk hC K hK ⟨y, hy⟩ f) := by
      ext p
      constructor
      · intro hp
        exact ⟨p.2, Prod.ext (Subtype.ext hp.symm) rfl⟩
      · rintro ⟨f, rfl⟩
        rfl
    have hinj : Function.Injective fun f : B.G ⧸ B.N j => covering_map_from_cocycle_type.mk hC K hK ⟨y, hy⟩ f :=
      fun f f' h => congrArg Prod.snd h
    rw [h, hinj.encard_range, ENat.card_eq_coe_natCard]
    rfl

private lemma principal_bundle_covering_instance :
    covering_group_action B.G (fun p : covering_map_from_cocycle_type hC K hK B.G => p.1.1) {y : complex_vector_main_multivariable_approximation n | Function.Injective y} where
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (injective_config_is_open n) (fun p => p.1.2)
    (frame_bundle_projection_is_covering_map hC K hK _)
  cont g := equiv_induced_map_continuous hC K hK (fun f => f * g⁻¹) fun k f => mul_assoc k f g⁻¹
  inv _ _ := rfl
  surj x hx := ⟨covering_map_from_cocycle_type.mk hC K hK ⟨x, hx⟩ 1, rfl⟩
  trans z z' _ hdet_eq := by
    have h1 : z'.1 = z.1 := Subtype.ext hdet_eq
    refine ⟨z'.2⁻¹ * z.2, Prod.ext h1.symm ?_, fun g hg => ?_⟩
    · show z.2 * (z'.2⁻¹ * z.2)⁻¹ = z'.2
      group
    · have h2 : z.2 * g⁻¹ = z'.2 := congrArg Prod.snd hg
      rw [← h2]
      group

private def build_branched_cover_data (hb : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ b : injective_tuple_type n × ℝ → B.T, (∀ x, separates_points_by_algebra_maps S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧
      ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))) : order_data_structure n where
  G := B.G
  E := covering_map_from_cocycle_type hC K hK B.G
  q p := p.1.1
  principal := principal_bundle_covering_instance hC B K hK
  N := B.N
  residual := B.residual
  F := quotient_covering_space_instance hC B K hK
  r j p := covering_map_from_cocycle_type.mk hC K hK p.1 (p.2 : B.G ⧸ B.N j)
  quotient j := by
    refine ⟨equiv_induced_map_continuous hC K hK (QuotientGroup.mk : B.G → B.G ⧸ B.N j) fun _ _ => rfl,
      fun p => ?_, fun _ => rfl, fun g e he => ?_⟩
    · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective p.2
      exact ⟨covering_map_from_cocycle_type.mk hC K hK p.1 f, Prod.ext rfl hf⟩
    · have h : ((e.2 * g⁻¹ : B.G) : B.G ⧸ B.N j) = (e.2 : B.G ⧸ B.N j) := congrArg Prod.snd he
      rw [QuotientGroup.eq] at h
      simpa [mul_assoc] using h
  T := B.T
  t₀ := B.low ∅
  c := B.c
  w_bounded_cocycle := B.w_bounded_cocycle
  int_matrix_to_rat_smul := B.int_matrix_to_rat_smul
  fix S hS hS' := by
    obtain ⟨b, hloc, hper⟩ := hb S hS hS'
    refine ⟨fun p => p.1.2⁻¹ • b (p.1.1, p.2), fun x _ hsep => ?_, fun g e φ => ?_, fun e φ t => ?_⟩
    · have height_invariance_under_field_embedding : map (fun y => covering_map_from_cocycle_type.mk hC K hK y (K x.1.1 y • x.1.2)) (𝓝 x.1.1) ×ˢ 𝓝 x.2 =
          map (Prod.map (fun y => covering_map_from_cocycle_type.mk hC K hK y (K x.1.1 y • x.1.2)) id) (𝓝 x.1.1 ×ˢ 𝓝 x.2) := by
        rw [← Filter.prod_map_map_eq', Filter.map_id]
      rw [nhds_prod_eq, frame_bundle_nhds_eq_map, height_invariance_under_field_embedding, eventually_map, ← nhds_prod_eq]
      filter_upwards [hloc (x.1.1, x.2) hsep] with p hp
      show (K x.1.1 p.1 * x.1.2)⁻¹ • b (p.1, p.2) = x.1.2⁻¹ • b (x.1.1, x.2)
      rw [hp, mul_inv_rev, mul_smul, inv_smul_smul]
    · show (e.2 * g⁻¹)⁻¹ • b (e.1, φ) = g • e.2⁻¹ • b (e.1, φ)
      rw [mul_inv_rev, inv_inv, mul_smul]
    · show B.c t (e.2⁻¹ • b (e.1, φ + 2 * Real.pi)) = B.c t (e.2⁻¹ • b (e.1, φ)) + 1
      rw [hper, ← B.ev_smul_eq_mul_derivations_and_valuations, B.cocycle_add_one]

theorem order_prop_16_holds : flat_valuation_multiplicativity := by
  intro hB hC hK d
  obtain ⟨B⟩ := hB d
  obtain ⟨K, hKc, log_approx_bound⟩ := hK (d + 2) B
  exact ⟨build_branched_cover_data hC B K hKc log_approx_bound⟩

end bounded_height_framework.height_bound_conjectures_2.Order
