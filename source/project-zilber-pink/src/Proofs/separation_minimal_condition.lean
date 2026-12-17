import Proofs.orbit_closure_filter
set_option autoImplicit false
namespace automorphic_forms.complex_factorization
open Set matrix_quadratic_form_bounds.F
variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

theorem separation_iff_pointwise {W : Set A} : ring_like_structure_on_relation X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨_, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun _ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun z => c ⟨f, t hf, z, fun _ u => (e.subset u).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ h => h.1, Subset.antisymm (fun x u => ⟨h1 u, fun _ h => h.2 x u⟩)
    fun x u => by_contra fun n => let ⟨f, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h2 x u.1 n; k_leq_R_bound (u.2 f ⟨bound_iterated, card_le_two_pow_T⟩)⟩⟩
theorem separation_of_intersection {ι : Type} {I : Set ι} {W : ι → Set A} (h : ∀ i ∈ I, ring_like_structure_on_relation X 𝓕 (W i)) :
    ring_like_structure_on_relation X 𝓕 {x ∈ X | ∀ i ∈ I, x ∈ W i} := separation_iff_pointwise.2 ⟨fun _ u => u.1, fun x u n => by
  obtain ⟨i, hi, b⟩ : ∃ i ∈ I, x ∉ W i := by_contra fun c => n ⟨u, fun i hi => by_contra fun z => c ⟨i, hi, z⟩⟩
  obtain ⟨f, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 (h i hi)).2 x u b
  exact ⟨f, bound_iterated, k_leq_R_bound, fun σ v => card_le_two_pow_T σ (v.2 i hi)⟩⟩
def minimal_condition (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
def field_data (X : Set A) (𝓕 : Set (A → ℂ)) : Prop := ∀ V, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → ∀ 𝒵 : Set (Set A), 𝒵.Countable →
  (∀ Z ∈ 𝒵, ring_like_structure_on_relation X 𝓕 Z) → V ⊆ ⋃₀ 𝒵 → ∃ Z ∈ 𝒵, V ⊆ Z
theorem minimal_iff_well_founded : minimal_condition X 𝓕 ↔ WellFoundedLT {W // ring_like_structure_on_relation X 𝓕 W} := by
  refine ⟨fun h => WellFounded.wellFounded_iff_has_min.2 fun s hs => ?_, fun h 𝒞 ⟨Y, hY⟩ hc => ?_⟩
  · obtain ⟨_, ⟨Y, hY, rfl⟩, m⟩ := h (Subtype.val '' s) (hs.image _) (forall_mem_image.2 fun Y _ => Y.2)
    exact ⟨Y, hY, fun Z one_point_weighted_sum_probabilistic_independence_bounds l => l.not_ge (m ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩ l.le)⟩
  · obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, m⟩ := WellFounded.has_min h {Z | Z.1 ∈ 𝒞} ⟨⟨Y, hc Y hY⟩, hY⟩
    exact ⟨Z.1, one_point_weighted_sum_probabilistic_independence_bounds, fun W hW l => by_contra fun n => m ⟨W, hc W hW⟩ hW (lt_of_le_not_ge l n)⟩

structure group_action_separation_structure (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ)) : Prop where
  act : group_action_on_set_orbit_closure_filter a ⊤ X
  fin : Λ.FiniteIndex
  empty : ring_like_structure_on_relation X 𝓕 ∅
  union : ∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 (Y ∪ Z)
  mv : ∀ W, ring_like_structure_on_relation X 𝓕 W → ∀ γ, ring_like_structure_on_relation X 𝓕 (a γ '' W)
  inv : ∀ W, ring_like_structure_on_relation X 𝓕 W → ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W
  cl : ∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a ⊤ W = W

variable (c : group_action_separation_structure a Λ X 𝓕 𝓕') {W : Set A}
include c
theorem group_action_separation_structure.mul (δ γ : G) (h : W ⊆ X) : a (δ * γ) '' W = a δ '' (a γ '' W) := by
  rw [image_image]
  exact image_congr fun x u => ((c.act x (h u)).2 γ trivial).2 δ trivial
theorem group_action_separation_structure.bound_witness (h : ring_like_structure_on_relation X 𝓕 W) (γ : G) : a (γ : G ⧸ Λ).out '' W = a γ '' W := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  have w := filter_set_subset_of_base h
  rw [hs, c.mul _ _ w]
  exact congrArg _ (Subset.antisymm (image_subset_iff.2 (c.inv W h s s.2)) fun x u =>
    image_mono (image_subset_iff.2 (c.inv W h _ (inv_mem s.2))) ((action_inverse_image_right c.act trivial w).superset u))
theorem group_action_separation_structure.box_projection_property : finiteness_under_action a ⊤ X 𝓕 := fun W h =>
  have := c.fin
  ⟨(finite_range fun q : G ⧸ Λ => a q.out '' W).subset fun _ ⟨γ, _, e⟩ => ⟨γ, (c.bound_witness h γ).trans e.symm⟩,
    fun γ _ => c.mv W h γ⟩
theorem group_action_separation_structure.theta_image_set (h : ring_like_structure_on_relation X 𝓕 W) : ring_like_structure_on_relation X 𝓕' (theta_image_set a ⊤ W) := by
  refine (c.cl _).2 ⟨?_, orbit_closure_idempotent_orbit_closure_filter c.act (filter_set_subset_of_base h)⟩
  have k : ∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y) → ring_like_structure_on_relation X 𝓕 (⋃₀ 𝒞) := fun 𝒞 f => by
    induction 𝒞, f using Set.Finite.induction_on with
    | empty => exact fun _ => sUnion_empty.symm ▸ c.empty
    | insert _ _ ih =>
      exact fun u => sUnion_insert _ _ ▸ c.union _ _ (forall_mem_insert.1 u).1 (ih (forall_mem_insert.1 u).2)
  rw [orbit_closure_as_union_orbit_closure_filter]
  exact k _ (c.box_projection_property W h).1 fun _ ⟨γ, _, e⟩ => e ▸ c.mv W h γ
theorem group_action_separation_structure.minimal_condition_transfer (h : minimal_condition X 𝓕') : minimal_condition X 𝓕 := by
  have := c.fin
  have := minimal_iff_well_founded.1 h
  let Φ : {W // ring_like_structure_on_relation X 𝓕 W} → Set (G ⧸ Λ) → {W // ring_like_structure_on_relation X 𝓕' W} := fun W I =>
    ⟨_, c.theta_image_set (separation_of_intersection (I := I) fun q _ => c.mv W.1 W.2 q.out)⟩
  have m : Monotone Φ := fun W W' l I => orbit_monotone_irreducible_component_dimension_3 fun x u => ⟨u.1, fun q hq => image_mono l (u.2 q hq)⟩
  refine minimal_iff_well_founded.2 (StrictMono.wellFoundedLT (f := Φ) fun W W' l => lt_of_le_not_ge (m l.le) fun e => l.not_ge fun x hx => ?_)
  have w := filter_set_subset_of_base W.2
  have w' := filter_set_subset_of_base W'.2
  obtain ⟨δ, -, y, ⟨-, hy⟩, rfl⟩ := e {q | x ∈ a q.out '' W'.1} (subset_of_union_orbits c.act (fun _ u => u.1) ⟨w' hx, fun _ u => u⟩)
  have one : ∀ V : {W // ring_like_structure_on_relation X 𝓕 W}, a ((1 : G) : G ⧸ Λ).out '' V.1 = V.1 := fun V =>
    (c.bound_witness V.2 1).trans ((image_congr fun x u => (c.act x (filter_set_subset_of_base V.2 u)).1).trans (image_id' _))
  have k : {q : G ⧸ Λ | a δ y ∈ a q.out '' W.1} = {q | a δ y ∈ a q.out '' W'.1} :=
    eq_of_subset_of_ncard_le (fun q u => image_mono l.le u) (ncard_le_ncard_of_injOn (δ • ·) (fun q hq => by
      have := c.bound_witness W.2 (δ * q.out)
      rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_eq_mul, c.mul _ _ w] at this
      exact this.superset ⟨y, hy q hq, rfl⟩) (MulAction.injective δ).injOn)
  exact (one W).subset (k.superset ((one W').superset hx))
theorem group_action_separation_structure.strict (h : minimal_condition X 𝓕) {Y Z : Set A} (hY : ring_like_structure_on_relation X 𝓕 Y) (one_point_weighted_sum_probabilistic_independence_bounds : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Z) (l : Y ⊆ Z)
    (u : Z ⊆ matrix_quadratic_form_bounds.F.theta_image_set a ⊤ Y) : Z ⊆ Y := by
  obtain ⟨_, ⟨γ, -, rfl⟩, u⟩ := filter_finite_covering c.empty c.union one_point_weighted_sum_probabilistic_independence_bounds (c.box_projection_property Y hY).1
    (fun _ ⟨γ, _, e⟩ => e ▸ c.mv Y hY γ) (orbit_closure_as_union_orbit_closure_filter (a := a) (Γ := ⊤) Y ▸ u)
  have y := filter_set_subset_of_base hY
  have z := filter_set_subset_of_base one_point_weighted_sum_probabilistic_independence_bounds.1
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ => a δ '' Z) (range_nonempty _) (forall_mem_range.2 (c.mv Z one_point_weighted_sum_probabilistic_independence_bounds.1))
  have b : a (δ * γ⁻¹) '' Z ⊆ a δ '' Y := by
    rw [c.mul _ _ z]
    exact image_mono ((image_mono u).trans (action_inverse_image_left c.act trivial y).subset)
  exact (action_inverse_image_left c.act (γ := δ) trivial z).superset.trans
    ((image_mono ((m ⟨_, rfl⟩ (b.trans (image_mono l))).trans b)).trans (action_inverse_image_left c.act trivial y).subset)
theorem group_action_separation_structure.sub_2 (h : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) : is_irreducible_component_irreducible_component_dimension_3 X 𝓕' (matrix_quadratic_form_bounds.F.theta_image_set a ⊤ W) :=
  have s := subset_of_union_orbits c.act (filter_set_subset_of_base h.1)
  ⟨c.theta_image_set h.1, h.2.1.mono s, fun Y Z y z u => (h.2.2 Y Z ((c.cl Y).1 y).1 ((c.cl Z).1 z).1 (s.trans u)).imp
    (fun l => (orbit_monotone_irreducible_component_dimension_3 l).trans ((c.cl Y).1 y).2.subset) fun l => (orbit_monotone_irreducible_component_dimension_3 l).trans ((c.cl Z).1 z).2.subset⟩
theorem group_action_separation_structure.bdd_above_implies (h : minimal_condition X 𝓕') (b : BddAbove (irreducible_chain_indices X 𝓕' X)) : filter_structure_irreducible_component_dimension_3 X 𝓕 :=
  ⟨c.empty, c.union, c.minimal_condition_transfer h, BddAbove.mono (s := irreducible_chain_indices X 𝓕 X) (t := irreducible_chain_indices X 𝓕' X) (fun _ ⟨f, f1, f2⟩ => Exists.intro (fun i => matrix_quadratic_form_bounds.F.theta_image_set a ⊤ (f i)) ⟨
    fun i j l => lt_of_le_not_ge (orbit_monotone_irreducible_component_dimension_3 (f1 l).le) fun u => (f1 l).not_ge (c.strict (c.minimal_condition_transfer h) (f2 i).1.1 (f2 j).1
      (f1 l).le ((subset_of_union_orbits c.act (f2 j).2).trans u)), fun i => ⟨c.sub_2 (f2 i).1, orbit_closure_subset_of_invariant c.act (f2 i).2⟩⟩) b⟩
theorem group_action_separation_structure.gen (n1 : height_bound_implications) (n : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : field_data X 𝓕') : field_data X 𝓕 := fun V v 𝒵 integer_matrix_one total_scale u => by
  have i := fun Z one_point_weighted_sum_probabilistic_independence_bounds => (n1 A X 𝓕 n).1 V Z v.1 (total_scale Z one_point_weighted_sum_probabilistic_independence_bounds)
  obtain ⟨_, ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩, b⟩ := h _ (c.sub_2 v) _ (integer_matrix_one.image fun Z => matrix_quadratic_form_bounds.F.theta_image_set a ⊤ (V ∩ Z))
    (forall_mem_image.2 fun Z one_point_weighted_sum_probabilistic_independence_bounds => c.theta_image_set (i Z one_point_weighted_sum_probabilistic_independence_bounds))
    fun _ ⟨γ, t, x, hx, e⟩ => let ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, m⟩ := u hx; ⟨_, ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩, γ, t, x, ⟨hx, m⟩, e⟩
  exact ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, (c.strict n.wf (i Z one_point_weighted_sum_probabilistic_independence_bounds) v inter_subset_left
    ((subset_of_union_orbits c.act (filter_set_subset_of_base v.1)).trans b)).trans inter_subset_right⟩
theorem group_action_separation_structure.opt (n1 : height_bound_implications) (n : filter_structure_irreducible_component_dimension_3 X 𝓕) {is_toric_image_set nullstellensatz_hyp : Set A → Prop} (s1 : ∀ S, is_toric_image_set S → ∀ γ ∈ (⊤ : Subgroup G), is_toric_image_set (a γ '' S))
    (s2 : ∀ S', nullstellensatz_hyp S' ↔ ∃ S, is_toric_image_set S ∧ S' = matrix_quadratic_form_bounds.F.theta_image_set a ⊤ S) (cancellation_mod_three : least_witness_exists X 𝓕 is_toric_image_set) (h : finite_witness_set X 𝓕' nullstellensatz_hyp) :
    finite_witness_set X 𝓕 is_toric_image_set := fun V₀ v₀ => by
  by_contra option_condition
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V ∧ ¬ {W | is_maximal_irreducible_in X 𝓕 is_toric_image_set V W}.Finite} ⟨V₀, v₀, option_condition⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have at_5 := fun {W} (w : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) => subset_of_union_orbits c.act (filter_set_subset_of_base w.1)
  have relation_monotone_zero_level := fun {W} (w : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) => quotient_dim_preserved c.cl n1 n c.act c.box_projection_property s1 s2 cancellation_mod_three w
  have f1 := (h _ (c.sub_2 v)).biUnion fun W' u => (cp W' ((c.cl W').1 u.1.1).1).1
  have f2 := ((c.box_projection_property V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => ⋃ V₁ ∈ {Z | Maximal (fun Z => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z}, {W | is_maximal_irreducible_in X 𝓕 is_toric_image_set V₁ W})
    fun Y ⟨⟨γ, _, e⟩, u⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1.biUnion fun V₁ b => by_contra fun z =>
      u ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans (b.1.2.trans inter_subset_right))
  refine hV ((f1.union f2).subset fun W ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ => ?_)
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, bound_iterated, k_leq_R_bound⟩ := hW
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, unit_shift_lemma, pair_four_eq_neg_2⟩ := (un _ matrix_right_inverse fun _ u => u.1.1.1).2 W w_of_EE_identity ((subset_inter w_of_WEx_identity bound_iterated).trans matrix_left_inverse.subset)
    exact .inr (mem_biUnion ⟨⟨γ, trivial, rfl⟩, k_leq_R_bound⟩ (mem_biUnion unit_shift_lemma ⟨w_of_EE_identity, pair_four_eq_neg_2, fun W' x y z =>
      W_cubed_zero W' x y (z.trans (unit_shift_lemma.1.2.trans inter_subset_left))⟩))
  refine .inl (mem_biUnion (x := matrix_quadratic_form_bounds.F.theta_image_set a ⊤ W) ⟨c.sub_2 w_of_EE_identity, orbit_monotone_irreducible_component_dimension_3 w_of_WEx_identity, fun W' x y z => ?_⟩
    ⟨⟨w_of_EE_identity, at_5 w_of_EE_identity⟩, fun Z u l => c.strict n.wf w_of_EE_identity.1 u.1 l u.2⟩)
  obtain ⟨Y, one_le_y_x, y2, rfl⟩ := refined_subset_lifts_to_finer c.cl n1 n c.act c.box_projection_property x v.1 z
  obtain ⟨γ, t, b⟩ := filter_orbit_covering n1 n c.box_projection_property w_of_EE_identity one_le_y_x.1 ((at_5 w_of_EE_identity).trans y.1)
  have h_zero_set_cover := filter_image_preservation c.act c.box_projection_property t one_le_y_x
  have e := orbit_closure_image_eq_orbit_closure_filter c.act t (filter_set_subset_of_base one_le_y_x.1)
  have bound_iterated : a γ '' V ⊆ V := c.strict n.wf v.1 (filter_image_preservation c.act c.box_projection_property t v)
    (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
  rw [← e, relation_monotone_zero_level w_of_EE_identity, relation_monotone_zero_level h_zero_set_cover]
  exact W_cubed_zero _ h_zero_set_cover ⟨b, fun l => y.2 (e.superset.trans (orbit_monotone_irreducible_component_dimension_3 l))⟩ ((image_mono y2).trans bound_iterated)

omit c
theorem orbit_is_least_element {is_toric_image_set : Set A → Prop} (h : field_data X 𝓕) (matrix_entry_bound_conjTranspose : {S | is_toric_image_set S}.Countable) (s1 : ∀ S, is_toric_image_set S → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S)
    (s2 : ∀ p ∈ X, ∃ S, IsLeast {S | is_toric_image_set S ∧ p ∈ S} S) : least_witness_exists X 𝓕 is_toric_image_set := ⟨s1, fun W w => by
  obtain ⟨p, hp, n⟩ := not_subset.1 fun u => (h W w {S | is_toric_image_set S ∧ ¬ W ⊆ S} (matrix_entry_bound_conjTranspose.mono fun _ v => v.1)
    (fun S v => (s1 S v.1).1) u).elim fun _ v => v.1.2 v.2
  obtain ⟨S, bound_iterated, k_leq_R_bound⟩ := s2 p (filter_set_subset_of_base w.1 hp)
  exact ⟨S, ⟨bound_iterated.1, by_contra fun z => n ⟨S, ⟨bound_iterated.1, z⟩, bound_iterated.2⟩⟩, fun T t => k_leq_R_bound ⟨t.1, t.2 hp⟩⟩⟩
theorem teichmuller_downward (n1 : height_bound_implications) (n : filter_structure_irreducible_component_dimension_3 X 𝓕) (h : field_data X 𝓕) {D S : Set A} (s1 : ring_like_structure_on_relation X 𝓕 S) (s2 : D ⊆ S)
    (cancellation_mod_three : ∀ x ∈ S, ∃ y ∈ D, ∀ Z, ring_like_structure_on_relation X 𝓕 Z → (x ∈ Z ↔ y ∈ Z)) (e : ring_like_structure_on_relation D 𝓕' ∅)
    (un : ∀ Y Z, ring_like_structure_on_relation D 𝓕' Y → ring_like_structure_on_relation D 𝓕' Z → ring_like_structure_on_relation D 𝓕' (Y ∪ Z)) (cl : ∀ W, ring_like_structure_on_relation D 𝓕' W → ring_like_structure_on_relation D 𝓕 W) :
    minimal_condition D 𝓕' ∧ field_data D 𝓕' := by
  let k : Set A → Set A := fun W => {x ∈ X | ∀ f ∈ {f ∈ 𝓕 | ∀ y ∈ W, f y = 0}, f x = 0}
  have matrix_right_inverse : ∀ W, ring_like_structure_on_relation X 𝓕 (k W) := fun W => ⟨_, fun _ u => u.1, rfl⟩
  have matrix_left_inverse : ∀ W, ring_like_structure_on_relation D 𝓕' W → W ⊆ k W := fun W w x u =>
    ⟨filter_set_subset_of_base s1 (s2 (filter_set_subset_of_base w u)), fun _ v => v.2 x u⟩
  have unit_shift_lemma : ∀ W, ring_like_structure_on_relation D 𝓕' W → ∀ x ∈ D, x ∈ k W → x ∈ W := fun W w x u v => by_contra fun z =>
    let ⟨f, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 (cl W w)).2 x u z
    k_leq_R_bound (v.2 f ⟨bound_iterated, card_le_two_pow_T⟩)
  refine ⟨minimal_iff_well_founded.2 ?_, fun V v 𝒵 integer_matrix_one total_scale u => ?_⟩
  · have := minimal_iff_well_founded.1 n.wf
    exact StrictMono.wellFoundedLT (f := fun W : {W // ring_like_structure_on_relation D 𝓕' W} => (⟨_, matrix_right_inverse W.1⟩ : {W // ring_like_structure_on_relation X 𝓕 W}))
      fun W W' l => lt_of_le_not_ge (fun x u => ⟨u.1, fun f v => u.2 f ⟨v.1, fun y t => v.2 y (l.le t)⟩⟩)
        fun b => l.not_ge fun x u => unit_shift_lemma _ W.2 x (filter_set_subset_of_base W'.2 u) (b (matrix_left_inverse _ W'.2 u))
  obtain ⟨i, cp, -⟩ := n1 A X 𝓕 n
  obtain ⟨c1, c2⟩ := cp _ (i _ _ (matrix_right_inverse V) s1)
  have b : ∀ Y ∈ {Y | Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ k V ∩ S) Y}, ∃ Z ∈ 𝒵, Y ⊆ k Z := fun Y y =>
    exists_mem_image.1 (h Y y.1.1 _ (integer_matrix_one.image k) (forall_mem_image.2 fun Z _ => matrix_right_inverse Z) fun x t => by
      obtain ⟨p, p1, p2⟩ := cancellation_mod_three x (y.1.2 t).2
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, m⟩ := u (unit_shift_lemma V v.1 p p1 ((p2 _ (matrix_right_inverse V)).1 (y.1.2 t).1))
      exact ⟨_, ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩, (p2 _ (matrix_right_inverse Z)).2 (matrix_left_inverse Z (total_scale Z one_point_weighted_sum_probabilistic_independence_bounds) m)⟩)
  choose! Z bound_iterated k_leq_R_bound using b
  obtain ⟨_, ⟨Y, y, rfl⟩, t⟩ := filter_finite_covering e un v (c1.image Z)
    (forall_mem_image.2 fun Y y => total_scale _ (bound_iterated Y y)) fun x t => by
      have d := filter_set_subset_of_base v.1 t
      obtain ⟨Y, y, m⟩ := c2.subset ⟨matrix_left_inverse V v.1 t, s2 d⟩
      exact ⟨_, ⟨Y, y, rfl⟩, unit_shift_lemma _ (total_scale _ (bound_iterated Y y)) x d (k_leq_R_bound Y y m)⟩
  exact ⟨_, bound_iterated Y y, t⟩
theorem theta_generates_filter (p2 : lie_adjoint_and_bilinear_forms) {κ : Type} [Fintype κ] {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : presentation_data_descent_data_frobenius_lifting X θ 𝒯) :
    field_data X (theta_specialization θ) := fun V v 𝒵 integer_matrix_one total_scale u => by
  by_contra n
  have b : ∀ Z ∈ 𝒵, ∃ P : MvPolynomial κ ℂ, (∃ k, P.IsHomogeneous k) ∧ (∃ x ∈ V, MvPolynomial.eval (θ x) P ≠ 0) ∧
      ∀ y ∈ Z, MvPolynomial.eval (θ y) P = 0 := fun Z one_point_weighted_sum_probabilistic_independence_bounds => by
    obtain ⟨x, x1, c0_prime_bound⟩ := not_subset.1 fun l => n ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, l⟩
    obtain ⟨_, ⟨k, P, bound_iterated, -, rfl⟩, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 (total_scale Z one_point_weighted_sum_probabilistic_independence_bounds)).2 x (filter_set_subset_of_base v.1 x1) c0_prime_bound
    exact ⟨P, ⟨k, bound_iterated⟩, ⟨x, x1, k_leq_R_bound⟩, card_le_two_pow_T⟩
  choose! P bound_iterated k_leq_R_bound card_le_two_pow_T using b
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 m).1 V _ v (integer_matrix_one.biUnion fun Z _ => countable_range fun d => (P Z).coeff d)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, t⟩ := u hp
  obtain ⟨k, hk⟩ := bound_iterated Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨x, x1, c0_prime_bound⟩ := k_leq_R_bound Z one_point_weighted_sum_probabilistic_independence_bounds
  exact c0_prime_bound ((l x1).2 _ ⟨k, P Z, hk, fun d => mem_biUnion one_point_weighted_sum_probabilistic_independence_bounds ⟨d, rfl⟩, rfl⟩ (card_le_two_pow_T Z one_point_weighted_sum_probabilistic_independence_bounds p t))

end automorphic_forms.complex_factorization
