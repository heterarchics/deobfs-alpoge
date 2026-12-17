import Proofs.homogeneous_variety_dim

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.automorphic_torus_weight
open Set matrix_quadratic_form_bounds.F automorphic_forms.complex_factorization

theorem finsupp_of_tuple {α I : Type} [Fintype I] {S : I → Set α} {c : ℕ} (h : ∀ i, (S i).encard ≤ c) {T : Set α} (k : ∀ x ∈ T, ∃ i, x ∈ S i) :
    T.encard ≤ (Fintype.card I * c : ℕ) := by
  classical
  have : ∀ s : Finset I, (⋃ i ∈ s, S i).encard ≤ (s.card * c : ℕ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, add_one_mul, add_comm, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  exact (encard_le_encard fun x u => let ⟨i, v⟩ := k x u; mem_biUnion (Finset.mem_univ i) v).trans (this .univ)

variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X V W Y : Set A} {𝓕 𝓕' : Set (A → ℂ)} {is_toric_image_set nullstellensatz_hyp : Set A → Prop}
variable (a V) in
def drop_prefix_x (q : G ⧸ Λ) : Set A := a q.out '' V
variable (a V) in
def idx_2 (s : Set (G ⧸ Λ)) : Set A := V ∩ ⋂ q ∈ s, drop_prefix_x a V q
variable (c : group_action_separation_structure a Λ X 𝓕 𝓕')
include c
theorem conjugate_sandwich_eq_id (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 V) {γ} (w : W ⊆ V) (b : W ⊆ a γ '' Y) (y : Y ⊆ idx_2 a V {q : G ⧸ Λ | W ⊆ drop_prefix_x a V q}) : a γ '' Y ⊆ V := by
  have := c.fin
  have diagonal_torus_element_root_group_frobenius : ∀ q : G ⧸ Λ, W ⊆ drop_prefix_x a V q → a γ '' Y ⊆ drop_prefix_x a V (γ • q) := fun q u => by
    rw [← MulAction.Quotient.mk_smul_out, drop_prefix_x, c.bound_witness v, smul_eq_mul, c.mul _ _ (filter_set_subset_of_base v)]
    exact image_mono fun x m => mem_iInter₂.1 (y m).2 q u
  have o : drop_prefix_x a V ((1 : G) : G ⧸ Λ) = V := (c.bound_witness v 1).trans ((image_congr fun x u => (c.act x (filter_set_subset_of_base v u)).1).trans (image_id' V))
  have m : MapsTo (γ • ·) {q : G ⧸ Λ | W ⊆ drop_prefix_x a V q} {q : G ⧸ Λ | W ⊆ drop_prefix_x a V q} := fun q u => b.trans (diagonal_torus_element_root_group_frobenius q u)
  obtain ⟨q, u, f⟩ := (((toFinite _).injOn_iff_bijOn_of_mapsTo m).1 (MulAction.injective γ).injOn).surjOn (w.trans o.superset)
  exact (diagonal_torus_element_root_group_frobenius q u).trans ((congrArg (drop_prefix_x a V) f).trans o).subset
variable (n1 : height_bound_implications) (n : filter_structure_irreducible_component_dimension_3 X 𝓕) (relation_monotone_zero_level : ∀ {W}, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕' nullstellensatz_hyp (theta_image_set a ⊤ W) = matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W)
include n1 n
theorem joint_condition_transfer (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) (y : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y) (e : theta_image_set a ⊤ Y = theta_image_set a ⊤ W) : ∃ q : G ⧸ Λ, drop_prefix_x a Y q = W := by
  obtain ⟨δ, t, l⟩ := filter_orbit_covering n1 n c.box_projection_property w y.1 ((subset_of_union_orbits c.act (filter_set_subset_of_base w.1)).trans e.superset)
  refine ⟨δ, (c.bound_witness y.1 δ).trans ((c.strict n.wf w.1 (filter_image_preservation c.act c.box_projection_property t y) l ?_).antisymm l)⟩
  rintro _ ⟨x, u, rfl⟩
  exact e.subset ⟨δ, t, x, u, rfl⟩
include relation_monotone_zero_level
theorem bounded_of_succ (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕' V) (w : matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕' nullstellensatz_hyp V W) : ∃ Y, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V Y ∧ theta_image_set a ⊤ Y = W := by
  obtain ⟨Y, y, rfl⟩ := exists_preimage_under_gamma c.cl n1 n c.act c.box_projection_property w.1
  refine ⟨Y, ⟨y, (subset_of_union_orbits c.act (filter_set_subset_of_base y.1)).trans w.2.1, fun Z z l u => ?_⟩, rfl⟩
  rw [← relation_monotone_zero_level y, ← relation_monotone_zero_level z]
  exact w.2.2 _ (c.sub_2 z) (orbit_map_preserves_strict_inclusion n1 n c.act c.box_projection_property y z l) ((orbit_monotone_irreducible_component_dimension_3 u).trans ((c.cl V).1 v).2.subset)
theorem up (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 V) (v' : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 (idx_2 a V {q : G ⧸ Λ | W ⊆ drop_prefix_x a V q})) (w : matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V W) :
    matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕' nullstellensatz_hyp (theta_image_set a ⊤ (idx_2 a V {q : G ⧸ Λ | W ⊆ drop_prefix_x a V q})) (theta_image_set a ⊤ W) := by
  refine ⟨c.sub_2 w.1, orbit_monotone_irreducible_component_dimension_3 (subset_inter w.2.1 (subset_iInter₂ fun _ u => u)), fun W' x y z => ?_⟩
  obtain ⟨Y, one_le_y_x, y2, rfl⟩ := refined_subset_lifts_to_finer c.cl n1 n c.act c.box_projection_property x v' z
  obtain ⟨γ, t, b⟩ := filter_orbit_covering n1 n c.box_projection_property w.1 one_le_y_x.1 ((subset_of_union_orbits c.act (filter_set_subset_of_base w.1.1)).trans y.1)
  have h_zero_set_cover := filter_image_preservation c.act c.box_projection_property t one_le_y_x
  have e := orbit_closure_image_eq_orbit_closure_filter c.act t (filter_set_subset_of_base one_le_y_x.1)
  rw [← e, relation_monotone_zero_level w.1, relation_monotone_zero_level h_zero_set_cover]
  exact w.2.2 _ h_zero_set_cover ⟨b, fun l => y.2 (e.superset.trans (orbit_monotone_irreducible_component_dimension_3 l))⟩ (conjugate_sandwich_eq_id c v w.2.1 b y2)

omit c n1 n relation_monotone_zero_level in
theorem block_to_move_alt : group_action_implication := fun n1 A G _ a Λ X 𝓕 𝓕' is_toric_image_set nullstellensatz_hyp c n s1 s2 cancellation_mod_three => by
  have relation_monotone_zero_level := fun {W} (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) => quotient_dim_preserved c.cl n1 n c.act c.box_projection_property (fun S u γ _ => s1 S u γ) s2 cancellation_mod_three w
  refine ⟨fun V v => le_trans (encard_le_encard fun W => bounded_of_succ c n1 n relation_monotone_zero_level v) (encard_image_le (theta_image_set a ⊤) _), fun b => ?_⟩
  have := c.fin
  have := Fintype.ofFinite (Set (G ⧸ Λ) × (G ⧸ Λ))
  choose! rep r1 r2 using fun W (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕' W) => exists_preimage_under_gamma c.cl n1 n c.act c.box_projection_property w
  refine ⟨Fintype.card (Set (G ⧸ Λ) × (G ⧸ Λ)) * b, fun 𝒦 k V v => ?_⟩
  have m : ∀ s : Set (G ⧸ Λ), idx_2 a V s ∈ 𝒦 := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [idx_2, biInter_empty, inter_univ]
    | insert _ _ ih => rw [idx_2, biInter_insert, inter_left_comm]; exact (k _ ((k V v).2.1 _)).2.2.1 _ ih
  refine finsupp_of_tuple (S := fun i : Set (G ⧸ Λ) × (G ⧸ Λ) => (fun W => drop_prefix_x a (rep W) i.2) '' {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕' nullstellensatz_hyp (theta_image_set a ⊤ (idx_2 a V i.1)) W})
    (fun i => (encard_image_le _ _).trans (k _ (m i.1)).2.2.2) fun W w => ?_
  obtain ⟨q, e⟩ := joint_condition_transfer c n1 n w.1 (r1 _ (c.sub_2 w.1)) (r2 _ (c.sub_2 w.1))
  exact ⟨(_, q), _, up c n1 n relation_monotone_zero_level (k V v).1 (k _ (m _)).1 w, e⟩

end almost_complex_lattice_automorphic.derivation_basis_structure.automorphic_torus_weight
