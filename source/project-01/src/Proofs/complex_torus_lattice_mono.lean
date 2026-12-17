import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open Matrix Module
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)
open Fintype (card)

structure proof_dependency_graph : Prop where
  main_result_block_matrix_equivalence : elliptic_torsion_conjecture
  main_theorem_assembly_4 : positive_definite_transfer
  avg : projection_scalar_bound
  key : derivation_spanning_property
  main_result_4_2 : pairwise_condition_transfer
  from_2 : self_product_condition
  tor : dimension_one_membership
  sub : subgroup_from_local_data
  mapped_sub : power_subgroup_lift
  iso : lattice_pair_bound
  ord : single_lattice_bound
  num : ackermann_growth_bounds_3
  numeral_result : order_bound_under_map
  G_is_well_defined : dual_lattice_covering_bound
  proj_comp_distrib : invariant_diagonal_intersection
  main_theorem_assembly_3 : core_implies_bound
  block_matrix_reindex_holds : lattice_join_preserves_property
  lattice_scaling_preserves_property_instance : lattice_scaling_preserves_property
  implies_2_2 : lattice_sublattice_and_power_closure
  main_theorem_duality : extended_data_nonempty

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : graded_system Γ ι} {L' : graded_system Γ κ}
  {X Y R h : ℕ} {k : field_structure_def} {r : lie_algebra_slice_axioms_bundle k →* Γ} {χ : Γ → modular_family_torsion} {Δ : Subgroup Γ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem choice_admissibility.mono {S : Set (Matrix κ ι ℤ)} (l : X ≤ Y) (s : choice_admissibility X S) : choice_admissibility Y S := fun _ m =>
  AddSubgroup.closure_mono (fun _ b => by exact ⟨b.1, fun i j => (b.2 i j).trans (Nat.cast_le.2 l)⟩) (s m)
theorem Order.mono {O : Subring (Matrix ι ι ℤ)} (l : X ≤ Y) (s : Order X O) : Order Y O :=
  ⟨s.1.mono l, s.2.imp fun _ => Exists.imp fun _ b => ⟨b.1, b.2.trans (Nat.cast_le.2 l)⟩⟩
theorem theta_structure_torus_fourier_theta_series.mono {x} (l : X ≤ Y) (s : theta_structure_torus_fourier_theta_series (ι := ι) X x) : theta_structure_torus_fourier_theta_series Y x :=
  ⟨s.1.mono l, fun i j => (s.2.1 i j).trans (Nat.cast_le.2 l), s.2.2.trans (Nat.cast_le.2 l)⟩
theorem normalization_structure.mono (l : X ≤ Y) (s : normalization_structure L Δ X) : normalization_structure L Δ Y := fun L₁ i =>
  (s L₁ i).imp fun _ b => ⟨b.1.trans l, b.2⟩
theorem conjugate_ring_condition.mono (l : X ≤ Y) : conjugate_ring_condition L Δ X → conjugate_ring_condition L Δ Y := fun ⟨γ, O, a, b⟩ => ⟨γ, O, a.mono l, b⟩
theorem full_hypotheses.mono {j : Matrix ι ι ℝ} (l : X ≤ Y) : full_hypotheses j X → full_hypotheses j Y := fun ⟨γ, j₁, E, a, b, c⟩ => ⟨γ, j₁, E, a, b, c.mono l⟩
theorem structure_sigma_decomposition_and_lattice.mono (l : X ≤ Y) (s : structure_sigma_decomposition_and_lattice L L' Δ X) : structure_sigma_decomposition_and_lattice L L' Δ Y := fun a =>
  let ⟨b, m, δ, c, d⟩ := s a; ⟨b, m, δ, c.trans l, d⟩
theorem full_data_structure_complex_torus_lattice.mono {c} (l : X ≤ Y) (p : full_data_structure_complex_torus_lattice L L' r c X) : full_data_structure_complex_torus_lattice L L' r c Y :=
  ⟨fun Δ => (p.ord Δ).mono l, p.main_theorem_assembly_3.mono l, fun Δ => (p.iso Δ).mono l, p.main_result_four_hypotheses.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n H s => let ⟨N, u, m, a, b, d⟩ := p.sub n H s; ⟨N, u, m, a, b.trans l, d⟩,
    fun n H s a b => p.from_2 n H s a (l.trans_lt b), fun n => (p.mapped_sub n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n => (p.tor n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩⟩
theorem hom_bottom_eq : Hom L L' ⊥ = Hom (.orthogonal_rep_trivial L.j) (.orthogonal_rep_trivial L'.j) ⊥ := by
  ext a
  refine and_congr Iff.rfl (iff_of_true ?_ ?_) <;> intro s m <;> rw [Subgroup.mem_bot.1 m, map_one, map_one] <;> simp
theorem isometry_condition_complex_torus_lattice.reindex_T (i : isometry_condition_complex_torus_lattice L L') : isometry_condition_complex_torus_lattice (L.reindex_T r) (L'.reindex_T r) :=
  let ⟨a, T, m, b⟩ := i; ⟨a, T, ⟨m.1, fun s _ => m.2 (r s) trivial⟩, b⟩
theorem Sc.mono {h'} (s : Sc h R) (l : h' ≤ h) : Sc h' R := ⟨s.1, fun _ a => s.2 _ (a.trans l)⟩

namespace proof_dependency_graph
variable (o : proof_dependency_graph) (s : Sc h R) (f : FiniteDimensional ℚ k)
include o s f

theorem index_type_constructor {L : graded_system (lie_algebra_slice_axioms_bundle k) ι} (l : 4 * card ι ≤ h) (m : nested_sum_type_x k L) :
    (∃ N ≤ power_sum_product_bound 18 R (finrank ℚ k), Proj (Hom (.orthogonal_rep_trivial L.j) (.orthogonal_rep_trivial L.j) ⊥) N) ∧ full_hypotheses L.j (power_sum_product_bound 25 R (finrank ℚ k)) := by
  obtain ⟨τ, a, b⟩ := o.main_theorem_duality k ι L m
  obtain ⟨γ, 𝔥, c, d, e⟩ := o.numeral_result _ R k τ (s.mono l) f a
  have q := (s.2 _ l).2.2
  have b' := (o.proj_comp_distrib ι _ R 0 τ _ s.1 q b a.1).1 γ
  have x : Core _ _ := ⟨c, o.G_is_well_defined _ R _ _ 𝔥 s.1 q d e⟩
  have y := o.num.1 9 16 17 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  obtain ⟨N, n₁, n₂, -⟩ := (o.proj_comp_distrib ι _ R _ _ _ s.1 q b' c.1).2 x
  exact ⟨⟨N, n₁.trans (o.num.1 4 17 18 R _ _ s.1 (by omega) (by omega) y), n₂⟩,
    (o.main_theorem_assembly_3 ι _ R _ _ _ (s.mono l) b' x).mono (o.num.1 24 17 25 R _ _ s.1 (by omega) (by omega) y)⟩

theorem int_valuation (l : 4 * card ι ≤ h) (g : good_basis_data k r χ L) (Δ) : normalization_structure L Δ (power_sum_product_bound 19 R (finrank ℚ k)) := fun L₁ i => by
  obtain ⟨N, a, b⟩ := (o.index_type_constructor s f l ((o.implies_2_2 k ι ι _).1 _ i.reindex_T g.restricted_product_implies_bounded_finite_field)).1
  obtain ⟨m, c, d⟩ := o.avg _ _ L₁ χ N Δ (((o.main_result_block_matrix_equivalence _ _ _ L₁ L).2.2.1 i).2.2 χ g.map_aeval_2) ((o.main_theorem_assembly_4 _ _ _ L₁ L).1 i g.nilpotent_ideal_membership)
    (hom_bottom_eq (L := L₁) (L' := L₁) ▸ b)
  have q := (s.2 _ l).2.2
  exact ⟨_, ((Nat.mul_le_mul_right N c).trans ((o.num.2.1 0 R N s.1).2.2 _ (by omega)).1).trans
    (o.num.1 1 18 19 R _ _ s.1 (by omega) (by omega) a), d⟩

omit s f in
theorem G_sum (g : good_basis_data k r χ L) (g' : good_basis_data k r χ L') (n : compatible_tau_lie L L') (n' : compatible_tau_lie L' L) : good_basis_data k r χ (L.G_sum L') :=
  let ⟨E, e⟩ := g.map_aeval_2; let ⟨E', e'⟩ := g'.map_aeval_2
  ⟨⟨_, (o.main_result_block_matrix_equivalence _ _ _ L L').2.2.2.2 χ E E' e e'⟩, (o.main_theorem_assembly_4 _ _ _ L L').2.1 g.nilpotent_ideal_membership n n' g'.nilpotent_ideal_membership, o.block_matrix_reindex_holds k ι κ _ _ g.restricted_product_implies_bounded_finite_field g'.restricted_product_implies_bounded_finite_field⟩

theorem sub_lattice_existence_at_degree_twenty (l : 8 * card ι ≤ h) (g : good_basis_data k r χ L) : Sub L (power_sum_product_bound 20 R (finrank ℚ k)) := o.sub _ _ L _ fun L₁ i => by
  have q := (s.2 _ l).2.2
  have a := o.int_valuation s f (by rw [Fintype.card_sum]; omega) (o.G_sum g g g.nilpotent_ideal_membership g.nilpotent_ideal_membership) ⊤
  have b := (o.main_result_block_matrix_equivalence _ _ _ L L).2.2.2.1 L L₁ (o.main_result_block_matrix_equivalence _ _ _ L L).2.1 i
  exact (o.iso _ _ _ L L₁ R _ χ ⊤ s.1 (by omega) g.map_aeval_2 (((o.main_result_block_matrix_equivalence _ _ _ L₁ L).2.2.1 i).2.2 χ g.map_aeval_2)
    fun L₂ c => a L₂ (((o.main_result_block_matrix_equivalence _ _ _ _ _).2.2.1 b).2.1 L₂ c)).mono (o.num.1 16 19 20 R _ _ s.1 (by omega) (by omega) le_rfl)

end proof_dependency_graph

theorem elliptic_curve_existence_result (o : proof_dependency_graph) : bounded_isomorphism_conjecture := by
  intro Γ ι κ _ _ _ _ _ L L' g R k r c χ l l' s f hc G G' n n'
  have q := (s.2 _ le_rfl).2.2
  have up : ∀ a < 59, power_sum_product_bound a R (finrank ℚ k) ≤ power_sum_product_bound 60 R (finrank ℚ k) := fun a b =>
    o.num.1 a 0 60 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1
  have u := o.num.1 16 19 60 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  have e : 16 * g ≤ 32 * (g + 1) ^ 2 ∧ 8 * (card ι * card ι) ≤ 32 * (g + 1) ^ 2 := by
    have := Nat.mul_le_mul l l
    constructor <;> nlinarith
  have two := o.int_valuation s f (by rw [Fintype.card_sum]; omega) (o.G_sum G G' n n')
  have pointwise_subset_of_family_eq : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {M : graded_system Γ μ}, Sub M (power_sum_product_bound 20 R (finrank ℚ k)) →
      Sub M (power_sum_product_bound 60 R (finrank ℚ k)) := fun p n H s =>
    let ⟨N, u, m, a, b, d⟩ := p n H s; ⟨N, u, m, a, b.trans (up _ (by omega)), d⟩
  have primrec_list_int_get := (o.main_theorem_assembly_4 _ _ _ L L).2.2 ι
  refine ⟨fun Δ => (o.ord _ _ L R _ χ Δ s.1 (by omega) G.map_aeval_2 (o.int_valuation s f (by omega) G Δ)).mono u,
    (o.index_type_constructor s f (by omega) G.restricted_product_implies_bounded_finite_field).2.mono (up _ (by omega)),
    fun Δ => (o.iso _ _ _ L L' R _ χ Δ s.1 (by omega) G.map_aeval_2 G'.map_aeval_2 (two Δ)).mono u,
    o.main_result_4_2 _ _ _ L L' χ _ G.map_aeval_2 G'.map_aeval_2 (o.key _ _ _ _ _ ((two ⊤).mono (up _ (by omega)))),
    pointwise_subset_of_family_eq (o.sub_lattice_existence_at_degree_twenty s f (by omega) G), o.from_2 _ _ L χ _ G.map_aeval_2 (o.key _ _ _ _ _ ((o.int_valuation s f
      (by rw [Fintype.card_sum]; omega) (o.G_sum G G G.nilpotent_ideal_membership G.nilpotent_ideal_membership) ⊤).mono (up _ (by omega)))),
    o.mapped_sub _ _ L _ (pointwise_subset_of_family_eq (o.sub_lattice_existence_at_degree_twenty s f (by rw [Fintype.card_prod]; exact e.2)
      ⟨primrec_list_int_get.2 χ G.map_aeval_2, primrec_list_int_get.1 G.nilpotent_ideal_membership, (o.implies_2_2 k ι ι _).2 G.restricted_product_implies_bounded_finite_field⟩)),
    o.tor _ _ _ c _ G.map_aeval_2.choose_spec.1 (o.key _ _ _ _ _ fun L₁ i => ?_)⟩
  obtain ⟨N, a, b⟩ := (o.index_type_constructor s f (by rw [Fintype.card_sum]; omega)
    ((o.implies_2_2 k _ _ _).1 L₁ i (o.block_matrix_reindex_holds k ι ι _ _ G.restricted_product_implies_bounded_finite_field (o.lattice_scaling_preserves_property_instance k ι _ c hc G.restricted_product_implies_bounded_finite_field)))).1
  exact ⟨N, a.trans (up _ (by omega)), hom_bottom_eq (L := L₁) (L' := L₁) ▸ b⟩

end complex_torus_lattice
