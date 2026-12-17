module

public import Proofs.tensor_complexity_fisher_info
import Proofs.strongly_separating_width
import Proofs.measurable_selection_schedule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B : Type} [Fintype B] [DecidableEq B]

structure mesh_data (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [h_bounded_weight_finite : Fintype A]
  [decidable_eq_a : DecidableEq A]
  [h_fintype_5 : Fintype C]
  [h_decidable_eq : DecidableEq C]
  [h_fintype_3 : Fintype J]
  [h_decidable_eq_3 : DecidableEq J]
  node : A → B
  pos : A → euclidean_plane
  mesh_data_map : A → Option C
  map_c_to_b : C → B
  a1_2 : J → A
  index_map_4 : J → C
  single_element_monomial : J → euclidean_plane
  γ : J → ℝ
  pt : B → Bool

attribute [instance] mesh_data.h_bounded_weight_finite mesh_data.decidable_eq_a mesh_data.h_fintype_5 mesh_data.h_decidable_eq mesh_data.h_fintype_3 mesh_data.h_decidable_eq_3

namespace mesh_data
variable (D : mesh_data B)

def node_image (b : B) : Set euclidean_plane := node_preimage_positions D.node D.pos b
def edge_node (j : D.J) : B := D.node (D.a1_2 j)
def edge_length (j : D.J) : ℝ := dist (D.pos (D.a1_2 j)) (D.single_element_monomial j)
def cell_weight (i : D.C) : ℝ := ∑ j with D.index_map_4 j = i, D.γ j
def edge_point (j : D.J) (t : ℝ) : euclidean_plane := AffineMap.lineMap (D.pos (D.a1_2 j)) (D.single_element_monomial j) t
def modified_node_set (t : D.J → ℝ) (b : B) : Set euclidean_plane :=
  D.pos '' {a | D.node a = b ∧ D.mesh_data_map a = none} ∪ (fun j => D.edge_point j (t j)) '' {j | D.edge_node j = b}
def epsilon_index (i : D.C) : Set euclidean_plane :=
  D.pos '' {a | D.node a = D.map_c_to_b i ∧ D.mesh_data_map a ≠ some i} ∪ D.single_element_monomial '' {j | D.index_map_4 j = i}
def master_structure (a : D.A) : Prop := D.mesh_data_map a ≠ none ∨ D.pt (D.node a) = true

structure good_function_structure_probabilistic_independence_bounds (ε γ₀ : ℝ) : Prop where
  surjective_cover : Function.Surjective D.node
  node_eq_index : ∀ a i, D.mesh_data_map a = some i → D.node a = D.map_c_to_b i
  mesh_consistency : ∀ j, D.mesh_data_map (D.a1_2 j) = some (D.index_map_4 j)
  pt_is_false : ∀ i, D.pt (D.map_c_to_b i) = false
  c0_maps_to_zero : ∀ b, D.pt b = true → mean_width (D.node_image b) = 0
  indexed_values_in_set : ∀ j, D.single_element_monomial j ∈ convexHull ℝ (D.node_image (D.edge_node j))
  second_component_nonempty : ∀ j, 0 < D.edge_length j
  gamma_nonneg : ∀ j, 0 ≤ D.γ j
  h_cell_weight : ∀ i, γ₀ ≤ D.cell_weight i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    mean_width (D.node_image b) - ∑ j with D.edge_node j = b, t j * D.γ j ≤ mean_width (D.modified_node_set t b)
  rem : ∀ i, mean_width (D.epsilon_index i) ≤ mean_width (D.node_image (D.map_c_to_b i)) - D.cell_weight i
  small : ∑ i, mean_width (D.pos '' {a | D.mesh_data_map a = some i}) ≤ ε
  lifted_weighted_sum : ∀ b, (∃ a, D.node a = b ∧ D.master_structure a) ∧ mean_width (D.node_image b) - ε ≤ mean_width (D.pos '' {a | D.node a = b ∧ D.master_structure a})

end mesh_data

section section_name_16
open family_separation_width
variable {K : B → Set euclidean_plane} {ε r γ₀ : ℝ} {P : B → Finset euclidean_plane}

private theorem exists_ball_assignment (hC : family_separation_data K ε P r γ₀) (V : B → Finset euclidean_plane) :
    ∃ mesh_data_map : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, mesh_data_map a = some i ↔ a.1 = i.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i.2 : euclidean_plane) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i.2 : euclidean_plane) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i.2 : euclidean_plane) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i'.2 : euclidean_plane) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra kernel_nonzero
      have h_integrable_9 := hC.union_translated_tiles b p' hp' p hp fun hpp => kernel_nonzero (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : euclidean_plane), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem exists_good_tuple (hC : family_separation_data K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset euclidean_plane) (kernel_nonzero : ∀ b, (V b).Nonempty) (prime_lift : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set euclidean_plane) ⊆ K b)
    (h_move_eq_2 : ∀ b, mean_width (K b) - γ₀ ≤ mean_width (V b)) (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : mesh_data B, D.good_function_structure_probabilistic_independence_bounds ε γ₀ ∧ ∀ b, D.node_image b = V b := by
  classical
  obtain ⟨mesh_data_map, hcap⟩ := exists_ball_assignment hC V
  let pos : (Σ b, V b) → euclidean_plane := fun a => a.2
  have pos_in_k : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have h_dual_result_2 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have h_normal_form : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (kernel_nonzero b).choose_spec⟩, rfl⟩
  have outward_set_mem_iff : ∀ (i : Σ b, P b) a, a ∈ outward_set Sigma.fst mesh_data_map Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : euclidean_plane) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => exists_schedule_for_finite_set pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (h_normal_form b)
  choose x hx using fun i : Σ b, P b => exists_schedule_for_finite_set pos (Set.toFinite (outward_set Sigma.fst mesh_data_map Sigma.fst i)) <|
    let ⟨q, hq, h_valuation_nonneg_2⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (outward_set_mem_iff _ _).2 ⟨rfl, h_valuation_nonneg_2⟩⟩
  have hM : ValidStructure Sigma.fst pos mesh_data_map Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.finite_2 (node := Sigma.fst) (mesh_data_map := mesh_data_map) (map_c_to_b := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst mesh_data_map Sigma.fst)
  let D : mesh_data B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst mesh_data_map Sigma.fst, node := Sigma.fst, pos := pos,
      mesh_data_map := mesh_data_map, map_c_to_b := Sigma.fst, a1_2 := Pair.a1_2, index_map_4 := Pair.idx_2, single_element_monomial := fun j => pos j.a2_2,
      γ := fun j => j.masked_perturbed_ratio_flat_main_constructions pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.cell_weight i = mean_width (D.node_image i.1) - mean_width (pos '' outward_set Sigma.fst mesh_data_map Sigma.fst i) := hM.fiber_sum_reindexing_2
  have existence_special_eigenvector : ∀ b, (K b).Subsingleton → mean_width (D.node_image b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := kernel_nonzero b
    have hsub : (V b : Set euclidean_plane).Subsingleton := hb.anti (hVK b)
    exact (congrArg mean_width ((h_dual_result_2 b).trans (hsub.eq_singleton_of_mem hq))).trans (diameter_singleton_zero q)
  have h_norm_bound_19 : ∀ b p (hp : p ∈ P b), D.master_structure ⟨b, p, prime_lift b hp⟩ := fun b p hp => Or.inl <| by
    have : mesh_data_map ⟨b, p, prime_lift b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨h_normal_form, hM.node_eq_index, Pair.parent_eq, fun i => ?_, fun b hb => existence_special_eigenvector b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.pair_integral_nonneg, fun i => ?_, fun t _ b => hM.valuation_eventually_max t b, fun i => ?_, ?_,
    fun b => ?_⟩, h_dual_result_2⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.a2_2, j.mem_outward_set.1.trans (hM.node_eq_label j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((outward_set_mem_iff _ _).1 j.mem_outward_set).2 ?_
    exact (show pos j.a1_2 = pos j.a2_2 from heq) ▸ ((hcap _ _).1 j.parent_eq).2
  ·
    have h_prod_bound : mean_width (pos '' outward_set Sigma.fst mesh_data_map Sigma.fst i) ≤ mean_width (K i.1 \ Metric.ball i.2 r) := by
      refine diameter_monotone ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((outward_set_mem_iff _ _).1 ha).1 ▸ pos_in_k a, ((outward_set_mem_iff _ _).1 ha).2⟩
    have hV : mean_width (D.node_image i.1) = mean_width (V i.1) := congrArg mean_width (h_dual_result_2 i.1)
    linarith [hγ i, hC.distance_p1X_2L i.1 i.2 i.2.2, h_move_eq_2 i.1]
  ·
    have h_prod_bound : D.epsilon_index i = pos '' outward_set Sigma.fst mesh_data_map Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.a2_2, j.mem_outward_set, rfl⟩
    rw [h_prod_bound, hγ, sub_sub_cancel]
  ·
    have h_mean_width_bound : ∀ i : Σ b, P b, mean_width (pos '' {a | mesh_data_map a = some i}) ≤ Real.pi * r := fun i => by
      have h := diameter_approx_bound_indexed_norm_entropy_fiber_2 (K := pos '' {a | mesh_data_map a = some i}) (K' := {(i.2 : euclidean_plane)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [diameter_singleton_zero, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => h_mean_width_bound i).trans ?_
    simpa using hC.small
  ·
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.master_structure a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := h_normal_form b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [existence_special_eigenvector _ hb, diameter_nonneg_indexed_norm_entropy_fiber homogeneous_poly_eval_bound_galois_valuation_analytic_structure]⟩
    · obtain ⟨⟨p, hp⟩, term_fmemnl⟩ := hC.full b hb
      have h1 : mean_width (D.node_image b) ≤ mean_width (K b) := diameter_monotone ((h_dual_result_2 b).subset.trans (hVK b)) (hK b)
      have h2 : mean_width (P b) ≤ mean_width (pos '' {a | a.1 = b ∧ D.master_structure a}) :=
        diameter_monotone (fun q hq => ⟨⟨b, q, prime_lift b hq⟩, ⟨rfl, h_norm_bound_19 b q hq⟩, rfl⟩) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      exact ⟨⟨_, rfl, h_norm_bound_19 b p hp⟩, by linarith⟩

end section_name_16

theorem compact_convex_discrete_approximation (K : B → Set euclidean_plane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset euclidean_plane, (∀ b, (S b : Set euclidean_plane) ⊆ K b) →
      ∃ D : mesh_data B, D.good_function_structure_probabilistic_independence_bounds ε γ₀ ∧ ∀ b, (S b : Set euclidean_plane) ⊆ D.node_image b ∧ D.node_image b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := family_separation_width.existence_family_separation_data K hK' hε
  refine ⟨γ₀, hC.gamma_pos_x, fun S hS => ?_⟩
  choose V kernel_nonzero h_surj_9 prime_lift hVK h_move_eq_2 hout using hC.extend_separation_to_superset hK' S hS
  obtain ⟨D, hD, h_dual_result_2⟩ := exists_good_tuple hC hε (fun b => (hK b).2.1.isBounded) V kernel_nonzero prime_lift hVK h_move_eq_2 hout
  exact ⟨D, hD, fun b => h_dual_result_2 b ▸ ⟨coe_subset.2 (h_surj_9 b), hVK b⟩⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
