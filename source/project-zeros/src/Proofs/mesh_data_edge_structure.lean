module

public import Proofs.tensor_complexity_fisher_info
import Proofs.convex_measure_approximation
import Proofs.measurable_selection_pairs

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
  [h_fintype_4 : Fintype C]
  [h_decidable_eq : DecidableEq C]
  [h_fintype_3 : Fintype J]
  [h_decidable_eq_3 : DecidableEq J]
  node : A → B
  pos : A → euclidean_plane
  mesh_data_map : A → Option C
  map_c_to_b : C → B
  a1_2 : J → A
  index_map_2 : J → C
  single_element_monomial : J → euclidean_plane
  γ : J → ℝ
  pt : B → Bool

attribute [instance] mesh_data.h_bounded_weight_finite mesh_data.decidable_eq_a mesh_data.h_fintype_4 mesh_data.h_decidable_eq mesh_data.h_fintype_3 mesh_data.h_decidable_eq_3

namespace mesh_data
variable (D : mesh_data B)

def node_image (b : B) : Set euclidean_plane := node_preimage_positions D.node D.pos b
def edge_node (j : D.J) : B := D.node (D.a1_2 j)
def edge_length (j : D.J) : ℝ := dist (D.pos (D.a1_2 j)) (D.single_element_monomial j)
def cell_weight (i : D.C) : ℝ := ∑ j with D.index_map_2 j = i, D.γ j
def edge_point (j : D.J) (t : ℝ) : euclidean_plane := AffineMap.lineMap (D.pos (D.a1_2 j)) (D.single_element_monomial j) t
def modified_node_set (t : D.J → ℝ) (b : B) : Set euclidean_plane :=
  D.pos '' {a | D.node a = b ∧ D.mesh_data_map a = none} ∪ (fun j => D.edge_point j (t j)) '' {j | D.edge_node j = b}
def shift_erase (i : D.C) : Set euclidean_plane :=
  D.pos '' {a | D.node a = D.map_c_to_b i ∧ D.mesh_data_map a ≠ some i} ∪ D.single_element_monomial '' {j | D.index_map_2 j = i}
def is_active_vertex (a : D.A) : Prop := D.mesh_data_map a ≠ none ∨ D.pt (D.node a) = true

structure good_function_structure_probabilistic_independence_bounds (ε γ₀ : ℝ) : Prop where
  curry_factorizes_through_a : Function.Surjective D.node
  node_eq_index : ∀ a i, D.mesh_data_map a = some i → D.node a = D.map_c_to_b i
  mesh_consistency : ∀ j, D.mesh_data_map (D.a1_2 j) = some (D.index_map_2 j)
  pt_is_false : ∀ i, D.pt (D.map_c_to_b i) = false
  c0_maps_to_zero : ∀ b, D.pt b = true → mean_width (D.node_image b) = 0
  weight_in_R : ∀ j, D.single_element_monomial j ∈ convexHull ℝ (D.node_image (D.edge_node j))
  second_component_nonempty : ∀ j, 0 < D.edge_length j
  gamma_nonneg_2 : ∀ j, 0 ≤ D.γ j
  h_cell_weight : ∀ i, γ₀ ≤ D.cell_weight i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    mean_width (D.node_image b) - ∑ j with D.edge_node j = b, t j * D.γ j ≤ mean_width (D.modified_node_set t b)
  rem : ∀ i, mean_width (D.shift_erase i) ≤ mean_width (D.node_image (D.map_c_to_b i)) - D.cell_weight i
  small : ∑ i, mean_width (D.pos '' {a | D.mesh_data_map a = some i}) ≤ ε
  composed_evaluation : ∀ b, (∃ a, D.node a = b ∧ D.is_active_vertex a) ∧
    mean_width (D.node_image b) - ε ≤ mean_width (D.pos '' {a | D.node a = b ∧ D.is_active_vertex a})

end mesh_data

section section_name_8
open family_separation_width
variable {K : B → Set euclidean_plane} {ε r γ₀ : ℝ} {P : B → Finset euclidean_plane}

private theorem exists_ball_membership_map (hC : family_separation_data K ε P r γ₀) (V : B → Finset euclidean_plane) :
    ∃ mesh_data_map : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, mesh_data_map a = some i ↔ a.1 = i.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i.2 : euclidean_plane) r := by
  classical
  have uniq : ∀ (a : Σ b, V b) (i i' : Σ b, P b),
      a.1 = i.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i.2 : euclidean_plane) r →
      a.1 = i'.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i'.2 : euclidean_plane) r → i = i' := by
    rintro ⟨b, v⟩ ⟨c, p, hp⟩ ⟨c', q, hq⟩ ⟨rfl, h⟩ ⟨rfl, h'⟩
    rw [Metric.mem_ball] at h h'
    by_contra kernel_nonzero_2
    have hpq : p ≠ q := fun e => kernel_nonzero_2 (by subst e; rfl)
    linarith [hC.reduced_matrix_construction _ p hp q hq hpq, dist_triangle_left p q (v : euclidean_plane)]
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i.2 : euclidean_plane) r
    then some h.choose else none, fun a i => ?_⟩
  dsimp only
  by_cases h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : euclidean_plane) ∈ Metric.ball (i.2 : euclidean_plane) r
  · rw [dif_pos h, Option.some_inj]
    exact ⟨fun e => (by subst e; exact h.choose_spec), fun hi => uniq a _ _ h.choose_spec hi⟩
  · rw [dif_neg h]
    exact ⟨fun e => (nomatch e), fun hi => (h ⟨i, hi⟩).elim⟩

private theorem dense_nonempty (hC : family_separation_data K ε P r γ₀) (hε : 0 < ε)
    (hK : ∀ b, Bornology.IsBounded (K b)) (V : B → Finset euclidean_plane) (kernel_nonzero_2 : ∀ b, (V b).Nonempty)
    (prime_lift : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set euclidean_plane) ⊆ K b)
    (h_move_eq_2 : ∀ b, mean_width (K b) - γ₀ ≤ mean_width (V b))
    (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : mesh_data B, D.good_function_structure_probabilistic_independence_bounds ε γ₀ ∧ ∀ b, D.node_image b = V b := by
  classical
  obtain ⟨mesh_data_map, hcap⟩ := exists_ball_membership_map hC V
  let pos : (Σ b, V b) → euclidean_plane := fun a => a.2
  have h_dual_result : ∀ b, pos '' {a | a.1 = b} = V b := fun b => by
    ext q
    refine ⟨?_, fun hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩⟩
    rintro ⟨⟨c, v, boolean_component_weight⟩, rfl, rfl⟩
    exact boolean_component_weight
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ T, Bornology.IsBounded (pos '' T) := fun T => ((Set.toFinite T).image _).isBounded
  have extended_node_to_base : ∀ b, {a : Σ b, V b | a.1 = b}.Nonempty := fun b =>
    let ⟨v, boolean_component_weight⟩ := kernel_nonzero_2 b; ⟨⟨b, v, boolean_component_weight⟩, rfl⟩
  have h_norm_bound_56 : ∀ b, ∀ p (hp : p ∈ P b), mesh_data_map ⟨b, p, prime_lift b hp⟩ ≠ none := fun b p hp => by
    rw [(hcap _ ⟨b, p, hp⟩).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩]
    exact Option.some_ne_none _
  have ideal_exclusion_hypothesis : ∀ i : Σ b, P b, (outward_set Sigma.fst mesh_data_map Sigma.fst i).Nonempty := fun i => by
    obtain ⟨q, hq, hqr⟩ := hout i.1 i.2 i.2.2
    exact ⟨⟨i.1, q, hq⟩, rfl, fun h => hqr ((hcap _ _).1 h).2⟩
  choose k hk using fun b => finite_set_has_element pos (Set.toFinite _) (extended_node_to_base b)
  choose x hx using fun i => finite_set_has_element pos (Set.toFinite _) (ideal_exclusion_hypothesis i)
  have hM : pair_structure_family_separation_width Sigma.fst pos mesh_data_map Sigma.fst k x :=
    ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  letI : Fintype (Pair (Sigma.fst : (Σ b, V b) → B) mesh_data_map Sigma.fst) :=
    @Fintype.ofFinite _ Pair.pair_finite_instance
  refine ⟨{
      A := (Σ b, V b), C := (Σ b, P b), J := Pair (Sigma.fst : (Σ b, V b) → B) mesh_data_map Sigma.fst,
      node := Sigma.fst, pos := pos, mesh_data_map := mesh_data_map, map_c_to_b := Sigma.fst, a1_2 := Pair.a1_2,
      index_map_2 := Pair.idx_2, single_element_monomial := fun j => pos j.a2_2, γ := fun j => j.action_2 pos k x,
      pt := fun b => decide (K b).Subsingleton },
    ⟨fun b => extended_node_to_base b, fun a i h => ((hcap a i).1 h).1, fun j => j.parent_eq, fun i =>
      decide_eq_false fun hs => Finset.ne_empty_of_mem i.2.2 (hC.point _ hs), fun b hb => ?_,
      fun j => subset_convexHull ℝ _ ⟨j.a2_2, j.mem_outward_set.1.trans (hM.pair_node_eq_child j).symm, rfl⟩, fun j => ?_,
      fun j => hM.integrand_nonneg j, fun i => ?_, fun t _ b => hM.integral_step_def t b, fun i => ?_, ?_,
      fun b => ?_⟩, fun b => h_dual_result b⟩
  · obtain ⟨v, boolean_component_weight⟩ := kernel_nonzero_2 b
    dsimp only [mesh_data.node_image, node_preimage_positions]
    rw [h_dual_result, ((of_decide_eq_true hb).anti (hVK b)).eq_singleton_of_mem boolean_component_weight, singleton_zero_2]
  · refine dist_pos.2 fun he => j.mem_outward_set.2 ((hcap _ _).2 ⟨j.mem_outward_set.1, ?_⟩)
    rw [← show (j.a1_2.2 : euclidean_plane) = j.a2_2.2 from he]
    exact ((hcap _ _).1 j.parent_eq).2
  · dsimp only [mesh_data.cell_weight]
    rw [hM.pi_finset_product_sums_to_one i, h_dual_result]
    refine le_trans ?_ (sub_le_sub_left (mono_indexed_norm_entropy_fiber_3 ?_
      ((hK i.1).subset (Set.diff_subset (t := Metric.ball (i.2 : euclidean_plane) r)))) _)
    · linarith [h_move_eq_2 i.1, hC.distance_p1X_2L i.1 i.2 i.2.2]
    · rintro _ ⟨⟨c, v, boolean_component_weight⟩, ⟨rfl, hc⟩, rfl⟩
      exact ⟨hVK _ boolean_component_weight, fun hb => hc ((hcap _ _).2 ⟨rfl, hb⟩)⟩
  · dsimp only [mesh_data.shift_erase, mesh_data.node_image, mesh_data.cell_weight, node_preimage_positions]
    rw [hM.pi_finset_product_sums_to_one i, sub_sub_cancel]
    refine (congrArg mean_width (Set.union_eq_left.2 ?_)).le
    rintro _ ⟨j, rfl, rfl⟩
    exact ⟨j.a2_2, j.mem_outward_set, rfl⟩
  · refine (Finset.sum_le_sum (g := fun _ => Real.pi * r) fun i _ => ?_).trans
      (le_of_eq_of_le ?_ hC.small)
    · refine (diameter_approx_bound_indexed_norm_entropy_fiber_3 (Bornology.isBounded_singleton (x := (i.2 : euclidean_plane))) hC.r_pos.le
        ?_).trans (by rw [singleton_zero_2, zero_add])
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_sum]
  · dsimp only [mesh_data.node_image, node_preimage_positions]
    rw [h_dual_result]
    by_cases hs : (K b).Subsingleton
    · obtain ⟨a, ha⟩ := extended_node_to_base b
      obtain ⟨v, boolean_component_weight⟩ := kernel_nonzero_2 b
      refine ⟨⟨a, ha, Or.inr (decide_eq_true (by subst ha; exact hs))⟩, ?_⟩
      rw [(hs.anti (hVK b)).eq_singleton_of_mem boolean_component_weight, singleton_zero_2]
      exact le_trans (by linarith) (nonneg_indexed_norm_entropy_fiber_3 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _))
    · obtain ⟨⟨p, hp⟩, term_dcreeo⟩ := hC.full b hs
      refine ⟨⟨⟨b, p, prime_lift b hp⟩, rfl, Or.inl (h_norm_bound_56 b p hp)⟩,
        le_trans ?_ (mono_indexed_norm_entropy_fiber_3 (K := P b) (fun q hq => ?_) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _))⟩
      · linarith [mono_indexed_norm_entropy_fiber_3 (hVK b) (hK b)]
      · exact ⟨⟨b, q, prime_lift b hq⟩, ⟨rfl, Or.inl (h_norm_bound_56 b q hq)⟩, rfl⟩

end section_name_8

theorem exists_gamma_zero_decomposition (K : B → Set euclidean_plane)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset euclidean_plane, (∀ b, (S b : Set euclidean_plane) ⊆ K b) →
      ∃ D : mesh_data B, D.good_function_structure_probabilistic_independence_bounds ε γ₀ ∧ ∀ b, (S b : Set euclidean_plane) ⊆ D.node_image b ∧ D.node_image b ⊆ K b := by
  classical
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := family_separation_width.fiberwise_compact_approximation K hK' hε
  refine ⟨γ₀, hC.gamma_pos_x, fun S hS => ?_⟩
  choose V kernel_nonzero_2 h_surj_9 prime_lift hVK h_move_eq_2 hout using hC.fiberwise_approximation_enrichment hK' S hS
  obtain ⟨D, hD, boolean_component_weight⟩ :=
    dense_nonempty hC hε (fun b => (hK b).2.1.isBounded) V kernel_nonzero_2 prime_lift hVK h_move_eq_2 hout
  exact ⟨D, hD, fun b => by rw [boolean_component_weight]; exact ⟨Finset.coe_subset.2 (h_surj_9 b), hVK b⟩⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
