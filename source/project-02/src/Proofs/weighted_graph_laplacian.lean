import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace weighted_graph_laplacian_2

variable {L : Type} [Field L] (S : galois_frame_structure L) (w : S.dependent_pair_type → ℚ)

theorem neighbor_preserves_edge_set {β : S.dependent_pair_type} (h : β ∈ S.count_in_N) : S.H_dominates_image β ∈ S.count_in_N := by
  simp only [galois_frame_structure.count_in_N, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.involution_is_identity]
  exact fun e => h e.symm

def weighted_graph_laplacian : (S.ι → ℚ) →ₗ[ℚ] (S.ι → ℚ) where
  toFun h i := ∑ β ∈ S.count_in_N with β.1 = i, w β * (h β.1 - h (S.H_dominates_image β).1)
  map_add' h g := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  map_smul' c h := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

def step_integral : (S.ι → ℚ) →ₗ[ℚ] ℚ where
  toFun e := ∑ i, e i
  map_add' e f := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum]

theorem weighted_graph_laplacian_apply (h : S.ι → ℚ) (i : S.ι) :
    weighted_graph_laplacian S w h i = ∑ β ∈ S.count_in_N with β.1 = i, w β * (h β.1 - h (S.H_dominates_image β).1) := rfl

theorem laplacian_range_in_sum_kernel (hw : ∀ β ∈ S.count_in_N, 0 < w β ∧ w (S.H_dominates_image β) = w β) :
    LinearMap.range (weighted_graph_laplacian S w) ≤ LinearMap.ker (step_integral S) := by
  rintro _ ⟨h, rfl⟩
  show ∑ i, weighted_graph_laplacian S w h i = 0
  simp only [weighted_graph_laplacian_apply]
  rw [Finset.sum_fiberwise S.count_in_N (fun β => β.1) (fun β => w β * (h β.1 - h (S.H_dominates_image β).1))]
  have hs : ∑ β ∈ S.count_in_N, w β * h (S.H_dominates_image β).1 = ∑ β ∈ S.count_in_N, w β * h β.1 :=
    Finset.sum_nbij' S.H_dominates_image S.H_dominates_image (fun β hβ => neighbor_preserves_edge_set S hβ) (fun β hβ => neighbor_preserves_edge_set S hβ)
      (fun β _ => S.involution_is_identity β) (fun β _ => S.involution_is_identity β)
      (fun β hβ => by rw [(hw β hβ).2])
  simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]

theorem laplacian_kernel_constant (hc : S.group_action_transitive) (hw : ∀ β ∈ S.count_in_N, 0 < w β ∧ w (S.H_dominates_image β) = w β)
    {h : S.ι → ℚ} (hh : weighted_graph_laplacian S w h = 0) (i j : S.ι) : h i = h j := by
  have := S.pos
  obtain ⟨m, hm⟩ := Finite.exists_max h
  have key : {i | h i = h m} = Set.univ := by
    refine hc _ ⟨m, rfl⟩ fun β hβ => ?_
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    by_cases hn : β ∈ S.count_in_N
    · have h0 := congrFun hh β.1
      rw [weighted_graph_laplacian_apply, Pi.zero_apply] at h0
      have hnn : ∀ b ∈ S.count_in_N.filter (fun b => b.1 = β.1),
          0 ≤ w b * (h b.1 - h (S.H_dominates_image b).1) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        refine mul_nonneg (hw b hb.1).1.le ?_
        rw [hb.2, hβ]
        linarith [hm (S.H_dominates_image b).1]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 β (Finset.mem_filter.2 ⟨hn, rfl⟩)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hw β hn).1.ne'
      · linarith
    · have ho : S.H_dominates_image β = β := by
        by_contra kernel_nonzero
        exact hn (by simp [galois_frame_structure.count_in_N, kernel_nonzero])
      rw [ho]
      exact hβ
  have hi : i ∈ {i | h i = h m} := key ▸ Set.mem_univ i
  have hj : j ∈ {i | h i = h m} := key ▸ Set.mem_univ j
  exact hi.trans hj.symm

theorem laplacian_kernel_finrank_le_one (hc : S.group_action_transitive) (hw : ∀ β ∈ S.count_in_N, 0 < w β ∧ w (S.H_dominates_image β) = w β) :
    Module.finrank ℚ (LinearMap.ker (weighted_graph_laplacian S w)) ≤ 1 := by
  obtain ⟨i0⟩ := S.pos
  have kernel_nonzero : (fun _ : S.ι => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e i0)
  have hle : LinearMap.ker (weighted_graph_laplacian S w) ≤ Submodule.span ℚ {fun _ : S.ι => (1 : ℚ)} := by
    intro h hh
    rw [Submodule.mem_span_singleton]
    refine ⟨h i0, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact laplacian_kernel_constant S w hc hw (LinearMap.mem_ker.1 hh) i0 j
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton kernel_nonzero).le

theorem sub_range_equality (hc : S.group_action_transitive) (hw : ∀ β ∈ S.count_in_N, 0 < w β ∧ w (S.H_dominates_image β) = w β) :
    LinearMap.range (weighted_graph_laplacian S w) = LinearMap.ker (step_integral S) := by
  obtain ⟨i0⟩ := S.pos
  apply Submodule.eq_of_le_of_finrank_le (laplacian_range_in_sum_kernel S w hw)
  have h1 := LinearMap.finrank_range_add_finrank_ker (weighted_graph_laplacian S w)
  have h2 := LinearMap.finrank_range_add_finrank_ker (step_integral S)
  have h3 : LinearMap.range (step_integral S) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single i0 c, ?_⟩
    show ∑ i, Pi.single i0 c i = c
    simp
  rw [h3, finrank_top, Module.finrank_self] at h2
  have h4 := laplacian_kernel_finrank_le_one S w hc hw
  omega

end weighted_graph_laplacian_2

theorem weighted_graph_laplacian_2 : rational_flow_solvability_alias := by
  intro L _ S w e hc hw he
  have hm : e ∈ LinearMap.ker (weighted_graph_laplacian_2.step_integral S) := he
  rw [← weighted_graph_laplacian_2.sub_range_equality S w hc hw] at hm
  obtain ⟨h, hh⟩ := hm
  exact ⟨h, fun i => congrFun hh i⟩

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
