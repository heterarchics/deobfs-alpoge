module

public import Proofs.weighted_family_properties
import Proofs.shifted_convolution_exponent
import Proofs.scaling_tag_identities

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.scaled_pair_convexity

theorem convex_on_right_limit_exists {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have h1 := hB 1 ⟨one_pos, le_rfl⟩
  have hB0 : 0 ≤ B := h1.1.trans h1.2
  have hA : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    show g y - 2 * B * y ≤ g x - 2 * B * x
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    have hs := hg.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨one_pos, le_rfl⟩ hlt
      (by linarith [hy.2])
    rw [div_le_div_iff₀ (by linarith) (by linarith [hy.2])] at hs
    have hy' := hB y ⟨hy.1, by linarith [hy.2]⟩
    by_contra hc
    have hd : 0 < g y - g x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - y by linarith [hy.2]) hd.le,
      mul_le_mul_of_nonneg_right (show g 1 - g y ≤ B by linarith) (sub_nonneg.2 hlt.le)]
  refine ⟨_, ((hA.tendsto_nhdsWithin_Ioo_right ⟨1 / 4, by norm_num, by norm_num⟩ ⟨B, ?_⟩).add
    ((tendsto_id.const_mul (2 * B)).mono_left nhdsWithin_le_nhds)).congr fun x => by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  nlinarith [hB x ⟨hx.1, by linarith [hx.2]⟩, mul_nonneg hB0 hx.1.le]

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → weighted_family A) (β : κ → ℝ) (a : ι → weighted_family A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def scaled_convex_combination (η : ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action 1 (fun k => ((b k).scaling η).up (-β k)) (fun i => ((a i).scaling η).up (α i)) m

def scaled_pair_vertex_label_extraction (η : ℝ) : (onepoint_action 1 b a m).V → euclidean_plane := (scaled_convex_combination b β a α m η).y

def wt_component_extraction (η : ℝ) : ∀ v, (onepoint_action 1 b a m).X v → ℝ := (scaled_convex_combination b β a α m η).wt

theorem scaled_combination_decomposition (η : ℝ) :
    scaled_convex_combination b β a α m η =
      (onepoint_action 1 b a m).update_fields (scaled_pair_vertex_label_extraction b β a α m η) (wt_component_extraction b β a α m η) (onepoint_action 1 b a m).kronecker_delta_index := rfl

theorem affine_map_scaled_pair_convexity_2 (x y θ : ℝ) :
    scaled_pair_vertex_label_extraction b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaled_pair_vertex_label_extraction b β a α m x + θ • scaled_pair_vertex_label_extraction b β a α m y := by
  funext v
  change scaled_pair_vertex_label_extraction b β a α m _ v = (1 - θ) • scaled_pair_vertex_label_extraction b β a α m x v + θ • scaled_pair_vertex_label_extraction b β a α m y v
  rcases v with (_ | _) | (_ | _) <;>
    simp only [scaled_pair_vertex_label_extraction, scaled_convex_combination, onepoint_action, link_exists_lift, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.block_diagonal_matrix_house_bound_infrastructure, weighted_family.up, weighted_family.scaling, Option.elim,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> module

theorem affine_map_scaled_pair_convexity_3 (x y θ : ℝ) :
    wt_component_extraction b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • wt_component_extraction b β a α m x + θ • wt_component_extraction b β a α m y := by
  funext v o
  change wt_component_extraction b β a α m _ v o = (1 - θ) * wt_component_extraction b β a α m x v o + θ * wt_component_extraction b β a α m y v o
  rcases v with (_ | _) | (_ | _) <;> (try cases o) <;>
    simp only [wt_component_extraction, scaled_convex_combination, onepoint_action, link_exists_lift, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.block_diagonal_matrix_house_bound_infrastructure, weighted_family.up, weighted_family.scaling, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem ex_function_convexity (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (scaled_convex_combination b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (scaled_convex_combination b β a α m x).ex F 1 + θ * (scaled_convex_combination b β a α m y).ex F 1 := by
  have h := flat_instance_indexed_norm_entropy_fiber.ex_convex_inequality F (onepoint_action 1 b a m) (scaled_pair_vertex_label_extraction b β a α m x) (scaled_pair_vertex_label_extraction b β a α m y)
    (wt_component_extraction b β a α m x) (wt_component_extraction b β a α m y) (onepoint_action 1 b a m).kronecker_delta_index (onepoint_action 1 b a m).kronecker_delta_index hθ one_pos
  rw [← affine_map_scaled_pair_convexity_2, ← affine_map_scaled_pair_convexity_3, ← add_mul, sub_add_cancel, one_mul] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..)
    (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..) (sub_add_cancel 1 θ))

theorem ex_scaling_identity (hF : F.diophantine_approximation_main_4) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (onepoint_action s (fun k => ((b k).scaling δ).up (-(s * β k)))
      (fun i => ((a i).scaling δ).up (s * α i)) m).ex F s =
      (scaled_convex_combination b β a α m (δ / s)).ex F 1 := by
  have h := matrix_form_scaling_invariance F hF hs 1 1 (fun k => ((b k).scaling (δ / s)).up (-β k))
    (fun i => ((a i).scaling (δ / s)).up (α i)) m
  simp only [scaling_tag_identities.eval_up_scalar_commute, scaling_tag_identities.scale_mul, mul_div_cancel₀ _ hs.ne', mul_one, mul_neg] at h
  exact h

theorem ex_upper_bound_scaled_pair_convexity_3 {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).max_distance ≤ R)
    (ha : ∀ i, (a i).max_distance ≤ R) (hB : ∀ k i, (shifted_pair 1 ((b k).scaling η) ((a i).scaling η)).ex F 1 ≤ B) :
    (scaled_convex_combination b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  rw [flat_instance_indexed_norm_entropy_fiber.ex_power_law F hG one_pos, div_one]
  refine Real.rpow_le_rpow (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..) ((subadditivity_of_ex_measure F zero_le_one
    (fun k => ((b k).scaling η).up (-β k)) (fun i => ((a i).scaling η).up (α i)) m
    (fun k => (weighted_family.scalar_mul_weight _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (weighted_family.norm_nonneg_tensor_product_filtration _) hη.2).trans (hb k)))
    (fun i => (weighted_family.scalar_mul_weight _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (weighted_family.norm_nonneg_tensor_product_filtration _) hη.2).trans (ha i)))
    hR le_rfl hG).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) hG.le
  rw [← matrix_form_unit_reduction, ex_scaling_by_exp_factor, matrix_form_unit_reduction, flat_instance_indexed_norm_entropy_fiber.ex_power_law F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.scaled_pair_convexity
