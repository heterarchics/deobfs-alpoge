module

public import Proofs.tensor_norm_entailment
import Proofs.exponentiation_tensor_bounds
import Proofs.tag_scaling_identities

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.scaled_pair_convexity

theorem bounded_convex_on_has_right_limit {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → weighted_family A) (β : κ → ℝ) (a : ι → weighted_family A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def scaled_pair_construction_from_families (η : ℝ) : flat_instance_indexed_norm_entropy_fiber := onepoint_action 1 (fun k => ((b k).loc_scale η).up (-β k)) (fun i => ((a i).loc_scale η).up (α i)) m

def scaled_pair_vertex_label_extraction (η : ℝ) : (onepoint_action 1 b a m).V → grid_pair := (scaled_pair_construction_from_families b β a α m η).y

def wt_component_extraction (η : ℝ) : ∀ v, (onepoint_action 1 b a m).X v → ℝ := (scaled_pair_construction_from_families b β a α m η).wt

theorem construction_decomposition (η : ℝ) :
    scaled_pair_construction_from_families b β a α m η = (onepoint_action 1 b a m).flat_set_fields (scaled_pair_vertex_label_extraction b β a α m η) (wt_component_extraction b β a α m η) (onepoint_action 1 b a m).kronecker_delta_index := rfl

theorem y_component_linearity (x y θ : ℝ) :
    scaled_pair_vertex_label_extraction b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • scaled_pair_vertex_label_extraction b β a α m x + θ • scaled_pair_vertex_label_extraction b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : grid_pair) + !₂[0, 1] = (1 - θ) • ((0 : grid_pair) + !₂[0, 1]) + θ • ((0 : grid_pair) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : grid_pair) = (1 - θ) • (0 : grid_pair) + θ • (0 : grid_pair)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem wt_component_linearity (x y θ : ℝ) :
    wt_component_extraction b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • wt_component_extraction b β a α m x + θ • wt_component_extraction b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem ex_convexity_inequality (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (scaled_pair_construction_from_families b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (scaled_pair_construction_from_families b β a α m x).ex F 1 + θ * (scaled_pair_construction_from_families b β a α m y).ex F 1 := by
  have h := flat_instance_indexed_norm_entropy_fiber.entropy_convexity_inequality F (onepoint_action 1 b a m) (scaled_pair_vertex_label_extraction b β a α m x) (scaled_pair_vertex_label_extraction b β a α m y) (wt_component_extraction b β a α m x)
    (wt_component_extraction b β a α m y) (onepoint_action 1 b a m).kronecker_delta_index (onepoint_action 1 b a m).kronecker_delta_index hθ one_pos
  rw [← y_component_linearity, ← wt_component_linearity, ← add_mul, sub_add_cancel, one_mul, ← construction_decomposition, ← construction_decomposition, ← construction_decomposition] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..)
    (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) (sub_add_cancel ..))

theorem scaling_ex_identity (hF : F.diophantine_approximation_main_2) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (onepoint_action s (fun k => ((b k).loc_scale δ).up (-(s * β k))) (fun i => ((a i).loc_scale δ).up (s * α i)) m).ex F s =
      (scaled_pair_construction_from_families b β a α m (δ / s)).ex F 1 := by
  rw [scaled_pair_construction_from_families, ← ex_scaling_invariance F hF hs 1 1]
  simp only [scaling_tag_identities.up_interaction, scaling_tag_identities.scale_scale_mul, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem ex_exp_shift (s G c d : ℝ) (t u : weighted_family A) :
    (computable_pair_computable_function_closure_5_2 s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (computable_pair_computable_function_closure_5_2 s t u).ex F G := by
  rw [← unit_reduces_to, ← unit_reduces_to, ex_up_scaling]

theorem ex_upper_bound_scaled_pair_convexity_2 {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R)
    (ha : ∀ i, (a i).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (hB : ∀ k i, (computable_pair_computable_function_closure_5_2 1 ((b k).loc_scale η) ((a i).loc_scale η)).ex F 1 ≤ B) :
    (scaled_pair_construction_from_families b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have delta_bound_hypothesis (e : weighted_family A) (he : e.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (c : ℝ) : ((e.loc_scale η).up c).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R :=
    (e.scalar_mul_norm hη.1.le).trans_le ((mul_le_of_le_one_left e.norm_nonneg_tensor_product_filtration hη.2).trans he)
  rw [flat_instance_indexed_norm_entropy_fiber.ex_scale_G F hG one_pos, div_one]
  refine Real.rpow_le_rpow (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) ?_ hG.le
  refine (ex_bounded_by_sum_of_pairs F zero_le_one _ _ m (fun k => delta_bound_hypothesis _ (hb k) _) (fun i => delta_bound_hypothesis _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [ex_exp_shift, flat_instance_indexed_norm_entropy_fiber.ex_scale_G F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.scaled_pair_convexity
