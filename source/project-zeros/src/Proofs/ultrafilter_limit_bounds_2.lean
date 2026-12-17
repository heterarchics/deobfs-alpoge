module

public import Proofs.energy_state_construction
public import Proofs.weighted_family_properties
import Proofs.scaled_convex_combination

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {D S C R : Type}

private theorem tendsto_product_filter {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ}
    {g : D → ℝ} {a : ℝ} (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m)))
    (hg : Tendsto g 𝒟 (𝓝 a)) : Tendsto f (ultrafilter_prod 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U ⟨ha, hU⟩ => product_ultrafilter_eventually.2 ?_
  filter_upwards [h, hg (hU.mem_nhds ha)] with m hm hgm
  exact hm (hU.mem_nhds hgm)

def indexed_family_evaluation {𝒜 : S → Type} (u : C → ∀ σ, weighted_family (𝒜 σ)) (c : C) (z : ℕ × S) : weighted_family (𝒜 z.2) :=
  (u c z.2).scaling (1 / (z.1 + 1))

def uniformly_bounded_family (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, weighted_family (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).max_distance ≤ B

def uniform_bounded_ratio (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, weighted_family (𝒜 σ)) (t : R → ∀ σ, weighted_family (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱,
    (shifted_pair 1 ((t k σ).scaling η) ((u c σ).scaling η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.diophantine_approximation_main_4) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)}

private theorem lam_times_log_u_tends_to_top : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) ultrafilter_on_naturals (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem uniformly_bounded_family.bounded_implies_tendsto_product (h : uniformly_bounded_family (𝒱 : Filter S) u) :
    vanishing_weight_condition (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilter_prod ultrafilter_on_naturals 𝒱 : Filter (ℕ × S)) (indexed_family_evaluation u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have h0 : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1)) (ultrafilter_prod ultrafilter_on_naturals 𝒱) (𝓝 0) :=
    tendsto_product_filter (.of_forall fun _ => tendsto_const_nhds) lam_times_log_u_tends_to_top
  refine squeeze_zero' (.of_forall fun z => weighted_family.norm_nonneg_tensor_product_filtration _) ?_ (by simpa using h0.const_mul B)
  refine product_ultrafilter_eventually.2 (.of_forall fun m => hB.mono fun σ hσ => ?_)
  show ((u c σ).scaling (1 / ((m : ℝ) + 1))).max_distance ≤ B * ((m : ℝ) + 1)⁻¹
  rw [weighted_family.scalar_mul_weight _ (by positivity), one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hσ (by positivity)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem uniformly_bounded_family.uniform_bounded_ratio_finite (h : uniformly_bounded_family (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).max_distance ≤ B := by
  choose B hB using fun i => h (c i)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  exact ⟨M, eventually_all.2 fun i => (hB i).mono fun σ hσ => hσ.trans (hM i)⟩

private theorem uniform_bounded_ratio.uniform_bounded_ratio_finite (h : uniform_bounded_ratio F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι]
    [Fintype κ] (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S),
      ∀ k i, (shifted_pair 1 ((t (r k) σ).scaling η) ((u (c i) σ).scaling η)).ex F 1 ≤ B := by
  choose B hB using fun p : κ × ι => h (c p.2) (r p.1)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  refine ⟨M, fun η hη => ?_⟩
  filter_upwards [eventually_all.2 fun p => hB p η hη] with σ hσ k i
  exact (hσ (k, i)).trans (hM (k, i))

section frame_data_structure_transcendence_main_implications
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
  (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (scaled_pair_convexity.scaled_convex_combination (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ)
    (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem uniform_bound_for_val_family (hu : uniformly_bounded_family (𝒱 : Filter S) u) (ht : uniformly_bounded_family (𝒱 : Filter S) t)
    (hb : uniform_bounded_ratio F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨residue_subfield, h_galois_scaling⟩ := hu.uniform_bounded_ratio_finite fun i => (a i).c
  obtain ⟨option_eval_logheight, option_equiv_eq⟩ := ht.uniform_bounded_ratio_finite fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.uniform_bounded_ratio_finite (fun i => (a i).c) fun k => (b k).c
  have hR := le_max_right 0 (max residue_subfield option_eval_logheight)
  exact ⟨_, fun η hη => (h_galois_scaling.and (option_equiv_eq.and (hB η hη))).mono fun σ h =>
    scaled_pair_convexity.ex_upper_bound_scaled_pair_convexity_3 F _ _ _ _ m hη (le_max_left _ _)
      (fun k => (h.2.1 k).trans ((le_max_right _ _).trans hR))
      (fun i => (h.1 i).trans ((le_max_left _ _).trans hR)) h.2.2⟩

private theorem existence_of_limit_function_indexed_norm_entropy_fiber (hu : uniformly_bounded_family (𝒱 : Filter S) u) (ht : uniformly_bounded_family (𝒱 : Filter S) t)
    (hb : uniform_bounded_ratio F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := uniform_bound_for_val_family b a m hu ht hb
  have h0 : ∀ η σ, 0 ≤ val F u t b a m η σ := fun _ _ => flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 _ _ _
  have hG : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (val F u t b a m η) 𝒱 (𝓝 (ultrafilter_limit_ennreal 𝒱 (val F u t b a m η))) := fun η hη =>
    tendsto_to_supremum 𝒱 ((hB η hη).mono fun σ h => abs_le.2 ⟨by linarith [h0 η σ], h⟩)
  have hc : ConvexOn ℝ (Set.Ioc 0 1) fun η => ultrafilter_limit_ennreal 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hq hpq))
      (((hG x hx).const_mul _).add ((hG y hy).const_mul _)) fun σ => ?_
    exact scaled_pair_convexity.ex_function_convexity F _ _ _ _ m x y ⟨hq, by linarith⟩
  obtain ⟨L, hL⟩ := scaled_pair_convexity.convex_on_right_limit_exists hc fun η hη =>
    ⟨ge_of_tendsto (hG η hη) (.of_forall (h0 η)), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem joint_limit_exists (hu : uniformly_bounded_family (𝒱 : Filter S) u) (ht : uniformly_bounded_family (𝒱 : Filter S) t)
    (hb : uniform_bounded_ratio F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (onepoint_action s (fun k => (indexed_family_evaluation t (b k).c z).up (-(s * (b k).h)))
        (fun i => (indexed_family_evaluation u (a i).c z).up (s * (a i).h)) m).ex F s) (ultrafilter_prod ultrafilter_on_naturals 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := existence_of_limit_function_indexed_norm_entropy_fiber b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) ultrafilter_on_naturals (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using lam_times_log_u_tends_to_top.div_const s, .of_forall fun n => div_pos (by positivity) hs⟩
  refine tendsto_product_filter ?_ (hL.comp hη)
  filter_upwards [hη.eventually (Ioc_mem_nhdsGT one_pos)] with n hn
  refine (hG _ hn).congr fun σ => ?_
  exact (scaled_pair_convexity.ex_scaling_identity F (fun k => t (b k).c σ) (fun k => (b k).h)
    (fun i => u (a i).c σ) (fun i => (a i).h) m hF hs (1 / (n + 1))).symm

end frame_data_structure_transcendence_main_implications

include hF in
theorem existence_of_special_element_with_limit (hu : uniformly_bounded_family (𝒱 : Filter S) u) (ht : uniformly_bounded_family (𝒱 : Filter S) t)
    (hb : uniform_bounded_ratio F (𝒱 : Filter S) u t) : ∃ r : tagged_rmk C R, r.rmk_exp_scaling ∧ ∀ s > (0 : ℝ),
      asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilter_prod ultrafilter_on_naturals 𝒱 : Filter (ℕ × S)) s (indexed_family_evaluation u) (indexed_family_evaluation t)
        r := by
  obtain ⟨r, hr, h_approx_cond_14⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_4 F (ultrafilter_prod ultrafilter_on_naturals 𝒱) one_pos (indexed_family_evaluation u) (indexed_family_evaluation t) hu.bounded_implies_tendsto_product
    ht.bounded_implies_tendsto_product fun c k => (hb c k).imp fun B hB => product_ultrafilter_eventually.2 (.of_forall fun n =>
      hB (1 / (n + 1)) ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩)
  refine ⟨r, h_approx_cond_14, fun s hs => ?_⟩
  intro ι κ _ _ b a m
  obtain ⟨L, hL⟩ := joint_limit_exists hF b a m hu ht hb
  rw [← tendsto_nhds_unique (hL 1 one_pos) (hr b a m)]
  exact hL s hs

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
