module

public import Proofs.ultrafilter_energy_states
public import Proofs.tensor_norm_entailment
import Proofs.scaled_convex_decomposition

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {D S C R : Type}

private theorem iterated_limit_interchange {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ} {g : D → ℝ} {a : ℝ}
    (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg : Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (subexponential_growth_iterate 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => ultrafilter_prod_eventually_iff.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm h_mem_nhds
  exact hm (hU.2.mem_nhds h_mem_nhds)

def indexed_family_evaluation {𝒜 : S → Type} (u : C → ∀ σ, weighted_family (𝒜 σ)) (c : C) (z : ℕ × S) : weighted_family (𝒜 z.2) :=
  (u c z.2).loc_scale (1 / (z.1 + 1))

def uniformly_bounded_family (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, weighted_family (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ B

def uniform_exponent_bound_indexed_norm_entropy_fiber (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, weighted_family (𝒜 σ))
    (t : R → ∀ σ, weighted_family (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, (computable_pair_computable_function_closure_5_2 1 ((t k σ).loc_scale η) ((u c σ).loc_scale η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.diophantine_approximation_main_2) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)}

private theorem one_over_n_tends_to_zero : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) preserved_under_map_commutation_under_algebra_map (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem uniformly_bounded_family.uniformly_bounded_implies_bounded_on_product (h : uniformly_bounded_family (𝒱 : Filter S) u) :
    vanishing_weight_condition (A := fun z : ℕ × S => 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)) (indexed_family_evaluation u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1) * B) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱) (𝓝 0) :=
    iterated_limit_interchange (g := fun m : ℕ => (1 : ℝ) / (m + 1) * B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using one_over_n_tends_to_zero.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => weighted_family.norm_nonneg_tensor_product_filtration _) (ultrafilter_prod_eventually_iff.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  exact ((u c σ).scalar_mul_norm hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem uniformly_bounded_family.parametrization_bound_conjecture (h : uniformly_bounded_family (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩

private theorem uniform_exponent_bound_indexed_norm_entropy_fiber.parametrization_bound_conjecture (h : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), ∀ k i,
      (computable_pair_computable_function_closure_5_2 1 ((t (r k) σ).loc_scale η) ((u (c i) σ).loc_scale η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩

section frame_data_structure_transcendence_main_implications
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (scaled_pair_convexity.scaled_pair_construction_from_families (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem val_is_bounded (hu : uniformly_bounded_family (𝒱 : Filter S) u) (ht : uniformly_bounded_family (𝒱 : Filter S) t)
    (hb : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨residue_subfield_2, h_galois_scaling⟩ := hu.parametrization_bound_conjecture fun i => (a i).c
  obtain ⟨poly_roots_set, option_equiv_eq⟩ := ht.parametrization_bound_conjecture fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.parametrization_bound_conjecture (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (h_galois_scaling.and (option_equiv_eq.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    scaled_pair_convexity.ex_upper_bound_scaled_pair_convexity_2 F _ _ _ _ m (R := max 0 (max residue_subfield_2 poly_roots_set)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩

private theorem val_has_limit (hu : uniformly_bounded_family (𝒱 : Filter S) u) (ht : uniformly_bounded_family (𝒱 : Filter S) t)
    (hb : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := val_is_bounded b a m hu ht hb
  have h0 (η σ) : 0 ≤ val F u t b a m η σ := flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..
  have hG (η) (hη : η ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (val F u t b a m η) 𝒱 (𝓝 (ultrafilter_limit_ennreal 𝒱 (val F u t b a m η))) :=
    ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv : ConvexOn ℝ (Set.Ioc 0 1) fun η => ultrafilter_limit_ennreal 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ h_mem_ioc => ?_⟩
    obtain rfl : p = 1 - θ := eq_sub_of_add_eq h_mem_ioc
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ h_mem_ioc))
      (((hG x hx).const_mul (1 - θ)).add ((hG y hy).const_mul θ))
      fun σ => scaled_pair_convexity.ex_convexity_inequality F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := scaled_pair_convexity.bounded_convex_on_has_right_limit (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem scaled_exponent_has_limit (hu : uniformly_bounded_family (𝒱 : Filter S) u) (ht : uniformly_bounded_family (𝒱 : Filter S) t)
    (hb : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (onepoint_action s (fun k => (indexed_family_evaluation t (b k).c z).up (-(s * (b k).h)))
        (fun i => (indexed_family_evaluation u (a i).c z).up (s * (a i).h)) m).ex F s) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := val_has_limit b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) preserved_under_map_commutation_under_algebra_map (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using one_over_n_tends_to_zero.div_const s,
      .of_forall fun n => show (0 : ℝ) < 1 / (n + 1) / s by positivity⟩
  refine iterated_limit_interchange ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (scaled_pair_convexity.scaling_ex_identity F _ _ _ _ m hF hs _).symm

end frame_data_structure_transcendence_main_implications

include hF in
theorem exists_pairing_with_limit (hu : uniformly_bounded_family (𝒱 : Filter S) u) (ht : uniformly_bounded_family (𝒱 : Filter S) t)
    (hb : uniform_exponent_bound_indexed_norm_entropy_fiber F (𝒱 : Filter S) u t) : ∃ r : finite_gen_and_algebraic_trivial C R, r.good_shift_structure ∧ ∀ s > (0 : ℝ),
      asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)) s (indexed_family_evaluation u) (indexed_family_evaluation t) r := by
  have hδ (n : ℕ) : (1 : ℝ) / (n + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have h_lift_preserves_pair (c k) : ∃ B : ℝ, ∀ᶠ z in (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱 : Filter (ℕ × S)),
      (computable_pair_computable_function_closure_5_2 1 (indexed_family_evaluation t k z) (indexed_family_evaluation u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, ultrafilter_prod_eventually_iff.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_2 F (𝒜 := fun z : ℕ × S => 𝒜 z.2) (subexponential_growth_iterate preserved_under_map_commutation_under_algebra_map 𝒱) one_pos (indexed_family_evaluation u) (indexed_family_evaluation t)
    hu.uniformly_bounded_implies_bounded_on_product ht.uniformly_bounded_implies_bounded_on_product h_lift_preserves_pair
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := scaled_exponent_has_limit hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
