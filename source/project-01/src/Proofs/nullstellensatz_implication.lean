import Proofs.gauge_data_framework
import Proofs.homogeneous_derivations
import Proofs.homogeneous_integral_adjoin
import Proofs.ideal_gen_vanishing
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.C
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B Set

theorem theorem_implication_c_effective_nullstellensatz_framework : structure_gauge_data → subadditive_monotone_functional → galois_descent_statement := by
  intro o ga N n d k R J _ _ _ _ _ _ G x y D fg_implies_finite_span image_preserves_family G_composition m e m0 ⟨h, hh, x₀, u, w, p, t, r⟩
  obtain ⟨ρ, r₁, r₂, r₃⟩ := ga N n d k R J G x y D fg_implies_finite_span image_preserves_family G_composition
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 image_preserves_family.1.1
  have nested_aeval_evaluation_map : ∀ (f : exponential_map_posdef N k) m, homogeneousComponent m f ∈ saturation_2 (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => image_preserves_family.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : exponential_map_posdef N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ saturation_2 (gen G) := fun f => (field_torsion_bound.zero_2 f).trans
    ⟨fun q => (congrArg (· ∈ saturation_2 (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (nested_aeval_evaluation_map f m).2 (q m)),
      fun q m => (nested_aeval_evaluation_map f m).1 (((o.gen N k J G).2.1 (fun _ => d) fg_implies_finite_span.1).2.1 f q m)⟩
  have on : is_pull_family (gen G) (algebraMap k R) x := (o.valuation_divisibility_axioms N d k R J G x fg_implies_finite_span.1 image_preserves_family).1.1
  have va : ∀ f ∈ saturation_2 (gen G), aeval x f = 0 := (((o.sat N k _).2.2.2.1 R _ x).1.2 on).2
  obtain ⟨ι, κ, s, -, n0⟩ := fg_implies_finite_span.2.1 R _ x on
  rw [eval₂_mul] at n0
  have ex : ∀ i, ∃ g, ∀ v, aeval x (h i v) = g * (x v.1 ^ (e + m * (n + 1)) * ρ v.2 ^ m) := fun i =>
    scaled_convexity_bound.triple_from_pair (M := fun a => aeval x (det_update_col_def G a κ)) (H := fun v => aeval x (h i v)) (fun a b => r₁ a b κ) r₂ (u := (l₀, ι)) x0 (right_ne_zero_of_mul n0) fun v => by
      have := va _ ((dvr_uniformizer_order.vanishing_lifting o fg_implies_finite_span.2.1 _).2 ((hh i v).2 (l₀, ι) κ))
      simp only [lift_concat, map_sub, map_mul, map_pow, aeval_X] at this
      exact this
  choose g hg using ex
  obtain ⟨a, b⟩ := scaled_convexity_bound.ratio_in_field (h := fun i => h i u) (fun i => (hh i u).1) (fun i => hg i u)
    (scaled_convexity_bound.index_type_constructor o.toauxiliary_data_spectral_sl2_analytic fg_implies_finite_span.2.1 (field_torsion_bound.top image_preserves_family.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z p t (h := fun i => h i u) r)
  refine scaled_convexity_bound.gt_from_derivations o.sigma_tendsto_at_top G_composition m0 (fun i => (r₃ m (g i)).2 fun O l c fiber_over_set n1 q => ?_) a b
  rw [scaled_convexity_bound.hensel_lemma_uniqueness n1 e, ← hg i (l, c)]
  exact scaled_convexity_bound.mem_2 (hh i (l, c)).1 fiber_over_set q
end ideal_saturation_main_theorems.C
