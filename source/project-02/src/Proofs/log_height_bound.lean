import Proofs.valuation_approximation_hierarchy
import Proofs.ring_hom_lifting

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open NumberField Module Height smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data ultraproduct_valuation_hierarchy ring_hom_lifting_2
namespace ring_hom_lifting_2

theorem derivation_transfer {E K : Type} [Field E] [Field K] (σ : E →+* K) {n k : ℕ} {b : Fin n → E} {l a μ : E} {s : Set K}
    (hk : 0 < k) (hb : b ≠ 0) (hl : l ≠ 0) (H : ∀ j, ∃ G ∈ s, σ l * σ (b j) = G * σ a * σ μ ^ k) :
    μ ≠ 0 ∧ ∀ j, ∃ G, σ G ∈ s ∧ l * b j ^ 1 = G * a ^ 1 * μ ^ k := by
  simp only [mul_assoc, ← map_pow, ← map_mul, pow_one] at H ⊢
  have ne : a * μ ^ k ≠ 0 := fun z => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
    obtain ⟨G, -, e⟩ := H j
    rw [z, map_zero, mul_zero, map_eq_zero] at e
    exact mul_ne_zero hl hj e
  refine ⟨fun z => ne (by rw [z, zero_pow hk.ne', mul_zero]), fun j => ⟨_, ?_, (div_mul_cancel₀ _ ne).symm⟩⟩
  obtain ⟨G, m, e⟩ := H j
  rwa [map_div₀, e, mul_div_cancel_right₀ _ ((map_ne_zero σ).2 ne)]

end ring_hom_lifting_2

theorem log_height_bound_main_valuation_approximation_hierarchy (_h : prop_level_4_valuation_approximation_hierarchy_3) : valuation_approximation_hierarchy.log_height_bound_valuation_approximation_hierarchy := by
  classical
  intro K L _ _ _ _ _ _ F _ _ _ _ g m n n' k N x y τ T a b l hk ha hb hl H
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  refine ⟨insert l (T.image (fun Δ => x.ev (τ / Δ.u)) ∪ Finset.univ.image fun i => algebraMap F K (finBasis ℚ F i)),
    fun E _ _ σ hs => ?_⟩
  obtain ⟨ι, hι⟩ := ring_hom_lifting_number_field (algebraMap F K) σ fun i => hs (by simp)
  obtain ⟨l, rfl⟩ := hs (Finset.mem_insert_self _ _)
  have hl' : l ≠ 0 := (map_ne_zero σ).1 hl
  have key : ∀ β : ℕ+ → Set K, norm_structure_extended_scheme_height_properties β → ∃ μ : E, (∃ Δ ∈ T, σ μ = x.ev (τ / Δ.u) ∧ Δ.bounded_support_step g x y (β N)) ∧ μ ≠ 0 ∧
      ∃ i, ∀ j, ∃ G, σ G ∈ β N ∧ l * (ι ∘ b) j ^ 1 = G * (ι ∘ a) i ^ 1 * μ ^ k := fun β hβ => by
    obtain ⟨Δ, image_in_domain, w, i, e⟩ := H β hβ
    obtain ⟨μ, hμ⟩ := hs (a := x.ev (τ / Δ.u))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ image_in_domain)))
    have := derivation_transfer σ (a := (ι ∘ a) i) (μ := μ) (s := β N) hk (valuation_subring_height_transfer.ring_hom_preserves_nonzero_valuation_subring_height_transfer ι hb) hl'
      (by simpa only [Function.comp_apply, hι, hμ] using e)
    exact ⟨μ, ⟨Δ, image_in_domain, hμ, w⟩, this.1, i, this.2⟩
  choose χ hχ using fun v : InfinitePlace E => valuation_subring_height_transfer.extends_embedding_to_complex σ v.embedding
  choose W hW using cast_succ_2 σ
  choose μ hμ mu_is_nonzero hm using fun v => key _ ((pole_instance.h_standard_filtrations K).2.1 (χ v))
  choose μ' hμ' h_mu_exists hm' using fun v => key _ ((pole_instance.h_standard_filtrations K).1 (W v))
  have h_norm_chi_eq_val : ∀ v a, ‖χ v (σ a)‖ = v a := fun v a => by rw [hχ, InfinitePlace.norm_embedding_eq]
  refine ⟨μ, μ', fun v => ?_, fun v => ?_, ?_⟩
  · obtain ⟨Δ, image_in_domain, e, w⟩ := hμ v
    exact ⟨Δ, image_in_domain, e, χ v, h_norm_chi_eq_val v, w⟩
  · obtain ⟨Δ, image_in_domain, e, w⟩ := hμ' v
    exact ⟨Δ, image_in_domain, e, W v, hW v, w⟩
  have := pole_instance.height_bounds_8 E _ _ 1 k N (ι ∘ b) (ι ∘ a) l μ μ' one_pos N.pos (valuation_subring_height_transfer.ring_hom_preserves_nonzero_valuation_subring_height_transfer ι hb)
    (valuation_subring_height_transfer.ring_hom_preserves_nonzero_valuation_subring_height_transfer ι ha) hl'
    (delta_bounded_finite_range σ T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩)
    (fun v => ⟨mu_is_nonzero v, (hm v).imp fun i h j => (h j).imp fun G e => ⟨(h_norm_chi_eq_val v G).ge.trans e.1, e.2⟩⟩)
    fun v => ⟨h_mu_exists v, (hm' v).imp fun i h j => (h j).imp fun G e => ⟨(hW v _).1 (by
      rw [map_mul, map_natCast]; exact e.1), e.2⟩⟩
  simp only [valuation_subring_height_transfer.normal_form, Nat.cast_one, one_mul] at this
  have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
  have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have q : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have r : 0 ≤ finrank ℚ E * Real.log (N : ℕ) := mul_nonneg p.le (Real.log_natCast_nonneg _)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have e : (k : ℝ) * (finrank ℚ E * ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log (N : ℕ))) =
      finrank ℚ E * (logHeight a / finrank ℚ F) - finrank ℚ E * (logHeight b / finrank ℚ F) +
        k * (2 * (finrank ℚ E * Real.log (N : ℕ))) := by field_simp
  rw [e]
  nlinarith

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
