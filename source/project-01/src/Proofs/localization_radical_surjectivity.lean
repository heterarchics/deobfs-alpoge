module
public import Proofs.integral_dep_radical_surj

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

theorem localization_surjectivity_from_radical : localization_surjectivity_from_radical_condition := by
  intro A _ ι φ σ θ W χ e ch hch hχ hW
  set J := Ideal.span (Set.range W)
  set f := algebraMap A (Localization.Away ch)
  have h_deformation : Ideal.span (Set.range fun x => f (W x)) = J.map f := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h_deformation, ← Ideal.radical_eq_top]
  have hmul : ∀ a, ∀ x ∈ Ideal.span (Set.range χ), x * θ a ^ e ∈ J.radical := by
    intro a x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact hW s a
    | zero => simp
    | add x y _ _ hx hy => simpa [add_mul] using add_mem hx hy
    | smul r x _ hx => simpa [mul_assoc] using J.radical.mul_mem_left r hx
  have hu : IsUnit (f ch) := IsLocalization.Away.algebraMap_isUnit ch
  have hθ : ∀ a, f (θ a) ∈ (J.map f).radical := by
    intro a
    refine Ideal.mem_radical_of_pow_mem (m := e) ?_
    have h := Ideal.map_radical_le f (Ideal.mem_map_of_mem f (hmul a ch hch))
    rwa [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ hu] at h
  have hle : Ideal.span (Set.range θ) ≤ (J.map f).radical.comap f :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun a => Ideal.mem_comap.2 (hθ a))
  have h_span_le_span : Ideal.span (Set.range χ) ≤ Ideal.span (Set.range θ) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 hχ)
  exact Ideal.eq_top_of_isUnit_mem _ (hle (h_span_le_span hch)) hu

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
