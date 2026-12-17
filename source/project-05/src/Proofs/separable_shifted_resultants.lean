module
public import Proofs.resultant_separability

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace root_separation_coprimality

theorem separable_translation_invariant {K : Type*} [Field K] {g : K[X]} (hg : g.Separable) (c : K) :
    (g.comp (X + C c)).Separable := by
  obtain ⟨a, b, h⟩ := (separable_def' g).1 hg
  refine (separable_def' _).2 ⟨a.comp (X + C c), b.comp (X + C c), ?_⟩
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  have h' := congrArg (fun p => p.comp (X + C c)) h
  simpa [add_comp, mul_comp] using h'

theorem integer_resultant_map_to_rat (f : ℤ[X]) (S : Finset ℤ) :
    (prod_nu_pow f S).map (Int.castRingHom ℚ) =
      ∏ s ∈ S, (f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)) := by
  simp [prod_nu_pow, Polynomial.map_prod, Polynomial.map_comp]

theorem root_of_shifted_comp {g : ℚ[X]} (hg : g ≠ 0) {c : ℚ} {z : ℂ}
    (hz : aeval z (g.comp (X + C c)) = 0) : z + (c : ℂ) ∈ (g.map (algebraMap ℚ ℂ)).roots := by
  rw [mem_roots_map hg, ← aeval_def]
  simpa [aeval_comp] using hz

def root_pair_distance_sum (g : ℚ[X]) : ℝ :=
  ∑ α ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ∑ β ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β - α‖

theorem root_distance_bounded_by_sum {g : ℚ[X]} {α β : ℂ} (hα : α ∈ (g.map (algebraMap ℚ ℂ)).roots)
    (hβ : β ∈ (g.map (algebraMap ℚ ℂ)).roots) : ‖β - α‖ ≤ root_pair_distance_sum g := by
  classical
  unfold root_pair_distance_sum
  calc ‖β - α‖ ≤ ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α‖ :=
        Finset.single_le_sum (f := fun β' => ‖β' - α‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.2 hβ)
    _ ≤ _ := Finset.single_le_sum
        (f := fun α' => ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.2 hα)

theorem coprime_shifted_polys_from_root_gap {g : ℚ[X]} (hg : g ≠ 0) {s t : ℤ} (hst : root_pair_distance_sum g < |(s : ℝ) - t|) :
    IsCoprime (g.comp (X + C (s : ℚ))) (g.comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  have hle := root_distance_bounded_by_sum (root_of_shifted_comp hg h.1) (root_of_shifted_comp hg h.2)
  have e : (z + (((t : ℚ)) : ℂ)) - (z + (((s : ℚ)) : ℂ)) = ((t - s : ℤ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_intCast, Int.cast_sub, abs_sub_comm] at hle
  linarith

end root_separation_coprimality

theorem separable_shifted_resultants_main : root_separation_coprimality := by
  unfold root_separation_coprimality
  intro f hf
  refine ⟨⌈root_separation_coprimality.root_pair_distance_sum (f.map (Int.castRingHom ℚ))⌉₊, fun S hS => ?_⟩
  rw [root_separation_coprimality.integer_resultant_map_to_rat]
  refine separable_prod' (fun s hs t ht kernel_nonzero => ?_)
    (fun s _ => root_separation_coprimality.separable_translation_invariant hf _)
  refine root_separation_coprimality.coprime_shifted_polys_from_root_gap hf.ne_zero ?_
  have h := hS s hs t ht kernel_nonzero
  have h' : ((⌈root_separation_coprimality.root_pair_distance_sum (f.map (Int.castRingHom ℚ))⌉₊ : ℕ) : ℝ) < |(s : ℝ) - t| := by
    exact_mod_cast h
  exact (Nat.le_ceil _).trans_lt h'

end bounded_height_framework.squarefree_value_density_3
