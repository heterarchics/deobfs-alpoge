import Proofs.formal_series_subalgebra_iso
import Proofs.algebraic_map_uniqueness

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem main_result_conclusion_i : conclusion_i := by
  intro cl product_gaussian_measure dl single_element gamma_bound_to_self_bound fr g k d C a u B hk hg hd hF hB hinj ⟨β, n, _, h₂, h₃, h₄⟩
  obtain ⟨-, hC, hp⟩ := hF.choose_spec.2.2 0 (mem_ball_self hF.choose_spec.1)
  have hA := product_gaussian_measure.1 g _ hC
  let φ : (C 0).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
  let f : (C 0).ring := ⟨(C 0).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
  have hu : quadratic_extension_data φ f (u 0) := hp φ f rfl rfl
  obtain ⟨i, hn, -⟩ := hB.f_is_additive product_gaussian_measure hA
  obtain ⟨hB₀, hc⟩ := root_multiplicity_bound_and_divisibility product_gaussian_measure dl single_element hA hB hk hd hu h₂ h₃
  obtain ⟨b, h, hb, b_is_homogeneous⟩ := fr g k d C a u β φ f hk hg hF rfl rfl
  obtain ⟨c, hc₀, hs⟩ := h₄ b hb
  have kernel_nonzero : φ - algebraMap ℂ _ β ≠ 0 := fun h₀ => by
    have h : φ.1 = algebraMap ℂ ℂ⸨X⸩ β := congrArg Subtype.val (sub_eq_zero.1 h₀)
    have h' := hu.1.1
    rw [h, algebra_map_hahn_series_fiber_integral_analyticity, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at h'
    exact zero_ne_one h'
  have hβ : ∀ x : B →ₐ[ℂ] ℂ, x.comp (Subalgebra.inclusion i) ∈ vanishing_hom_set _ B →
      x (Subalgebra.inclusion i φ) = β := fun x hx => by
    have h := hx _ hc
    rw [map_pow, map_sub, AlgHom.commutes] at h
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1
  exact subalgebra_root_existence product_gaussian_measure gamma_bound_to_self_bound hA hB₀ i (pow_ne_zero g kernel_nonzero) hc fun x hx x' hx' =>
    algebraic_map_extension_uniqueness dl single_element i hB₀ hn hk hu (fun z => b (0, z)) h b_is_homogeneous hc₀ hs (hβ x hx)
      (hinj φ rfl hx hx' ((hβ x hx).trans (hβ x' hx').symm))

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
