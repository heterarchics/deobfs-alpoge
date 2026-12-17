module
public import Proofs.extended_algebra_domain
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def algHom_embedding (g : ℕ) : extended_algebra_abbreviation g →ₐ[ℂ] localized_ring_gaussian_theta_transformations g :=
  smooth_function_subalgebra_ring_localization_derivation.comap_alg_hom (fun x => Sum.elim x fun t => t.elim (x none) fun _ => 0)
    (by
      refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
      rcases i with s | _ | j
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : extended_domain_as_option g → ℂ => x s)
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : extended_domain_as_option g → ℂ => x none)
      · exact contDiff_const) fun _ hx => hx

theorem algHom_left_inverse (F : localized_ring_gaussian_theta_transformations g) : algHom_embedding g (include_algebra_map g F) = F :=
  Subtype.ext (funext fun _ => rfl)

theorem alg_hom_embedding_normalized_polynomial_equals_theta_series (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    algHom_embedding g (normalized_polynomial M c) = theta_series_with_characteristic M c := by
  refine Subtype.ext (funext fun x => ?_)
  show x.1 none * rational_point_lattice_term 0 M (matrix_from_extended_function fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c =
    x.1 none * rational_point_lattice_term 0 M (matrix_from_extended_function x.1) 0 c
  rw [one_smul]
  rfl

private def embed_fin_to_sigma_g_type (w : Fin g → ℂ) : sigma_g_type g → ℂ := Sum.elim 0 fun o => o.elim 0 w

private def extend_option_to_sigma_g_type (y : extended_domain_as_option g → ℂ) : sigma_g_type g → ℂ := Sum.elim y fun t => t.elim (y none) fun _ => 0

private theorem affine_combination_in_opens_sigma_g {y : extended_domain_as_option g → ℂ} (hy : y ∈ invertible_matrix_opens g) (w : Fin g → ℂ) (t : ℂ) :
    extend_option_to_sigma_g_type y + t • embed_fin_to_sigma_g_type w ∈ opens_sigma_g g := by
  have h : (fun s => (extend_option_to_sigma_g_type y + t • embed_fin_to_sigma_g_type w) (.inl s)) = y := by
    funext s
    simp [extend_option_to_sigma_g_type, embed_fin_to_sigma_g_type]
  show (fun s => (extend_option_to_sigma_g_type y + t • embed_fin_to_sigma_g_type w) (.inl s)) ∈ invertible_matrix_opens g
  rw [h]
  exact hy

private theorem directional_derivative_as_scaled_sum (w : Fin g → ℂ) (G : extended_algebra_abbreviation g) :
    smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (embed_fin_to_sigma_g_type w) G =
      ∑ j, (2 * Real.pi * I * w j) • derivation_j j G := by
  have ratio_le_sum_cross : embed_fin_to_sigma_g_type w = ∑ j, w j • (Pi.single (.inr (some j)) 1 : sigma_g_type g → ℂ) := by
    funext t
    rcases t with s | _ | j <;> simp [embed_fin_to_sigma_g_type, Finset.sum_apply, Pi.single_apply]
  have h2 := Complex.two_pi_I_ne_zero
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G) x (embed_fin_to_sigma_g_type w) =
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (∑ j, (2 * Real.pi * I * w j) • derivation_j j G)
  rw [map_sum, ratio_le_sum_cross, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (derivation_j j G) =
      (2 * Real.pi * I)⁻¹ * fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G) x (Pi.single (.inr (some j)) 1) := rfl
  rw [map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul]
  linear_combination -(w j * fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G) x (Pi.single (.inr (some j)) 1)) *
    mul_inv_cancel₀ h2

private theorem has_deriv_at_directional (G : extended_algebra_abbreviation g) (x v : sigma_g_type g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ opens_sigma_g g) (t : ℂ) :
    HasDerivAt (fun s : ℂ => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G (x + s • v))
      (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v G) (x + t • v)) t := by
  rw [show smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension _ (x + t • v) = _ from
    smooth_function_subalgebra_ring_localization_derivation.extend_coe_x (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v G) ⟨x + t • v, hx t⟩,
    smooth_function_subalgebra_ring_localization_derivation.derivation_apply_eq_underlying_map]
  have hG : HasFDerivAt (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G) (fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G) (x + t • v)) (x + t • v) :=
    (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable G (hx t)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hG.comp_hasDerivAt t hl

private theorem iterated_deriv_shift (x v : sigma_g_type g → ℂ) (hx : ∀ t : ℂ, x + t • v ∈ opens_sigma_g g)
    (k : ℕ) (G : extended_algebra_abbreviation g) :
    iteratedDeriv k (fun s : ℂ => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G (x + s • v)) =
      fun s => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension ((smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v)^[k] G) (x + s • v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v G)]
    congr 1
    funext t
    exact (has_deriv_at_directional G x v hx t).deriv

private theorem vanishing_along_line (G : extended_algebra_abbreviation g) (x v : sigma_g_type g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ opens_sigma_g g)
    (h : ∀ k, smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension ((smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v)^[k] G) x = 0) (t : ℂ) :
    smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G (x + t • v) = 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G (x + s • v)) :=
    fun s => (has_deriv_at_directional G x v hx s).differentiableAt
  have hk : ∀ n, iteratedDeriv n (fun s : ℂ => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G (x + s • v)) 0 = 0 := fun n => by
    rw [iterated_deriv_shift x v hx]
    simp only [zero_smul, add_zero]
    exact h n
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 t
  simp only [hk, smul_zero] at hs
  exact hs.unique hasSum_zero

private def compose_operators_from_list (l : List (Fin g)) : extended_algebra_abbreviation g →ₗ[ℂ] extended_algebra_abbreviation g :=
  l.foldr (fun j L => (derivation_j j).toLinearMap ∘ₗ L) LinearMap.id

private theorem compose_operators_eval (l : List (Fin g)) (G : extended_algebra_abbreviation g) :
    compose_operators_from_list l G = l.foldr (fun j G => derivation_j j G) G := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (fun G => derivation_j j G) ih

private theorem annihilator_step_one {G : extended_algebra_abbreviation g}
    (h : ∀ l : List (Fin g), algHom_embedding g (l.foldr (fun j G => derivation_j j G) G) = 0)
    (w : Fin g → ℂ) (l : List (Fin g)) :
    algHom_embedding g (l.foldr (fun j G => derivation_j j G)
      (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (embed_fin_to_sigma_g_type w) G)) = 0 := by
  rw [← compose_operators_eval, directional_derivative_as_scaled_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h (l ++ [j])
  rw [List.foldr_append] at hj
  rw [map_smul, map_smul, compose_operators_eval, smul_eq_zero]
  exact Or.inr hj

private theorem annihilator_iterated {G : extended_algebra_abbreviation g}
    (h : ∀ l : List (Fin g), algHom_embedding g (l.foldr (fun j G => derivation_j j G) G) = 0)
    (w : Fin g → ℂ) (k : ℕ) : ∀ l : List (Fin g), algHom_embedding g (l.foldr (fun j G => derivation_j j G)
      ((smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (embed_fin_to_sigma_g_type w))^[k] G)) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact annihilator_step_one ih w

theorem vanishing_implies_zero_gaussian_theta_transformations_4 {m : ℕ} {F : extended_algebra_abbreviation g}
    (hF : ∀ x x' : opens_sigma_g g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
      x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x')
    (h : ∀ l : List (Fin g), algHom_embedding g (l.foldr (fun j G => derivation_j j G) F) = 0) : F = 0 := by
  have hdiag : ∀ x : opens_sigma_g g, x.1 (.inr none) = x.1 (.inl none) → F.1 x = 0 := by
    intro x hx_mem_2
    have hyo : (fun s => x.1 (.inl s)) ∈ invertible_matrix_opens g := x.2
    have hmem := affine_combination_in_opens_sigma_g hyo fun j => x.1 (.inr (some j))
    have hx : x.1 = extend_option_to_sigma_g_type (fun s => x.1 (.inl s)) + (1 : ℂ) • embed_fin_to_sigma_g_type fun j => x.1 (.inr (some j)) := by
      funext t
      rcases t with s | _ | j
      · simp [extend_option_to_sigma_g_type, embed_fin_to_sigma_g_type]
      · simp [extend_option_to_sigma_g_type, embed_fin_to_sigma_g_type, hx_mem_2]
      · simp [extend_option_to_sigma_g_type, embed_fin_to_sigma_g_type]
    have norm_nonneg_z : extend_option_to_sigma_g_type (fun s => x.1 (.inl s)) ∈ opens_sigma_g g := by
      have h0 := hmem 0
      rwa [zero_smul, add_zero] at h0
    have hz := vanishing_along_line F _ _ hmem (fun k => ?_) 1
    · rw [← hx, smooth_function_subalgebra_ring_localization_derivation.extend_coe_x] at hz
      exact hz
    · have h0 := congrArg (fun G : localized_ring_gaussian_theta_transformations g => G.1 ⟨_, hyo⟩) (annihilator_iterated h (fun j => x.1 (.inr (some j))) k [])
      exact (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x _ ⟨_, norm_nonneg_z⟩).trans h0
  have hpos : ∀ x : opens_sigma_g g, x.1 (.inl none) ≠ 0 → F.1 x = 0 := by
    intro x hκ
    have he : (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) = fun s => x.1 (.inl s) := by
      funext s
      exact Function.update_of_ne Sum.inl_ne_inr _ _
    have hx' : Function.update x.1 (.inr none) (x.1 (.inl none)) ∈ opens_sigma_g g := by
      show (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) ∈ invertible_matrix_opens g
      rw [he]
      exact x.2
    have hd := hdiag ⟨_, hx'⟩ (by simp)
    have hh := hF x ⟨_, hx'⟩ fun t ht => (Function.update_of_ne ht _ _).symm
    simp only [hd, mul_zero, Function.update_self] at hh
    exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ hκ)
  have hκ : include_algebra_map g (scalar_at_none g) * F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show x.1 (.inl none) * F.1 x = 0
    by_cases h0 : x.1 (.inl none) = 0
    · rw [h0, zero_mul]
    · rw [hpos x h0, mul_zero]
  have kernel_nonzero : include_algebra_map g (scalar_at_none g) ≠ 0 := by
    obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
    have hx : (Sum.elim (fun o => o.elim 1 t) 0 : sigma_g_type g → ℂ) ∈ opens_sigma_g g := ht
    intro h0
    have h1 : (1 : ℂ) = 0 := congrArg (fun f : extended_algebra_abbreviation g => f.1 ⟨_, hx⟩) h0
    exact one_ne_zero h1
  exact (mul_eq_zero.1 hκ).resolve_left kernel_nonzero

end bounded_height_framework_2.gaussian_theta_transformations
