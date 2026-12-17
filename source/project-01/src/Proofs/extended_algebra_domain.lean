module
public import Proofs.localized_matrix_ring
import Proofs.theta_function_identities

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 TopologicalSpace

abbrev sigma_g_type (g : ℕ) := extended_domain_as_option g ⊕ Option (Fin g)

def opens_sigma_g (g : ℕ) : Opens (sigma_g_type g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ invertible_matrix_opens g},
    (invertible_matrix_opens g).isOpen.preimage (f := fun (x : sigma_g_type g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev extended_algebra_abbreviation (g : ℕ) := smooth_function_subalgebra_ring_localization_derivation (opens_sigma_g g)

instance : IsDomain (extended_algebra_abbreviation g) := by
  refine smooth_function_subalgebra_ring_localization_derivation.function_algebra_is_domain (fun x hx y hy a b ha hb hab => positive_definite_set_is_convex hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def include_algebra_map (g : ℕ) : localized_ring_gaussian_theta_transformations g →ₐ[ℂ] extended_algebra_abbreviation g :=
  smooth_function_subalgebra_ring_localization_derivation.comap_alg_hom (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem cont_diff_on_extended_poly (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : sigma_g_type g → ℂ =>
      rational_point_lattice_term s M (matrix_from_extended_function fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (opens_sigma_g g) := by
  have hf : ContDiff ℂ ∞ (fun x : sigma_g_type g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : sigma_g_type g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (opens_sigma_g g) {x | symmetric_positive_definite_complex_matrix (matrix_from_symmetric_function x.1)} := fun x hx => hx
  exact ((theta_smooth_on_domain s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def constant_one_element (g : ℕ) : extended_algebra_abbreviation g := smooth_function_subalgebra_ring_localization_derivation.mk_2 (fun x => x (.inr none)) (by fun_prop)

def extended_polynomial (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : derivation_rank_kernel_structure g M) : extended_algebra_abbreviation g :=
  smooth_function_subalgebra_ring_localization_derivation.mk_2 _ (cont_diff_on_extended_poly s M c r)

def normalized_polynomial (M : ℕ) (c : derivation_rank_kernel_structure g M) : extended_algebra_abbreviation g := constant_one_element g * extended_polynomial 0 M 1 c

def derivation_j (j : Fin g) : Derivation ℂ (extended_algebra_abbreviation g) (extended_algebra_abbreviation g) :=
  (2 * Real.pi * I : ℂ)⁻¹ • smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inr (some j)) 1)

def derivation_t (t : extended_domain_as_option g) : Derivation ℂ (extended_algebra_abbreviation g) (extended_algebra_abbreviation g) :=
  smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inl t) 1)

private theorem restrict_inl_single_add (x : sigma_g_type g → ℂ) (u : ℂ) (t : extended_domain_as_option g) :
    (fun s => (x + u • Pi.single (.inl t) 1 : sigma_g_type g → ℂ) (.inl s)) =
      (fun s => x (.inl s)) + u • Pi.single t 1 := by
  funext s
  simp [Pi.single_apply]

private theorem restrict_inl_inr_single_zero (x : sigma_g_type g → ℂ) (u : ℂ) (o : Option (Fin g)) :
    (fun s => (x + u • Pi.single (.inr o) 1 : sigma_g_type g → ℂ) (.inl s)) = fun s => x (.inl s) := by
  funext s
  simp

private theorem map_single_some_add (y : extended_domain_as_option g → ℂ) (t : ℂ) (p : upper_triangle_indices g) :
    matrix_from_extended_function (y + t • Pi.single (some p) 1) = matrix_from_extended_function y + t • symmetric_single_entry_matrix p := by
  simp only [matrix_from_extended_function, matrix_from_symmetric_function, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem derivation_vanishes_on_invariant_gaussian_theta_transformations (v : sigma_g_type g → ℂ) (f : extended_algebra_abbreviation g)
    {F : (sigma_g_type g → ℂ) → ℂ}
    (h : ∀ x : opens_sigma_g g, f.1 x = F x) (hF : ∀ x (t : ℂ), F (x + t • v) = F x) :
    smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _ h x ?_
  simp only [hF]
  exact hasDerivAt_const _ _

private theorem eval_include_map (F : localized_ring_gaussian_theta_transformations g) (x : opens_sigma_g g) :
    (include_algebra_map g F).1 x = smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F fun s => x.1 (.inl s) :=
  (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x F ⟨fun s => x.1 (.inl s), x.2⟩).symm

theorem include_map_injective : Function.Injective (include_algebra_map g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : extended_algebra_abbreviation g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

theorem derivation_j_kills_base (j : Fin g) (F : localized_ring_gaussian_theta_transformations g) : derivation_j j (include_algebra_map g F) = 0 := by
  rw [derivation_j, Derivation.smul_apply, derivation_vanishes_on_invariant_gaussian_theta_transformations _ _
    (F := fun y => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F fun s => y (.inl s)) (eval_include_map F)
    fun x t => by rw [restrict_inl_inr_single_zero], smul_zero]

theorem eval_single_eq_eval_pi_single (t : extended_domain_as_option g) (F : localized_ring_gaussian_theta_transformations g) :
    derivation_t t (include_algebra_map g F) =
      include_algebra_map g (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) F) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : (fun s => x.1 (.inl s)) ∈ invertible_matrix_opens g := x.2
  refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _
    (F := fun y => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F fun s => y (.inl s)) (eval_include_map F) x ?_
  have hl : HasDerivAt (fun u : ℂ => (fun s => x.1 (.inl s)) + u • (Pi.single t 1 : extended_domain_as_option g → ℂ))
      (Pi.single t 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single t 1 : extended_domain_as_option g → ℂ)).const_add
      (fun s => x.1 (.inl s))
  have hF : HasFDerivAt (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F) (fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F) fun s => x.1 (.inl s))
      ((fun s => x.1 (.inl s)) + (0 : ℂ) • (Pi.single t 1 : extended_domain_as_option g → ℂ)) := by
    simpa using (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable F hx).hasFDerivAt
  simp only [restrict_inl_single_add]
  exact hF.comp_hasDerivAt (0 : ℂ) hl

theorem coefficient_at_index_zero (j : Fin g) : derivation_j j (constant_one_element g) = 0 := by
  rw [derivation_j, Derivation.smul_apply, derivation_vanishes_on_invariant_gaussian_theta_transformations _ _ (F := fun x => x (.inr none))
    (fun _ => rfl) fun x t => by simp, smul_zero]

theorem eval_at_zero_is_zero_gaussian_theta_transformations (t : extended_domain_as_option g) : derivation_t t (constant_one_element g) = 0 := by
  exact derivation_vanishes_on_invariant_gaussian_theta_transformations _ _ (F := fun x => x (.inr none)) (fun _ => rfl) fun x t => by simp

theorem coefficient_cons_multiset (j : Fin g) (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    derivation_j j (extended_polynomial s M 1 c) = extended_polynomial (j ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function fun t => x.1 (.inl t)) := x.2
  have hD : (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inr (some j)) 1) (extended_polynomial s M 1 c)).1 x =
      2 * Real.pi * I * (extended_polynomial (j ::ₘ s) M 1 c).1 x := by
    refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _ (F := fun y =>
      rational_point_lattice_term s M (matrix_from_extended_function fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
    have h := has_deriv_at_multiset_shift s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    simp only [zero_smul, add_zero] at h
    simp only [rational_point_lattice_term, restrict_inl_inr_single_zero]
    convert h using 1
    · funext u
      congr 1
      funext i
      simp [Pi.single_apply]
      ring
    · simp [Pi.single_apply, rational_point_lattice_term, extended_polynomial, smooth_function_subalgebra_ring_localization_derivation.mk_2]
  show (2 * Real.pi * I : ℂ)⁻¹ *
    (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inr (some j)) 1) (extended_polynomial s M 1 c)).1 x = _
  rw [hD, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

theorem eval_none_is_zero (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    derivation_t none (extended_polynomial s M 1 c) = 0 := by
  refine derivation_vanishes_on_invariant_gaussian_theta_transformations _ _ (F := fun y =>
    rational_point_lattice_term s M (matrix_from_extended_function fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) ?_
  intro x t
  simp only [restrict_inl_single_add]
  simp [matrix_from_extended_function]

theorem eval_some_is_complex_scalar (p : upper_triangle_indices g) (s : Multiset (Fin g)) (M : ℕ)
    (c : derivation_rank_kernel_structure g M) : derivation_t (some p) (extended_polynomial s M 1 c) =
      (2 * Real.pi * I : ℂ) • extended_polynomial (p.1.1 ::ₘ p.1.2 ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function fun t => x.1 (.inl t)) := x.2
  refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _ (F := fun y =>
    rational_point_lattice_term s M (matrix_from_extended_function fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
  have h := has_deriv_at_matrix_perturbation s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
    (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) p
  simp only [rational_point_lattice_term, restrict_inl_single_add, map_single_some_add]
  convert h using 1
  · funext u
    congr 1
    funext i
    simp
  · rfl

theorem zero_exponent_eq (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    extended_polynomial s M 0 c = include_algebra_map g (matrix_function_in_ring s M c) := by
  refine Subtype.ext (funext fun x => ?_)
  show rational_point_lattice_term s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) c = rational_point_lattice_term s M _ 0 c
  rw [zero_smul]

theorem nonzero_gaussian_theta_transformations (M : ℕ) (c : derivation_rank_kernel_structure g M) : normalized_polynomial M c ≠ 0 := by
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  have hτ : symmetric_positive_definite_complex_matrix (matrix_from_symmetric_function t) := ht
  obtain ⟨z₀, hz₀⟩ := nonvanishing_theta_function hτ
  have key := theta_function_shift_identity_gaussian_theta_transformations hτ.1 0 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (z₀ - matrix_from_symmetric_function t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ))
  rw [zero_add, sub_add_cancel] at key
  set w : Fin g → ℂ := z₀ - (matrix_from_symmetric_function t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) -
    fun j => ((c.2 j : ℕ) : ℂ) / M with hw
  have hx : (Sum.elim (fun o => o.elim 1 t) fun o => o.elim 1 w : sigma_g_type g → ℂ) ∈ opens_sigma_g g := hτ
  intro h
  have h1 := congrArg (fun f : extended_algebra_abbreviation g => f.1 ⟨_, hx⟩) h
  have complex_sign_to_zmod2 : (normalized_polynomial M c).1 ⟨_, hx⟩ = shifted_lattice_sum 0 (matrix_from_symmetric_function t) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (z₀ - matrix_from_symmetric_function t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) := by
    show 1 * rational_point_lattice_term 0 M _ ((1 : ℂ) • w) c = _
    rw [one_mul, one_smul, rational_point_lattice_term]
    congr 1
    funext j
    simp [hw]
  have kernel_nonzero : (normalized_polynomial M c).1 ⟨_, hx⟩ ≠ 0 := by
    rw [complex_sign_to_zmod2, key]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz₀
  exact kernel_nonzero h1

end bounded_height_framework_2.gaussian_theta_transformations
