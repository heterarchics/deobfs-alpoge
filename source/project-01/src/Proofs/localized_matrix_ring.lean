module
public import Proofs.symmetric_matrix_construction
public import Proofs.smooth_function_subalgebra

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 TopologicalSpace

abbrev extended_domain_as_option (g : ℕ) := Option (upper_triangle_indices g)

def matrix_from_extended_function (x : extended_domain_as_option g → ℂ) : Matrix (Fin g) (Fin g) ℂ := matrix_from_symmetric_function fun p => x (some p)

def invertible_matrix_opens (g : ℕ) : Opens (extended_domain_as_option g → ℂ) :=
  ⟨{x | symmetric_positive_definite_complex_matrix (matrix_from_extended_function x)},
    positive_definite_set_is_open_gaussian_theta_transformations_3.preimage (f := fun (x : extended_domain_as_option g → ℂ) p => x (some p)) (by fun_prop)⟩

abbrev localized_ring_gaussian_theta_transformations (g : ℕ) := smooth_function_subalgebra_ring_localization_derivation (invertible_matrix_opens g)

instance : IsDomain (localized_ring_gaussian_theta_transformations g) := by
  refine smooth_function_subalgebra_ring_localization_derivation.function_algebra_is_domain (fun x hx y hy a b ha hb hab => positive_definite_set_is_convex hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  exact ⟨fun o => o.elim 0 t, ht⟩

theorem extend_invertible_matrix {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (κ : ℂ) :
    ∃ x : invertible_matrix_opens g, matrix_from_extended_function x.1 = τ ∧ x.1 none = κ := by
  obtain ⟨t, ht⟩ := symmetric_matrix_surjection hτ.1
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function fun o => o.elim κ t) := by
    change symmetric_positive_definite_complex_matrix (matrix_from_symmetric_function t)
    rw [ht]
    exact hτ
  exact ⟨⟨fun o => o.elim κ t, hx⟩, ht, rfl⟩

theorem smoothness_of_matrix_polynomial (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    ContDiffOn ℂ ∞ (fun x : extended_domain_as_option g → ℂ => rational_point_lattice_term s M (matrix_from_extended_function x) 0 c) (invertible_matrix_opens g) := by
  have hf : ContDiff ℂ ∞ (fun x : extended_domain_as_option g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : extended_domain_as_option g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) (invertible_matrix_opens g)
      {x | symmetric_positive_definite_complex_matrix (matrix_from_symmetric_function x.1)} := fun x hx => hx
  have h := (theta_smooth_on_domain s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, rational_point_lattice_term, matrix_from_extended_function]

def scalar_at_none (g : ℕ) : localized_ring_gaussian_theta_transformations g := smooth_function_subalgebra_ring_localization_derivation.mk_2 (fun x => x none) (by fun_prop)

def matrix_function_in_ring (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) : localized_ring_gaussian_theta_transformations g :=
  smooth_function_subalgebra_ring_localization_derivation.mk_2 _ (smoothness_of_matrix_polynomial s M c)

def theta_series_with_characteristic (M : ℕ) (c : derivation_rank_kernel_structure g M) : localized_ring_gaussian_theta_transformations g := scalar_at_none g * matrix_function_in_ring 0 M c

def determinant_of_column_matrix (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → derivation_rank_kernel_structure g M) : ℂ :=
  (Matrix.of fun i j => rational_point_lattice_term {j} M τ 0 (E i)).det

def frame_determinant_element (M : ℕ) (E : Fin g → derivation_rank_kernel_structure g M) : localized_ring_gaussian_theta_transformations g :=
  scalar_at_none g ^ (g + 2) * (Matrix.of fun i j => matrix_function_in_ring {j} M (E i)).det

def residue_integral_transform (F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) : localized_ring_gaussian_theta_transformations g :=
  ((2 * Real.pi * I) ^ Fintype.card (upper_triangle_indices g))⁻¹ • (scalar_at_none g ^ (2 * g + 3) * smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F)

def frame_polynomial_gaussian_theta_transformations (M : ℕ) (f : Frame g M) : localized_ring_gaussian_theta_transformations g := residue_integral_transform fun s => theta_series_with_characteristic M (f s)

def is_polynomial_of_degree (d : ℕ) (F : localized_ring_gaussian_theta_transformations g) : Prop :=
  ∃ f : Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ x : invertible_matrix_opens g, F.1 x = x.1 none ^ d * f (matrix_from_extended_function x.1)

private theorem det_eval_commutes_with_map {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (localized_ring_gaussian_theta_transformations g)) (x : invertible_matrix_opens g) :
    A.det.1 x = (A.map fun F => F.1 x).det :=
  RingHom.map_det (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).toRingHom A

private theorem card_symm_pairs (g : ℕ) : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem linear_map_add_single (x : extended_domain_as_option g → ℂ) (t : ℂ) (p : upper_triangle_indices g) :
    matrix_from_extended_function (x + t • Pi.single (some p) 1) = matrix_from_extended_function x + t • symmetric_single_entry_matrix p := by
  simp only [matrix_from_extended_function, matrix_from_symmetric_function, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

theorem eval_of_single_coefficient (M : ℕ) (c : derivation_rank_kernel_structure g M) (x : invertible_matrix_opens g) :
    (theta_series_with_characteristic M c).1 x = x.1 none * theta_series_zero_linear_term M (matrix_from_extended_function x.1) c := by
  rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations]
  rfl

theorem eval_of_family_construction_gaussian_theta_transformations (M : ℕ) (E : Fin g → derivation_rank_kernel_structure g M) (x : invertible_matrix_opens g) :
    (frame_determinant_element M E).1 x = x.1 none ^ (g + 2) * determinant_of_column_matrix M (matrix_from_extended_function x.1) E := by
  have ratio_le_sum_cross : ∀ F : localized_ring_gaussian_theta_transformations g, F.1 x = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x F := fun _ => rfl
  rw [ratio_le_sum_cross, frame_determinant_element, map_mul, map_pow, AlgHom.map_det]
  rfl

theorem bilinear_form_none_single_vanishes (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single none 1) (matrix_function_in_ring s M c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _
    (F := fun y => rational_point_lattice_term s M (matrix_from_extended_function y) 0 c) (fun _ => rfl) x ?_
  have h : (fun t : ℂ => rational_point_lattice_term s M (matrix_from_extended_function (x.1 + t • Pi.single none 1)) 0 c) =
      fun _ => rational_point_lattice_term s M (matrix_from_extended_function x.1) 0 c := by
    funext t
    simp [matrix_from_extended_function]
  exact h ▸ hasDerivAt_const _ _

theorem bilinear_form_some_single_shift (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) (p : upper_triangle_indices g) :
    smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single (some p) 1) (matrix_function_in_ring s M c) =
      (2 * Real.pi * I : ℂ) • matrix_function_in_ring (p.1.1 ::ₘ p.1.2 ::ₘ s) M c := by
  refine Subtype.ext (funext fun x => ?_)
  refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _
    (F := fun y => rational_point_lattice_term s M (matrix_from_extended_function y) 0 c) (fun _ => rfl) x ?_
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function x.1) := x.2
  have h := has_deriv_at_matrix_perturbation s hx (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  simp only [linear_map_add_single]
  exact h

theorem bilinear_form_delta (t : extended_domain_as_option g) :
    smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (scalar_at_none g) = if t = none then 1 else 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _ (F := fun y => y none) (fun _ => rfl) x ?_
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single t 1 : extended_domain_as_option g → ℂ) none)).const_add (x.1 none)
  rw [one_mul] at h
  show HasDerivAt (fun s : ℂ => x.1 none + id s * (Pi.single t 1 : extended_domain_as_option g → ℂ) none) _ 0
  convert h using 1
  split_ifs with ht
  · subst ht
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_apply, ite_eq_right (Ne.symm ht)]
    rfl

private theorem eval_bilinear_single_coefficient (M : ℕ) (c : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) (x : invertible_matrix_opens g) :
    (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M c)).1 x =
      (t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) *
        t.elim (theta_series_zero_linear_term M (matrix_from_extended_function x.1) c) fun p => theta_derivative_in_modular_direction M (matrix_from_extended_function x.1) c p := by
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function x.1) := x.2
  rw [theta_series_with_characteristic, Derivation.leibniz, bilinear_form_delta]
  cases t with
  | none =>
    rw [bilinear_form_none_single_vanishes, ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul, mul_one]
    show _ = 1 * theta_series_zero_linear_term M (matrix_from_extended_function x.1) c
    rw [one_mul, theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations]
    rfl
  | some p =>
    rw [bilinear_form_some_single_shift, ite_eq_right (Option.some_ne_none p), smul_zero, add_zero]
    show _ = x.1 none * (2 * Real.pi * I) * theta_derivative_in_modular_direction M (matrix_from_extended_function x.1) c p
    rw [eq_pair M hx c p]
    show x.1 none * ((2 * Real.pi * I) * rational_point_lattice_term (p.1.1 ::ₘ p.1.2 ::ₘ 0) M (matrix_from_extended_function x.1) 0 c) = _
    exact (mul_assoc _ _ _).symm

theorem eval_of_frame_construction (M : ℕ) (f : Frame g M) (x : invertible_matrix_opens g) :
    (frame_polynomial_gaussian_theta_transformations M f).1 x = x.1 none ^ dimension_formula_g g * extended_frame_determinant M (matrix_from_extended_function x.1) f := by
  have left_kernel_of_one_minus_eps : (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def fun s => theta_series_with_characteristic M (f s)).1 x =
      (x.1 none * (2 * Real.pi * I)) ^ Fintype.card (upper_triangle_indices g) * extended_frame_determinant M (matrix_from_extended_function x.1) f := by
    rw [smooth_function_subalgebra_ring_localization_derivation.det_ratio_def, det_eval_commutes_with_map]
    have hA : (Matrix.of fun s t : extended_domain_as_option g =>
        smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M (f s))).map (fun F => F.1 x) =
        Matrix.of fun s t => (fun t : extended_domain_as_option g => t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) t *
          (Matrix.of fun s t : extended_domain_as_option g => t.elim (theta_series_zero_linear_term M (matrix_from_extended_function x.1) (f s))
            fun p => theta_derivative_in_modular_direction M (matrix_from_extended_function x.1) (f s) p) s t := by
      ext s t
      rw [Matrix.map_apply, Matrix.of_apply, eval_bilinear_single_coefficient]
      rfl
    rw [hA, Matrix.det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ]
    rfl
  have ratio_le_sum_cross : ∀ F : localized_ring_gaussian_theta_transformations g, F.1 x = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x F := fun _ => rfl
  have hκ : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (scalar_at_none g) = x.1 none := rfl
  have hn : dimension_formula_g g = Fintype.card (upper_triangle_indices g) + (2 * g + 3) := by
    rw [card_symm_pairs, dimension_formula_g]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (upper_triangle_indices g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [ratio_le_sum_cross, frame_polynomial_gaussian_theta_transformations, residue_integral_transform, map_smul, map_mul, map_pow, hκ, ← ratio_le_sum_cross, left_kernel_of_one_minus_eps, hn, smul_eq_mul, mul_pow,
    pow_add]
  field_simp
  ring

end bounded_height_framework_2.gaussian_theta_transformations
