module
public import Proofs.algebra_map_adjoin

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M s : ℕ}

private theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B]
    (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) : e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem ball_containment_preserved_under_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {b : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions b P) : bounded_height_number_field_conditions b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem option_sum_eval_inl (o : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) :
    fraction_ring_lift_to_target g (algebra_map_option_sum g M o) = global_target_map g M (.inl o) :=
  IsFractionRing.lift_algebraMap _ _

private theorem frame_power_property_transfer {k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : frame_dependent_vanishing s M k u)
    (f : Frame g M) {F : localized_ring_gaussian_theta_transformations g} (hF : ∀ x : invertible_matrix_opens g, F.1 x = x.1 none ^ k * u (matrix_from_extended_function x.1)) :
    bounded_dependence_with_constant s (fun i => fraction_ring_lift_to_target g (embed_into_ring_of_integers M (f i))) (alg_hom_to_extension g F) := by
  obtain ⟨P, hP0, hPb, hP⟩ := h f
  refine ⟨P, hP0, hPb, ?_⟩
  have ratio_le_sum_cross : (fun o : Option (Option (upper_triangle_indices g)) =>
      o.elim (alg_hom_to_extension g F) fun i => fraction_ring_lift_to_target g (embed_into_ring_of_integers M (f i))) =
      fun o => alg_hom_to_extension g (o.elim F fun i => theta_series_with_characteristic M (f i)) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact IsFractionRing.lift_algebraMap _ _
  rw [ratio_le_sum_cross, ← ring_hom_commutes_with_aeval_gaussian_theta_transformations (alg_hom_to_extension g)]
  convert map_zero (alg_hom_to_extension g)
  refine Subtype.ext (funext fun x => ?_)
  change bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (aeval _ P) = 0
  rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations]
  convert hP (x.1 none, matrix_from_extended_function x.1) x.2 using 2
  congr 1
  funext o
  cases o with
  | none => exact hF x
  | some i => exact eval_of_single_coefficient M (f i) x

theorem sum_property_inl_some (hR : multi_level_vanishing g M s) (f : Frame g M)
    (o : derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) :
    bounded_dependence_with_constant s (fun i => fraction_ring_lift_to_target g (embed_into_ring_of_integers M (f i))) (global_target_map g M (.inl (some o))) := by
  obtain ⟨h1, h2, h3, -⟩ := hR
  rcases o with a | f' | E
  · exact frame_power_property_transfer (h1 a) f fun x => (eval_of_single_coefficient M a x).trans (by rw [pow_one])
  · exact frame_power_property_transfer (h2 f') f (eval_of_frame_construction M f')
  · exact frame_power_property_transfer (h3 E) f (eval_of_family_construction_gaussian_theta_transformations M E)

private def index_shift_embedding_simultaneous_vanishing_lift (g : ℕ) :
    Option (upper_triangle_indices g) ⊕ Fin (g + 2) → Option (Option (upper_triangle_indices g) ⊕ Fin (g + 1)) :=
  Sum.elim (fun i => some (.inl i)) (Fin.snoc (α := fun _ => Option (Option (upper_triangle_indices g) ⊕ Fin (g + 1)))
    (fun j => some (.inr j)) none)

private theorem index_shift_injective_simultaneous_vanishing_lift : Function.Injective (index_shift_embedding_simultaneous_vanishing_lift g) := by
  rintro (i | j) (i' | j') h
  · simpa [index_shift_embedding_simultaneous_vanishing_lift] using h
  · induction j' using Fin.lastCases <;> simp [index_shift_embedding_simultaneous_vanishing_lift] at h
  · induction j using Fin.lastCases <;> simp [index_shift_embedding_simultaneous_vanishing_lift] at h
  · induction j using Fin.lastCases <;> induction j' using Fin.lastCases <;> simp_all [index_shift_embedding_simultaneous_vanishing_lift]

theorem mixed_sum_property (hR : multi_level_vanishing g M s) (f : Frame g M) (c : Fin (g + 1) → derivation_rank_kernel_structure g M)
    (a : derivation_rank_kernel_structure g M) :
    bounded_dependence_with_constant s (Sum.elim (fun i => fraction_ring_lift_to_target g (embed_into_ring_of_integers M (f i))) fun j => algebra_map_coefficient M (c j))
      (algebra_map_coefficient M a) := by
  set c' : Fin (g + 2) → derivation_rank_kernel_structure g M := Fin.snoc (α := fun _ => derivation_rank_kernel_structure g M) c a with hc'
  obtain ⟨P, hP0, hPb, hP⟩ := hR.2.2.2 f c'
  refine ⟨rename (index_shift_embedding_simultaneous_vanishing_lift g) P, fun h => hP0 (rename_injective _ index_shift_injective_simultaneous_vanishing_lift (by rw [h, map_zero])),
    ball_containment_preserved_under_rename index_shift_injective_simultaneous_vanishing_lift hPb, ?_⟩
  let W : Option (upper_triangle_indices g) ⊕ Fin (g + 2) → extended_algebra_abbreviation g :=
    Sum.elim (fun i => include_algebra_map g (theta_series_with_characteristic M (f i))) fun j => normalized_polynomial M (c' j)
  have ratio_le_sum_cross : (fun o : Option (Option (upper_triangle_indices g) ⊕ Fin (g + 1)) => o.elim (algebra_map_coefficient M a)
      (Sum.elim (fun i => fraction_ring_lift_to_target g (embed_into_ring_of_integers M (f i))) fun j => algebra_map_coefficient M (c j))) ∘
      index_shift_embedding_simultaneous_vanishing_lift g = fun i => algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (W i) := by
    funext i
    rcases i with i | j
    · exact IsFractionRing.lift_algebraMap _ _
    · induction j using Fin.lastCases with
      | last => simp [index_shift_embedding_simultaneous_vanishing_lift, W, hc', algebra_map_coefficient]
      | cast j => simp [index_shift_embedding_simultaneous_vanishing_lift, W, hc', algebra_map_coefficient]
  rw [aeval_rename, ratio_le_sum_cross, ← ring_hom_commutes_with_aeval_gaussian_theta_transformations (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g))]
  convert map_zero (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g))
  refine Subtype.ext (funext fun x => ?_)
  change bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (aeval W P) = 0
  rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations]
  convert hP ((x.1 (.inl none), x.1 (.inr none)), matrix_from_extended_function (fun t => x.1 (.inl t)), fun j => x.1 (.inr (some j)))
    x.2 using 2
  congr 1
  funext i
  rcases i with i | j
  · exact eval_of_single_coefficient M (f i) ⟨fun t => x.1 (.inl t), x.2⟩
  · change x.1 (.inr none) * rational_point_lattice_term 0 M _ _ (c' j) = _
    simp only [Sum.elim_inr, eq_zero_gaussian_theta_transformations, one_smul]

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
