import Proofs.homogeneous_ideal_properties
import Proofs.separating_vector_jacobian
import Proofs.ideal_radical_properties
import Proofs.matrix_substitution_endomorphism
import Proofs.jacobian_submatrix_determinant
set_option autoImplicit false

noncomputable section
open MvPolynomial Set IsLocalRing derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.good_ideal_structure_2

namespace ideal_saturation_main_theorems.W
namespace lie_algebra_analytic
variable {N n d a b σ D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (exponential_map_posdef N K)}

theorem hom (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.comap (map O.subtype), ∀ m, homogeneousComponent m f ∈ I.comap (map O.subtype) :=
  fun f p m => Ideal.mem_comap.2 (by rw [graded_map_preserves_homogeneous_components]; exact h _ p m)

theorem index_type_constructor [CharZero K] [IsAlgClosed K] (o : auxiliary_data_spectral_sl2_analytic) (la : entropy_admissibility) (sr : alg_hom_smoothness) (subring_of_pairs : filtration_data_structure_module_map_teichmuller)
    (fourier_transform_sum_b_identity : ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (G : Fin c → exponential_map_posdef c F) (x : Fin c → L) (t : exponential_map_posdef c F),
      (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) → aeval x (det_update_col_def G id id) ≠ 0 → t.totalDegree ≤ 1 →
        ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0)
    (le : N + d ≤ σ) (ex_mem_degree_sum : entropy_axioms_full n d a b I) {κ : Fin (N - (n + 1)) → Fin N} (i : κ.Injective)
    (proper_subgroup_existence : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) z, is_pull_family (I.comap (map O.subtype)) (φ.comp (residue O)) z → ∃ l ∉ range κ, z l ≠ 0)
    {x : Fin N → ResidueField O} (x0 : x ≠ 0)
    (ta : is_pull_family (I.comap (map O.subtype)) (residue O) x → ∀ v ∈ base_to_add_hom (I.comap (map O.subtype)) (residue O) x, (∀ l ∉ range κ, v l = 0) → v = 0)
    (va : ∀ f ∈ I.comap (map O.subtype), f.IsHomogeneous D → eval₂ (residue O) x f = 0) : is_pull_family (I.comap (map O.subtype)) (residue O) x ∧
      ∃ G : Fin (N - (n + 1)) → exponential_map_posdef N O, (∀ j, G j ∈ I.comap (map O.subtype) ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (det_update_col_def G id κ) ≠ 0 := by
  classical
  have := implies_alg_closed O
  obtain ⟨sum_is_type_fn, hI, -⟩ := (la N n K I).1 d a b ex_mem_degree_sum
  have nN := ((la N n K I).2 sum_is_type_fn).2.2 inferInstance
  have equiv_via_e6 : I = saturation_2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext ex_mem_degree_sum.cut
  obtain ⟨P, pr, hP, ln⟩ := ex_mem_degree_sum.integral K (RingHom.id K)
  obtain rfl : P = I := Ideal.ext fun f => by
    rw [hP, show (map (RingHom.id K) : exponential_map_posdef N K →+* exponential_map_posdef N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id, ← index_type_main.mem_radical_iff_2, equiv_via_e6, index_type_main.radical_idempotent]
  obtain ⟨L, _, _, ξ, det_nonzero_adjoin, hξ⟩ := build_monic_poly P
  have on : is_pull_family P (algebraMap K L) ξ := ⟨fun z => X_ne_zero (R := K) (⟨0, by omega⟩ : Fin N) (ln _ ((hξ _).2 (by simp [z])) (isHomogeneous_X _ _)), fun f m => (hξ f).1 m⟩
  have left_kernel_of_one_minus_eps : ∀ f, f ∈ P.comap (map O.subtype) ↔ aeval ξ (map O.subtype f) = 0 := fun f => hξ _
  have h_wronskian_commute : ∀ f, eval₂ ((algebraMap K L).comp O.subtype) ξ f = aeval ξ (map O.subtype f) := fun f => (eval₂_map _ _ _ _).symm
  have it := subring_of_pairs N O L ((algebraMap K L).comp O.subtype) _ (range κ)ᶜ ξ (hom hI) (fun f m => (h_wronskian_commute f).trans ((left_kernel_of_one_minus_eps f).1 m)) proper_subgroup_existence
  obtain ⟨Z, h_measurable_3, morphism_evaluation_at_points⟩ := n_lt_T_bound _ (residue O) x it
  rw [show range ((algebraMap K L).comp O.subtype) = algebraMap K L '' O from Set.ext fun y =>
    ⟨fun ⟨u, e⟩ => ⟨u, u.2, e⟩, fun ⟨u, m, e⟩ => ⟨⟨u, m⟩, e⟩⟩] at it
  obtain ⟨w, li, hw⟩ := sum_is_type_fn.smooth L _ ξ on.1 on.2
  have lF : Subring.closure (algebraMap K L '' O ∪ ξ '' (range κ)ᶜ) ≤ (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)).toSubring := Subring.closure_le.2
    (union_subset (image_subset_iff.2 fun u _ => IntermediateField.algebraMap_mem _ u) (IntermediateField.subset_adjoin K _))
  obtain ⟨inj, forall_measurable⟩ := image_of_e_as_finset o.derive o.derivation_axioms_2 i det_nonzero_adjoin (by omega) li (fun v m f z => hw.le m f ((hξ f).2 z)) fun l =>
    ((it l).map_of_comp_eq (T := IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) ((Subring.subtype _).codRestrict _ fun u => lF u.2) (RingHom.id L) rfl).isAlgebraic
  obtain ⟨G, mG, polynomial_evaluation_pairing⟩ := submatrix_nonsingular_from_rank (algebraMap K L) ξ {g | g ∈ P ∧ g.IsHomogeneous d} i fun v h => inj v (hw.ge (by
    have s : Ideal.span {g | g ∈ P ∧ g.IsHomogeneous d} ≤ index_type_main.joint_vanishing_ideal (algebraMap K L) ξ v := Ideal.span_le.2 fun f m => (index_type_main.joint_vanishing_ideal_mem_iff _ _ _ f).2 ⟨on.2 f m.1, h f m⟩
    rw [equiv_via_e6, index_type_main.vanishing_agrees_under_localization _ _ _ ⟨on.1, fun f m => ((index_type_main.joint_vanishing_ideal_mem_iff _ _ _ f).1 (s m)).1⟩]
    exact fun f m => ((index_type_main.joint_vanishing_ideal_mem_iff _ _ _ f).1 (s m)).2))
  obtain ⟨θ, hθ⟩ := root_element (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) i fun l m => IntermediateField.subset_adjoin K _ ⟨l, m, rfl⟩
  have : CharZero (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) := algebraRat.charZero _
  obtain ⟨l, xl⟩ := Function.ne_iff.1 x0
  have one : ∀ s : Fin N → ResidueField O, (∀ u ∈ (· - x) '' Z, ∑ i, s i * u i = 0 → u = 0) → is_pull_family (P.comap (map O.subtype)) (residue O) x ∧
      ∃ f, (f ∈ P.comap (map O.subtype) ∧ f.IsHomogeneous D) ∧ ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * s (κ j) := fun s hs => by
    choose t ht using fun l => residue_surjective (s l)
    obtain ⟨χ, chi_zero_eq_y, h_independence_3, h_sep_3⟩ := fourier_transform_sum_b_identity _ (by omega) _ L (fun j => θ (G j)) (ξ ∘ κ) (θ (∑ l, C (t l : K) * X l))
      (fun j => ⟨(hθ _).2.1.trans ((mG j).2.totalDegree_le.trans (by omega)), (hθ _).1.trans ((hξ _).1 (mG j).1)⟩)
      (by
        rw [show det_update_col_def (fun j => θ (G j)) id id = θ (det_update_col_def G id κ) from (congrArg Matrix.det (Matrix.ext fun p q => (hθ (G p)).2.2 q)).trans (θ.map_det _).symm, (hθ _).1]
        exact polynomial_evaluation_pairing)
      ((hθ _).2.1.trans (IsHomogeneous.sum _ _ 1 fun l _ => isHomogeneous_C_mul_X _ l).totalDegree_le)
    rw [(hθ _).1, show aeval ξ (∑ l, C (t l : K) * X l : exponential_map_posdef N K) = ∑ l, (t l : K) • ξ l by simp [Algebra.smul_def]] at h_sep_3
    obtain ⟨f, coeff_lift_surjective, m, squared_base_times_linear_param, hf, f1, f2⟩ := sr N _ D K L O ξ κ _ t x χ left_kernel_of_one_minus_eps (hom hI) forall_measurable it chi_zero_eq_y h_independence_3 h_sep_3 fun k _ φ z p q r => by
      obtain ⟨y, my, rfl⟩ := morphism_evaluation_at_points k φ z (fun f e => p f ((left_kernel_of_one_minus_eps f).2 ((h_wronskian_commute f).symm.trans e))) q
      rw [sub_eq_zero.1 (hs _ ⟨y, my, rfl⟩ (φ.injective (by simpa [ht] using r)))]
    have mF : X l ^ (D - m) * f ∈ P.comap (map O.subtype) ∧ (X l ^ (D - m) * f).IsHomogeneous D :=
      ⟨Ideal.mul_mem_left _ _ coeff_lift_surjective, by simpa [Nat.sub_add_cancel squared_base_times_linear_param] using (isHomogeneous_X_pow l (D - m)).mul hf⟩
    have z := va _ mF.1 mF.2
    rw [eval₂_mul, eval₂_pow, eval₂_X] at z
    replace z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ xl)
    have j_invariant_formula : is_pull_family (P.comap (map O.subtype)) (residue O) x := ⟨x0, fun g p => by_contra fun q => f1 ⟨g, p, q⟩ z⟩
    obtain ⟨H, scaled_square_minus_one, hom_exists⟩ := submatrix_nonsingular_from_rank (residue O) x (P.comap (map O.subtype)) i (ta j_invariant_formula)
    obtain ⟨u, u0, hu⟩ := f2 H scaled_square_minus_one j_invariant_formula.2 hom_exists
    refine ⟨j_invariant_formula, _, mF, x l ^ (D - m) * u, mul_ne_zero (pow_ne_zero _ xl) u0, fun j => ?_⟩
    rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, z, hu, ht, eval₂_pow, eval₂_X]
    ring
  obtain ⟨s₀, h₀⟩ := exists_close_index (h_measurable_3.image (· - x))
  obtain ⟨s, hs, snd_equivariant_maps_and_constructible_functions_2⟩ := separating_vectors_with_nonsingular_matrix (h_measurable_3.image (· - x)) i
  choose f coeff_lift_surjective u u0 hu using fun p => (one _ (hs p)).2
  refine ⟨(one _ h₀).1, f, coeff_lift_surjective, ?_⟩
  rw [show eval₂ (residue O) x (det_update_col_def f id κ) = (Matrix.of fun p j => u p * (Matrix.of fun p j => s p (κ j)) p j).det from
    ((eval₂Hom (residue O) x).map_det _).trans (congrArg Matrix.det (Matrix.ext hu)), Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => u0 p) snd_equivariant_maps_and_constructible_functions_2
end lie_algebra_analytic
open lie_algebra_analytic

theorem algebraic_closure_nonvanishing_chain : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → entropy_admissibility → bounded_degree_nonvanishing_property_ideal_theory_main → alg_hom_smoothness → linear_independence_GL_reduction_property → filtration_data_structure_module_map_teichmuller → alg_closed_nonvanishing_property := by
  rintro o e la ⟨c, cc, fourier_transform_sum_b_identity⟩ sr weight_sum_equals_fderiv_ratio subring_of_pairs
  refine ⟨fun σ => σ + c σ, ((e id c).2 Computable.id cc).1, fun σ => ⟨Nat.le_add_right _ _, fun N n d a b K _ _ O I le ex_mem_degree_sum sum_is_type_fn cl x x0 va => ?_⟩⟩
  have := implies_alg_closed O
  have pointwise_subset_of_family_eq := o.subst
  have left_kernel_of_one_minus_eps := hom (O := O) ((la N n K I).1 d a b ex_mem_degree_sum).2.1
  have nN := ((la N n O _).2 sum_is_type_fn).2.2 inferInstance
  obtain ⟨w, li, hw⟩ : ∃ w : Fin (n + 1) → Fin N → ResidueField O, LinearIndependent (ResidueField O) w ∧ (is_pull_family (I.comap (map O.subtype)) (residue O) x →
      (Submodule.span (ResidueField O) (range w) : Set _) = base_to_add_hom (I.comap (map O.subtype)) (residue O) x) := by
    by_cases h : is_pull_family (I.comap (map O.subtype)) (residue O) x
    · exact (sum_is_type_fn.smooth _ _ x h.1 h.2).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨_, (Pi.basisFun (ResidueField O) (Fin N)).linearIndependent.comp _ (Fin.castLE_injective nN), fun p => absurd p h⟩
  obtain ⟨g', κ, i, proper_subgroup_existence, ta⟩ := weight_sum_equals_fderiv_ratio N n _ _ w (((la N n O _).2 sum_is_type_fn).2.1 _ (residue O)) (fun f p m => by
    obtain ⟨f, q, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 p
    rw [← graded_map_preserves_homogeneous_components]
    exact Ideal.mem_map_of_mem _ (left_kernel_of_one_minus_eps f q m)) li
  obtain ⟨g, rfl⟩ := lift g'
  have mv : (move (Matrix.GeneralLinearGroup.map O.subtype g) I).comap (map O.subtype) = move g (I.comap (map O.subtype)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, rational_or_closure_prop.mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, rational_or_closure_prop.mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, Ideal.mem_comap, ((pointwise_subset_of_family_eq N O f).2.2.2.2.2.1 K O.subtype).1, ← map_inv]
    rfl
  have nested_aeval_evaluation_map : (g.val.map (residue O)).mulVec ((g⁻¹.val.map (residue O)).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have k := index_type_constructor (D := σ + c σ) (O := O) (x := (g⁻¹.val.map (residue O)).mulVec x) o la sr subring_of_pairs
    (fun r h F L _ _ _ _ G y t p q s => (fourier_transform_sum_b_identity σ r h F L G y t p q s).imp fun χ u => ⟨u.1, u.2.1.trans (Nat.le_add_left _ _), u.2.2⟩) le
    ((o.gl_action_preserves_val N n a b K I (Matrix.GeneralLinearGroup.map O.subtype g)).2 d ex_mem_degree_sum) i
  rw [mv] at k
  obtain ⟨j_invariant_formula, G, mG, polynomial_evaluation_pairing⟩ := k (fun k _ φ z p => proper_subgroup_existence k φ z (by rw [← rational_or_closure_prop.move_map_ring_hom pointwise_subset_of_family_eq]; exact (index_type_main.invariant_under_automorphism _ _ φ z).2 p))
    (fun z => x0 (by rw [← nested_aeval_evaluation_map, z, Matrix.mulVec_zero])) (fun p v q => ta v (by
      rw [rational_or_closure_prop.mem_gen_subst_iff pointwise_subset_of_family_eq, nested_aeval_evaluation_map] at p
      rw [rational_or_closure_prop.move_gl_preserves_tangent_space pointwise_subset_of_family_eq, nested_aeval_evaluation_map, ← hw p] at q
      exact q)) fun f p q => by
      rw [← rational_or_closure_prop.eval_subst_eq_height_degree_bounds_2]
      exact va _ ((rational_or_closure_prop.mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq g _ f).1 p) ((pointwise_subset_of_family_eq N O f).2.2.1 _ _ q)
  rw [rational_or_closure_prop.mem_gen_subst_iff pointwise_subset_of_family_eq, nested_aeval_evaluation_map] at j_invariant_formula
  obtain ⟨κ', h⟩ := height_bound_thue_siegel.nonvanishing_eval_subst_transfer _ x pointwise_subset_of_family_eq g⁻¹ polynomial_evaluation_pairing
  exact ⟨j_invariant_formula, _, κ', fun j => ⟨(rational_or_closure_prop.mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq g _ _).1 (mG j).1, (pointwise_subset_of_family_eq N O _).2.2.1 _ _ (mG j).2⟩, h⟩
end ideal_saturation_main_theorems.W
