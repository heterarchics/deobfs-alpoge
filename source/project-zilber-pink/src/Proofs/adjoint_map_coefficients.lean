import Mathlib
import Proofs.lie_algebra_derivation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix MvPolynomial
open matrix_degree_bounded (CoefficientData)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : CoefficientData} {n N : ℕ}

theorem ad_map_ring_hom_commutes (P : subspace_data_structure A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : vec_2 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [subspace_data_structure.ad, ad_equivariance, Matrix.sum_apply, map_sum]

theorem ad_map_ring_hom_frame_derivation_lift_3 (L : structure_alt_jac N) (ψ : B →+* B') (x : vec_2 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem discriminant_map_ring_hom (ψ : B →+* B') : (diag_weight_shift s B).map ψ = diag_weight_shift s B' := by
  ext i j; by_cases h : i = j <;> simp [diag_weight_shift, diagonal_apply, h]

theorem ad_mul_vector_expansion (L : structure_alt_jac N) (g : sq_matrix N B) (x : vec_2 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem ad_single_is_coefficient_map (P : subspace_data_structure A s.N n) (φ : A →+* B) (i : Fin s.N) : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
  simp [subspace_data_structure.ad, ad_equivariance, Pi.single_apply]

theorem unit_solution_characterization {P : subspace_data_structure A s.N n} {φ : A →+* B} {g : sq_matrix s.N B} (hu : IsUnit g)
    (hb : ∀ i, g * (P.c i).map φ = ad s.L B (fun a => g a i) * g) (hd : g * P.ad φ (φ ∘ P.h) = diag_weight_shift s B * g) :
    lie_subalgebra_carrier_condition P φ g := by
  refine ⟨hu, fun x => ?_, hd⟩
  calc g * P.ad φ x = ∑ i, x i • (g * (P.c i).map φ) := by
        simp [subspace_data_structure.ad, ad_equivariance, Matrix.mul_sum, Matrix.mul_smul]
    _ = ∑ i, x i • (ad s.L B (fun a => g a i) * g) := by simp only [hb]
    _ = ad s.L B (g *ᵥ x) * g := by rw [ad_mul_vector_expansion, Finset.sum_mul]; simp [Matrix.smul_mul]

theorem solution_implies_coefficient_adjoint_identity {P : subspace_data_structure A s.N n} {φ : A →+* B} {g : sq_matrix s.N B} (h : lie_subalgebra_carrier_condition P φ g) (i : Fin s.N) :
    g * (P.c i).map φ = ad s.L B (fun a => g a i) * g := by
  have e := h.2.1 (Pi.single i 1)
  rw [ad_single_is_coefficient_map] at e
  have h2 : g *ᵥ Pi.single i 1 = fun a => g a i := by funext a; simp [mulVec_single]
  rwa [h2] at e

variable (A N) in
abbrev mv_poly_fin_prod_vars := MvPolynomial (Fin N × Fin N) A

variable (A N) in
def generic_matrix_of_polynomial_vars : sq_matrix N (mv_poly_fin_prod_vars A N) := Matrix.of fun i j => X (i, j)

variable (P : subspace_data_structure A s.N n)

def defining_ideal_frame_derivation_lift : Ideal (mv_poly_fin_prod_vars A s.N) := Ideal.span
  ({r | ∃ i a b, r = (generic_matrix_of_polynomial_vars A s.N * (P.c i).map (algebraMap A (mv_poly_fin_prod_vars A s.N)) -
      ad s.L (mv_poly_fin_prod_vars A s.N) (fun a => generic_matrix_of_polynomial_vars A s.N a i) * generic_matrix_of_polynomial_vars A s.N) a b} ∪
    {r | ∃ a b, r = (generic_matrix_of_polynomial_vars A s.N * P.ad (algebraMap A (mv_poly_fin_prod_vars A s.N)) (algebraMap A _ ∘ P.h) - diag_weight_shift s (mv_poly_fin_prod_vars A s.N) * generic_matrix_of_polynomial_vars A s.N) a b})

abbrev away_localization_frame_derivation_lift (w : mv_poly_fin_prod_vars A s.N) := Localization.Away (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * w))

def quotient_to_away_frame_derivation_lift (w : mv_poly_fin_prod_vars A s.N) : mv_poly_fin_prod_vars A s.N →+* away_localization_frame_derivation_lift P w :=
  (algebraMap (mv_poly_fin_prod_vars A s.N ⧸ defining_ideal_frame_derivation_lift P) (away_localization_frame_derivation_lift P w)).comp (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P))

def base_to_away (w : mv_poly_fin_prod_vars A s.N) : A →+* away_localization_frame_derivation_lift P w := (quotient_to_away_frame_derivation_lift P w).comp (algebraMap A (mv_poly_fin_prod_vars A s.N))

def matrix_map_to_away (w : mv_poly_fin_prod_vars A s.N) : sq_matrix s.N (away_localization_frame_derivation_lift P w) := (generic_matrix_of_polynomial_vars A s.N).map (quotient_to_away_frame_derivation_lift P w)

theorem commutator_relation_map (f : mv_poly_fin_prod_vars A s.N →+* B) (i : Fin s.N) :
    (generic_matrix_of_polynomial_vars A s.N * (P.c i).map (algebraMap A (mv_poly_fin_prod_vars A s.N)) - ad s.L (mv_poly_fin_prod_vars A s.N) (fun a => generic_matrix_of_polynomial_vars A s.N a i) * generic_matrix_of_polynomial_vars A s.N).map f =
      (generic_matrix_of_polynomial_vars A s.N).map f * (P.c i).map (f.comp (algebraMap A (mv_poly_fin_prod_vars A s.N))) -
        ad s.L B (fun a => (generic_matrix_of_polynomial_vars A s.N).map f a i) * (generic_matrix_of_polynomial_vars A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, ad_map_ring_hom_frame_derivation_lift_3, Matrix.map_map]
  rfl

theorem ad_relation_map (f : mv_poly_fin_prod_vars A s.N →+* B) :
    (generic_matrix_of_polynomial_vars A s.N * P.ad (algebraMap A (mv_poly_fin_prod_vars A s.N)) (algebraMap A _ ∘ P.h) - diag_weight_shift s (mv_poly_fin_prod_vars A s.N) * generic_matrix_of_polynomial_vars A s.N).map f =
      (generic_matrix_of_polynomial_vars A s.N).map f * P.ad (f.comp (algebraMap A (mv_poly_fin_prod_vars A s.N))) (f.comp (algebraMap A (mv_poly_fin_prod_vars A s.N)) ∘ P.h) -
        diag_weight_shift s B * (generic_matrix_of_polynomial_vars A s.N).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, ad_map_ring_hom_commutes, discriminant_map_ring_hom]
  rfl

theorem ideal_in_kernel (f : mv_poly_fin_prod_vars A s.N →+* B) (hf : lie_subalgebra_carrier_condition P (f.comp (algebraMap A (mv_poly_fin_prod_vars A s.N))) ((generic_matrix_of_polynomial_vars A s.N).map f)) :
    defining_ideal_frame_derivation_lift P ≤ RingHom.ker f := by
  rw [defining_ideal_frame_derivation_lift, Ideal.span_le]
  rintro r (⟨i, a, b, rfl⟩ | ⟨a, b, rfl⟩)
  · have hz := commutator_relation_map P f i
    rw [solution_implies_coefficient_adjoint_identity hf i, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e
  · have hz := ad_relation_map P f
    rw [hf.2.2, sub_self] at hz
    have e := congrFun (congrFun hz a) b
    simpa using e

theorem away_satisfies_relations (w : mv_poly_fin_prod_vars A s.N) : lie_subalgebra_carrier_condition P (base_to_away P w) (matrix_map_to_away P w) := by
  have hq : ∀ r ∈ defining_ideal_frame_derivation_lift P, quotient_to_away_frame_derivation_lift P w r = 0 := fun r hr => by
    simp only [quotient_to_away_frame_derivation_lift, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have hunit : IsUnit (quotient_to_away_frame_derivation_lift P w ((generic_matrix_of_polynomial_vars A s.N).det * w)) :=
    IsLocalization.Away.algebraMap_isUnit (S := away_localization_frame_derivation_lift P w) (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * w))
  refine unit_solution_characterization ?_ (fun i => ?_) ?_
  · rw [isUnit_iff_isUnit_det, matrix_map_to_away, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [map_mul (quotient_to_away_frame_derivation_lift P w)] at hunit
    exact isUnit_of_mul_isUnit_left hunit
  · have e := commutator_relation_map P (quotient_to_away_frame_derivation_lift P w) i
    have z : (generic_matrix_of_polynomial_vars A s.N * (P.c i).map (algebraMap A (mv_poly_fin_prod_vars A s.N)) - ad s.L (mv_poly_fin_prod_vars A s.N) (fun a => generic_matrix_of_polynomial_vars A s.N a i) * generic_matrix_of_polynomial_vars A s.N).map
        (quotient_to_away_frame_derivation_lift P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm
  · have e := ad_relation_map P (quotient_to_away_frame_derivation_lift P w)
    have z : (generic_matrix_of_polynomial_vars A s.N * P.ad (algebraMap A (mv_poly_fin_prod_vars A s.N)) (algebraMap A _ ∘ P.h) - diag_weight_shift s (mv_poly_fin_prod_vars A s.N) * generic_matrix_of_polynomial_vars A s.N).map
        (quotient_to_away_frame_derivation_lift P w) = 0 := by
      ext a b; simp only [Matrix.map_apply, Matrix.zero_apply]
      exact hq _ (Ideal.subset_span (Or.inr ⟨a, b, rfl⟩))
    rw [z] at e
    exact sub_eq_zero.mp e.symm

theorem uniqueness_via_quotient (w : mv_poly_fin_prod_vars A s.N) (y₁ y₂ : away_localization_frame_derivation_lift P w →+* B) (h : y₁.comp (quotient_to_away_frame_derivation_lift P w) = y₂.comp (quotient_to_away_frame_derivation_lift P w)) : y₁ = y₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * w))) ?_
  refine Ideal.Quotient.ringHom_ext ?_
  simpa only [quotient_to_away_frame_derivation_lift, RingHom.comp_assoc] using h

theorem uniqueness_via_base_and_matrix (w : mv_poly_fin_prod_vars A s.N) (y₁ y₂ : away_localization_frame_derivation_lift P w →+* B) (h1 : y₁.comp (base_to_away P w) = y₂.comp (base_to_away P w))
    (h2 : (matrix_map_to_away P w).map y₁ = (matrix_map_to_away P w).map y₂) : y₁ = y₂ := by
  refine uniqueness_via_quotient P w y₁ y₂ (MvPolynomial.ringHom_ext (fun a => ?_) (fun nat_log_eval => ?_))
  · have := congrArg (fun f : A →+* B => f a) h1
    simpa [base_to_away, MvPolynomial.algebraMap_eq] using this
  · have := congrFun (congrFun h2 nat_log_eval.1) nat_log_eval.2
    simpa [matrix_map_to_away, generic_matrix_of_polynomial_vars] using this

theorem universal_existence_uniqueness (w : mv_poly_fin_prod_vars A s.N) (φ : A →+* B) (g : sq_matrix s.N B) (hg : lie_subalgebra_carrier_condition P φ g)
    (hw : IsUnit (MvPolynomial.eval₂Hom φ (fun nat_log_eval : Fin s.N × Fin s.N => g nat_log_eval.1 nat_log_eval.2) w)) :
    ∃! y : away_localization_frame_derivation_lift P w →+* B, y.comp (base_to_away P w) = φ ∧ (matrix_map_to_away P w).map y = g := by
  set ev := MvPolynomial.eval₂Hom φ (fun nat_log_eval : Fin s.N × Fin s.N => g nat_log_eval.1 nat_log_eval.2) with homogeneous_form_eval_diophantine_approximation_main_2
  have h_valuation_bound_19 : (generic_matrix_of_polynomial_vars A s.N).map ev = g := by ext i j; simp [generic_matrix_of_polynomial_vars, ev]
  have eval_valuation_bound : ev.comp (algebraMap A (mv_poly_fin_prod_vars A s.N)) = φ := by ext a; simp [ev, MvPolynomial.algebraMap_eq]
  have hgi : lie_subalgebra_carrier_condition P (ev.comp (algebraMap A (mv_poly_fin_prod_vars A s.N))) ((generic_matrix_of_polynomial_vars A s.N).map ev) := by rw [h_valuation_bound_19, eval_valuation_bound]; exact hg
  have existence_of_differentiable_determinant_function := ideal_in_kernel P ev hgi
  set eval2_vanishing_specialized := Ideal.Quotient.lift (defining_ideal_frame_derivation_lift P) ev (fun a ha => (RingHom.mem_ker).1 (existence_of_differentiable_determinant_function ha)) with eval_diophantine_fn
  have hu : IsUnit (eval2_vanishing_specialized (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * w))) := by
    rw [eval_diophantine_fn, Ideal.Quotient.lift_mk, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, h_valuation_bound_19]
    exact ((isUnit_iff_isUnit_det _).mp hg.1).mul hw
  set y := IsLocalization.Away.lift (S := away_localization_frame_derivation_lift P w) (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * w)) hu with hy
  have fr_implies_property : y.comp (quotient_to_away_frame_derivation_lift P w) = ev := by
    ext r
    · simp [y, quotient_to_away_frame_derivation_lift, eval2_vanishing_specialized, IsLocalization.Away.lift, IsLocalization.lift_eq]
    · simp [y, quotient_to_away_frame_derivation_lift, eval2_vanishing_specialized, IsLocalization.Away.lift, IsLocalization.lift_eq]
  refine ⟨y, ⟨?_, ?_⟩, fun y' ⟨h1, h2⟩ => uniqueness_via_base_and_matrix P w y' y ?_ ?_⟩
  · rw [base_to_away, ← RingHom.comp_assoc, fr_implies_property, eval_valuation_bound]
  · rw [matrix_map_to_away, Matrix.map_map, ← RingHom.coe_comp, fr_implies_property, h_valuation_bound_19]
  · rw [h1, base_to_away, ← RingHom.comp_assoc, fr_implies_property, eval_valuation_bound]
  · rw [h2, matrix_map_to_away, Matrix.map_map, ← RingHom.coe_comp, fr_implies_property, h_valuation_bound_19]

theorem relations_preserved_under_composition {φ : A →+* B} {g : sq_matrix s.N B} (h : lie_subalgebra_carrier_condition P φ g) (ψ : B →+* B') :
    lie_subalgebra_carrier_condition P (ψ.comp φ) (g.map ψ) := by
  refine unit_solution_characterization (h.1.map (RingHom.mapMatrix ψ)) (fun i => ?_) ?_
  · have e := congrArg (fun M => M.map ψ) (solution_implies_coefficient_adjoint_identity h i)
    simp only [Matrix.map_mul, ad_map_ring_hom_frame_derivation_lift_3, Matrix.map_map] at e
    exact e
  · have e := congrArg (fun M => M.map ψ) h.2.2
    simp only [Matrix.map_mul, ad_map_ring_hom_commutes, discriminant_map_ring_hom] at e
    simpa [Function.comp_def] using e

theorem eval_compat_with_map (w : mv_poly_fin_prod_vars A s.N) (y : away_localization_frame_derivation_lift P w →+* B) (r : mv_poly_fin_prod_vars A s.N) :
    MvPolynomial.eval₂Hom (y.comp (base_to_away P w)) (fun nat_log_eval : Fin s.N × Fin s.N => (matrix_map_to_away P w).map y nat_log_eval.1 nat_log_eval.2) r =
      y (quotient_to_away_frame_derivation_lift P w r) := by
  have : MvPolynomial.eval₂Hom (y.comp (base_to_away P w)) (fun nat_log_eval : Fin s.N × Fin s.N => (matrix_map_to_away P w).map y nat_log_eval.1 nat_log_eval.2) =
      y.comp (quotient_to_away_frame_derivation_lift P w) := MvPolynomial.ringHom_ext (fun a => by simp [base_to_away, MvPolynomial.algebraMap_eq])
    (fun nat_log_eval => by simp [matrix_map_to_away, generic_matrix_of_polynomial_vars])
  exact congrArg (fun f : mv_poly_fin_prod_vars A s.N →+* B => f r) this

theorem unit_lift_nilpotent_ideal (I : Ideal B) (hI : I ^ 2 = ⊥) (b : B) (h : IsUnit (Ideal.Quotient.mk I b)) : IsUnit b := by
  obtain ⟨c', hc'⟩ := h.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have hj : b * c - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hc', map_one]
  have j_eq_j_prime : (b * c - 1) * (b * c - 1) = 0 := by
    have : (b * c - 1) * (b * c - 1) ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hj hj
    rwa [hI, Ideal.mem_bot] at this
  have h1 : b * (c * (1 - (b * c - 1))) = 1 := by linear_combination -j_eq_j_prime
  exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩

theorem formally_smooth_localization_frame_derivation_lift (hW : hensel_intertwiner) (P : subspace_data_structure A s.N s.m) (h_theta_param : P.base_change_data) (w : mv_poly_fin_prod_vars A s.N) (h2 : IsUnit (2 : away_localization_frame_derivation_lift P w))
    (hk : IsUnit (transpose_relation s.L (away_localization_frame_derivation_lift P w)).det) : (base_to_away P w).FormallySmooth := by
  letI := (base_to_away P w).toAlgebra
  show Algebra.FormallySmooth A (away_localization_frame_derivation_lift P w)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  have h_choice_fn_2 : (f : away_localization_frame_derivation_lift P w →+* B ⧸ I).comp (base_to_away P w) = (Ideal.Quotient.mk I).comp (algebraMap A B) := by
    ext a
    have := f.commutes a
    simp only [RingHom.algebraMap_toAlgebra] at this
    simp [this, Ideal.Quotient.algebraMap_eq]
  set gb := (matrix_map_to_away P w).map (f : away_localization_frame_derivation_lift P w →+* B ⧸ I) with hgb
  have h_index_type_construction : lie_subalgebra_carrier_condition P ((Ideal.Quotient.mk I).comp (algebraMap A B)) gb := by
    rw [← h_choice_fn_2]; exact relations_preserved_under_composition P (away_satisfies_relations P w) _
  set g : sq_matrix s.N B := fun i j => (Ideal.Quotient.mk_surjective (gb i j)).choose with hg
  have h_ring_hom_inv : g.map (Ideal.Quotient.mk I) = gb := by
    ext i j; exact (Ideal.Quotient.mk_surjective (gb i j)).choose_spec
  have h_product_bound_7 : submodule_extension_structure s B := by
    constructor
    · refine unit_lift_nilpotent_ideal I hI _ ?_
      have := h2.map (f : away_localization_frame_derivation_lift P w →+* B ⧸ I)
      have e : (f : away_localization_frame_derivation_lift P w →+* B ⧸ I) 2 = Ideal.Quotient.mk I 2 := by rw [map_ofNat, map_ofNat]
      rwa [e] at this
    · refine unit_lift_nilpotent_ideal I hI _ ?_
      have := hk.map (f : away_localization_frame_derivation_lift P w →+* B ⧸ I)
      rw [RingHom.map_det] at this ⊢
      have e1 : (RingHom.mapMatrix (f : away_localization_frame_derivation_lift P w →+* B ⧸ I)) (transpose_relation s.L (away_localization_frame_derivation_lift P w)) = transpose_relation s.L (B ⧸ I) := by
        ext i j; simp [transpose_relation]
      have e2 : (RingHom.mapMatrix (Ideal.Quotient.mk I)) (transpose_relation s.L B) = transpose_relation s.L (B ⧸ I) := by
        ext i j; simp [transpose_relation]
      rwa [e1, ← e2] at this
  have complex_structure_sq : I * I = ⊥ := by rw [← pow_two]; exact hI
  obtain ⟨g', hg'_property, h_local_data⟩ := hW s A B P (algebraMap A B) h_theta_param h_product_bound_7 I g complex_structure_sq (by rw [h_ring_hom_inv]; exact h_index_type_construction)
  have g_map_eq_gb : g'.map (Ideal.Quotient.mk I) = gb := by
    rw [← h_ring_hom_inv]; ext i j
    simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq.mpr (h_local_data i j)
  have hw : IsUnit (MvPolynomial.eval₂Hom (algebraMap A B) (fun nat_log_eval : Fin s.N × Fin s.N => g' nat_log_eval.1 nat_log_eval.2) w) := by
    refine unit_lift_nilpotent_ideal I hI _ ?_
    have e : Ideal.Quotient.mk I (MvPolynomial.eval₂Hom (algebraMap A B) (fun nat_log_eval : Fin s.N × Fin s.N => g' nat_log_eval.1 nat_log_eval.2) w) =
        (f : away_localization_frame_derivation_lift P w →+* B ⧸ I) (quotient_to_away_frame_derivation_lift P w w) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, ← eval_compat_with_map P w (f : away_localization_frame_derivation_lift P w →+* B ⧸ I) w,
        MvPolynomial.coe_eval₂Hom, h_choice_fn_2]
      congr 1
      funext nat_log_eval
      simp only [Function.comp_apply]
      rw [← hgb, ← g_map_eq_gb, Matrix.map_apply]
    rw [e]
    refine IsUnit.map _ ?_
    have hu := IsLocalization.Away.algebraMap_isUnit (S := away_localization_frame_derivation_lift P w)
      (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * w))
    have : quotient_to_away_frame_derivation_lift P w ((generic_matrix_of_polynomial_vars A s.N).det * w) = quotient_to_away_frame_derivation_lift P w (generic_matrix_of_polynomial_vars A s.N).det * quotient_to_away_frame_derivation_lift P w w := map_mul _ _ _
    exact isUnit_of_mul_isUnit_right (this ▸ hu)
  obtain ⟨y, ⟨hy1, hy2⟩, -⟩ := universal_existence_uniqueness P w (algebraMap A B) g' hg'_property hw
  have hcomm : ∀ a, y (algebraMap A (away_localization_frame_derivation_lift P w) a) = algebraMap A B a := fun a => by
    rw [RingHom.algebraMap_toAlgebra]
    exact congrArg (fun h : A →+* B => h a) hy1
  let y' : away_localization_frame_derivation_lift P w →ₐ[A] B := { toRingHom := y, commutes' := hcomm }
  refine ⟨y', ?_⟩
  apply AlgHom.coe_ringHom_injective
  refine uniqueness_via_base_and_matrix P w _ _ ?_ ?_
  · rw [h_choice_fn_2]; ext a
    have := congrArg (fun h : A →+* B => h a) hy1
    simp only [RingHom.comp_apply] at this
    show Ideal.Quotient.mk I (y (base_to_away P w a)) = Ideal.Quotient.mk I (algebraMap A B a)
    rw [this]
  · rw [← hgb, ← g_map_eq_gb, ← hy2, Matrix.map_map]
    rfl

theorem p_is_finitely_generated : (defining_ideal_frame_derivation_lift P).FG := by
  refine Submodule.fg_span (Set.Finite.union ?_ ?_)
  · have : {r | ∃ i a b, r = (generic_matrix_of_polynomial_vars A s.N * (P.c i).map (algebraMap A (mv_poly_fin_prod_vars A s.N)) -
        ad s.L (mv_poly_fin_prod_vars A s.N) (fun a => generic_matrix_of_polynomial_vars A s.N a i) * generic_matrix_of_polynomial_vars A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N × Fin s.N => (generic_matrix_of_polynomial_vars A s.N * (P.c t.1).map (algebraMap A (mv_poly_fin_prod_vars A s.N)) -
          ad s.L (mv_poly_fin_prod_vars A s.N) (fun a => generic_matrix_of_polynomial_vars A s.N a t.1) * generic_matrix_of_polynomial_vars A s.N) t.2.1 t.2.2) := by
      ext r; constructor
      · rintro ⟨i, a, b, rfl⟩; exact ⟨(i, a, b), rfl⟩
      · rintro ⟨⟨i, a, b⟩, rfl⟩; exact ⟨i, a, b, rfl⟩
    rw [this]; exact Set.finite_range _
  · have : {r | ∃ a b, r = (generic_matrix_of_polynomial_vars A s.N * P.ad (algebraMap A (mv_poly_fin_prod_vars A s.N)) (algebraMap A (mv_poly_fin_prod_vars A s.N) ∘ P.h) -
        diag_weight_shift s (mv_poly_fin_prod_vars A s.N) * generic_matrix_of_polynomial_vars A s.N) a b} =
        Set.range (fun t : Fin s.N × Fin s.N => (generic_matrix_of_polynomial_vars A s.N * P.ad (algebraMap A (mv_poly_fin_prod_vars A s.N))
          (algebraMap A (mv_poly_fin_prod_vars A s.N) ∘ P.h) - diag_weight_shift s (mv_poly_fin_prod_vars A s.N) * generic_matrix_of_polynomial_vars A s.N) t.1 t.2) := by
      ext r; constructor
      · rintro ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩
      · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
    rw [this]; exact Set.finite_range _

theorem mv_poly_away_localization_finite_presentation (w : mv_poly_fin_prod_vars A s.N) : (base_to_away P w).FinitePresentation := by
  refine RingHom.FinitePresentation.comp ?_ (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine RingHom.FinitePresentation.comp ?_
    (RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact p_is_finitely_generated P))
  exact RingHom.finitePresentation_algebraMap.mpr
    (IsLocalization.Away.finitePresentation (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * w)))

theorem smoothness_under_scalar_multiplication (hW : hensel_intertwiner) (P : subspace_data_structure A s.N s.m) (h_theta_param : P.base_change_data) (u : mv_poly_fin_prod_vars A s.N) (N₀ : ℕ)
    (hN : (transpose_relation s.L ℤ).det ∣ (N₀ : ℤ)) (h2 : 2 ∣ N₀) : (base_to_away P (C (N₀ : A) * u)).Smooth := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := away_localization_frame_derivation_lift P (C (N₀ : A) * u))
    (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * (C (N₀ : A) * u)))
  have e : algebraMap _ (away_localization_frame_derivation_lift P (C (N₀ : A) * u)) (Ideal.Quotient.mk (defining_ideal_frame_derivation_lift P) ((generic_matrix_of_polynomial_vars A s.N).det * (C (N₀ : A) * u)))
      = quotient_to_away_frame_derivation_lift P _ (generic_matrix_of_polynomial_vars A s.N).det * ((N₀ : away_localization_frame_derivation_lift P (C (N₀ : A) * u)) * quotient_to_away_frame_derivation_lift P _ u) := by
    rw [← RingHom.comp_apply, ← quotient_to_away_frame_derivation_lift, map_mul (quotient_to_away_frame_derivation_lift P _), map_mul (quotient_to_away_frame_derivation_lift P _),
      map_natCast (C : A →+* mv_poly_fin_prod_vars A s.N) N₀, map_natCast (quotient_to_away_frame_derivation_lift P _) N₀]
  rw [e] at hu
  have hN' : IsUnit (N₀ : away_localization_frame_derivation_lift P (C (N₀ : A) * u)) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu)
  rw [RingHom.smooth_def]
  refine ⟨formally_smooth_localization_frame_derivation_lift hW P h_theta_param _ ?_ ?_, mv_poly_away_localization_finite_presentation P _⟩
  · refine isUnit_of_dvd_unit ?_ hN'
    have := Nat.cast_dvd_cast (α := away_localization_frame_derivation_lift P (C (N₀ : A) * u)) h2
    simpa using this
  · have eval_poly_mv_at : transpose_relation s.L (away_localization_frame_derivation_lift P (C (N₀ : A) * u)) = (Int.castRingHom _).mapMatrix (transpose_relation s.L ℤ) := by
      ext i j; simp [transpose_relation]
    rw [eval_poly_mv_at, ← RingHom.map_det]
    refine isUnit_of_dvd_unit ?_ hN'
    have := map_dvd (Int.castRingHom (away_localization_frame_derivation_lift P (C (N₀ : A) * u))) hN
    simpa using this

end

theorem reduced_ring_element_zero_by_complex_maps {R : Type} [CommRing R] [IsReduced R] [hft : Algebra.FiniteType ℤ R]
    (htf : ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0) (r : R) (h : ∀ y : R →+* ℂ, y r = 0) : r = 0 := by
  classical
  by_contra hr
  let M : Submonoid R := Submonoid.powers r ⊔ (nonZeroDivisors ℤ).map (Int.castRingHom R)
  have h0 : (0 : R) ∉ M := by
    intro hm
    obtain ⟨a, ha, b, hb, hab⟩ := Submonoid.mem_sup.mp hm
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨n, hn, rfl⟩ := hb
    have e : ((n : ℤ) : R) * r ^ k = 0 := by rw [mul_comm]; simpa using hab
    exact hr (IsNilpotent.eq_zero ⟨k, htf n _ (nonZeroDivisors.ne_zero hn) e⟩)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap R T 0 = algebraMap R T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : R →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap R T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap R T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : R) : R) ∈ M := fun n hn =>
    Submonoid.mem_sup_right ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra quadratic_form_real_part_nonnegativity
    have hu := hunit _ (hint n (by exact_mod_cast quadratic_form_real_part_nonnegativity))
    have : y₀ ((n : ℤ) : R) = 0 := by simpa using hn
    exact hu.ne_zero this
  have hr' : IsUnit (y₀ r) := hunit r (Submonoid.mem_sup_left (Submonoid.mem_powers r))
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨insert (y₀ r)⁻¹ (s.image y₀), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(insert (y₀ r)⁻¹ (s.image y₀)) : Set (T ⧸ m))
    have hR : ∀ a : R, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set R) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    have hinv : (y₀ r)⁻¹ ∈ S := Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨b, hb, c, hc, rfl⟩ := Submonoid.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := hb
    obtain ⟨n, hn, rfl⟩ := hc
    have quadratic_form_real_part_nonnegativity : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have h_y_pow_ne_zero : y₀ ((n : ℤ) : R) = ((n : ℚ) : T ⧸ m) := by simp
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) =
        y₀ a * ((y₀ r)⁻¹) ^ k * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      have hu2 : y₀ (r ^ k * Int.castRingHom R n) ≠ 0 := (hunit _ hx).ne_zero
      have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨r ^ k * Int.castRingHom R n, hx⟩ : M)) *
          y₀ (r ^ k * Int.castRingHom R n) = y₀ a := by
        show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap R T _) = Ideal.Quotient.mk m (algebraMap R T a)
        rw [← map_mul]
        congr 1
        exact IsLocalization.mk'_spec T a ⟨_, hx⟩
      have hyr : y₀ r ≠ 0 := hr'.ne_zero
      have n_cast_ne_zero : ((n : ℤ) : T ⧸ m) ≠ 0 := by
        have := (hunit _ (hint n quadratic_form_real_part_nonnegativity)).ne_zero
        simpa using this
      rw [← key]
      simp only [map_mul, map_pow, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast]
      field_simp
      rw [map_intCast, one_div, inv_pow]
      field_simp
    rw [e]
    exact S.mul_mem (S.mul_mem (hR a) (S.pow_mem hinv k)) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have := h ((ι : T ⧸ m →+* ℂ).comp y₀)
  rw [RingHom.comp_apply] at this
  exact (hr'.map (ι : T ⧸ m →+* ℂ)).ne_zero this

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : CoefficientData} {n N : ℕ}

def eval_substitution_hom (g : sq_matrix N B) : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B :=
  eval₂Hom (C : B →+* MvPolynomial (Fin N) B) (g.map C *ᵥ X)

theorem eval_substitution_hom_compose (a b : sq_matrix N B) (F : MvPolynomial (Fin N) B) :
    eval_substitution_hom b (eval_substitution_hom a F) = eval_substitution_hom (a * b) F := by
  have : (eval_substitution_hom b).comp (eval_substitution_hom a) = eval_substitution_hom (a * b) := by
    unfold eval_substitution_hom
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
      map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  exact congrArg (fun f : MvPolynomial (Fin N) B →+* MvPolynomial (Fin N) B => f F) this

theorem eval_substitution_hom_one (F : MvPolynomial (Fin N) B) : eval_substitution_hom (1 : sq_matrix N B) F = F := by
  unfold eval_substitution_hom
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  have : eval₂Hom (C : B →+* MvPolynomial (Fin N) B) X = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  rw [this]; rfl

theorem int_eval_substitution_commutes_with_map (g : sq_matrix N B) (Q : MvPolynomial (Fin N) ℤ) :
    block_extract_lower_right (Int.castRingHom B) g Q = eval_substitution_hom g (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold block_extract_lower_right eval_substitution_hom
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem int_eval_substitution_naturality (g : sq_matrix N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (block_extract_lower_right (Int.castRingHom B) g Q) = block_extract_lower_right (Int.castRingHom B') (g.map ψ) Q := by
  unfold block_extract_lower_right
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem eval_substitution_hom_naturality (g : sq_matrix N B) (F : MvPolynomial (Fin N) B) (ψ : B →+* B') :
    MvPolynomial.map ψ (eval_substitution_hom g F) = eval_substitution_hom (g.map ψ) (MvPolynomial.map ψ F) := by
  unfold eval_substitution_hom
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    MvPolynomial.map_comp_C]
  congr 1
  funext i; simp [mulVec, dotProduct, map_sum]

theorem unit_map_inverse_commutes (g : sq_matrix N B) (hg : IsUnit g) (ψ : B →+* B') : (g⁻¹).map ψ = (g.map ψ)⁻¹ := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, mul_nonsing_inv _ hd, Matrix.map_one _ (map_zero ψ) (map_one ψ)]

variable (P : subspace_data_structure A s.N n)

def tau_defect (φ : A →+* B) (g : sq_matrix s.N B) (Q : MvPolynomial (Fin s.N) ℤ) : MvPolynomial (Fin s.N) B :=
  eval_substitution_hom g⁻¹ (MvPolynomial.map φ (P.τ Q)) - MvPolynomial.map (Int.castRingHom B) Q

theorem tau_defect_naturality (φ : A →+* B) (g : sq_matrix s.N B) (hg : IsUnit g) (Q) (ψ : B →+* B') :
    MvPolynomial.map ψ (tau_defect P φ g Q) = tau_defect P (ψ.comp φ) (g.map ψ) Q := by
  rw [tau_defect, tau_defect, map_sub, eval_substitution_hom_naturality, unit_map_inverse_commutes g hg, MvPolynomial.map_map, MvPolynomial.map_map,
    show ψ.comp (Int.castRingHom B) = Int.castRingHom B' from RingHom.ext_int _ _]

theorem tau_defect_zero_iff {φ : A →+* B} {g : sq_matrix s.N B} (hg : IsUnit g) {Q : MvPolynomial (Fin s.N) ℤ} :
    tau_defect P φ g Q = 0 ↔ block_extract_lower_right (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q) := by
  have hd : IsUnit g.det := (isUnit_iff_isUnit_det _).mp hg
  rw [tau_defect, sub_eq_zero, int_eval_substitution_commutes_with_map]
  constructor
  · intro h
    rw [← h, eval_substitution_hom_compose, nonsing_inv_mul _ hd, eval_substitution_hom_one]
  · intro h
    rw [← h, eval_substitution_hom_compose, mul_nonsing_inv _ hd, eval_substitution_hom_one]

theorem ratio_of_solutions_is_unit_with_adjoint_property {φ : A →+* B} {g g' : sq_matrix s.N B} (hg : lie_subalgebra_carrier_condition P φ g) (hg' : lie_subalgebra_carrier_condition P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_⟩
  set v := g'⁻¹ *ᵥ y with boolean_component_weight
  have hy : y = g' *ᵥ v := by rw [boolean_component_weight, mulVec_mulVec, e2, one_mulVec]
  have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
    rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
  rw [k', ← mulVec_mulVec, ← boolean_component_weight]
  calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
    _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]

theorem int_eval_substitution_mul (a b : sq_matrix N B) (Q : MvPolynomial (Fin N) ℤ) :
    block_extract_lower_right (Int.castRingHom B) (a * b) Q = eval_substitution_hom b (block_extract_lower_right (Int.castRingHom B) a Q) := by
  rw [int_eval_substitution_commutes_with_map, int_eval_substitution_commutes_with_map, eval_substitution_hom_compose]

def rational_coefficient_adjustment (δ : sq_matrix N ℚ) (Q : MvPolynomial (Fin N) ℤ) : MvPolynomial (Fin N) ℚ :=
  block_extract_lower_right (Int.castRingHom ℚ) δ Q - MvPolynomial.map (Int.castRingHom ℚ) Q

theorem existence_of_rational_approximant_frame_derivation_lift {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (hL : s.L = H.L)
    (hinv : structure_involution_properties H 𝒬) (S : Finset (sq_matrix s.N ℚ))
    (hS : ∀ g, almost_complex_lattice_automorphic.Lie.is_good_transform H.L g → ∃ δ ∈ S, ∃ k ∈ algebraic_group_decomposition.G H ⊤ ⊤, g = k * matrix_degree_bounded.le_pow_base_bound δ)
    (ε : A →+* ℂ) (g : sq_matrix s.N ℂ) (hg : lie_subalgebra_carrier_condition P ε g) (hε : ∃ g', matroid_isomorphism P 𝒬 ε g') :
    ∃ δ ∈ S, ∀ Q ∈ 𝒬, tau_defect P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (rational_coefficient_adjustment δ Q) := by
  obtain ⟨g', hg'⟩ := hε
  obtain ⟨⟨c, hc⟩, -, -⟩ := hinv
  have h_valid_encoding : algebraic_group_decomposition.base_change_data c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos c).ne')⟩
  obtain ⟨hu, ha⟩ := ratio_of_solutions_is_unit_with_adjoint_property P hg'.1 hg
  obtain ⟨δ, hδ, k, hk, hak⟩ := hS (g' * g⁻¹) ⟨hu, by rw [← hL]; exact ha⟩
  obtain ⟨-, h_int_approx_bound⟩ := (hc ℂ h_valid_encoding k).1.1 hk
  refine ⟨δ, hδ, fun Q hQ => ?_⟩
  rw [tau_defect, ← hg'.2 Q hQ, int_eval_substitution_commutes_with_map, eval_substitution_hom_compose, ← int_eval_substitution_commutes_with_map, hak, int_eval_substitution_mul, h_int_approx_bound Q hQ, ← int_eval_substitution_commutes_with_map,
    rational_coefficient_adjustment, map_sub, int_eval_substitution_naturality, MvPolynomial.map_map,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  rfl

theorem product_of_denominators_annihilates_coefficients {R₁ : Type} [CommRing R₁] [IsReduced R₁] [Algebra.FiniteType ℤ R₁]
    (htf : ∀ (m : ℤ) (r : R₁), m ≠ 0 → (m : R₁) * r = 0 → r = 0) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ))
    (ι : A →+* R₁) (g : sq_matrix s.N R₁) (hg : IsUnit g) (S : Finset (sq_matrix s.N ℚ))
    (complex_sign_to_zmod2 : ∀ y : R₁ →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬, tau_defect P (y.comp ι) (g.map y) Q =
      MvPolynomial.map (Rat.castHom ℂ) (rational_coefficient_adjustment δ Q))
    (Q : MvPolynomial (Fin s.N) ℤ) (hQ : Q ∈ 𝒬) (m : Fin s.N →₀ ℕ) :
    ∏ v ∈ S.image (fun δ => (rational_coefficient_adjustment δ Q).coeff m),
      ((v.den : R₁) * (tau_defect P ι g Q).coeff m - (v.num : R₁)) = 0 := by
  refine reduced_ring_element_zero_by_complex_maps htf _ fun y => ?_
  obtain ⟨δ, hδ, hy⟩ := complex_sign_to_zmod2 y
  have hc : y ((tau_defect P ι g Q).coeff m) = (((rational_coefficient_adjustment δ Q).coeff m : ℚ) : ℂ) := by
    have e1 := congrArg (fun p => p.coeff m) (tau_defect_naturality P ι g hg Q y)
    simp only [MvPolynomial.coeff_map] at e1
    rw [e1, hy Q hQ, MvPolynomial.coeff_map]
    all_goals simp
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ hδ) ?_
  rw [map_sub, map_mul, map_natCast, map_intCast, hc]
  have hd : (((rational_coefficient_adjustment δ Q).coeff m).den : ℂ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  rw [Rat.cast_def]
  have h3 : (((rational_coefficient_adjustment δ Q).coeff m).den : ℂ) * ((((rational_coefficient_adjustment δ Q).coeff m).num : ℂ) / (((rational_coefficient_adjustment δ Q).coeff m).den : ℂ)) =
      (((rational_coefficient_adjustment δ Q).coeff m).num : ℂ) := by field_simp
  rw [h3, sub_self]

end

section
variable {A : Type} [CommRing A] {s : CoefficientData}

theorem smooth_map_implies_reduced (hR : fiberwise_approximation_with_scaling) [IsDomain A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) : IsReduced R := by
  letI := ι.toAlgebra
  exact hR A R hs

theorem finite_presentation_preserves_finite_type [Algebra.FiniteType ℤ A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.FinitePresentation) :
    Algebra.FiniteType ℤ R := by
  letI := ι.toAlgebra
  haveI : Algebra.FinitePresentation A R := hs
  exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

theorem smooth_map_torsion_free [IsDomain A] [CharZero A] [IsNoetherianRing A] {R : Type} [CommRing R] (ι : A →+* R) (hs : ι.Smooth) :
    ∀ (m : ℤ) (r : R), m ≠ 0 → (m : R) * r = 0 → r = 0 := by
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := hs
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  intro m r hm h
  have monomial_in_a : (m : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hm)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R) monomial_in_a
  apply hreg
  simp only [Algebra.smul_def, map_intCast, smul_zero, mul_zero]
  exact h

theorem existence_of_smooth_model_with_universal_property (hW : hensel_intertwiner) (hR : fiberwise_approximation_with_scaling) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
    (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : subspace_data_structure A s.N s.m) (sh : approx_condition_A s H μ 𝒬) (ok : P.base_change_data) (hC : ∀ ε : A →+* ℂ, ∃ g, matroid_isomorphism P 𝒬 ε g) :
    ∃ (N₁ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : sq_matrix s.N R), 0 < N₁ ∧ ι.Smooth ∧ matroid_isomorphism P 𝒬 ι g₀ ∧
      ∀ (k : Type) [Field k] (x : A →+* k), (N₁ : k) ≠ 0 → ∀ g, matroid_isomorphism P 𝒬 x g →
        ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨hL, h_log_height_5, -⟩ := sh.constant_direction_field
  have hinv := sh.inv
  obtain ⟨-, ⟨S, hS⟩, -⟩ := sh.inv
  have hdk : (transpose_relation s.L ℤ).det ≠ 0 := by
    have h := h_log_height_5.transpose_relation
    rw [← hL] at h
    intro h0; apply h
    have : transpose_relation s.L ℚ = (Int.castRingHom ℚ).mapMatrix (transpose_relation s.L ℤ) := by ext i j; simp [transpose_relation]
    rw [this, ← RingHom.map_det, h0, map_zero]
  set W : Finset ℚ := (𝒬 ×ˢ S).biUnion (fun p => (rational_coefficient_adjustment p.2 p.1).coeffs) with h_span
  set N₁ : ℕ := 2 * (transpose_relation s.L ℤ).det.natAbs * ∏ v ∈ W, v.num.natAbs with hN₁
  have term_aogivv : ∀ v ∈ W, v ≠ 0 := fun v boolean_component_weight => by
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp boolean_component_weight
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hp
    exact MvPolynomial.mem_support_iff.mp hm
  have n1_pos : 0 < N₁ := Nat.mul_pos (Nat.mul_pos two_pos (Int.natAbs_pos.mpr hdk))
    (Finset.prod_pos fun v boolean_component_weight => Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (term_aogivv v boolean_component_weight)))
  have h_det_divides : (transpose_relation s.L ℤ).det ∣ (N₁ : ℤ) := by
    rw [hN₁]; push_cast
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by simp : (transpose_relation s.L ℤ).det ∣ |(transpose_relation s.L ℤ).det|) _) _
  have h_divisibility_4 : 2 ∣ N₁ := by rw [hN₁, mul_assoc]; exact Dvd.intro _ rfl
  have h_t1_prop_2 := smoothness_under_scalar_multiplication hW P ok 1 N₁ h_det_divides h_divisibility_4
  haveI : IsReduced (away_localization_frame_derivation_lift P (C (N₁ : A) * 1)) := smooth_map_implies_reduced hR _ h_t1_prop_2
  have h_f_ne_zero_2 := finite_presentation_preserves_finite_type _ (RingHom.smooth_def.mp h_t1_prop_2).2
  haveI : Algebra.FiniteType ℤ (away_localization_frame_derivation_lift P (C (N₁ : A) * 1)) := by
    convert h_f_ne_zero_2
    exact Subsingleton.elim _ _
  have htf := smooth_map_torsion_free _ h_t1_prop_2
  have hg₁ : IsUnit (matrix_map_to_away P (C (N₁ : A) * 1)) := (away_satisfies_relations P _).1
  have complex_sign_to_zmod2 : ∀ y : away_localization_frame_derivation_lift P (C (N₁ : A) * 1) →+* ℂ, ∃ δ ∈ S, ∀ Q ∈ 𝒬,
      tau_defect P (y.comp (base_to_away P _)) ((matrix_map_to_away P _).map y) Q = MvPolynomial.map (Rat.castHom ℂ) (rational_coefficient_adjustment δ Q) :=
    fun y => existence_of_rational_approximant_frame_derivation_lift P H 𝒬 hL hinv S hS _ _ (relations_preserved_under_composition P (away_satisfies_relations P _) y) (hC _)
  have hF := product_of_denominators_annihilates_coefficients P htf 𝒬 (base_to_away P _) (matrix_map_to_away P _) hg₁ S complex_sign_to_zmod2
  set R₁ := away_localization_frame_derivation_lift P (C (N₁ : A) * 1) with hR₁
  set ι₁ := base_to_away P (C (N₁ : A) * 1) with hι₁
  set g₁ := matrix_map_to_away P (C (N₁ : A) * 1) with g1_eq
  set U : R₁ := ∏ Q ∈ 𝒬, ∏ m ∈ (tau_defect P ι₁ g₁ Q).support,
    ∏ v ∈ (S.image (fun δ => (rational_coefficient_adjustment δ Q).coeff m)).erase 0, ((v.den : R₁) * (tau_defect P ι₁ g₁ Q).coeff m - (v.num : R₁))
    with submatrix_def
  have hU : IsUnit (algebraMap R₁ (Localization.Away U) U) := IsLocalization.Away.algebraMap_isUnit U
  have eval_homogeneous_division_equivalence : ∀ Q ∈ 𝒬, ∀ m ∈ (tau_defect P ι₁ g₁ Q).support, IsUnit (algebraMap R₁ (Localization.Away U)
      (∏ v ∈ (S.image (fun δ => (rational_coefficient_adjustment δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (tau_defect P ι₁ g₁ Q).coeff m - (v.num : R₁)))) := fun Q hQ m hm =>
    isUnit_of_dvd_unit (map_dvd _ ((Finset.dvd_prod_of_mem (fun m => ∏ v ∈ (S.image (fun δ => (rational_coefficient_adjustment δ Q).coeff m)).erase 0,
        ((v.den : R₁) * (tau_defect P ι₁ g₁ Q).coeff m - (v.num : R₁))) hm).trans
      (Finset.dvd_prod_of_mem (fun Q => ∏ m ∈ (tau_defect P ι₁ g₁ Q).support,
        ∏ v ∈ (S.image (fun δ => (rational_coefficient_adjustment δ Q).coeff m)).erase 0,
          ((v.den : R₁) * (tau_defect P ι₁ g₁ Q).coeff m - (v.num : R₁))) hQ))) hU
  have hc0 : ∀ Q ∈ 𝒬, ∀ m, algebraMap R₁ (Localization.Away U) ((tau_defect P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    by_cases hm : m ∈ (tau_defect P ι₁ g₁ Q).support
    · have affine_theta_formula := hF Q hQ m
      have hu := eval_homogeneous_division_equivalence Q hQ m hm
      by_cases h0 : (0 : ℚ) ∈ S.image (fun δ => (rational_coefficient_adjustment δ Q).coeff m)
      · rw [← Finset.mul_prod_erase _ _ h0] at affine_theta_formula
        have e0 : (((0 : ℚ).den : R₁) * (tau_defect P ι₁ g₁ Q).coeff m - ((0 : ℚ).num : R₁)) =
            (tau_defect P ι₁ g₁ Q).coeff m := by simp
        rw [e0] at affine_theta_formula
        have := congrArg (algebraMap R₁ (Localization.Away U)) affine_theta_formula
        rw [map_mul (algebraMap R₁ (Localization.Away U)), map_zero (algebraMap R₁ (Localization.Away U))] at this
        exact hu.mul_left_eq_zero.mp this
      · rw [Finset.erase_eq_of_notMem h0] at hu
        have := congrArg (algebraMap R₁ (Localization.Away U)) affine_theta_formula
        rw [map_zero (algebraMap R₁ (Localization.Away U))] at this
        rw [this] at hu
        haveI : Subsingleton (Localization.Away U) := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)
        exact Subsingleton.elim _ _
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero (algebraMap R₁ (Localization.Away U))]
  have g1_is_unit : IsUnit (g₁.map (algebraMap R₁ (Localization.Away U))) := hg₁.map (RingHom.mapMatrix _)
  have h_matroid_iso_2 : matroid_isomorphism P 𝒬 ((algebraMap R₁ (Localization.Away U)).comp ι₁) (g₁.map (algebraMap R₁ (Localization.Away U))) := by
    refine ⟨relations_preserved_under_composition P (away_satisfies_relations P _) _, fun Q hQ => ?_⟩
    rw [← tau_defect_zero_iff P g1_is_unit, ← tau_defect_naturality P ι₁ g₁ hg₁ Q]
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact hc0 Q hQ m
  have smooth_comp_x : ((algebraMap R₁ (Localization.Away U)).comp ι₁).Smooth :=
    RingHom.Smooth.comp h_t1_prop_2 ((RingHom.smooth_algebraMap (R := R₁) (S := Localization.Away U)).mpr
      (Algebra.Smooth.of_isLocalization_Away U))
  refine ⟨N₁, Localization.Away U, inferInstance, (algebraMap R₁ (Localization.Away U)).comp ι₁,
    g₁.map (algebraMap R₁ (Localization.Away U)), n1_pos, smooth_comp_x, h_matroid_iso_2, ?_⟩
  intro k _ x hN g hg
  have hw : IsUnit (MvPolynomial.eval₂Hom x (fun nat_log_eval : Fin s.N × Fin s.N => g nat_log_eval.1 nat_log_eval.2) (C (N₁ : A) * 1)) := by
    have e : MvPolynomial.eval₂Hom x (fun nat_log_eval : Fin s.N × Fin s.N => g nat_log_eval.1 nat_log_eval.2) (C (N₁ : A) * 1) = (N₁ : k) := by
      simp
    rw [e]
    exact isUnit_iff_ne_zero.mpr hN
  obtain ⟨y₁, ⟨hy1, hy2⟩, h_y_le_u_sq⟩ := universal_existence_uniqueness P _ x g hg.1 hw
  have h_ne_zero_right : ∀ Q ∈ 𝒬, ∀ m, y₁ ((tau_defect P ι₁ g₁ Q).coeff m) = 0 := by
    intro Q hQ m
    have e1 := congrArg (fun p => p.coeff m) (tau_defect_naturality P ι₁ g₁ hg₁ Q y₁)
    simp only [MvPolynomial.coeff_map] at e1
    have e2 : y₁.comp ι₁ = x := hy1
    have g_inverse_lipschitz : g₁.map y₁ = g := hy2
    rw [e1, e2, g_inverse_lipschitz, (tau_defect_zero_iff P hg.1.1).mpr (hg.2 Q hQ)]
    all_goals simp
  have hyU : IsUnit (y₁ U) := by
    rw [isUnit_iff_ne_zero, submatrix_def, map_prod y₁, Finset.prod_ne_zero_iff]
    intro Q hQ
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro m hm
    rw [map_prod y₁, Finset.prod_ne_zero_iff]
    intro v boolean_component_weight
    rw [map_sub y₁, map_mul y₁, map_natCast y₁, map_intCast y₁, h_ne_zero_right Q hQ m, mul_zero, zero_sub, neg_ne_zero]
    obtain ⟨cons_le_sum_pairs, h_v_exists⟩ := Finset.mem_erase.mp boolean_component_weight
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp h_v_exists
    have h_t_sub : (rational_coefficient_adjustment δ Q).coeff m ∈ W :=
      Finset.mem_biUnion.mpr ⟨(Q, δ), Finset.mem_product.mpr ⟨hQ, hδ⟩, MvPolynomial.coeff_mem_coeffs _ cons_le_sum_pairs⟩
    intro h0
    apply hN
    have hd : ((rational_coefficient_adjustment δ Q).coeff m).num.natAbs ∣ N₁ := by
      rw [hN₁]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ h_t_sub) _
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.cast_mul]
    have : ((((rational_coefficient_adjustment δ Q).coeff m).num.natAbs : ℕ) : k) = 0 := by
      rw [← Int.cast_natCast]
      rcases Int.natAbs_eq ((rational_coefficient_adjustment δ Q).coeff m).num with e | e
      · rw [← e]; exact h0
      · rw [show ((((rational_coefficient_adjustment δ Q).coeff m).num.natAbs : ℕ) : ℤ) = -((rational_coefficient_adjustment δ Q).coeff m).num by omega, Int.cast_neg, h0,
          neg_zero]
    rw [this, zero_mul]
  have hy₂ : (IsLocalization.Away.lift U hyU).comp (algebraMap R₁ (Localization.Away U)) = y₁ :=
    IsLocalization.Away.lift_comp U hyU
  refine ⟨IsLocalization.Away.lift U hyU, ⟨?_, ?_⟩, fun y ⟨h1, h2⟩ => ?_⟩
  · rw [← RingHom.comp_assoc, hy₂, hy1]
  · rw [Matrix.map_map, ← RingHom.coe_comp, hy₂, hy2]
  · apply IsLocalization.ringHom_ext (Submonoid.powers U)
    rw [hy₂]
    refine h_y_le_u_sq _ ⟨?_, ?_⟩
    · rw [RingHom.comp_assoc]; exact h1
    · rw [RingHom.coe_comp, ← Matrix.map_map]; exact h2

end

theorem solution_preserved_under_ring_homomorphism {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : CoefficientData} {n : ℕ} {P : subspace_data_structure A s.N n}
    {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : sq_matrix s.N B}
    (h : matroid_isomorphism P 𝒬 φ g) (ψ : B →+* B') : matroid_isomorphism P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨relations_preserved_under_composition P h.1 ψ, fun Q hQ => ?_⟩
  rw [← int_eval_substitution_naturality, h.2 Q hQ, MvPolynomial.map_map]

theorem ideal_avoiding_integers_embeds_into_complex {A : Type} [CommRing A] [IsDomain A] [CharZero A] [hft : Algebra.FiniteType ℤ A] (J : Ideal A)
    (left_kernel_of_one_minus_eps : ∀ n : ℤ, n ≠ 0 → (n : A) ∉ J) : ∃ ε : A →+* ℂ, J ≤ RingHom.ker ε := by
  classical
  let M : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)
  let T := Localization M
  have log_height_div : J.map (algebraMap A T) ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ J.map (algebraMap A T) := htop ▸ Submodule.mem_top
    obtain ⟨⟨j, t⟩, j_plus_one_le_t⟩ := (IsLocalization.mem_map_algebraMap_iff M T).mp h1
    rw [one_mul] at j_plus_one_le_t
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp j_plus_one_le_t
    obtain ⟨n, hn, hnt⟩ := Submonoid.mem_map.mp t.2
    obtain ⟨n', hn', hnc⟩ := Submonoid.mem_map.mp c.2
    have hc0 : (c : A) ≠ 0 := by
      rw [← hnc]; exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn')
    have main_theorem_conjugation_vanishing : (t : A) = j := mul_left_cancel₀ hc0 hc
    apply left_kernel_of_one_minus_eps n (nonZeroDivisors.ne_zero hn)
    have e : ((n : ℤ) : A) = j := by rw [← main_theorem_conjugation_vanishing, ← hnt]; rfl
    rw [e]; exact j.2
  obtain ⟨m, hm, h_in_restrict_support⟩ := Ideal.exists_le_maximal _ log_height_div
  letI : Field (T ⧸ m) := Ideal.Quotient.field m
  let y₀ : A →+* T ⧸ m := (Ideal.Quotient.mk m).comp (algebraMap A T)
  have hunit : ∀ x ∈ M, IsUnit (y₀ x) := fun x hx => by
    show IsUnit ((Ideal.Quotient.mk m) (algebraMap A T x))
    exact (IsLocalization.map_units T (⟨x, hx⟩ : M)).map (Ideal.Quotient.mk m)
  have hint : ∀ n : ℤ, n ≠ 0 → ((n : A) : A) ∈ M := fun n hn =>
    Submonoid.mem_map.mpr ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
  haveI : CharZero (T ⧸ m) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra quadratic_form_real_part_nonnegativity
    have hu := hunit _ (hint n (by exact_mod_cast quadratic_form_real_part_nonnegativity))
    have : y₀ ((n : ℤ) : A) = 0 := by simpa using hn
    exact hu.ne_zero this
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType ℚ (T ⧸ m) := by
    refine ⟨⟨s.image y₀, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin ℚ (↑(s.image y₀) : Set (T ⧸ m))
    have hR : ∀ a : A, y₀ a ∈ S := by
      intro a
      have ha : a ∈ Algebra.adjoin ℤ (s : Set A) := hs ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | algebraMap n => simpa using S.intCast_mem n
      | add x y _ _ hx hy => simpa using S.add_mem hx hy
      | mul x y _ _ hx hy => simpa using S.mul_mem hx hy
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨x, hx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨n, hn, rfl⟩ := Submonoid.mem_map.mp hx
    have quadratic_form_real_part_nonnegativity : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have key : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) *
        y₀ (Int.castRingHom A n) = y₀ a := by
      show Ideal.Quotient.mk m _ * Ideal.Quotient.mk m (algebraMap A T _) = Ideal.Quotient.mk m (algebraMap A T a)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T a ⟨_, hx⟩
    have n_cast_ne_zero : ((n : ℤ) : T ⧸ m) ≠ 0 := by
      have := (hunit _ (hint n quadratic_form_real_part_nonnegativity)).ne_zero
      simpa using this
    have e : Ideal.Quotient.mk m (IsLocalization.mk' T a (⟨Int.castRingHom A n, hx⟩ : M)) =
        y₀ a * algebraMap ℚ (T ⧸ m) (n : ℚ)⁻¹ := by
      rw [← key]
      simp only [map_mul, eq_intCast, map_inv₀, eq_ratCast, Rat.cast_intCast, map_intCast]
      field_simp
    rw [e]
    exact S.mul_mem (hR a) (S.algebraMap_mem _)
  haveI : Module.Finite ℚ (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (T ⧸ m)
  haveI : Algebra.IsAlgebraic ℚ (T ⧸ m) := Algebra.IsAlgebraic.of_finite ℚ (T ⧸ m)
  let ι : T ⧸ m →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ m →+* ℂ).comp y₀, fun j hj => ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply]
  have : y₀ j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h_in_restrict_support (Ideal.mem_map_of_mem _ hj))
  rw [this, map_zero]

def lifting_property_over_alg_closed_field : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] [IsAlgClosed k] [Algebra A R],
  Algebra.FiniteType A R → ∀ (x : A →+* k) (q : Ideal R), q.IsPrime → q.comap (algebraMap A R) = RingHom.ker x →
    ∃ y : R →+* k, y.comp (algebraMap A R) = x

theorem lifting_implies_main_result (hW : hensel_intertwiner) (hR : fiberwise_approximation_with_scaling) (hP : lifting_property_over_alg_closed_field) : existence_x := by
  intro s l H μ 𝒬 A _ _ _ _ P sh ok hC
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N₁, R, _, ι, g₀, hN₁, P_holds_for_algebra_map, hiso, huniq⟩ := existence_of_smooth_model_with_universal_property hW hR H μ 𝒬 P sh ok hC
  have hlift : ∀ ε : A →+* ℂ, ∃ y : R →+* ℂ, y.comp ι = ε := fun ε => by
    obtain ⟨g, hg⟩ := hC ε
    obtain ⟨y, ⟨h1, -⟩, -⟩ := huniq ℂ ε (by exact_mod_cast hN₁.ne') g hg
    exact ⟨y, h1⟩
  letI := ι.toAlgebra
  haveI : Algebra.Smooth A R := P_holds_for_algebra_map
  haveI : Module.Flat A R := Algebra.Smooth.flat_of_isNoetherianRing A R
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap A R)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  set Z := (Set.range (PrimeSpectrum.comap (algebraMap A R)))ᶜ with z_def_3
  have one_point_weighted_sum_probabilistic_independence_bounds : IsClosed Z := hopen.isOpen_range.isClosed_compl
  set J := PrimeSpectrum.vanishingIdeal Z with def_j_eq
  have divisibility_prop : PrimeSpectrum.zeroLocus (J : Set A) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, one_point_weighted_sum_probabilistic_independence_bounds.closure_eq]
  have left_kernel_of_one_minus_eps : ∃ n : ℤ, n ≠ 0 ∧ (n : A) ∈ J := by
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    obtain ⟨ε, hε⟩ := ideal_avoiding_integers_embeds_into_complex J kernel_nonzero
    obtain ⟨y, hy⟩ := hlift ε
    have hmem : (⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩ : PrimeSpectrum A) ∈ Z := by
      rw [← divisibility_prop, PrimeSpectrum.mem_zeroLocus]; exact hε
    apply hmem
    refine ⟨⟨RingHom.ker y, RingHom.ker_isPrime y⟩, ?_⟩
    ext a
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, RingHom.algebraMap_toAlgebra]
    rw [← hy, RingHom.comp_apply]
  obtain ⟨M₀, h_continuous_bound, h_kernel_bound_2⟩ := left_kernel_of_one_minus_eps
  refine ⟨N₁ * M₀.natAbs, R, inferInstance, ι, g₀, Nat.mul_pos hN₁ (Int.natAbs_pos.mpr h_continuous_bound), P_holds_for_algebra_map, hiso, ?_⟩
  intro k _ x hN
  have hN1 : (N₁ : k) ≠ 0 := fun h => hN (by rw [Nat.cast_mul, h, zero_mul])
  have hM : (M₀ : k) ≠ 0 := by
    intro h
    apply hN
    rw [Nat.cast_mul, ← Int.cast_natCast (M₀.natAbs)]
    rcases Int.natAbs_eq M₀ with e | e
    · rw [← e, h, mul_zero]
    · rw [show ((M₀.natAbs : ℕ) : ℤ) = -M₀ by omega, Int.cast_neg, h, neg_zero, mul_zero]
  refine ⟨fun hac => ?_, fun g hg => huniq k x hN1 g hg⟩
  have hp : (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum A) ∉ Z := by
    rw [← divisibility_prop, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    have := hsub h_kernel_bound_2
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_intCast] at this
    exact hM this
  obtain ⟨q, hq⟩ := not_not.mp hp
  have hq' : q.asIdeal.comap (algebraMap A R) = RingHom.ker x := by
    have := congrArg PrimeSpectrum.asIdeal hq
    simpa using this
  obtain ⟨y, hy⟩ := hP A R k inferInstance x q.asIdeal q.2 hq'
  refine ⟨g₀.map y, ?_⟩
  have hy' : y.comp ι = x := hy
  rw [← hy']
  exact solution_preserved_under_ring_homomorphism hiso y

theorem lifting_property_holds_frame_derivation_lift : lifting_property_over_alg_closed_field := by
  intro A R k _ _ _ _ _ hft x q hq q_pair
  classical
  haveI := hq
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  let π : A →+* R ⧸ q := (Ideal.Quotient.mk q).comp (algebraMap A R)
  have hπ : ∀ a, π a = 0 ↔ x a = 0 := fun a => by
    rw [← RingHom.mem_ker (f := x), ← q_pair, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem
  let M : Submonoid (R ⧸ q) := (RingHom.ker x).primeCompl.map π
  have h0 : (0 : R ⧸ q) ∉ M := by
    intro hm
    obtain ⟨a, ha, h⟩ := Submonoid.mem_map.mp hm
    exact ha ((hπ a).mp h)
  let T := Localization M
  haveI : Nontrivial T := by
    refine ⟨⟨0, 1, fun e => ?_⟩⟩
    have e' : algebraMap (R ⧸ q) T 0 = algebraMap (R ⧸ q) T 1 := by simpa using e
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M T).mp e'
    simp only [mul_zero, mul_one] at hc
    exact h0 (hc ▸ c.2)
  obtain ⟨n, hn⟩ := Ideal.exists_maximal T
  letI : Field (T ⧸ n) := Ideal.Quotient.field n
  let y₀ : R ⧸ q →+* T ⧸ n := (Ideal.Quotient.mk n).comp (algebraMap (R ⧸ q) T)
  have hunit : ∀ z ∈ M, IsUnit (y₀ z) := fun z hz => by
    show IsUnit ((Ideal.Quotient.mk n) (algebraMap (R ⧸ q) T z))
    exact (IsLocalization.map_units T (⟨z, hz⟩ : M)).map (Ideal.Quotient.mk n)
  let e : A ⧸ RingHom.ker x →+* T ⧸ n := Ideal.Quotient.lift (RingHom.ker x) (y₀.comp π) (fun a ha => by
    have : π a = 0 := (hπ a).mpr (RingHom.mem_ker.mp ha)
    simp [this])
  have he : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    by_contra kernel_nonzero
    have ha : a ∉ RingHom.ker x := fun h => kernel_nonzero (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hu := hunit (π a) (Submonoid.mem_map.mpr ⟨a, ha, rfl⟩)
    exact hu.ne_zero hz
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := (IsFractionRing.lift he).toAlgebra
  letI : Algebra (FractionRing (A ⧸ RingHom.ker x)) k := (IsFractionRing.lift (RingHom.kerLift_injective x)).toAlgebra
  have h_e_eq_zero : ∀ a, y₀ (π a) = algebraMap (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
      (algebraMap (A ⧸ RingHom.ker x) (FractionRing (A ⧸ RingHom.ker x)) (Ideal.Quotient.mk _ a)) := fun a => by
    rw [RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨s, hs⟩ := hft.out
  have hfin : Algebra.FiniteType (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    refine ⟨⟨s.image (y₀.comp (Ideal.Quotient.mk q)), ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    set S := Algebra.adjoin (FractionRing (A ⧸ RingHom.ker x))
      (↑(s.image (y₀.comp (Ideal.Quotient.mk q))) : Set (T ⧸ n))
    have hE : ∀ a : A, y₀ (π a) ∈ S := fun a => by rw [h_e_eq_zero]; exact S.algebraMap_mem _
    have hR : ∀ r : R, y₀ (Ideal.Quotient.mk q r) ∈ S := by
      intro r
      have hr : r ∈ Algebra.adjoin A (s : Set R) := hs ▸ Algebra.mem_top
      induction hr using Algebra.adjoin_induction with
      | mem r hr => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr))
      | algebraMap a => exact hE a
      | add r t _ _ hr ht => simpa using S.add_mem hr ht
      | mul r t _ _ hr ht => simpa using S.mul_mem hr ht
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨d, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M t
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hu := hunit m hm
    have key : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) * y₀ m =
        y₀ (Ideal.Quotient.mk q r) := by
      show Ideal.Quotient.mk n _ * Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _) =
        Ideal.Quotient.mk n (algebraMap (R ⧸ q) T _)
      rw [← map_mul]
      congr 1
      exact IsLocalization.mk'_spec T _ ⟨m, hm⟩
    have hinv : (y₀ m)⁻¹ ∈ S := by
      obtain ⟨a, -, rfl⟩ := Submonoid.mem_map.mp hm
      rw [h_e_eq_zero, ← map_inv₀]
      exact S.algebraMap_mem _
    have e2 : Ideal.Quotient.mk n (IsLocalization.mk' T (Ideal.Quotient.mk q r) (⟨m, hm⟩ : M)) =
        y₀ (Ideal.Quotient.mk q r) * (y₀ m)⁻¹ := by
      rw [← key, mul_assoc, mul_inv_cancel₀ hu.ne_zero, mul_one]
    rw [e2]
    exact S.mul_mem (hR r) hinv
  haveI : Module.Finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    finite_of_finite_type_of_isJacobsonRing (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Algebra.IsAlgebraic (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) :=
    Algebra.IsAlgebraic.of_finite (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n)
  haveI : Module.IsTorsionFree (FractionRing (A ⧸ RingHom.ker x)) (T ⧸ n) := by
    first
      | exact DivisionSemiring.to_moduleIsTorsionFree
      | exact Module.DivisionSemiring.to_moduleIsTorsionFree
      | exact (Module.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
      | exact (Algebra.isTorsionFree_iff_algebraMap_injective).2 (RingHom.injective _)
  let ι : T ⧸ n →ₐ[FractionRing (A ⧸ RingHom.ker x)] k := IsAlgClosed.lift
  refine ⟨(ι : T ⧸ n →+* k).comp (y₀.comp (Ideal.Quotient.mk q)), ?_⟩
  ext a
  show ι (y₀ (π a)) = x a
  rw [h_e_eq_zero, ι.commutes, RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
  rfl

theorem main_result_without_lifting_hypothesis (hW : hensel_intertwiner) (hR : fiberwise_approximation_with_scaling) : existence_x := lifting_implies_main_result hW hR lifting_property_holds_frame_derivation_lift

end almost_complex_lattice_automorphic.evaluation_subspace
