import Proofs.hensel_lifting_deformation
import Proofs.root_space_vanishing
import Proofs.cartan_subalgebra_basis
import Proofs.lie_algebra_embedding_2
import Proofs.galois_ring_automorphism
import Proofs.kronecker_product_matrix
import Proofs.adjoint_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.M
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A Complex
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℂ}

theorem abs_le_one_cases (y : vec_2 D.n ℂ) : B D.L (unit_conjugate D.y₀) (B D.L (unit_conjugate D.y₀) (B D.L (unit_conjugate D.y₀) y)) = -B D.L (unit_conjugate D.y₀) y := by
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, b_eq_ad_mul_vec] using congrArg (· *ᵥ y) (ad_left_cubed_is_neg_self D.mem)
theorem zero_and_trivial_conditions (s : Top.is_zero_or_monomial D) {W : Submodule ℂ (vec_2 D.n ℂ)} (w : Lie.Sub D.L W) (g : ∀ σ, ∀ x ∈ W, S σ x ∈ W)
    (p : ∀ y, B D.L (unit_conjugate D.y₀) y ∈ W) (x : vec_2 D.n ℂ) : x ∈ W := by
  obtain ⟨E, q, -⟩ := s
  obtain ⟨N, s, p', le⟩ : ∃ N : Submodule ℂ (vec_2 D.n ℂ), Lie.Sub D.L N ∧ (∀ y, B D.L (unit_conjugate D.y₀) y ∈ N) ∧
      ∀ W, Lie.Sub D.L W → (∀ y, B D.L (unit_conjugate D.y₀) y ∈ W) → N ≤ W :=
    ⟨sInf {W | Lie.Sub D.L W ∧ ∀ y, B D.L (unit_conjugate D.y₀) y ∈ W}, fun x a y b => Submodule.mem_sInf.2 fun W h =>
      h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h), fun y => Submodule.mem_sInf.2 fun W h => h.2 y,
      fun W a b => sInf_le ⟨a, b⟩⟩
  have i : ∀ y ∈ N, ∀ x, B D.L y x ∈ N := fun y m x => by
    have k : B D.L (x + B D.L (unit_conjugate D.y₀) (B D.L (unit_conjugate D.y₀) x)) y ∈ N := (le _ (shift_deriv s s _) (fun y => ⟨p' y,
      show B D.L _ (B D.L (unit_conjugate D.y₀) y) ∈ N by
        rw [b_jacobi_identity, b_antisymmetric _ (unit_conjugate D.y₀), map_add (B D.L (unit_conjugate D.y₀)) x, abs_le_one_cases, add_neg_cancel, neg_zero, map_zero, LinearMap.zero_apply, zero_add]
        exact p' _⟩) m).2
    rw [map_add, LinearMap.add_apply] at k
    rw [b_antisymmetric]
    exact neg_mem ((add_mem_cancel_right (s _ (p' _) y m)).1 k)
  have u : ⨆ j, q.U j ≤ (W.restrictScalars ℚ).comap (rational_to_complex_matrix_embedding D.n) := iSup_le fun j t m => by
    obtain ⟨-, witt_trunc_lift, -, σ, a⟩ := q.opaque_composition_claim j
    obtain ⟨l, a⟩ := Function.ne_iff.1 a
    have all := (q.P j).eval_shift_hom.1.con {i | S σ ((q.P j).e i) ∈ N} ⟨l, (N.smul_mem_iff (mul_ne_zero I_ne_zero
      (Int.cast_ne_zero.2 a))).1 ((congrArg (· ∈ N) ((q.P j).eigenvalue_equation_for_P_e σ l)).mp (p' _))⟩ fun l a k z => by
        have e : B D.L (B D.L ((q.P j).e l) ((q.P j).f l)) ((q.P j).e k) = _ := ((q.P j).rel k l).1
        have := i _ (i _ a (S σ ((q.P j).f l))) (S σ ((q.P j).e k))
        rw [← s_preserves_b, ← s_preserves_b, e, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at this
        exact (N.smul_mem_iff (Int.cast_ne_zero.2 fun e => z ((congrFun₂ witt_trunc_lift l k).symm.trans e))).1 this
    refine (q.P j).gen.2 ⟨w, fun τ l => ?_⟩ (Submodule.subset_span ⟨t, m, rfl⟩)
    have := g τ _ (g σ.symm _ (le W w p (all.ge trivial : l ∈ _)))
    rwa [s_symm_inverse_right] at this
  refine Submodule.span_le.2 ?_ ((span_rational_characterization (U := ⊤) (y := x)).2 fun _ => trivial)
  rintro _ ⟨t, -, rfl⟩
  exact u (q.sum.1.ge (trivial : t ∈ ⊤))
theorem kernel_is_lie_subalgebra (x : vec_2 D.n ℂ) : Lie.Sub D.L (LinearMap.ker (B D.L x)) := fun y a z b => show B D.L x (B D.L y z) = 0 by
  rw [b_jacobi_identity, a, b, map_zero, map_zero, LinearMap.zero_apply, add_zero]
theorem implies_E (s : Top.is_zero_or_monomial D) : E.is_constructible_curve D := fun a h => by
  have r : ad D.L ℝ (int_to_rat_coe a) * ad D.L ℝ D.y₀ = 0 := matrix_bilinear_form_injective fun u v => by
    have := matrix_entrywise_analytic_complex_structure_analytic_matrices.G.exp_of_nilpotent_truncated_series (ad D.L ℝ v) (u ᵥ* ad D.L ℝ (int_to_rat_coe a)) D.y₀ 0
    have := this.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => by
      change _ ⬝ᵥ _ = (0 : ℝ)
      rw [← dotProduct_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_smul_linear_bilinear_symplectic_bounds, h _ (exp_ad_preserves_set (s • v) (mem_connectedComponentIn D.mem)), neg_zero,
        dotProduct_zero]))
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie D.y₀, mulVec_neg, dotProduct_neg, this, neg_zero, zero_mulVec, dotProduct_zero]
  have := ad_trivial_kernel D.mem (ext_iff_mulVec.2 fun x => (zero_and_trivial_conditions s (kernel_is_lie_subalgebra (rational_to_complex_matrix_embedding _ a)) (fun σ x m => ?_) (fun y => ?_) x).trans
    (zero_mulVec x).symm)
  · exact funext fun i => (algebraMap ℚ ℂ).injective ((congrFun this i).trans (map_zero _).symm)
  · change B D.L _ _ = 0
    rw [← show S σ (rational_to_complex_matrix_embedding _ a) = _ from sigma_fixes_rational_matrices σ a, ← s_preserves_b, m, map_zero]
  · change ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ y = 0
    rw [embedding_equals_composition_map, ad_complex_lifts_real, ad_complex_lifts_real, mulVec_mulVec, ← show _ = (ad D.L ℝ (int_to_rat_coe a)).map ofReal * (ad D.L ℝ D.y₀).map ofReal from
      Matrix.map_mul (f := ofRealHom), r, Matrix.map_zero _ (map_zero _), zero_mulVec]

theorem linear_map_scalar_commute {n : ℕ} (φ : ℂ →ₗ[ℚ] ℚ) (A : sq_matrix n ℚ) (y : vec_2 n ℂ) : φ ∘ (A.map (algebraMap ℚ ℂ) *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem set_Q_membership {t : vec_2 D.n ℚ} (m : t ∈ 𝔱) : rational_to_complex_matrix_embedding _ t ∈ cons_bit 𝔱 := Submodule.subset_span ⟨t, m, (embedding_equals_composition_map t).symm⟩
theorem span_le_iff {W : Submodule ℂ (vec_2 D.n ℂ)} (h : ∀ t ∈ 𝔱, rational_to_complex_matrix_embedding _ t ∈ W) : cons_bit 𝔱 ≤ W :=
  Submodule.span_le.2 fun _ ⟨t, m, e⟩ => ((embedding_equals_composition_map t).trans e : rational_to_complex_matrix_embedding _ t = _) ▸ h t m
theorem maps_into {y : vec_2 D.n ℝ} (m : y ∈ real_span_lie 𝔱) : unit_conjugate y ∈ cons_bit 𝔱 :=
  lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
theorem span_equals : Submodule.span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 D.n ℝ))) = cons_bit 𝔱 :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, m, e⟩ => e ▸ maps_into m) (Submodule.span_mono fun _ ⟨_, m, e⟩ => ⟨_, coe_mem_real_span m, e⟩)
theorem formal_sum_in_subring (σ : fixed_weight_structure) (m : x ∈ cons_bit 𝔱) : S σ x ∈ cons_bit 𝔱 :=
  lie_algebra_galois_descent.2 fun φ => lie_algebra_galois_descent.1 m (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
section
variable (b : matrix_degree_bounded.growth_param_conditions D D.y₀ 𝔱)
include b
theorem bilinear_form_vanishes_on_special_set : ∀ x ∈ cons_bit 𝔱, ∀ y ∈ cons_bit 𝔱, B D.L x y = 0 := fun _ a y m => span_le_iff (W := LinearMap.ker ((B D.L).flip y))
  (fun t k => span_le_iff (W := LinearMap.ker (B D.L (rational_to_complex_matrix_embedding _ t))) (fun u l => (ad_product_commutes_with_embedding t u).symm.trans (by
    rw [(b.2.1 t).1 k u l, map_zero])) m) a
theorem characterization_of_weight_space_by_bilinear (h : ∀ t ∈ 𝔱, B D.L (rational_to_complex_matrix_embedding _ t) (B D.L (rational_to_complex_matrix_embedding _ t) x) = 0) : x ∈ cons_bit 𝔱 := lie_algebra_galois_descent.2 fun φ => (b.2.1 _).2 fun t m => by
  have := (ad_L_anticommutes_with (x := x) (l := 0) D.mem (t := int_to_rat_coe t) (real_embed_injective ((real_embed_preserves_ad _ _).trans
    ((bilinear_form_vanishes_on_special_set b _ (maps_into b.1.2.2) _ (maps_into (coe_mem_real_span m))).trans (funext fun _ => ofReal_zero.symm))))).2 (embedding_equals_composition_map t ▸ h t m :)
  rw [← embedding_equals_composition_map, ad_rational_lift] at this
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← linear_map_scalar_commute, this]
  exact funext fun _ => neg_eq_zero.2 (map_zero φ)
theorem triple_bilinear_vanishes_outside_weight_space (s : Top.is_zero_or_monomial D) (w : ∀ h ∈ cons_bit 𝔱, ∃ c : ℂ, B D.L h x = c • x) (n : x ∉ cons_bit 𝔱) (z : vec_2 D.n ℂ) :
    B D.L x (B D.L x (B D.L x z)) = 0 := by
  by_cases h : ∀ y σ, B D.L (S σ x) (B D.L (unit_conjugate D.y₀) y) = 0
  · have m : ∀ {y}, y ∈ ⨅ σ, LinearMap.ker (B D.L (S σ x)) ↔ ∀ σ, B D.L (S σ x) y = 0 := Submodule.mem_iInf _
    exact m.1 (zero_and_trivial_conditions s (fun y u z v => m.2 fun σ => kernel_is_lie_subalgebra _ y (m.1 u σ) z (m.1 v σ)) (fun σ y u => m.2 fun τ => by
      rw [← s_symm_inverse_left σ (S τ x), ← s_preserves_b, s_composition, m.1 u, map_zero]) (fun y => m.2 (h y)) _) (.refl ℂ)
  obtain ⟨y, σ, d⟩ : ∃ y σ, B D.L (S σ x) (B D.L (unit_conjugate D.y₀) y) ≠ 0 := by simpa only [not_forall] using h
  refine by_contra fun k => s_nonzero_preservation (σ := σ) k ?_
  rw [s_preserves_b, s_preserves_b, s_preserves_b]
  let := left_right_mul D.L ℂ; let := la D.L ℂ
  have := membership_implies_lie_property D.L ℂ D.mem
  let H : LieSubalgebra ℂ (vec_2 D.n ℂ) := ⟨cons_bit 𝔱, fun {x y} u v => (congrArg (· ∈ cons_bit 𝔱) (bilinear_form_vanishes_on_special_set b x u y v)).mpr (zero_mem _)⟩
  have := torus_is_cartan_subalgebra (H := H) (bilinear_form_vanishes_on_special_set b) fun y k => characterization_of_weight_space_by_bilinear b fun t m => k _ (set_Q_membership m)
  refine uniform_ball (H := H) (fun h m => ?_) (fun m => n (s_symm_inverse_right σ x ▸ formal_sum_in_subring σ.symm m)) (maps_into b.1.2.2) abs_le_one_cases d _
  obtain ⟨c, e⟩ := w _ (formal_sum_in_subring σ.symm m)
  exact ⟨σ c, show B D.L h _ = _ by rw [← s_smul_compat, ← e, s_preserves_b, s_symm_inverse_left]⟩
theorem ext_galois_basis : ∃ (v : Fin D.n → vec_2 D.n ℂ) (c : Fin D.n → sq_matrix D.n ℤ) (T : Set (Fin D.n)), IsUnit (of v)ᵀ ∧
    (∀ i j, IsAlgebraic ℚ (v i j)) ∧ (∀ i j, B D.L (v i) (v j) = ∑ k, (c i k j : ℂ) • v k) ∧
    (∀ i ∈ T, v i ∈ cons_bit 𝔱 ∧ (c i).IsDiag) ∧ ∀ j, j ∈ T ↔ ∀ i ∈ T, c i j j = 0 := by
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse⟩ : ∃ K : IntermediateField ℚ ℂ, IsAlgClosed K ∧ ∀ a ∈ K, IsAlgebraic ℚ a :=
    ⟨_, (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed, fun _ => mem_algebraicClosure_iff.1⟩
  let ι : vec_2 D.n K →ₗ[K] vec_2 D.n ℂ := (Algebra.linearMap K ℂ).compLeft _
  have i_two_ge_one : ∀ x y, ι (ad D.L K x *ᵥ y) = B D.L (ι x) (ι y) := fun x y =>
    ((congrArg (· *ᵥ ι y) (ad_commutes_algebra_map (L := D.L) (R := ℂ) x)).trans (funext fun i => ((algebraMap K ℂ).map_mulVec _ y i).symm)).symm
  have inv_gamma_mul_eq_one : ∀ x, ι x = 0 → x = 0 := fun x e => funext fun i => Subtype.ext (congrFun e i)
  have iterate_three_eq_compose : ∀ t : vec_2 D.n ℚ, ι (fun i => (t i : K)) = rational_to_complex_matrix_embedding _ t := fun t => funext fun i => map_ratCast (algebraMap K ℂ) (t i)
  let := left_right_mul D.L K; let := la D.L K
  have := membership_implies_lie_property D.L K D.mem
  let H : LieSubalgebra K (vec_2 D.n K) := ⟨((cons_bit 𝔱).restrictScalars K).comap ι, fun {x y} u v =>
    show ι (ad D.L K x *ᵥ y) ∈ cons_bit 𝔱 by rw [i_two_ge_one, bilinear_form_vanishes_on_special_set b _ u _ v]; exact zero_mem _⟩
  obtain ⟨v, c, T, e, t1, t2⟩ := cartan_subalgebra_basis_decomposition (H := H) (fun x u y v => inv_gamma_mul_eq_one _ ((i_two_ge_one x y).trans (bilinear_form_vanishes_on_special_set b _ u _ v)))
    (fun y k => characterization_of_weight_space_by_bilinear b fun t m => by
      rw [← iterate_three_eq_compose, ← i_two_ge_one, ← i_two_ge_one, show ad D.L K _ *ᵥ ad D.L K _ *ᵥ y = 0 from k _ (show ι _ ∈ cons_bit 𝔱 from iterate_three_eq_compose t ▸ set_Q_membership m), map_zero])
    (Module.finrank_fin_fun K)
  refine ⟨fun i => ι (v i), c, T, (algebraMap K ℂ).mapMatrix.isUnit_map (a := (of v)ᵀ) (mulVec_surjective_iff_isUnit.1 fun y =>
    ⟨v.repr y, by rw [mulVec_transpose, vecMul_eq_sum]; exact v.sum_repr y⟩), fun i j => matrix_left_inverse _ (v i j).2, fun i j => ?_, t1, t2⟩
  rw [← i_two_ge_one, show ad D.L K (v i) *ᵥ v j = _ from e i j]
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
end

section
variable {n : ℕ} {L L₀ : structure_alt_jac n} {P : sq_matrix n ℂ} (u : IsUnit P)
theorem inj_on_powers_of_nonroot : Function.Injective (Int.castRingHom ℂ).mapMatrix (α := sq_matrix n ℤ) := Matrix.map_injective Int.cast_injective
theorem ad_single_maps_to_int_matrix (R : Type) [CommRing R] (i : Fin n) : ad L R (Pi.single i 1) = (Int.castRingHom R).mapMatrix (L.c i) :=
  (Fintype.linearCombination_apply_single R _ i 1).trans (one_smul _ _)
include u
theorem exists_lifted_adjoint_from_column_data {c : Fin n → sq_matrix n ℤ} (h : ∀ i, P * (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (Pᵀ i) * P) :
    ∃ L₀ : structure_alt_jac n, L₀.c = c ∧ ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P := by
  have l : ∀ x : vec_2 n ℂ, P * ∑ i, x i • (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (P *ᵥ x) * P := fun x => by
    rw [show P *ᵥ x = ∑ i, x i • Pᵀ i by rw [← vecMul_transpose, vecMul_eq_sum], ad_finset_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, h, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc]
  have k : ∀ i j, P *ᵥ (fun k => (c i k j : ℂ)) = ad L ℂ (Pᵀ i) *ᵥ Pᵀ j := fun i j => funext fun k => congrFun₂ (h i) k j
  refine ⟨⟨c, fun i j k' => Int.cast_injective (α := ℂ) ?_, fun i j => inj_on_powers_of_nonroot (u.mul_left_cancel ?_)⟩, rfl, l⟩
  · have := mulVec_injective_iff_isUnit.2 u ((k i j).trans ((ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans
      ((congrArg (-·) (k j i).symm).trans (mulVec_neg _ _).symm)))
    exact (congrFun this k').trans (Int.cast_neg _).symm
  · have := l fun k => c i k j
    simp only [Int.cast_smul_eq_zsmul] at this
    simp only [map_sum, map_zsmul, this, k, ad_antisymmetry_lie_algebra_adjoint_properties, map_sub, map_mul, mul_sub, sub_mul, ← mul_assoc, h]
    simp only [mul_assoc, h]
theorem intertwining_implies_casimir_relation (h : ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P) : transpose_relation L₀ ℂ = Pᵀ * transpose_relation L ℂ * P := matrix_bilinear_form_injective fun x y => by
  obtain ⟨Q, e⟩ := u.exists_right_inv
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, ← mul_one (ad L ℂ _ * _), ← e,
    ← mul_assoc, mul_assoc _ _ P, ← h, ← mul_assoc, ← h, trace_mul_comm _ Q, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end

theorem approximation_main_estimate : auxiliary_field_reduction := fun D 𝔱 s b => ⟨implies_E s, by
  obtain ⟨v, c, T, u, al, e, t1, t2⟩ := ext_galois_basis b
  have p : ∀ x, (of v)ᵀ *ᵥ x = ∑ j, x j • v j := fun x => by rw [mulVec_transpose, vecMul_eq_sum]; rfl
  obtain ⟨L₀, rfl, l⟩ := exists_lifted_adjoint_from_column_data (L := D.L) u (c := c) fun i => Matrix.ext fun k j => congrFun ((p _).trans (e i j).symm) k
  have p1 : ∀ i, (of v)ᵀ *ᵥ Pi.single i 1 = v i := fun i => mulVec_single_one _ i
  replace al : ∀ i j, IsAlgebraic ℚ ((of v)ᵀ i j) := fun i j => al j i
  generalize (of v)ᵀ = P at u p l p1 al
  have commutator_x : ∀ x y, P *ᵥ ad L₀ ℂ x *ᵥ y = B D.L (P *ᵥ x) (P *ᵥ y) := fun x y => by rw [b_eq_ad_mul_vec, mulVec_mulVec, mulVec_mulVec, l]
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => mulVec_injective_iff_isUnit.2 u (z.trans (mulVec_zero P).symm)
  have ev : ∀ i ∈ T, ∀ j, B D.L (v i) (v j) = (L₀.c i j j : ℂ) • v j := fun i m j => (e i j).trans
    (Finset.sum_eq_single j (fun k _ d => by rw [(t1 i m).2 d, Int.cast_zero, zero_smul]) fun d => (d (Finset.mem_univ j)).elim)
  have sup : ∀ x, P *ᵥ x ∈ cons_bit 𝔱 → ∀ j ∉ T, x j = 0 := fun x m j n => by_contra fun d => n ((t2 j).2 fun i k => by
    have := congrFun (inj (fun j => x j * L₀.c i j j) (by
      rw [← bilinear_form_vanishes_on_special_set b _ (t1 i k).1 _ m, p, p, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ev i k, mul_smul])) j
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d))
  obtain ⟨r, H, rfl, st⟩ := algebraic_group_decomposition.lie_algebra_standardizability_assertion _ L₀ ⟨T, fun i m => (t1 i m).2, t2⟩ (fun z => by
    have d := ((isUnit_iff_isUnit_det P).1 u).ne_zero
    have := (algebraMap ℚ ℂ).map_det (transpose_relation L₀ ℚ)
    rw [z, map_zero, show (algebraMap ℚ ℂ).mapMatrix (transpose_relation L₀ ℚ) = transpose_relation L₀ ℂ from Matrix.ext fun _ _ => map_intCast (algebraMap ℚ ℂ) _,
      intertwining_implies_casimir_relation u l, det_mul, det_mul, det_transpose] at this
    exact mul_ne_zero (mul_ne_zero d (M_nonsingular D.mem)) d this.symm) fun j => (em (j ∈ T)).imp (fun m => (t1 j m).2) fun n =>
      inj_on_powers_of_nonroot (ext_iff_mulVec.2 fun z => by
        rw [map_pow, map_zero, zero_mulVec, ← ad_single_maps_to_int_matrix, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        refine inj _ ?_
        rw [commutator_x, commutator_x, commutator_x, p1]
        refine triple_bilinear_vanishes_outside_weight_space b s (fun h m => ?_) (fun m => by simpa using sup (Pi.single j 1) (p1 j ▸ m) j n) _
        obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u h
        refine ⟨∑ i, x i * L₀.c i j j, ?_⟩
        rw [p, map_sum, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, mul_smul]
        exact (em (i ∈ T)).elim (fun k => by rw [ev i k]) fun k => by rw [sup x m i k, zero_smul, zero_smul])
  refine ⟨r, H, P, st, u, al, l, fun x m => ?_⟩
  rw [span_equals, p]
  refine sum_mem fun j _ => (eq_or_ne (H.wt j) 0).elim (fun z => Submodule.smul_mem _ _ (t1 j ((t2 j).2 fun i _ => ?_)).1)
    fun n => by rw [m j n, zero_smul]; exact zero_mem _
  have a := H.L.alt i j j
  obtain rfl | d := eq_or_ne j i
  · omega
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (H.torus_is_cartan_subalgebra j i z)
  have := congrFun e j
  rw [ad_single_maps_to_int_matrix, mulVec_single_one, Pi.smul_apply, Pi.single_eq_of_ne d, smul_zero] at this
  exact a.trans (neg_eq_zero.2 this.symm)⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.M
