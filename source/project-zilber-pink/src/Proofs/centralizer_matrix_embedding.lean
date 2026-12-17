import Proofs.lie_algebra_rat_cast
import Proofs.integral_patching_fixed_points

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem trace_of_matrix_equals_algebraic_trace (A : sq_matrix n F) : LinearMap.trace ℚ (vec_2 n F) (A.mulVecLin.restrictScalars ℚ) = Algebra.trace ℚ F A.trace := by
  have e : A.mulVecLin.restrictScalars ℚ = ∑ i, LinearMap.single ℚ (fun _ => F) i ∘ₗ
      (LinearMap.proj i ∘ₗ A.mulVecLin.restrictScalars ℚ) := LinearMap.ext fun v => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply]
    exact (Finset.univ_sum_single _).symm
  rw [e, map_sum, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', Algebra.trace_apply]
  exact congrArg _ (LinearMap.ext fun t => by simp [mulVec, dotProduct, Pi.single_apply])
theorem val_adjugate {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Matrix ι ι ℤ) (x : ι → R) :
    (T.det : R) • x = T.adjugate.map (Int.cast : ℤ → R) *ᵥ (T.map (Int.cast : ℤ → R) *ᵥ x) := by
  have : T.adjugate.map (Int.cast : ℤ → R) * T.map (Int.cast : ℤ → R) = (T.det : R) • 1 :=
    (Matrix.map_mul (f := Int.castRingHom R)).symm.trans (by
      rw [adjugate_mul]; ext i j
      simp only [map_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite (Int.castRingHom R),
        map_zero, eq_intCast])
  rw [mulVec_mulVec, this, smul_mulVec, one_mulVec]
open scoped Classical in
theorem irreducible_times_integral_element_is_integral {t : F} (h : ∀ b : 𝓞 F, ∃ z : ℤ, Algebra.trace ℚ F (t * b) = z) : ∃ b : 𝓞 F, (discr F : F) * t = b := by
  choose z hz using fun i => h (RingOfIntegers.basis F i)
  have hT : Algebra.traceMatrix ℚ (integralBasis F) = (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)).map (Int.cast : ℤ → ℚ) :=
    Algebra.traceMatrix_localizationLocalization ℤ _ F (RingOfIntegers.basis F)
  have e := val_adjugate (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)) ((integralBasis F).equivFun t)
  rw [← hT, Algebra.traceMatrix_of_basis_mulVec] at e
  have m : (discr F : F) * t ∈ Submodule.span ℤ (Set.range (integralBasis F)) := by
    rw [← (integralBasis F).sum_equivFun t, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have k : (discr F : ℚ) * (integralBasis F).equivFun t i =
        (((Algebra.traceMatrix ℤ (RingOfIntegers.basis F)).adjugate *ᵥ z) i : ℤ) := (congrFun e i).trans (by
      simp only [integralBasis_apply, mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (hz k))
    rw [← Rat.cast_intCast, ← Rat.smul_def, smul_smul, k, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨b, hb⟩ := (mem_span_integralBasis F).1 m
  exact ⟨b, hb.symm⟩
theorem linear_map_scalar_commute (φ : F →ₗ[ℚ] ℚ) (x : F) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_matrix_mul_rational_right (φ : F →ₗ[ℚ] ℚ) (X : sq_matrix n F) (A : sq_matrix n ℚ) : (X * map_int_poly_to_rat F A).map φ = X.map φ * A := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, map_int_poly_to_rat, map_sum, mul_comm (X i _), linear_map_scalar_commute, mul_comm (φ _)]
theorem map_matrix_mul_rational_left (φ : F →ₗ[ℚ] ℚ) (X : sq_matrix n F) (A : sq_matrix n ℚ) : (map_int_poly_to_rat F A * X).map φ = A * X.map φ := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, map_int_poly_to_rat, map_sum, linear_map_scalar_commute]
theorem c_vertex_element (X : sq_matrix n F) : X = ∑ k, finBasis ℚ F k • map_int_poly_to_rat F (X.map ((finBasis ℚ F).coord k)) := Matrix.ext fun i j => by
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_int_poly_to_rat, map_apply, smul_eq_mul, mul_comm (finBasis ℚ F _), ← Rat.smul_def]
  exact ((finBasis ℚ F).sum_repr _).symm

section
variable (L : structure_alt_jac n) (R : Type) [Field R]
def compose_single : Subalgebra R (sq_matrix n R) := Subalgebra.centralizer R (Set.range (ad L R))
variable {L R} {X Y : sq_matrix n R}
theorem mem_centralizer_iff_commute_eigenspace_valuation_conjugation : X ∈ compose_single L R ↔ ∀ x, X * ad L R x = ad L R x * X :=
  (Subalgebra.mem_centralizer_iff R).trans (Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm))
theorem ad_embed_eq_mapMatrix (h : X ∈ compose_single L R) (x : vec_2 n R) : ad L R (X *ᵥ x) = X * ad L R x := ext_iff_mulVec.2 fun y => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie y, mulVec_neg, neg_neg, mulVec_mulVec]
theorem centralizer_bilinear_form_symmetry (h : X ∈ compose_single L R) (u v : vec_2 n R) : (X *ᵥ u) ⬝ᵥ transpose_relation L R *ᵥ v = u ⬝ᵥ transpose_relation L R *ᵥ X *ᵥ v := by
  rw [ad_trace_bilinear_form, ad_trace_bilinear_form, ad_embed_eq_mapMatrix h, ad_embed_eq_mapMatrix h, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h u, mul_assoc]
variable [CharZero R]
theorem centralizer_elements_commute_under_action {J : vec_2 n ℝ} (p : J ∈ special_mu_set L) (h : X ∈ compose_single L R) (h' : Y ∈ compose_single L R) : X * Y = Y * X :=
  ext_iff_mulVec.2 fun x => ad_L_injective_char_zero p (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_embed_eq_mapMatrix h, ad_embed_eq_mapMatrix h' x, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h' x, ad_embed_eq_mapMatrix h', mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h' (X *ᵥ x), ad_embed_eq_mapMatrix h, mul_assoc])
theorem single_embedding_idempotent (i : Fin n) : p_adic_val R (Pi.single i 1) = Pi.single i 1 := funext fun k => by
  by_cases h : k = i <;> simp [p_adic_val, Pi.single_apply, h]
theorem commute_with_ad_implies_centralizer (h : ∀ x, X * map_int_poly_to_rat R (ad L ℚ x) = map_int_poly_to_rat R (ad L ℚ x) * X) : X ∈ compose_single L R := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun y => by
  have e : ∀ i, X * ad_linear_map_simultaneous_diagonalization_lie L R (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie L R (Pi.single i 1) * X := fun i => by
    rw [← ad_eq_linear_map, ← single_embedding_idempotent, ad_commutes_with_cast, h]
  rw [ad_eq_linear_map, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem rational_centralizer_maps_to_R {a : sq_matrix n ℚ} (h : a ∈ compose_single L ℚ) : map_int_poly_to_rat R a ∈ compose_single L R := commute_with_ad_implies_centralizer fun x => by rw [← matrix_map_rat_cast_mul, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h, matrix_map_rat_cast_mul]
end
theorem centralizer_preserved_under_linear_map {L : structure_alt_jac n} {X : sq_matrix n F} (h : X ∈ compose_single L F) (φ : F →ₗ[ℚ] ℚ) : X.map φ ∈ compose_single L ℚ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => by
  rw [← map_matrix_mul_rational_right, ← map_matrix_mul_rational_left, ← ad_commutes_with_cast, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h]

variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem commuting_operator_eigenvalue (s : W.irreducibility_and_nonzero D) {a : sq_matrix D.n ℚ} (h : a ∈ compose_single D.L ℚ) (z : a ≠ 0) : ∃ b ∈ compose_single D.L ℚ, a * b = 1 := by
  have k := (s.2 (LinearMap.ker a.mulVecLin) fun x y (e : a *ᵥ y = 0) => show a *ᵥ _ = 0 by
    rw [mulVec_mulVec, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t =>
      z (ext_iff_mulVec.2 fun v => (show a *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm)
  have u := (isUnit_iff_isUnit_det a).1 (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 k))
  refine ⟨a⁻¹, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => ?_, mul_nonsing_inv a u⟩
  rw [← mul_nonsing_inv_cancel_right a (a⁻¹ * _) u, mul_assoc a⁻¹, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h, nonsing_inv_mul_cancel_left a _ u]
theorem Q_to_B (s : W.irreducibility_and_nonzero D) {a : sq_matrix D.n ℚ} (h : a ∈ compose_single D.L ℚ) (t : ∀ b ∈ compose_single D.L ℚ, (a * b).trace = 0) : a = 0 := by_contra fun z => by
  obtain ⟨b, c, e⟩ := commuting_operator_eigenvalue s h z
  have := t b c
  rw [e, trace_one, Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at this
  exact s.1 (Subsingleton.elim _ _)
theorem P_idempotent (s : W.irreducibility_and_nonzero D) (j : sq_matrix D.n ℚ → F) (delta_x_expansion_sum : j 1 = 1)
    (J_preserves_adjoint_product : ∀ a ∈ compose_single D.L ℚ, ∀ b ∈ compose_single D.L ℚ, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ ε ∈ compose_single D.L F, ε * ε = ε ∧ ε ≠ 0 ∧ (∀ a ∈ compose_single D.L ℚ, map_int_poly_to_rat F a * ε = j a • ε) ∧ ∀ X ∈ compose_single D.L F, ∃ t : F, X * ε = t • ε := by
  let Z := Subalgebra.toSubmodule (compose_single D.L ℚ)
  let J : Z →ₗ[ℚ] F := (AddMonoidHom.mk' (fun a : Z => j a.1) fun a b => (J_preserves_adjoint_product _ a.2 _ b.2).1).toRatLinearMap
  let B : Z →ₗ[ℚ] Module.Dual ℚ Z := LinearMap.mk₂ ℚ (fun a b : Z => (a.1 * b.1).trace)
    (fun a a' b => by rw [Submodule.coe_add, add_mul, trace_add]) (fun c a b => by rw [Submodule.coe_smul, smul_mul_assoc, trace_smul])
    (fun a b b' => by rw [Submodule.coe_add, mul_add, trace_add]) fun c a b => by rw [Submodule.coe_smul, mul_smul_comm, trace_smul]
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero B).2 fun a e => Subtype.ext (Q_to_B s a.2 fun b c => LinearMap.congr_fun e ⟨b, c⟩))
  choose η hη using fun k => sj ((finBasis ℚ F).coord k ∘ₗ J)
  obtain ⟨H, m, t⟩ : ∃ H ∈ compose_single D.L F, ∀ a ∈ compose_single D.L ℚ, (H * map_int_poly_to_rat F a).trace = j a := by
    refine ⟨∑ k, finBasis ℚ F k • map_int_poly_to_rat F (η k).1, sum_mem fun k _ => Subalgebra.smul_mem _ (rational_centralizer_maps_to_R (η k).2) _, fun a c => ?_⟩
    rw [← (finBasis ℚ F).sum_repr (j a), Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((η k).1 * a).trace = (finBasis ℚ F).repr (j a) k := LinearMap.congr_fun (hη k) ⟨a, c⟩
    rw [smul_mul_assoc, ← matrix_map_rat_cast_mul, trace_smul, ← this, Rat.smul_def, smul_eq_mul, mul_comm]
    exact congrArg (· * _) (by simp [map_int_poly_to_rat, trace])
  have z : ∀ X ∈ compose_single D.L F, (∀ b ∈ compose_single D.L ℚ, (X * map_int_poly_to_rat F b).trace = 0) → X = 0 := fun X c e => by
    rw [c_vertex_element X]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Q_to_B s (centralizer_preserved_under_linear_map c _) fun b d => ?_, matrix_rat_cast_zero, smul_zero]
    rw [← map_matrix_mul_rational_right, ← map_zero ((finBasis ℚ F).coord k), ← e b d, trace, trace, map_sum]
    rfl
  have e1 : ∀ a ∈ compose_single D.L ℚ, map_int_poly_to_rat F a * H = j a • H := fun a c => sub_eq_zero.1 (z _
    (sub_mem (mul_mem (rational_centralizer_maps_to_R c) m) (Subalgebra.smul_mem _ m _)) fun b d => by
      rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, t b d, centralizer_elements_commute_under_action D.mem (rational_centralizer_maps_to_R c) m, mul_assoc, ← matrix_map_rat_cast_mul,
        t _ (mul_mem c d), (J_preserves_adjoint_product a c b d).2, smul_eq_mul, sub_self])
  have e2 : ∀ X ∈ compose_single D.L F, ∃ t : F, X * H = t • H := fun X c =>
    ⟨∑ k, finBasis ℚ F k * j (X.map ((finBasis ℚ F).coord k)), by
      conv_lhs => rw [c_vertex_element X]
      rw [Matrix.sum_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, e1 _ (centralizer_preserved_under_linear_map c _), smul_smul]⟩
  have t1 : H.trace = 1 := by rw [← delta_x_expansion_sum, ← t 1 (one_mem _), matrix_map_rat_cast_one, mul_one]
  obtain ⟨r, hr⟩ := e2 H m
  have height_zero_real : r ≠ 0 := fun e => not_isNilpotent_one (R := F) (t1 ▸ isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two, hr, e, zero_smul]⟩)
  refine ⟨r⁻¹ • H, Subalgebra.smul_mem _ m _, ?_, fun e => ?_, fun a c => by rw [mul_smul_comm, e1 a c, smul_comm], fun X c => ?_⟩
  · rw [smul_mul_smul_comm, hr, smul_smul, inv_mul_cancel_right₀ height_zero_real]
  · have := congrArg trace e
    rw [trace_smul, t1, trace_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero height_zero_real this
  · obtain ⟨u, hu⟩ := e2 X c
    exact ⟨u, by rw [mul_smul_comm, hu, smul_comm]⟩

end almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
