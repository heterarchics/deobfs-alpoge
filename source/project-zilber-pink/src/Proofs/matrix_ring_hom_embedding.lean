import Proofs.centralizer_matrix_embedding

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {ε : sq_matrix n F}
  {P : Matrix (Fin n) (Fin m) F}

abbrev option_elim_int (F : Type) [Field F] : 𝓞 F →+* F := algebraMap (𝓞 F) F
abbrev map_int_to_rat (A : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem map_ad_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : vec_2 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem ring_hom_map_matVec_mul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : vec_2 n R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext fun i => f.map_mulVec A x i
theorem int_matrix_cast_to_field (A : Matrix (Fin m) (Fin k) ℤ) : map_int_poly_to_rat F (map_int_to_rat A) = A.map (Int.cast : ℤ → F) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem rat_vec_embedding_respects_smul (c : ℚ) (x : vec_2 m ℚ) : p_adic_val F (c • x) = (c : F) • p_adic_val F x := funext fun _ => Rat.cast_mul _ _
theorem rat_vec_embedding_respects_sub (x y : vec_2 m ℚ) : p_adic_val F (x - y) = p_adic_val F x - p_adic_val F y := funext fun _ => Rat.cast_sub _ _
variable (L ε P) in
structure lie_algebra_basis_structure : Prop where
  cf : ε ∈ compose_single L F
  id : ε * ε = ε
  int : ∃ P₀ : Matrix (Fin n) (Fin m) (𝓞 F), P = ε * P₀.map (option_elim_int F)
  inj : ∀ x, P *ᵥ p_adic_val F x = 0 → x = 0
  surj_onto_image : ∀ v : vec_2 n (𝓞 F), ∃ x, P *ᵥ p_adic_val F (cast_vec_int_to_rat x) = ε *ᵥ (option_elim_int F ∘ v)
theorem energy_vector (c : ε ∈ compose_single L F) (i : ε * ε = ε) : ∃ (m : ℕ) (P : Matrix (Fin n) (Fin m) F), m ≤ n * finrank ℚ F ∧ lie_algebra_basis_structure L ε P := by
  let π : vec_2 n (𝓞 F) →ₗ[ℤ] vec_2 n F := (ε.mulVecLin.toAddMonoidHom.comp ((option_elim_int F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
  let b := finBasis ℤ (LinearMap.range π)
  choose v boolean_component_weight using fun k => LinearMap.mem_range.1 (b k).2
  have li : LinearIndependent ℚ fun k => (b k).1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (LinearMap.range π).subtype (Submodule.ker_subtype _))
  have e : ∀ x, (of fun i k => (b k).1 i) *ᵥ p_adic_val F x = ∑ k, x k • (b k).1 := fun x => funext fun i => by
    simp only [mulVec, dotProduct, of_apply, p_adic_val, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  refine ⟨_, of fun i k => (b k).1 i, π.finrank_range_le.trans_eq ?_, c, i, ⟨of fun i k => v k i, Matrix.ext fun i k =>
    (congrFun (boolean_component_weight k) i).symm⟩, fun x z => funext (Fintype.linearIndependent_iff.1 li x ((e x).symm.trans z)), fun w => ?_⟩
  · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, RingOfIntegers.rank, smul_eq_mul]
  · refine ⟨b.repr ⟨π w, w, rfl⟩, (e _).trans (Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨π w, w, rfl⟩)))⟩
    simp only [cast_vec_int_to_rat, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul]

namespace lie_algebra_basis_structure
variable (h : lie_algebra_basis_structure L ε P)
include h
theorem span_implies : ε * P = P := by
  obtain ⟨P₀, e⟩ := h.int
  rw [e, ← Matrix.mul_assoc, h.id]
theorem vector_injectivity_under_P {x y : vec_2 m ℚ} (e : P *ᵥ p_adic_val F x = P *ᵥ p_adic_val F y) : x = y :=
  sub_eq_zero.1 (h.inj _ (by rw [rat_vec_embedding_respects_sub, mulVec_sub, e, sub_self]))
theorem P_cast_injective_on_matrices {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * map_int_poly_to_rat F A = P * map_int_poly_to_rat F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.vector_injectivity_under_P (by rw [← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul, mulVec_mulVec, mulVec_mulVec, e])
theorem P_embedding_surjective_onto_idempotent_image (w : vec_2 n F) : ∃ x, P *ᵥ p_adic_val F x = ε *ᵥ w := by
  classical
  obtain ⟨N, triangular_action_conditions, hN⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image w)
  obtain ⟨x, e⟩ := h.surj_onto_image fun i => ⟨N • w i, hN _ (Finset.mem_image_of_mem w (Finset.mem_univ i))⟩
  refine ⟨(N : ℚ)⁻¹ • cast_vec_int_to_rat x, ?_⟩
  rw [rat_vec_embedding_respects_smul, mulVec_smul, e, ← mulVec_smul]
  refine congrArg _ (funext fun i => ?_)
  change _ * (N • w i) = _
  rw [zsmul_eq_mul, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 triangular_action_conditions)]
theorem reduction_type_nonempty (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * map_int_poly_to_rat F B = ε * A := by
  choose x hx using fun j => h.P_embedding_surjective_onto_idempotent_image fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem P_int_matrix_surjective_onto_idempotent_image (A : Matrix (Fin n) (Fin k) (𝓞 F)) :
    ∃ B : Matrix (Fin m) (Fin k) ℤ, P * map_int_poly_to_rat F (map_int_to_rat B) = ε * A.map (option_elim_int F) := by
  choose x hx using fun j => h.surj_onto_image fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem ad_invariant_under_idempotent (v : vec_2 n F) : ad L F (ε *ᵥ v) * P = ad L F v * P := by
  rw [ad_embed_eq_mapMatrix h.cf, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h.cf, Matrix.mul_assoc, h.span_implies]
theorem p_adic_span_submodule : ∃ L' : structure_alt_jac m, intertwines_ad L' L P := by
  obtain ⟨P₀, e⟩ := h.int
  choose c hc using fun i => h.P_int_matrix_surjective_onto_idempotent_image (ad L (𝓞 F) (fun a => P₀ a i) * P₀)
  have c2 : ∀ i, P * (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ Pi.single i 1) * P := fun i => by
    have q : P *ᵥ Pi.single i 1 = ε *ᵥ (option_elim_int F ∘ fun a => P₀ a i) := by
      rw [e, ← mulVec_mulVec, mulVec_single_one]; rfl
    refine ((congrArg (P * ·) (int_matrix_cast_to_field _).symm).trans (hc i)).trans ?_
    rw [q, h.ad_invariant_under_idempotent, Matrix.map_mul, map_ad_map, ← Matrix.mul_assoc, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h.cf, Matrix.mul_assoc, ← e]
  have submatrix_2 : ∀ x : vec_2 m F, P * ∑ i, x i • (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ x) * P := fun x => by
    rw [congrArg P.mulVec (pi_eq_sum_univ' x)]
    simp only [ad_eq_linear_map, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, P *ᵥ p_adic_val F (cast_vec_int_to_rat fun a => c i a j) = ad L F (P *ᵥ Pi.single i 1) *ᵥ P *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, ← c2, ← mulVec_mulVec, mulVec_single_one, ← int_matrix_cast_to_field (F := F)]; rfl
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) (h.P_cast_injective_on_matrices ?_)⟩, submatrix_2⟩
  · have : (cast_vec_int_to_rat fun a => c i a j) = (-1 : ℚ) • cast_vec_int_to_rat fun a => c j a i := h.vector_injectivity_under_P (by
      rw [rat_vec_embedding_respects_smul, mulVec_smul, hw, hw, ad_antisymmetric_simultaneous_diagonalization_lie, Rat.cast_neg, Rat.cast_one, neg_one_smul])
    have := congrFun this a
    rw [Pi.smul_apply, neg_one_smul, cast_vec_int_to_rat, cast_vec_int_to_rat] at this
    exact_mod_cast this
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → F) = ∑ a, p_adic_val F (cast_vec_int_to_rat fun a => c i a j) a • (c a).map (Int.cast : ℤ → F) :=
      Matrix.ext fun p q => by
        simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, p_adic_val, cast_vec_int_to_rat, Rat.cast_intCast]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → F) = (c i).map (Int.cast : ℤ → F) * (c j).map (Int.cast : ℤ → F) -
        (c j).map (Int.cast : ℤ → F) * (c i).map (Int.cast : ℤ → F) := Matrix.ext fun p q => by simp [mul_apply]
    rw [int_matrix_cast_to_field, int_matrix_cast_to_field, s, t, submatrix_2, hw, ad_antisymmetry_lie_algebra_adjoint_properties, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2,
      Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
theorem transpose_2 {A : sq_matrix n F} {B : sq_matrix m ℚ} (e : P * map_int_poly_to_rat F B = A * P) (e' : A * ε = A) : B.trace = Algebra.trace ℚ F A.trace := by
  let T : vec_2 m ℚ →ₗ[ℚ] vec_2 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  have hT : ∀ x, T x = P *ᵥ p_adic_val F x := fun _ => rfl
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ p_adic_val F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ p_adic_val F x)
    rw [mulVec_mulVec _ A, ← e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.span_implies, matrix_rat_cast_vec_mul, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← trace_of_matrix_equals_algebraic_trace]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ p_adic_val F (S (ε *ᵥ w)) = A *ᵥ w
  obtain ⟨x, hx⟩ := h.P_embedding_surjective_onto_idempotent_image w
  rw [← hx, s, hx, mulVec_mulVec, e']
variable (l : intertwines_ad L' L P)
include l
theorem span_eps_image (u v : vec_2 m ℚ) : u ⬝ᵥ transpose_relation L' ℚ *ᵥ v = Algebra.trace ℚ F ((P *ᵥ p_adic_val F u) ⬝ᵥ transpose_relation L F *ᵥ P *ᵥ p_adic_val F v) := by
  rw [ad_trace_bilinear_form, ad_trace_bilinear_form]
  refine h.transpose_2 ?_ ?_
  · rw [matrix_map_rat_cast_mul, ← ad_commutes_with_cast, ← ad_commutes_with_cast, ← Matrix.mul_assoc, l, Matrix.mul_assoc, l, Matrix.mul_assoc]
  · rw [mul_assoc, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h.cf, ← ad_embed_eq_mapMatrix h.cf, mulVec_mulVec _ ε, h.span_implies]
theorem dual_rep {u : vec_2 m ℚ} {i : Fin n} {t : F} (e : P *ᵥ p_adic_val F u = ε *ᵥ Pi.single i t) (x : vec_2 m ℚ) :
    u ⬝ᵥ transpose_relation L' ℚ *ᵥ x = Algebra.trace ℚ F ((transpose_relation L F *ᵥ P *ᵥ p_adic_val F x) i * t) := by
  rw [h.span_eps_image l, e, centralizer_bilinear_form_symmetry h.cf, mulVec_mulVec _ ε, h.span_implies, single_dotProduct, mul_comm]
theorem det {J : vec_2 n ℝ} (p : J ∈ special_mu_set L) : (transpose_relation L' ℚ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  refine x0 (h.inj x (eq_zero_of_mulVec_eq_zero (M_nonsingular p) (funext fun i => by_contra fun w => ?_)))
  obtain ⟨u, hu⟩ := h.P_embedding_surjective_onto_idempotent_image (Pi.single i ((transpose_relation L F *ᵥ P *ᵥ p_adic_val F x) i)⁻¹)
  have := h.dual_rep l hu x
  rw [e, dotProduct_zero, mul_inv_cancel₀ w, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_one] at this
  exact finrank_pos.ne' (Nat.cast_eq_zero.1 this.symm)
theorem den {x : vec_2 m ℚ} {z : vec_2 m ℤ} (e : transpose_relation L' ℚ *ᵥ x = cast_vec_int_to_rat z) : ∃ x', cast_vec_int_to_rat x' = ((discr F * (transpose_relation L ℤ).det : ℤ) : ℚ) • x := by
  have : ∀ i, ∃ b : 𝓞 F, (discr F : F) * (transpose_relation L F *ᵥ P *ᵥ p_adic_val F x) i = b := fun i => irreducible_times_integral_element_is_integral fun b => by
    obtain ⟨u, hu⟩ := h.surj_onto_image (Pi.single i b)
    rw [show option_elim_int F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
      by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
    exact ⟨u ⬝ᵥ z, by rw [← h.dual_rep l hu, e]; simp [dotProduct, cast_vec_int_to_rat]⟩
  choose b hb using this
  obtain ⟨x', q⟩ := h.surj_onto_image ((transpose_relation L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F) *ᵥ b)
  refine ⟨x', h.vector_injectivity_under_P ?_⟩
  have s : option_elim_int F ∘ b = (discr F : F) • (transpose_relation L ℤ).map (Int.cast : ℤ → F) *ᵥ P *ᵥ p_adic_val F x := funext fun i => (hb i).symm
  have t : ((transpose_relation L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F)).map (option_elim_int F) = (transpose_relation L ℤ).adjugate.map (Int.cast : ℤ → F) :=
    Matrix.ext fun _ _ => map_intCast (option_elim_int F) _
  rw [q, ring_hom_map_matVec_mul, s, t, mulVec_smul, ← val_adjugate, smul_smul, mulVec_smul, mulVec_mulVec _ ε, h.span_implies, rat_vec_embedding_respects_smul, mulVec_smul,
    Rat.cast_intCast, Int.cast_mul]
theorem bound {J : vec_2 n ℝ} (p : J ∈ special_mu_set L) : (transpose_relation L' ℤ).det.natAbs ≤ ((discr F).natAbs * (transpose_relation L ℤ).det.natAbs) ^ m := by
  choose x hx using fun i => h.den l (x := (transpose_relation L' ℚ)⁻¹ *ᵥ cast_vec_int_to_rat (Pi.single i 1)) (z := Pi.single i 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec])
  have e : transpose_relation L' ℤ * of (fun a i => x i a) = (discr F * (transpose_relation L ℤ).det) • 1 := Matrix.ext fun a i => by
    have := congrFun (congrArg (transpose_relation L' ℚ).mulVec (hx i)) a
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec] at this
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ (this.trans ?_))
    · simp [mul_apply, mulVec, dotProduct, cast_vec_int_to_rat, transpose_relation]
    · simp only [cast_vec_int_to_rat, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply, smul_eq_mul, Int.cast_mul]
  have d : (transpose_relation L ℤ).det ≠ 0 := fun z => M_nonsingular (R := ℚ) p ((Int.cast_det (transpose_relation L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  rw [← Int.natAbs_mul, ← Int.natAbs_pow]
  refine Int.natAbs_le_of_dvd_ne_zero ⟨(of fun a i => x i a).det, ?_⟩ (pow_ne_zero _ (mul_ne_zero (discr_ne_zero F) d))
  rw [← det_mul, e, det_smul, det_one, mul_one, Fintype.card_fin]
end lie_algebra_basis_structure

end almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
