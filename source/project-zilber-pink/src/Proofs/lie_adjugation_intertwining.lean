import Mathlib
import Proofs.lie_adjugation_intertwining_3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero)
open frobenius_lift_framework (map_int_to_rat)

section
variable {R : Type} [CommRing R]

theorem ad_map_ring_hom_lie_adjugation_intertwining_2 {m : ℕ} (L : structure_alt_jac m) {S : Type} [CommRing S] (φ : R →+* S) (x : vec_2 m R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext a b
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, map_intCast]

theorem ad_expand_basis {m : ℕ} (L : structure_alt_jac m) (v : vec_2 m R) :
    ad L R v = ∑ i, v i • ad L R (Pi.single i 1) := by
  unfold ad
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem ad_intertwines_under_map {D D₁ : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D D₁} (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
    (φ : ℚ →+* R) (z : vec_2 D.n R) : ι.map φ * ad D.L R z = ad D₁.L R (ι.map φ *ᵥ z) * ι.map φ := by
  have base : ∀ i, ι.map φ * ad D.L R (Pi.single i 1) = ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) * ι.map φ := by
    intro i
    have e := congrArg (fun A => A.map φ) (h (Pi.single i 1))
    simp only [Matrix.map_mul, ad_map_ring_hom_lie_adjugation_intertwining_2] at e
    have s1 : (fun j => φ ((Pi.single i (1 : ℚ) : vec_2 D.n ℚ) j)) = (Pi.single i 1 : vec_2 D.n R) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have s2 : (fun j => φ ((ι *ᵥ (Pi.single i (1 : ℚ) : vec_2 D.n ℚ)) j)) = ι.map φ *ᵥ (Pi.single i 1 : vec_2 D.n R) := by
      ext j; simp [Matrix.mulVec_single]
    rw [s1, s2] at e
    exact e
  rw [ad_expand_basis D.L z, Matrix.mul_sum]
  rw [ad_expand_basis D₁.L (ι.map φ *ᵥ z), Matrix.sum_mul]
  have col : ∀ i, ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) = ∑ k, ι.map φ k i • ad D₁.L R (Pi.single k 1) := by
    intro i; rw [ad_expand_basis D₁.L]; simp [Matrix.mulVec_single]
  simp only [Matrix.mul_smul, base, col, Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
end

open Complex

theorem ad_mul_vec_self_eq_zero {m : ℕ} (L : structure_alt_jac m) (x : vec_2 m ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  have e : (ad L ℂ x *ᵥ x) k = ∑ i, ∑ j, x i * x j * (L.c i k j : ℂ) := by
    simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = -(∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  have h2 : (2 : ℂ) * (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = 0 := by linear_combination hS
  rw [e, Pi.zero_apply]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem pm_mul_vec_orthogonal_eq_zero (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : D.pm y *ᵥ unit_conjugate y = 0 := by
  have a : D.embed_right_real y *ᵥ unit_conjugate y = 0 := ad_mul_vec_self_eq_zero D.L (unit_conjugate y)
  unfold data_bundle_almost_complex_lattice_automorphic.pm
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec, a,
    Matrix.mulVec_zero, smul_zero, sub_zero, smul_zero]

theorem co_self_eq_zero (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : D.co y y = 0 := by
  unfold data_bundle_almost_complex_lattice_automorphic.co; rw [pm_mul_vec_orthogonal_eq_zero, Matrix.mulVec_zero, smul_zero]

theorem intertwining_preserves_square {m n : ℕ} {A₁ : sq_matrix m ℂ} {A : sq_matrix n ℂ} {T : Matrix (Fin m) (Fin n) ℂ} (h : A₁ * T = T * A) :
    A₁ ^ 2 * T = T * A ^ 2 := by
  rw [pow_two, pow_two, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

abbrev matrix_rat_to_complex_lie_adjugation_intertwining {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := ι.map (Rat.castHom ℂ)

section
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D D₁}

theorem commutes_with_rat_coe_lie_adjugation_intertwining_2 (y : vec_2 D.n ℝ) : unit_conjugate (integrality_conditions_main ι y) = matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ unit_conjugate y := by
  ext i
  simp [unit_conjugate, integrality_conditions_main, matrix_rat_to_complex_lie_adjugation_intertwining, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem commutes_with_rat_coe_lie_adjugation_intertwining_3 (y : vec_2 D.n ℝ) : D₁.embed_right_real (integrality_conditions_main ι y) * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * D.embed_right_real y := by
  unfold data_bundle_almost_complex_lattice_automorphic.embed_right_real; rw [commutes_with_rat_coe_lie_adjugation_intertwining_2]; exact (ad_intertwines_under_map h (Rat.castHom ℂ) (unit_conjugate y)).symm

theorem pm_commutes_with_rat_coe (y : vec_2 D.n ℝ) : D₁.pm (integrality_conditions_main ι y) * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * D.pm y := by
  have a := commutes_with_rat_coe_lie_adjugation_intertwining_3 h y
  have a2 := intertwining_preserves_square a
  unfold data_bundle_almost_complex_lattice_automorphic.pm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem commutes_with_rat_coe_lie_adjugation_intertwining_4 (y : vec_2 D.n ℝ) : D₁.filter_add_step (integrality_conditions_main ι y) * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * D.filter_add_step y := by
  have a := commutes_with_rat_coe_lie_adjugation_intertwining_3 h y
  have a2 := intertwining_preserves_square a
  unfold data_bundle_almost_complex_lattice_automorphic.filter_add_step
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem e2_mul_vec_commute (Z : vec_2 D.n ℂ) : D₁.e2 (matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ Z) * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * D.e2 Z := by
  have a := (ad_intertwines_under_map h (Rat.castHom ℂ) Z).symm
  have a2 := intertwining_preserves_square a
  unfold data_bundle_almost_complex_lattice_automorphic.e2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, a,
    Matrix.smul_mul, Matrix.mul_smul, a2]

abbrev pm_pair_product (D : data_bundle_almost_complex_lattice_automorphic) (y₁ y : vec_2 D.n ℝ) : sq_matrix D.n ℂ := D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)

theorem pm_pair_mul_vec_commute (y₁ y : vec_2 D.n ℝ) : pm_pair_product D₁ (integrality_conditions_main ι y₁) (integrality_conditions_main ι y) * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * pm_pair_product D y₁ y := by
  have p := pm_commutes_with_rat_coe h y
  have p₁ := pm_commutes_with_rat_coe h y₁
  have q : (1 - D₁.pm (integrality_conditions_main ι y)) * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * (1 - D.pm y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p]
  have q₁ : (1 - D₁.pm (integrality_conditions_main ι y₁)) * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * (1 - D.pm y₁) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p₁]
  simp only [pm_pair_product]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, p₁, ← Matrix.mul_assoc, p, Matrix.mul_assoc,
    Matrix.mul_assoc (1 - _), q₁, ← Matrix.mul_assoc (1 - D₁.pm (integrality_conditions_main ι y)) (matrix_rat_to_complex_lie_adjugation_intertwining ι), q]
  simp only [Matrix.mul_assoc]

theorem co_mul_vec_equiv (inj : Function.Injective (matrix_rat_to_complex_lie_adjugation_intertwining ι).mulVec) (y₁ y : vec_2 D.n ℝ)
    (hM : IsUnit (pm_pair_product D₁ (integrality_conditions_main ι y₁) (integrality_conditions_main ι y)).det) :
    D₁.co (integrality_conditions_main ι y₁) (integrality_conditions_main ι y) = matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ D.co y₁ y := by
  have m_le_m_sq := pm_pair_mul_vec_commute h y₁ y
  set M₁ := pm_pair_product D₁ (integrality_conditions_main ι y₁) (integrality_conditions_main ι y)
  set M := pm_pair_product D y₁ y
  have i₁ : Function.Injective M₁.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hM)
  have iM : Function.Injective M.mulVec := by
    intro u v e
    apply inj; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, m_le_m_sq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  have h_mul_vec_zero : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 iM)
  have key : ∀ w, M₁⁻¹ *ᵥ (matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ w) = matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ (M⁻¹ *ᵥ w) := by
    intro w; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, Matrix.mulVec_mulVec, m_le_m_sq,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_mul_vec_zero, Matrix.mul_one]
  have hw : D₁.pm (integrality_conditions_main ι y) *ᵥ unit_conjugate (integrality_conditions_main ι y₁) = matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ (D.pm y *ᵥ unit_conjugate y₁) := by
    rw [commutes_with_rat_coe_lie_adjugation_intertwining_2, Matrix.mulVec_mulVec, pm_commutes_with_rat_coe h y, ← Matrix.mulVec_mulVec]
  unfold data_bundle_almost_complex_lattice_automorphic.co
  rw [hw, key, Matrix.mulVec_smul]
end

section
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem e2_embedding_identity (β₁ : sq_matrix D₁.n ℂ) (g : sq_matrix D.n ℂ) (hβ : β₁ * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * g) (y₀ : vec_2 D.n ℝ)
    (Z : vec_2 D.n ℂ) :
    (D₁.filter_add_step (integrality_conditions_main ι y₀) * β₁ * D₁.e2 (matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ Z) * D₁.filter_add_step (integrality_conditions_main ι y₀) + (1 - D₁.filter_add_step (integrality_conditions_main ι y₀))) * matrix_rat_to_complex_lie_adjugation_intertwining ι =
      matrix_rat_to_complex_lie_adjugation_intertwining ι * (D.filter_add_step y₀ * g * D.e2 Z * D.filter_add_step y₀ + (1 - D.filter_add_step y₀)) := by
  have p := commutes_with_rat_coe_lie_adjugation_intertwining_4 h y₀
  have e := e2_mul_vec_commute h Z
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p,
    Matrix.mul_assoc _ (D₁.filter_add_step _), p, ← Matrix.mul_assoc, Matrix.mul_assoc _ (D₁.e2 _), e, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ β₁, hβ, ← Matrix.mul_assoc, p]
  simp only [Matrix.mul_assoc]
end

theorem embedding_injective_lie_adjugation_intertwining {D D₁ : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D D₁} (inj : Function.Injective (matrix_rat_to_complex_lie_adjugation_intertwining ι).mulVec) :
    Function.Injective (integrality_conditions_main ι : vec_2 D.n ℝ → vec_2 D₁.n ℝ) := by
  intro u v e
  have e' : matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ unit_conjugate u = matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ unit_conjugate v := by rw [← commutes_with_rat_coe_lie_adjugation_intertwining_2, ← commutes_with_rat_coe_lie_adjugation_intertwining_2, e]
  have := inj e'
  funext i
  exact Complex.ofReal_injective (congrFun this i)

section
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι) (inj : Function.Injective (matrix_rat_to_complex_lie_adjugation_intertwining ι).mulVec)
  (hX : ∀ y ∈ D.X, integrality_conditions_main ι y ∈ D₁.X) (hy : D₁.y₀ = integrality_conditions_main ι D.y₀) (hinj : Set.InjOn (D₁.co D₁.y₀) D₁.X)
include h inj hX hy hinj

theorem co_basepoint_equiv {y : vec_2 D.n ℝ} (h_dist : y ∈ D.X) : D₁.co D₁.y₀ (integrality_conditions_main ι y) = matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ D.co D.y₀ y := by
  have m0 : D₁.y₀ ∈ D₁.X := show D₁.y₀ ∈ connectedComponentIn (special_mu_set D₁.L) D₁.y₀ from mem_connectedComponentIn D₁.mem
  by_cases hM : IsUnit (pm_pair_product D₁ (integrality_conditions_main ι D.y₀) (integrality_conditions_main ι y)).det
  · rw [hy]; exact co_mul_vec_equiv h inj _ _ hM
  · have z : D₁.co D₁.y₀ (integrality_conditions_main ι y) = D₁.co D₁.y₀ D₁.y₀ := by
      rw [co_self_eq_zero, hy]; unfold data_bundle_almost_complex_lattice_automorphic.co; rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]; simp
    have e := hinj (hX y h_dist) m0 z
    rw [hy] at e
    have := embedding_injective_lie_adjugation_intertwining inj e
    subst this
    rw [hy, co_self_eq_zero, co_self_eq_zero, Matrix.mulVec_zero]

theorem pullback_preserves_space {f : vec_2 D₁.n ℝ → ℂ} (hf : f ∈ D₁.tempered_analytic_functions) : (fun y => f (integrality_conditions_main ι y)) ∈ D.tempered_analytic_functions := by
  obtain ⟨⟨φ, hφ, hfe⟩, C, k, hC⟩ := hf
  refine ⟨⟨fun z => φ (matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ z), ?_, ?_⟩, ?_⟩
  · have lin : Differentiable ℂ (fun z : vec_2 D.n ℂ => matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ z) := by
      have : (fun z : vec_2 D.n ℂ => matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ z) =
          ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin (matrix_rat_to_complex_lie_adjugation_intertwining ι))) := by
        funext z; simp
      rw [this]; exact ContinuousLinearMap.differentiable _
    refine hφ.comp lin.differentiableOn ?_
    rintro _ ⟨y, h_dist, rfl⟩
    exact ⟨integrality_conditions_main ι y, hX y h_dist, co_basepoint_equiv h inj hX hy hinj h_dist⟩
  · intro y h_dist
    show f (integrality_conditions_main ι y) = φ (matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ D.co D.y₀ y)
    rw [hfe _ (hX y h_dist), co_basepoint_equiv h inj hX hy hinj h_dist]
  · set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ι.map (Rat.cast : ℚ → ℝ)))
    have hL : ∀ y, integrality_conditions_main ι y = L y := by intro y; simp [L, integrality_conditions_main]
    refine ⟨max C 0 * (1 + ‖L‖) ^ k, k, fun y h_dist => ?_⟩
    have b : 1 + ‖integrality_conditions_main ι y‖ ≤ (1 + ‖L‖) * (1 + ‖y‖) := by
      rw [hL]; nlinarith [L.le_opNorm y, norm_nonneg y, norm_nonneg L]
    calc ‖f (integrality_conditions_main ι y)‖ ≤ C * (1 + ‖integrality_conditions_main ι y‖) ^ k := hC _ (hX y h_dist)
      _ ≤ max C 0 * (1 + ‖integrality_conditions_main ι y‖) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * ((1 + ‖L‖) * (1 + ‖y‖)) ^ k := by gcongr
      _ = max C 0 * (1 + ‖L‖) ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow]; ring
end

theorem rank_eq_n_implies_injective {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) (hr : ι.rank = n) :
    Function.Injective (matrix_rat_to_complex_lie_adjugation_intertwining ι).mulVec := by
  have iq : Function.Injective ι.mulVec := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ι)
    rw [← Matrix.rank, hr, Module.finrank_fin_fun] at h1
    have h0 : LinearMap.ker (Matrix.mulVecLin ι) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact LinearMap.ker_eq_bot.1 h0
  have G : IsUnit (ιᵀ * ι).det := by
    have h_frame_closure : Function.Injective (ιᵀ * ι).mulVec := by
      intro a b hab
      have hz : ι *ᵥ (a - b) = 0 := by
        have h0 : (ιᵀ * ι) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
        have h1 : (a - b) ⬝ᵥ ((ιᵀ * ι) *ᵥ (a - b)) = (ι *ᵥ (a - b)) ⬝ᵥ (ι *ᵥ (a - b)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h0, dotProduct_zero] at h1
        exact dotProduct_self_eq_zero.1 h1.symm
      exact sub_eq_zero.1 (iq (by rw [hz, Matrix.mulVec_zero]))
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 h_frame_closure)
  have Gc : IsUnit ((matrix_rat_to_complex_lie_adjugation_intertwining ι)ᵀ * matrix_rat_to_complex_lie_adjugation_intertwining ι).det := by
    have : (matrix_rat_to_complex_lie_adjugation_intertwining ι)ᵀ * matrix_rat_to_complex_lie_adjugation_intertwining ι = (ιᵀ * ι).map (Rat.castHom ℂ) := by
      rw [Matrix.map_mul, Matrix.transpose_map]
    rw [this]
    have hd := RingHom.map_det (Rat.castHom ℂ) (ιᵀ * ι)
    rw [RingHom.mapMatrix_apply] at hd
    rw [← hd]; exact G.map _
  have mul_vec_injective := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 Gc)
  intro u v e
  apply mul_vec_injective
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

theorem basepoint_in_domain_lie_adjugation_intertwining (D : data_bundle_almost_complex_lattice_automorphic) : D.y₀ ∈ D.X :=
  show D.y₀ ∈ connectedComponentIn (special_mu_set D.L) D.y₀ from mem_connectedComponentIn D.mem

theorem co_inj_on_domain (hc : Lie.main_structural_properties) (coe : Lie.coefficient_integral_formula) (D : data_bundle_almost_complex_lattice_automorphic) : Set.InjOn (D.co D.y₀) D.X := by
  obtain ⟨-, -, co_intertwining⟩ := coe D D.y₀ (basepoint_in_domain_lie_adjugation_intertwining D)
  have hb := (hc D.n D.L D.y₀ D.mem).1
  intro y hy y' hy' e
  obtain ⟨b, hb1, rfl⟩ := hb.surjOn hy
  obtain ⟨b', h_eq_5, rfl⟩ := hb.surjOn hy'
  rw [(co_intertwining b hb1).1, (co_intertwining b' h_eq_5).1] at e
  have : b = b' := by
    funext i
    have := congrArg (fun v => (v i).re) e
    simpa [Lie.evaluated_family_in_kernel, unit_conjugate] using this
  rw [this]

def rebased_domain (D : data_bundle_almost_complex_lattice_automorphic) (y₁ : vec_2 D.n ℝ) (m : y₁ ∈ D.X) : data_bundle_almost_complex_lattice_automorphic := ⟨D.n, D.L, y₁, connectedComponentIn_subset _ _ m⟩

theorem rebased_domain_same_X (D : data_bundle_almost_complex_lattice_automorphic) (y₁ : vec_2 D.n ℝ) (m : y₁ ∈ D.X) : (rebased_domain D y₁ m).X = D.X :=
  (connectedComponentIn_eq m).symm

theorem rebased_domain_same_congruence (D : data_bundle_almost_complex_lattice_automorphic) (y₁ : vec_2 D.n ℝ) (m : y₁ ∈ D.X) (M : ℕ) : (rebased_domain D y₁ m).tag_of M = D.tag_of M := by
  have e : affine_set (rebased_domain D y₁ m).L (rebased_domain D y₁ m).y₀ = affine_set D.L D.y₀ := rebased_domain_same_X D y₁ m
  simp only [data_bundle_almost_complex_lattice_automorphic.tag_of, preserves_structure]
  rw [e]
  rfl

def nonvanishing_jacobian_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (y₁ : vec_2 D.n ℝ) (m : y₁ ∈ D.X), ∃ j : vec_2 D.n ℝ → ℂ, (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ Γ : Subgroup (gl_int D.n), Γ ≤ D.tag_of 3 → ∀ k, ∀ f ∈ F_S_inverse D Γ k, (fun y => j y ^ k * f y) ∈ F_S_inverse (rebased_domain D y₁ m) Γ k

def special_value_power_relation : Prop := ∀ D D₁ (ι : compatible_embedding_structure D D₁) N X, irreducibility_and_nonzero D → irreducibility_and_nonzero D₁ → theta_functoriality D D₁ ι N X → D₁.y₀ = integrality_conditions_main ι D.y₀ →
  ∃ e : ℕ, 0 < e ∧ e ≤ D₁.n ∧ ∀ (β : gl_int D₁.n) (γ : gl_int D.n), β ∈ D₁.tag_of 3 → γ ∈ D.tag_of 3 → ι * map_int_to_rat γ.1 = map_int_to_rat β.1 * ι →
    ∀ y ∈ D.X, D₁.twisted_determinant (β.1.map (Int.cast : ℤ → ℂ)) (integrality_conditions_main ι y) = D.twisted_determinant (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e

theorem equiv_intertwines_scalar_action {D D₁ : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D D₁} {γ : gl_int D.n} {β : gl_int D₁.n} (e : ι * map_int_to_rat γ.1 = map_int_to_rat β.1 * ι)
    (y : vec_2 D.n ℝ) : integrality_conditions_main ι (multiplicative_action_instance γ y) = multiplicative_action_instance β (integrality_conditions_main ι y) := by
  have e' : (ι * map_int_to_rat γ.1).map (Rat.castHom ℝ) = (map_int_to_rat β.1 * ι).map (Rat.castHom ℝ) := by rw [e]
  rw [Matrix.map_mul, Matrix.map_mul] at e'
  have integer_matrix_one : (map_int_to_rat γ.1).map (Rat.castHom ℝ) = γ.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [frobenius_lift_framework.map_int_to_rat]
  have total_scale : (map_int_to_rat β.1).map (Rat.castHom ℝ) = β.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [frobenius_lift_framework.map_int_to_rat]
  rw [integer_matrix_one, total_scale, Rat.coe_castHom] at e'
  simp only [integrality_conditions_main, multiplicative_action_instance, Matrix.mulVec_mulVec, e']

theorem function_space_membership_transfer (hc : Lie.main_structural_properties) (coe : Lie.coefficient_integral_formula) {D D₁ : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D D₁} {N X : ℕ} (hB : theta_functoriality D D₁ ι N X)
    (hy : D₁.y₀ = integrality_conditions_main ι D.y₀) {e : ℕ}
    (hd : ∀ (β : gl_int D₁.n) (γ : gl_int D.n), β ∈ D₁.tag_of 3 → γ ∈ D.tag_of 3 → ι * map_int_to_rat γ.1 = map_int_to_rat β.1 * ι →
      ∀ y ∈ D.X, D₁.twisted_determinant (β.1.map (Int.cast : ℤ → ℂ)) (integrality_conditions_main ι y) = D.twisted_determinant (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e)
    (Γ : Subgroup (gl_int D.n)) (hΓ : Γ ≤ D.tag_of 3) (Γ₁ : Subgroup (gl_int D₁.n)) (h_equiv_3 : Γ₁ ≤ D₁.tag_of 3)
    (hc' : ∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * map_int_to_rat γ.1 = map_int_to_rat β.1 * ι) (k : ℕ) (g : vec_2 D₁.n ℝ → ℂ) (hg : g ∈ F_S_inverse D₁ Γ₁ k) :
    (fun y => g (integrality_conditions_main ι y)) ∈ F_S_inverse D Γ (e * k) := by
  obtain ⟨-, hr, h, hX, -⟩ := hB
  have inj := rank_eq_n_implies_injective ι hr
  refine ⟨pullback_preserves_space h inj hX hy (co_inj_on_domain hc coe D₁) hg.1, fun γ hγ y h_dist => ?_⟩
  obtain ⟨β, hβ, eβ⟩ := hc' γ hγ
  show g (integrality_conditions_main ι (multiplicative_action_instance γ y)) = _ * g (integrality_conditions_main ι y)
  rw [equiv_intertwines_scalar_action eβ, hg.2 β hβ _ (hX y h_dist), hd β γ (h_equiv_3 hβ) (hΓ hγ) eβ y h_dist, ← pow_mul]

theorem main_result_lie_type (hc : Lie.main_structural_properties) (coe : Lie.coefficient_integral_formula) (mv : nonvanishing_jacobian_property) (dt : special_value_power_relation) : eigenvalue_transfer_property := by
  intro D D₁ ι N X h_remaining_16 hypothesis_6 hB
  have m : integrality_conditions_main ι D.y₀ ∈ D₁.X := hB.2.2.2.1 _ (basepoint_in_domain_lie_adjugation_intertwining D)
  obtain ⟨j₁, h_bound_40, hj₁⟩ := mv D₁ _ m
  have hX' := rebased_domain_same_X D₁ _ m
  have hB' : theta_functoriality D (rebased_domain D₁ _ m) ι N X := by
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact ⟨a, b, c, fun y hy => hX' ▸ d y hy, e, f⟩
  have irreducible_rebased : irreducibility_and_nonzero (rebased_domain D₁ _ m) := by
    refine ⟨fun h0 => h_remaining_16.1 (embedding_injective_lie_adjugation_intertwining (rank_eq_n_implies_injective ι hB.2.1) ?_), hypothesis_6.2⟩
    have : integrality_conditions_main ι (0 : vec_2 D.n ℝ) = 0 := by simp [integrality_conditions_main]
    rw [this]; exact h0
  obtain ⟨e, e0, en, differentiability_of_matrix_determinant⟩ := dt D (rebased_domain D₁ _ m) ι N X h_remaining_16 irreducible_rebased hB' rfl
  refine ⟨e, fun y => j₁ (integrality_conditions_main ι y), e0, en, fun y hy => h_bound_40 _ (hB.2.2.2.1 y hy), ?_⟩
  intro Γ hΓ Γ₁ h_equiv_3 hc' k f hf
  have hf' := hj₁ Γ₁ h_equiv_3 k f hf
  have h_rewritten : Γ₁ ≤ (rebased_domain D₁ _ m).tag_of 3 := by rw [rebased_domain_same_congruence]; exact h_equiv_3
  exact function_space_membership_transfer hc coe hB' rfl differentiability_of_matrix_determinant Γ hΓ Γ₁ h_rewritten hc' k _ hf'

def block_linear_map_lie_adjugation_intertwining {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ) :
    (Fin e → Fin n → ℚ) →ₗ[ℚ] (Fin n₁ → ℚ) :=
  ∑ a, (Matrix.mulVecLin (ω a * ι)).comp (LinearMap.proj a)

theorem block_linear_map_apply {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (v : Fin e → Fin n → ℚ) : block_linear_map_lie_adjugation_intertwining ι ω v = ∑ a, (ω a * ι) *ᵥ v a := by
  simp [block_linear_map_lie_adjugation_intertwining]

theorem existence_bijection_from_irreducibility {n n₁ : ℕ} (L : structure_alt_jac n) (L₁ : structure_alt_jac n₁) (ι : Matrix (Fin n₁) (Fin n) ℚ) (hn : 0 < n)
    (h : ∀ x, ι * ad L ℚ x = ad L₁ ℚ (ι *ᵥ x) * ι)
    (submatrix_2 : ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤)
    (sp : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω * ad L₁ ℚ z = ad L₁ ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}) :
    ∃ (e : ℕ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ), (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧
      Function.Bijective (block_linear_map_lie_adjugation_intertwining ι ω) := by
  classical
  let P : ℕ → Prop := fun e => ∃ ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ,
    (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧ Function.Injective (block_linear_map_lie_adjugation_intertwining ι ω)
  have bound : ∀ e, P e → e ≤ n₁ := by
    rintro e ⟨ω, -, hi⟩
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  have P0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun u v _ => funext fun a => Fin.elim0 a⟩
  set e₀ := Nat.findGreatest P n₁ with he₀
  have polynomial_growth_bound_approximation_growth_bounds : P e₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le n₁) P0
  obtain ⟨ω, hω, hi⟩ := polynomial_growth_bound_approximation_growth_bounds
  refine ⟨e₀, ω, hω, hi, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hR
  set R := LinearMap.range (block_linear_map_lie_adjugation_intertwining ι ω)
  have iterated_power_tower_bounded_height_finiteness : ∀ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ), (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') → ∀ x w,
      ad L₁ ℚ (ι *ᵥ x) *ᵥ ((ω' * ι) *ᵥ w) = (ω' * ι) *ᵥ (ad L ℚ x *ᵥ w) := by
    intro ω' hc x w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have ad_l_mem : ∀ x, ∀ r ∈ R, ad L₁ ℚ (ι *ᵥ x) *ᵥ r ∈ R := by
    rintro x _ ⟨v, rfl⟩
    refine ⟨fun a => ad L ℚ x *ᵥ v a, ?_⟩
    rw [block_linear_map_apply, block_linear_map_apply, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => (iterated_power_tower_bounded_height_finiteness (ω a) (hω a) x (v a)).symm
  obtain ⟨ω', x₀, hc', hx₀⟩ : ∃ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') ∧ (ω' * ι) *ᵥ x ∉ R := by
    by_contra hno
    push_neg at hno
    apply hR
    refine eq_top_iff.2 (le_trans sp (Submodule.span_le.2 ?_))
    rintro _ ⟨ω', x, hc, rfl⟩
    have := hno ω' x hc
    rwa [Matrix.mulVec_mulVec] at *
  set K := Submodule.comap (Matrix.mulVecLin (ω' * ι)) R
  have hK : K = ⊥ ∨ K = ⊤ := submatrix_2 K fun x y hy => by
    show (ω' * ι) *ᵥ (ad L ℚ x *ᵥ y) ∈ R
    rw [← iterated_power_tower_bounded_height_finiteness ω' hc' x y]; exact ad_l_mem x _ hy
  have K0 : K = ⊥ := hK.resolve_right fun ht => hx₀ (show x₀ ∈ K by rw [ht]; trivial)
  have poly_q : P (e₀ + 1) := by
    refine ⟨Fin.snoc ω ω', fun a => Fin.lastCases (by simpa using hc') (fun i => by simpa using hω i) a, ?_⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v boolean_component_weight
    rw [block_linear_map_apply, Fin.sum_univ_castSucc] at boolean_component_weight
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at boolean_component_weight
    have hl : v (Fin.last e₀) ∈ K := by
      show (ω' * ι) *ᵥ v (Fin.last e₀) ∈ R
      have : (ω' * ι) *ᵥ v (Fin.last e₀) = block_linear_map_lie_adjugation_intertwining ι ω (fun a : Fin e₀ => -v a.castSucc) := by
        rw [block_linear_map_apply]
        simp only [Matrix.mulVec_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right boolean_component_weight
      rw [this]; exact LinearMap.mem_range_self _ _
    rw [K0, Submodule.mem_bot] at hl
    rw [hl, Matrix.mulVec_zero, add_zero] at boolean_component_weight
    have hc0 : (fun a : Fin e₀ => v a.castSucc) = 0 := hi (by rw [map_zero, block_linear_map_apply]; exact boolean_component_weight)
    funext a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · exact hl
    · exact congrFun hc0 i
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e₀) (bound _ poly_q) poly_q

theorem intertwiner_block_diagonal {n n₁ e : ℕ} (W : Fin e → Matrix (Fin n₁) (Fin n) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ a, A₁ * W a = W a * A) :
    A₁ * Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) =
      Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) * Matrix.blockDiagonal (fun _ => A) := by
  classical
  ext r ⟨i, a⟩
  refine (congrFun (congrFun (hA a) r) i).trans (Eq.trans ?_ (Matrix.mul_apply (M := Matrix.of fun r (t : Fin n × Fin e) => W t.2 r t.1)).symm)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem bijectivity_dimension_constraint {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (block_linear_map_lie_adjugation_intertwining ι ω)) : e * n = n₁ := by
  have r_le_f_r := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (block_linear_map_lie_adjugation_intertwining ι ω) hb)
  rw [Module.finrank_pi_fintype] at r_le_f_r
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at r_le_f_r
  exact r_le_f_r

theorem determinant_power_relation {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (block_linear_map_lie_adjugation_intertwining ι ω)) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ a, A₁ * (ω a * ι).map (Rat.castHom ℂ) = (ω a * ι).map (Rat.castHom ℂ) * A) : A₁.det = A.det ^ e := by
  classical
  let W : Fin e → Matrix (Fin n₁) (Fin n) ℂ := fun a => (ω a * ι).map (Rat.castHom ℂ)
  let strong_transcendental_witness : Matrix (Fin n₁) (Fin n × Fin e) ℚ := Matrix.of fun r t => (ω t.2 * ι) r t.1
  have hP : ∀ w, strong_transcendental_witness *ᵥ w = block_linear_map_lie_adjugation_intertwining ι ω (fun a i => w (i, a)) := by
    intro w; ext r
    rw [block_linear_map_apply, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, strong_transcendental_witness, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have card : Fintype.card (Fin n × Fin e) = Fintype.card (Fin n₁) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact bijectivity_dimension_constraint ι ω hb
  let σ : Fin n × Fin e ≃ Fin n₁ := Fintype.equivOfCardEq card
  let Q : Matrix (Fin n₁) (Fin n₁) ℚ := strong_transcendental_witness.submatrix id σ.symm
  have log_scaled_ceil_bound : Function.Injective Q.mulVec := by
    intro u v huv
    have hQ : ∀ u, Q *ᵥ u = strong_transcendental_witness *ᵥ (u ∘ σ) := by
      intro u; ext r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply, id, Function.comp]
      rw [← Equiv.sum_comp σ]
      simp only [Equiv.symm_apply_apply]
    rw [hQ, hQ, hP, hP] at huv
    have := hb.1 huv
    funext s
    have := congrFun (congrFun this (σ.symm s).2) (σ.symm s).1
    simpa using this
  have directional_log_derivative : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 log_scaled_ceil_bound)
  let domain_conditions : Matrix (Fin n₁) (Fin n × Fin e) ℂ := Matrix.of fun r t => W t.2 r t.1
  let orbit_boundedness : Matrix (Fin n × Fin e) (Fin n × Fin e) ℂ := Matrix.blockDiagonal fun _ => A
  have key : A₁ * domain_conditions = domain_conditions * orbit_boundedness := intertwiner_block_diagonal W A₁ A hA
  have one_minus_eps_commutes_with_ad : domain_conditions.submatrix id σ.symm = Q.map (Rat.castHom ℂ) := by
    ext r s; simp [domain_conditions, W, Q, strong_transcendental_witness]
  have matrix_left_inverse : A₁ * domain_conditions.submatrix id σ.symm = domain_conditions.submatrix id σ.symm * orbit_boundedness.submatrix σ.symm σ.symm := by
    calc A₁ * domain_conditions.submatrix id σ.symm = (A₁ * domain_conditions).submatrix id σ.symm := by
          rw [Matrix.submatrix_mul A₁ domain_conditions id id σ.symm Function.bijective_id, Matrix.submatrix_id_id]
      _ = (domain_conditions * orbit_boundedness).submatrix id σ.symm := by rw [key]
      _ = _ := Matrix.submatrix_mul domain_conditions orbit_boundedness id σ.symm σ.symm σ.symm.bijective
  have submatrix_det_ne_zero : (domain_conditions.submatrix id σ.symm).det ≠ 0 := by
    have hd := RingHom.map_det (Rat.castHom ℂ) Q
    rw [RingHom.mapMatrix_apply] at hd
    rw [one_minus_eps_commutes_with_ad, ← hd]
    exact (directional_log_derivative.map (Rat.castHom ℂ)).ne_zero
  have := congrArg Matrix.det matrix_left_inverse
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_comm] at this
  exact mul_left_cancel₀ submatrix_det_ne_zero this

theorem commutant_coplant_extension {m : ℕ} (L : structure_alt_jac m) (ω : Matrix (Fin m) (Fin m) ℚ) (hc : ∀ z, ω * ad L ℚ z = ad L ℚ z * ω)
    (W : vec_2 m ℂ) : ω.map (Rat.castHom ℂ) * ad L ℂ W = ad L ℂ W * ω.map (Rat.castHom ℂ) := by
  have base : ∀ i, ω.map (Rat.castHom ℂ) * ad L ℂ (Pi.single i 1) = ad L ℂ (Pi.single i 1) * ω.map (Rat.castHom ℂ) := by
    intro i
    have e := congrArg (fun A => A.map (Rat.castHom ℂ)) (hc (Pi.single i 1))
    simp only [Matrix.map_mul, ad_map_ring_hom_lie_adjugation_intertwining_2] at e
    have s1 : (fun j => (Rat.castHom ℂ) ((Pi.single i (1 : ℚ) : vec_2 m ℚ) j)) = (Pi.single i 1 : vec_2 m ℂ) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    rw [s1] at e
    exact e
  rw [ad_expand_basis L W, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, base]

def commutant_commutation_property : Prop := ∀ D₁ : data_bundle_almost_complex_lattice_automorphic, irreducibility_and_nonzero D₁ → ∀ β ∈ D₁.tag_of 3, ∀ ω : sq_matrix D₁.n ℚ,
  (∀ z, ω * ad D₁.L ℚ z = ad D₁.L ℚ z * ω) → map_int_to_rat β.1 * ω = ω * map_int_to_rat β.1

theorem lie_commutation_implies_target (hc : Lie.main_structural_properties) (coe : Lie.coefficient_integral_formula) (torsion_subgroup_trivial : commutant_commutation_property) : special_value_power_relation := by
  intro D D₁ ι N X h_remaining_16 hypothesis_6 hB hy
  obtain ⟨-, hr, h, hX, -, sp⟩ := hB
  have inj := rank_eq_n_implies_injective ι hr
  have hinj := co_inj_on_domain hc coe D₁
  have pos : ∀ E : data_bundle_almost_complex_lattice_automorphic, irreducibility_and_nonzero E → 0 < E.n := by
    intro E norm_estimate_quadratic_remainder
    by_contra h0
    apply norm_estimate_quadratic_remainder.1
    funext i
    exact absurd i.2 (by omega)
  obtain ⟨e, ω, hω, hb⟩ := existence_bijection_from_irreducibility D.L D₁.L ι (pos D h_remaining_16) h h_remaining_16.2 sp
  have hcard := bijectivity_dimension_constraint ι ω hb
  have n0 := pos D h_remaining_16
  have n1 := pos D₁ hypothesis_6
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← hcard]; exact Nat.le_mul_of_pos_right e n0
  intro β γ hβ hγ eβ y h_dist
  have h_beta_bound_3 : β.1.map (Int.cast : ℤ → ℂ) * matrix_rat_to_complex_lie_adjugation_intertwining ι = matrix_rat_to_complex_lie_adjugation_intertwining ι * γ.1.map (Int.cast : ℤ → ℂ) := by
    have e' : (ι * map_int_to_rat γ.1).map (Rat.castHom ℂ) = (map_int_to_rat β.1 * ι).map (Rat.castHom ℂ) := by rw [eβ]
    rw [Matrix.map_mul, Matrix.map_mul] at e'
    have integer_matrix_one : (map_int_to_rat γ.1).map (Rat.castHom ℂ) = γ.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [frobenius_lift_framework.map_int_to_rat]
    have total_scale : (map_int_to_rat β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [frobenius_lift_framework.map_int_to_rat]
    rw [integer_matrix_one, total_scale] at e'
    exact e'.symm
  unfold data_bundle_almost_complex_lattice_automorphic.twisted_determinant
  rw [co_basepoint_equiv h inj hX hy hinj h_dist, hy]
  apply determinant_power_relation ι ω hb
  intro a
  set A₁ := D₁.filter_add_step (integrality_conditions_main ι D.y₀) * β.1.map (Int.cast : ℤ → ℂ) * D₁.e2 (matrix_rat_to_complex_lie_adjugation_intertwining ι *ᵥ D.co D.y₀ y) * D₁.filter_add_step (integrality_conditions_main ι D.y₀) +
    (1 - D₁.filter_add_step (integrality_conditions_main ι D.y₀))
  have matrix_to_complex : ∀ W : vec_2 D₁.n ℂ, Commute ((ω a).map (Rat.castHom ℂ)) (ad D₁.L ℂ W) := fun W => commutant_coplant_extension D₁.L (ω a) (hω a) W
  have exists_compl_x : ∀ w, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.filter_add_step w) := by
    intro w; unfold data_bundle_almost_complex_lattice_automorphic.filter_add_step data_bundle_almost_complex_lattice_automorphic.embed_right_real
    exact (((matrix_to_complex _).smul_right I).add_right ((matrix_to_complex _).pow_right 2)).smul_right _ |>.neg_right
  have h_homogeneous_4 : ∀ W, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.e2 W) := by
    intro W; unfold data_bundle_almost_complex_lattice_automorphic.e2
    exact ((Commute.one_right _).add_right (matrix_to_complex W)).add_right (((matrix_to_complex W).pow_right 2).smul_right _)
  have cβ : Commute ((ω a).map (Rat.castHom ℂ)) (β.1.map (Int.cast : ℤ → ℂ)) := by
    have e1 := congrArg (fun A => A.map (Rat.castHom ℂ)) (torsion_subgroup_trivial D₁ hypothesis_6 β hβ (ω a) (hω a))
    simp only [Matrix.map_mul] at e1
    have total_scale : (map_int_to_rat β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [frobenius_lift_framework.map_int_to_rat]
    rw [total_scale] at e1
    exact e1.symm
  have combined_param : Commute ((ω a).map (Rat.castHom ℂ)) A₁ :=
    ((((exists_compl_x _).mul_right cβ).mul_right (h_homogeneous_4 _)).mul_right (exists_compl_x _)).add_right ((Commute.one_right _).sub_right (exists_compl_x _))
  have hj := e2_embedding_identity h (β.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) h_beta_bound_3 D.y₀ (D.co D.y₀ y)
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← combined_param.eq, Matrix.mul_assoc, hj]
  exact (Matrix.mul_assoc _ _ _).symm

end almost_complex_lattice_automorphic.lie_adjugation_intertwining
