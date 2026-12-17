import Proofs.lie_algebra_derivation_lift
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset almost_complex_lattice_automorphic.L
open matrix_degree_bounded (CoefficientData)
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {N N' n : ℕ} {c : Fin N → sq_matrix N B} {L : structure_alt_jac N}

theorem singletons_iInf {S ι : Type} [CommRing S] [Algebra S B] (s : Finset ι) (D : ι → Derivation S B B) (x : B) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := map_sum (AddMonoidHom.mk' (fun D : Derivation S B B => D x) fun _ _ => rfl) D s
def linear_combination_map_evaluation_lift_propagation (c : Fin N → sq_matrix N B) : vec_2 N B →ₗ[B] sq_matrix N B := Fintype.linearCombination B c
theorem linear_combination_eq_def (c : Fin N → sq_matrix N B) (x : vec_2 N B) : ad_equivariance c x = linear_combination_map_evaluation_lift_propagation c x := rfl
theorem ac_one (c : Fin N → sq_matrix N B) (j : Fin N) : ad_equivariance c (Pi.single j 1) = c j := by simp [ad_equivariance, Pi.single_apply]
theorem linear_combination_commutes_with_ring_map_evaluation_lift_propagation (β : B →+* R) (c : Fin N → sq_matrix N B) (x : vec_2 N B) : (ad_equivariance c x).map β = ad_equivariance (fun i => (c i).map β) (β ∘ x) := by
  ext p q; simp [ad_equivariance, Matrix.sum_apply]
theorem map_ad_map (β : B →+* R) (x : vec_2 N B) : (ad L B x).map β = ad L R (β ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem ring_hom_map_matVec_mul {ι κ : Type} [Fintype κ] (β : B →+* R) (g : Matrix ι κ B) (x : κ → B) : β ∘ (g *ᵥ x) = g.map β *ᵥ (β ∘ x) :=
  funext fun i => β.map_mulVec g x i
theorem Lie.map (h : Lie c) (β : B →+* R) : Lie fun i => (c i).map β :=
  ⟨fun i j k => (congrArg β (h.1 i j k)).trans (map_neg β _), fun i j => by
    have := congrArg β.mapMatrix (h.2 i j)
    rw [map_sub, map_mul, map_mul] at this
    exact this.trans (linear_combination_commutes_with_ring_map_evaluation_lift_propagation β c fun k => c i k j)⟩
theorem linear_combination_anticommutator_evaluation_lift_propagation (h : Lie c) (x y : vec_2 N B) : ad_equivariance c (ad_equivariance c x *ᵥ y) = ad_equivariance c x * ad_equivariance c y - ad_equivariance c y * ad_equivariance c x := by
  have e : ∀ i j, linear_combination_map_evaluation_lift_propagation c (c i *ᵥ Pi.single j 1) = c i * c j - c j * c i := fun i j => by
    rw [h.2, mulVec_single_one]; rfl
  conv_lhs => rw [linear_combination_eq_def, ad_equivariance, pi_eq_sum_univ' y]
  simp only [ad_equivariance, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, map_sum, map_smul, e, smul_sub, sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum, smul_smul]
  congr 1
  all_goals first | rfl | exact sum_comm.trans (by simp only [mul_comm])
theorem norm_bound_matrix_cast {c' : Fin N' → sq_matrix N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ j, g * c j = ad_equivariance c' (g *ᵥ Pi.single j 1) * g)
    (x : vec_2 N B) : g * ad_equivariance c x = ad_equivariance c' (g *ᵥ x) * g := by
  conv_rhs => rw [linear_combination_eq_def, pi_eq_sum_univ' x]
  simp only [ad_equivariance, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sum_congr rfl fun j _ => congrArg _ (h j)
theorem circulant_intertwining_ring_hom_map {c' : Fin N' → sq_matrix N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ x, g * ad_equivariance c x = ad_equivariance c' (g *ᵥ x) * g) (β : B →+* R) :
    ∀ x, g.map β * ad_equivariance (fun i => (c i).map β) x = ad_equivariance (fun i => (c' i).map β) (g.map β *ᵥ x) * g.map β := norm_bound_matrix_cast fun j => by
  have := congrArg (·.map β) (h (Pi.single j 1))
  simp only [Matrix.map_mul, ac_one, linear_combination_commutes_with_ring_map_evaluation_lift_propagation, mulVec_single_one] at this ⊢
  exact this

section
variable (u : IsUnit (transpose_relation L B).det)
include u
theorem circulant_eq_of_mul_eq {S T : sq_matrix N B} (h : ∀ z x, z ⬝ᵥ transpose_relation L B *ᵥ S *ᵥ x = z ⬝ᵥ transpose_relation L B *ᵥ T *ᵥ x) : S = T :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (matrix_bilinear_form_injective fun z x => by rw [← mulVec_mulVec, ← mulVec_mulVec, h])
theorem ad_is_injective {x y : vec_2 N B} (e : ad L B x = ad L B y) : x = y :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun i => by
    have := ad_trace_bilinear_form (L := L) (Pi.single i 1) x
    rwa [e, ← ad_trace_bilinear_form, single_one_dotProduct, single_one_dotProduct] at this)
theorem ad_surjective {δ : sq_matrix N B} (d : ∀ x, ad L B (δ *ᵥ x) = δ * ad L B x - ad L B x * δ) : ∃ y, δ = ad L B y := by
  let φ : vec_2 N B →ₗ[B] B := traceLinearMap _ B B ∘ₗ LinearMap.mulRight B δ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L B
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ transpose_relation L B *ᵥ y = (ad L B x * δ).trace := ⟨(transpose_relation L B)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, circulant_eq_of_mul_eq u fun a b => ?_⟩
  have := e (ad L B b *ᵥ a)
  rw [ad_trace_bilinear_form, ad_antisymmetry_lie_algebra_adjoint_properties] at this
  rw [ad_trace_bilinear_form, ad_trace_bilinear_form, d, ad_antisymmetry_lie_algebra_adjoint_properties]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B a) _ (ad L B b)] at this ⊢
  exact this.symm
end

theorem map_compat_evaluation_lift_propagation (s : CoefficientData) (β : B →+* R) : (diag_weight_shift s B).map β = diag_weight_shift s R := by
  rw [diag_weight_shift, diagonal_map (map_zero β)]; simp [diag_weight_shift]
theorem idempotent_cubed (s : CoefficientData) : diag_weight_shift s B ^ 3 = diag_weight_shift s B := by
  rw [diag_weight_shift, diagonal_pow]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.pow_apply]
  generalize s.w a = w
  fin_cases w <;> norm_num
theorem ad_levich_identity (s : CoefficientData) (x : vec_2 s.N B) : ad s.L B (diag_weight_shift s B *ᵥ x) = diag_weight_shift s B * ad s.L B x - ad s.L B x * diag_weight_shift s B := by
  ext p q
  simp only [diag_weight_shift, ad, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    map_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases z : s.L.c a p q = 0
  · simp [z]
  · have := congrArg (Nat.cast : ℕ → B) (s.to_onnf_abbrev a q p z)
    push_cast at this
    linear_combination (-(x a * (s.L.c a p q : B))) * this

section
variable {I : Ideal B} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (Ideal.Quotient.mk I)
theorem projection_matrix {S : sq_matrix N B} : q S = 0 ↔ ∀ i j, S i j ∈ I := by
  simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
include hI
theorem ideal_elements_square_zero {a b : B} (h : a ∈ I) (h' : b ∈ I) : a * b = 0 := hI.le (Ideal.mul_mem_mul h h')
theorem imag_det_def {S T : sq_matrix N B} (h : q S = 0) (h' : q T = 0) : S * T = 0 :=
  Matrix.ext fun i j => mul_apply.trans (sum_eq_zero fun k _ => ideal_elements_square_zero hI (projection_matrix.1 h i k) (projection_matrix.1 h' k j))
theorem unit_of_q_unit {g : sq_matrix N B} (h : IsUnit (q g)) : IsUnit g := by
  obtain ⟨b, e⟩ := ((isUnit_iff_isUnit_det _).1 h).exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← RingHom.map_det, ← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at e
  exact (isUnit_iff_isUnit_det _).2 (.of_mul_eq_one (b * (2 - g.det * b)) (by linear_combination -ideal_elements_square_zero hI e e))

theorem existence_of_correction_psi (u : IsUnit (transpose_relation L B).det) (ρ : vec_2 N B →ₗ[B] sq_matrix N B) (h : ∀ x y, ρ (ρ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (e : ∀ x, q (ρ x) = q (ad L B x)) {η : sq_matrix N B} (a : ∀ x, ad L B (η *ᵥ x) = η * ad L B x - ad L B x * η)
    (b : ∀ x, ρ (η *ᵥ x) = η * ρ x - ρ x * η) :
    ∃ ψ, q ψ = 0 ∧ ψ * η = η * ψ ∧ ∀ x, (1 + ψ) * ρ x = ad L B ((1 + ψ) *ᵥ x) * (1 + ψ) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, ρ = ad_linear_map_simultaneous_diagonalization_lie L B + φ := ⟨ρ - ad_linear_map_simultaneous_diagonalization_lie L B, (add_sub_cancel _ _).symm⟩
  simp only [LinearMap.add_apply, ← ad_eq_linear_map] at h e b ⊢
  replace e : ∀ x, q (φ x) = 0 := fun x => add_eq_left.1 ((map_add _ _ _).symm.trans (e x))
  obtain ⟨T, hT⟩ := toBilin'.surjective (((LinearMap.mul B (sq_matrix N B)).compl₁₂ (ad_linear_map_simultaneous_diagonalization_lie L B) φ).compr₂ (traceLinearMap _ B B))
  have k : ∀ z x, z ⬝ᵥ transpose_relation L B *ᵥ ((transpose_relation L B)⁻¹ * T) *ᵥ x = (ad L B z * φ x).trace := fun z x => by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u, ← toBilin'_apply', hT]; rfl
  have t : q T = 0 := projection_matrix.2 fun i j => by
    rw [← toBilin'_single T i j, hT]
    exact I.sum_mem (t := univ) fun p _ => projection_matrix.1 (show q (ad L B (Pi.single i 1) * φ (Pi.single j 1)) = 0 by
      rw [map_mul, e, mul_zero]) p p
  have z : q ((transpose_relation L B)⁻¹ * T) = 0 := by rw [map_mul, t, mul_zero]
  generalize (transpose_relation L B)⁻¹ * T = ψ at k z
  have v : ∀ S, q S = 0 → ∀ y, φ (S *ᵥ y) = 0 ∧ q (ad L B (S *ᵥ y)) = 0 := fun S p y => by
    have m : ∀ i, (S *ᵥ y) i ∈ I := fun i => I.sum_mem (t := univ) fun j _ => I.mul_mem_right _ (projection_matrix.1 p i j)
    refine ⟨?_, projection_matrix.2 fun i j => ?_⟩
    · rw [pi_eq_sum_univ' (S *ᵥ y), map_sum]
      exact sum_eq_zero fun i _ => (map_smul _ _ _).trans (Matrix.ext fun _ _ => ideal_elements_square_zero hI (m i) (projection_matrix.1 (e _) _ _))
    · rw [ad, Matrix.sum_apply]
      exact I.sum_mem fun l _ => I.mul_mem_right _ (m l)
  refine ⟨ψ, z, circulant_eq_of_mul_eq u fun z x => ?_, fun x => ?_⟩
  · have p : φ (η *ᵥ x) = η * φ x - φ x * η := by linear_combination (norm := noncomm_ring) b x - a x
    have r := k (η *ᵥ z) x
    rw [ad_trace_bilinear_form, a] at r
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, p, ad_trace_bilinear_form, a]
    simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B z) _ η] at r ⊢
    linear_combination r
  · have p : φ x + ψ * ad L B x = ad L B (ψ *ᵥ x) + ad L B x * ψ := circulant_eq_of_mul_eq u fun z y => by
      have r : ad L B (φ x *ᵥ y) + φ (ad L B x *ᵥ y) = ad L B x * φ y - φ y * ad L B x + (φ x * ad L B y - ad L B y * φ x) := by
        have := h x y
        rw [add_mulVec, ad_additive_adjoint_structure_constants, map_add, (v _ (e x) y).1, ad_antisymmetry_lie_algebra_adjoint_properties] at this
        linear_combination (norm := noncomm_ring) this + imag_det_def hI (e x) (e y) - imag_det_def hI (e y) (e x)
      have r1 := k (ad L B z *ᵥ x) y
      have r2 := k (ad L B y *ᵥ z) x
      rw [ad_trace_bilinear_form, ad_antisymmetry_lie_algebra_adjoint_properties] at r1 r2
      rw [add_mulVec, add_mulVec, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, k,
        ad_trace_bilinear_form, ← trace_add, ← mul_add, r, ad_trace_bilinear_form, ad_trace_bilinear_form, ad_antisymmetry_lie_algebra_adjoint_properties, ad_antisymmetry_lie_algebra_adjoint_properties]
      simp only [mul_sub, mul_add, sub_mul, trace_sub, trace_add, ← mul_assoc, trace_mul_cycle (ad L B z) _ (ad L B x),
        trace_mul_cycle (ad L B z) _ (ad L B y)] at r1 r2 ⊢
      linear_combination -r1 - r2
    rw [add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants]
    linear_combination (norm := noncomm_ring) p + imag_det_def hI z (e x) - imag_det_def hI (v _ z x).2 z
end

theorem holds_evaluation_lift_propagation : hensel_intertwiner := fun s A B _ _ P φ ok un I g hI ⟨g1, g2, eta2_over_eta3_cubed⟩ => by
  obtain ⟨b, hb⟩ := un.1.exists_left_inv
  have lie := Lie.map ok.lie φ
  have abs_le_one_cases : P.ad φ (φ ∘ P.h) ^ 3 = P.ad φ (φ ∘ P.h) := by
    have := congrArg φ.mapMatrix ok.to_onnf_abbrev.1
    rwa [map_pow, RingHom.mapMatrix_apply, linear_combination_commutes_with_ring_map_evaluation_lift_propagation] at this
  have mp : ∀ x, (Ideal.Quotient.mk I).mapMatrix (P.ad φ x) = P.ad ((Ideal.Quotient.mk I).comp φ) (Ideal.Quotient.mk I ∘ x) :=
    fun x => linear_combination_commutes_with_ring_map_evaluation_lift_propagation _ _ x
  have g_inverse_lipschitz := idempotent_cubed (B := B) s
  have unit_shift_lemma : (Ideal.Quotient.mk I).mapMatrix (g * P.ad φ (φ ∘ P.h) - diag_weight_shift s B * g) = 0 := by
    rw [map_sub, map_mul, map_mul, mp, sub_eq_zero]
    exact eta2_over_eta3_cubed.trans (congrArg (· * _) (map_compat_evaluation_lift_propagation s _).symm)
  have exists_valuation_ratio_hom := linear_combination_anticommutator_evaluation_lift_propagation lie (φ ∘ P.h)
  change ∀ y, P.ad φ (P.ad φ _ *ᵥ y) = P.ad φ _ * P.ad φ y - P.ad φ y * P.ad φ _ at exists_valuation_ratio_hom
  unfold lie_subalgebra_carrier_condition
  generalize P.ad φ (φ ∘ P.h) = θ at abs_le_one_cases unit_shift_lemma exists_valuation_ratio_hom
  have de := ad_levich_identity (B := B) s
  generalize diag_weight_shift s B = η at g_inverse_lipschitz unit_shift_lemma de
  obtain ⟨g₀, a1, a2⟩ : ∃ g₀, g₀ * θ = η * g₀ ∧ (Ideal.Quotient.mk I).mapMatrix g₀ = (Ideal.Quotient.mk I).mapMatrix g := by
    refine ⟨(1 - η ^ 2) * g * (1 - θ ^ 2) + b • (η ^ 2 * g * θ ^ 2 + η * g * θ), ?_, ?_⟩
    · rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg₂ (· + b • ·) (by linear_combination (norm := noncomm_ring) g_inverse_lipschitz * g * (1 - θ ^ 2) - (1 - η ^ 2) * g * abs_le_one_cases)
        (by linear_combination (norm := noncomm_ring) η ^ 2 * g * abs_le_one_cases - g_inverse_lipschitz * g * θ ^ 2)
    · obtain ⟨W, hW⟩ : ∃ W, W = g * θ - η * g := ⟨_, rfl⟩
      have e1 : η ^ 2 * g * θ ^ 2 + η * g * θ = η ^ 2 * g + η ^ 2 * g + (η ^ 2 * (η * W + W * θ) + η * W) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * g_inverse_lipschitz * g
      have e2 : (1 - η ^ 2) * g * (1 - θ ^ 2) + η ^ 2 * g = g - (1 - η ^ 2) * (η * W + W * θ) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * g_inverse_lipschitz * g
      rw [← hW] at unit_shift_lemma
      rw [e1, smul_add, ← two_smul B (η ^ 2 * g), smul_smul, hb, one_smul, ← add_assoc, e2, Algebra.smul_def]
      simp only [map_add, map_sub, map_mul, unit_shift_lemma, mul_zero, zero_mul, add_zero, sub_zero]
  obtain ⟨G, rfl⟩ := unit_of_q_unit hI ((congrArg IsUnit a2).mpr g1)
  have a3 : θ * G⁻¹.1 = G⁻¹.1 * η := by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← a1, Units.inv_mul_cancel_left]
  obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := existence_of_correction_psi hI un.2 (LinearMap.mulLeft B G.1 ∘ₗ LinearMap.mulRight B G⁻¹.1 ∘ₗ linear_combination_map_evaluation_lift_propagation _ ∘ₗ G⁻¹.1.mulVecLin)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mulVecLin_apply, ← linear_combination_eq_def]
      rw [mulVec_mulVec, Units.inv_mul_cancel_left, ← mulVec_mulVec, linear_combination_anticommutator_evaluation_lift_propagation lie]
      simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]) (fun x => by
      have := g2 (Ideal.Quotient.mk I ∘ (G⁻¹.1 *ᵥ x))
      rw [← mp, ← RingHom.mapMatrix_apply, ← a2, RingHom.mapMatrix_apply _ G.1, ← ring_hom_map_matVec_mul, mulVec_mulVec, Units.mul_inv,
        one_mulVec, ← map_ad_map] at this
      refine ((map_mul _ _ _).trans (congrArg _ (map_mul _ _ _))).trans ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) this).trans ?_))
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]) de fun x => by
      change G.1 * (P.ad φ (G⁻¹.1 *ᵥ η *ᵥ x) * _) = η * (G.1 * (P.ad φ _ * _)) - G.1 * (P.ad φ _ * _) * η
      rw [mulVec_mulVec, ← a3, ← mulVec_mulVec, exists_valuation_ratio_hom, ← mul_assoc η, ← a1]
      simp only [mul_sub, sub_mul, mul_assoc, a3]
      rfl
  refine ⟨(1 + ψ) * G.1, ⟨(unit_of_q_unit hI (by rw [map_add, p1, add_zero, map_one]; exact isUnit_one)).mul G.isUnit, fun x => ?_,
    by rw [mul_assoc, a1, ← mul_assoc, add_mul, p2, ← mul_assoc, mul_add, one_mul, mul_one]⟩,
    projection_matrix.1 (by rw [map_sub, map_mul, map_add, p1, add_zero, map_one, one_mul, a2, sub_self])⟩
  have := two_pow_le_ack_three (G.1 *ᵥ x)
  change _ * (G.1 * (P.ad φ (G⁻¹.1 *ᵥ G.1 *ᵥ x) * _)) = _ at this
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_mulVec] at this
  rw [← mul_assoc (ad _ _ _), ← this]
  simp only [mul_assoc, Units.inv_mul, mul_one]

end almost_complex_lattice_automorphic.evaluation_subspace.P
