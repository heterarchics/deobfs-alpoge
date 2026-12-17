import Proofs.jacobian_valuation_model
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace derivation_frame_existence

def pair_to_matrix {n : ℕ} {A : Type} (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => x (i, j)

def matrix_substituted_polynomial {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  subst (pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)

theorem eval_matrix_of_X_gives_matrix {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) :
    (pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map (eval x) = pair_to_matrix x := by
  ext i j
  simp [pair_to_matrix]

theorem map_eval_C_recovers_F {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) (F : MvPolynomial (Fin n) R) :
    map (eval x) (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = F := by
  rw [map_map]
  have h : (eval x).comp (C : R →+* MvPolynomial (Fin n × Fin n) R) = RingHom.id R := by
    ext a
    simp
  rw [h, map_id]

theorem eval_matrix_substituted_polynomial (pointwise_subset_of_family_eq : subst_operational_identities) {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R)
    (F : MvPolynomial (Fin n) R) : map (eval x) (matrix_substituted_polynomial F) = subst (pair_to_matrix x) F := by
  have h := ((pointwise_subset_of_family_eq n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.1 R (eval x)).1
    (pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  rw [eval_matrix_of_X_gives_matrix, map_eval_C_recovers_F] at h
  exact h

theorem pderiv_of_matrix_substituted_coeff (pointwise_subset_of_family_eq : subst_operational_identities) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (r : Fin n × Fin n) (α : subexponential_growth_ultrafilter_limit_independence n) :
    pderiv r ((matrix_substituted_polynomial F).coeff α) = (X r.2 * matrix_substituted_polynomial (pderiv r.1 F)).coeff α := by
  classical
  have h1 := ((pointwise_subset_of_family_eq n (MvPolynomial (Fin n × Fin n) R) (matrix_substituted_polynomial F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (pointwise_subset_of_family_eq n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : extend_derivation_to_poly (pderiv r : Derivation R (MvPolynomial (Fin n × Fin n) R) (MvPolynomial (Fin n × Fin n) R))
      (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  have h5 : subst (pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
      (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) = 0 := by
    unfold subst
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold matrix_substituted_polynomial
  rw [h4]
  congr 1
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 r.2) = 1 :=
      pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 j) = 0 :=
      pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) i j) = 0 :=
      pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem det_product_eval_identity (pointwise_subset_of_family_eq : subst_operational_identities) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → subexponential_growth_ultrafilter_limit_independence n) (x : Fin n × Fin n → R) :
    eval x ((pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).det * (trans I (matrix_substituted_polynomial F)).det) =
      (pair_to_matrix x).det * (trans I (subst (pair_to_matrix x) F)).det := by
  have h := ((pointwise_subset_of_family_eq n (MvPolynomial (Fin n × Fin n) R) (matrix_substituted_polynomial F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [eval_matrix_substituted_polynomial pointwise_subset_of_family_eq] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, eval_matrix_of_X_gives_matrix, h]

theorem det_pderiv_matrix_substituted_at_identity (pointwise_subset_of_family_eq : subst_operational_identities) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → subexponential_growth_ultrafilter_limit_independence n) (x : Fin n × Fin n → R) (hx : pair_to_matrix x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((matrix_substituted_polynomial F).coeff (I q))).det = (trans I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((matrix_substituted_polynomial F).coeff (I q))) = (X r.2 * pderiv r.1 F).coeff (I q)
  rw [pderiv_of_matrix_substituted_coeff pointwise_subset_of_family_eq, ← coeff_map, map_mul, map_X, eval_matrix_substituted_polynomial pointwise_subset_of_family_eq, hx, (pointwise_subset_of_family_eq n R (pderiv r.1 F)).1]

theorem lift_implies_derivation_frame_existence : subst_operational_identities → nonvanishing_transformation_degree_ge_3 → Lift → valuation_reduction := by
  intro pointwise_subset_of_family_eq tr li n d k L _ _ _ _ _ O F hd hO hF hG
  classical
  obtain ⟨F₀, rfl, hs⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  have hF₀ : F₀.IsHomogeneous d := IsHomogeneous.of_map O.subtype_injective hF
  haveI : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_ringHom ((IsLocalRing.residue O).comp f).injective
  have hb := (pointwise_subset_of_family_eq n O F₀).2.2.2.2.2.1 (IsLocalRing.ResidueField O) (IsLocalRing.residue O)
  obtain ⟨I, hI⟩ := tr n d (IsLocalRing.ResidueField O) (map (IsLocalRing.residue O) F₀) hd
    (hF₀.map _) (hb.2.2.2.2 hs)
  have hu : IsUnit (trans I F₀).det := by
    rw [hb.2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hI
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hI
  let x₀ : Fin n × Fin n → O := fun r => (1 : Matrix (Fin n) (Fin n) O) r.1 r.2
  have hx₀ : pair_to_matrix x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin n × Fin n) (fun q => (matrix_substituted_polynomial F₀).coeff (I q))
    ((pair_to_matrix (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) O)).det * (trans I (matrix_substituted_polynomial F₀)).det) x₀ (by
      rw [map_mul, det_product_eval_identity pointwise_subset_of_family_eq, det_pderiv_matrix_substituted_at_identity pointwise_subset_of_family_eq F₀ I x₀ hx₀, hx₀, (pointwise_subset_of_family_eq n O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [det_product_eval_identity pointwise_subset_of_family_eq] at hx2
  have h1 : IsUnit (pair_to_matrix x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (trans I (subst (pair_to_matrix x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin n) O := Matrix.GeneralLinearGroup.mk'' (pair_to_matrix x) h1
  let g : GL (Fin n) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (pair_to_matrix x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : subst g.val (map O.subtype F₀) = map O.subtype (subst (pair_to_matrix x) F₀) := by
    rw [hg]
    exact (((pointwise_subset_of_family_eq n O F₀).2.2.2.2.2.1 L O.subtype).1 (pair_to_matrix x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (pair_to_matrix x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← eval_matrix_substituted_polynomial pointwise_subset_of_family_eq, coeff_map, ← hc]
    rfl
  · rw [hsub, ((pointwise_subset_of_family_eq n O (subst (pair_to_matrix x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end derivation_frame_existence
