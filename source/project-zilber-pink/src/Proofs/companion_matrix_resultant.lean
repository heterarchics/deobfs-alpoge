module
public import Proofs.invariant_conjecture_locus

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private def companion_matrix_gaussian_theta_transformations {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = N then -F.coeff i else if (i : ℕ) = j + 1 then 1 else 0

private theorem companion_matrix_commutes_with_ring_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : (companion_matrix_gaussian_theta_transformations F N).map φ = companion_matrix_gaussian_theta_transformations (F.map φ) N := by
  ext i j
  simp only [companion_matrix_gaussian_theta_transformations, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem trace_power_commutes_with_ring_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (m : ℕ) : (M.map φ ^ m).trace = φ ((M ^ m).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace,
    map_sum]
  rfl

private def resultant_via_companion_matrix {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) : R :=
  (Matrix.of fun i j : Fin N => (companion_matrix_gaussian_theta_transformations F N ^ ((i : ℕ) + j)).trace).det

private theorem resultant_commutes_with_ring_hom_gaussian_theta_transformations_2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : φ (resultant_via_companion_matrix F N) = resultant_via_companion_matrix (F.map φ) N := by
  rw [resultant_via_companion_matrix, RingHom.map_det, resultant_via_companion_matrix]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    ← companion_matrix_commutes_with_ring_hom, trace_power_commutes_with_ring_hom]

private theorem vandermonde_companion_matrix_identity {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (boolean_component_weight : ∀ k, G.eval (v k) = 0) :
    Matrix.vandermonde v * companion_matrix_gaussian_theta_transformations G N = Matrix.diagonal v * Matrix.vandermonde v := by
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simp only [Matrix.vandermonde_apply, companion_matrix_gaussian_theta_transformations, Matrix.of_apply]
  split_ifs with hj
  · have homogeneous_form_eval_diophantine_approximation_main_2 := boolean_component_weight k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, hN,
      ← Fin.sum_univ_eq_sum_range (fun i => G.coeff i * v k ^ i)] at homogeneous_form_eval_diophantine_approximation_main_2
    have hs : ∑ i : Fin N, v k ^ (i : ℕ) * -G.coeff i =
        -∑ i : Fin N, G.coeff i * v k ^ (i : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← pow_succ', hj]
    linear_combination -homogeneous_form_eval_diophantine_approximation_main_2
  · have h_power_eq_2 : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)     + 1, h_power_eq_2⟩]
    · simp [pow_succ']
    · intro b _ hb
      have hb' : (b : ℕ) ≠ j + 1 := fun   h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _)    h

private theorem trace_of_power_companion_matrix {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (boolean_component_weight : ∀ k, G.eval (v k) = 0)
    (hinj : Function.Injective v) (m : ℕ) :
    (companion_matrix_gaussian_theta_transformations G N ^ m).trace = ∑ k, v k ^ m := by
  set V := Matrix.vandermonde v
  have differentiability_of_matrix_determinant : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have house_pow_le_pow_house : V * companion_matrix_gaussian_theta_transformations G N ^ m = Matrix.diagonal v ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, vandermonde_companion_matrix_identity hG hN v boolean_component_weight,
        ← mul_assoc, ← pow_succ]
  have hC : companion_matrix_gaussian_theta_transformations G N ^ m = V⁻¹ * (Matrix.diagonal v ^ m * V) := by
    rw [← house_pow_le_pow_house, ← mul_assoc, Matrix.nonsing_inv_mul _ differentiability_of_matrix_determinant, one_mul]
  rw [hC, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ differentiability_of_matrix_determinant, mul_one,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem companion_matrix_nonzero_for_separable {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (hsep : G.Separable) : resultant_via_companion_matrix G N ≠ 0 := by
  classical
  have hcard : G.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hN]
    exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  let e := G.roots.toFinset.equivFin
  let v : Fin N → ℂ := fun k => (e.symm (Fin.cast hcard.symm k) : ℂ)
  have hinj : Function.Injective v := by
    intro a b hab
    have := Subtype.ext hab
    simpa using this
  have boolean_component_weight : ∀ k, G.eval (v k) = 0 := by
    intro k
    have hk := (e.symm (Fin.cast hcard.symm k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG.ne_zero] at hk
    exact hk
  have h_matrix_def : (Matrix.of fun i j : Fin N => (companion_matrix_gaussian_theta_transformations G N ^ ((i : ℕ) + j)).trace) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply,
      trace_of_power_companion_matrix hG hN v boolean_component_weight hinj]
  have hV := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  rw [resultant_via_companion_matrix, h_matrix_def, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV


section Represents

variable {ι : Type} {d : ℕ}

private theorem eval_unfold (H : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : eval_poly_at_point_gaussian_theta_transformations H s y = H.eval₂ (MvPolynomial.eval s) y := by
  rw [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map]

private theorem aeval_coord_eval_commute (𝒢 : coordinate_change_data ι d) (x : ι → ℂ) (c : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord c) = eval (𝒢.coord_change_map x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]
    rfl

private theorem division_uniqueness {F H : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic) (hD : D ≠ 0)
    (hsep : ∀ s, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (total_coeff_degree : H.natDegree < F.natDegree)
    (hH : ∀ s, eval s D ≠ 0 → ∀ y, eval_poly_at_point_gaussian_theta_transformations F s y = 0 → eval_poly_at_point_gaussian_theta_transformations H s y = 0) : H = 0 := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  have hmul : D * H.coeff j = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero]
    by_cases hs : eval s D = 0
    · rw [hs, zero_mul]
    have measurable_g : (F.map (MvPolynomial.eval s)).Monic := hF.map _
    have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep s hs)),
        ← hF.natDegree_map (MvPolynomial.eval s)]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    have house_zero_eq_zero_house_function_and_theta_polynomials : H.map (MvPolynomial.eval s) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (F.map (MvPolynomial.eval s)).roots.toFinset
      · intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots measurable_g.ne_zero, Polynomial.IsRoot.def] at hy
        exact hH s hs y hy
      · rw [hcard]
        exact Polynomial.natDegree_map_le.trans_lt total_coeff_degree
    have := congrArg (fun p => Polynomial.coeff p j) house_zero_eq_zero_house_function_and_theta_polynomials
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [this, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left hD

variable {L : Type*} [Field L] [Algebra (MvPolynomial (Fin d) ℂ) L]

private def residue_pair_def (P : Ideal (MvPolynomial ι ℂ)) (𝒢 : coordinate_change_data ι d) (ℓ z : L)
    (v : (ι → ℂ) → ℂ) : Prop :=
  ∃ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (m : ℕ),
    z * algebraMap _ L 𝒢.p_adic_norm_bound ^ m = Polynomial.aeval ℓ H ∧
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 →
      eval_poly_at_point_gaussian_theta_transformations H (𝒢.coord_change_map x) (eval x 𝒢.sep) = eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ^ m * v x

variable {P : Ideal (MvPolynomial ι ℂ)} {𝒢 : coordinate_change_data ι d} {ℓ : L}

private theorem residue_pair_def.congr {z z' : L} {v v' : (ι → ℂ) → ℂ} (hz : residue_pair_def P 𝒢 ℓ z v)
    (he : z = z') (boolean_component_weight : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 → v x = v' x) :
    residue_pair_def P 𝒢 ℓ z' v' := by
  obtain ⟨H, m, e, p⟩ := hz
  exact ⟨H, m, he ▸ e, fun x hx hD => by rw [p x hx hD, boolean_component_weight x hx hD]⟩

private theorem residue_pair_def.add {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : residue_pair_def P 𝒢 ℓ z₁ v₁) (h₂ : residue_pair_def P 𝒢 ℓ z₂ v₂) :
    residue_pair_def P 𝒢 ℓ (z₁ + z₂) (fun x => v₁ x + v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * Polynomial.C (𝒢.p_adic_norm_bound ^ m₂) + H₂ * Polynomial.C (𝒢.p_adic_norm_bound ^ m₁), m₁ + m₂, ?_, ?_⟩
  · simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [eval_unfold, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, map_pow] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem residue_pair_def.mul {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : residue_pair_def P 𝒢 ℓ z₁ v₁) (h₂ : residue_pair_def P 𝒢 ℓ z₂ v₂) :
    residue_pair_def P 𝒢 ℓ (z₁ * z₂) (fun x => v₁ x * v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * H₂, m₁ + m₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [eval_unfold, Polynomial.eval₂_mul] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem residue_pair_def.neg_2 {z : L} {v : (ι → ℂ) → ℂ} (h : residue_pair_def P 𝒢 ℓ z v) :
    residue_pair_def P 𝒢 ℓ (-z) (fun x => -v x) := by
  obtain ⟨H, m, e, p⟩ := h
  refine ⟨-H, m, by rw [map_neg, ← e]; ring, fun x hx hD => ?_⟩
  have q := p x hx hD
  simp only [eval_unfold, Polynomial.eval₂_neg] at q ⊢
  rw [q]
  ring

private theorem residue_pair_def.residue_pair_constant (c : MvPolynomial (Fin d) ℂ) :
    residue_pair_def P 𝒢 ℓ (algebraMap _ L c) (fun x => eval (𝒢.coord_change_map x) c) :=
  ⟨Polynomial.C c, 0, by simp, fun x _ _ => by simp [eval_unfold]⟩

private theorem residue_pair_def.aeval {z : L} {v : (ι → ℂ) → ℂ} (hz : residue_pair_def P 𝒢 ℓ z v)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    residue_pair_def P 𝒢 ℓ (Polynomial.aeval z E) (fun x => eval_poly_at_point_gaussian_theta_transformations E (𝒢.coord_change_map x) (v x)) := by
  refine Polynomial.induction_on E (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · exact (residue_pair_def.residue_pair_constant a).congr (by simp) (fun x _ _ => by simp [eval_unfold])
  · exact (hp.add hq).congr (by simp) (fun x _ _ => by simp [eval_unfold])
  · exact (ih.mul hz).congr (by simp [pow_succ, mul_assoc])
      (fun x _ _ => by simp [eval_unfold, pow_succ, mul_assoc])

private theorem residue_pair_def.e_vanishes_above_R {h : MvPolynomial ι ℂ} (hpres : 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L))
    (bounded_integral_power_and_root : Polynomial.aeval ℓ 𝒢.eqn = 0) {z : L} {v : (ι → ℂ) → ℂ}
    (hz : residue_pair_def P 𝒢 ℓ z v)
    (boolean_component_weight : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 → v x = 0) : z = 0 := by
  obtain ⟨h_nat_degree_bound_3, hirr, hD0, -, -, hF, -, hlift, hsep⟩ := hpres
  obtain ⟨H, m, e, p⟩ := hz
  have total_coeff_degree : 𝒢.eqn ≠ 1 := fun h1 => hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  have hr : H %ₘ 𝒢.eqn = 0 := by
    refine division_uniqueness h_nat_degree_bound_3 hD0 hsep
      (Polynomial.natDegree_modByMonic_lt H h_nat_degree_bound_3 total_coeff_degree) fun s hs y hy => ?_
    obtain ⟨x, hx, hcx, hsx⟩ := hlift s y hs hy
    have rep_zero_witness : eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 := hcx ▸ hs
    have hH := p x hx rep_zero_witness
    rw [boolean_component_weight x hx rep_zero_witness, mul_zero, hcx, hsx] at hH
    rw [Polynomial.modByMonic_eq_sub_mul_div H 𝒢.eqn]
    simp only [eval_unfold, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hH hy ⊢
    rw [hH, hy]
    ring
  have hH : Polynomial.aeval ℓ H = 0 := by
    rw [← Polynomial.modByMonic_add_div H 𝒢.eqn, hr, map_add, map_mul, bounded_integral_power_and_root]
    simp
  rw [hH] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hD0))

private theorem residue_pair_def.linear_map_vanishes_on_support
    (hF : ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn (𝒢.coord_change_map x) (eval x 𝒢.sep) = 0)
    (existence_of_differentiable_determinant_function : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v : (ι → ℂ) → ℂ} (hz : residue_pair_def P 𝒢 ℓ z v) (h0 : z = 0) :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 → v x = 0 := by
  obtain ⟨H, m, e, p⟩ := hz
  rw [h0, zero_mul] at e
  obtain ⟨Q, rfl⟩ := existence_of_differentiable_determinant_function H e.symm
  intro x hx hD
  have q := p x hx hD
  have h_nonzero_9 := hF x hx
  rw [eval_unfold] at h_nonzero_9
  rw [eval_unfold, Polynomial.eval₂_mul, h_nonzero_9, zero_mul] at q
  exact (mul_eq_zero.1 q.symm).resolve_left (pow_ne_zero _ hD)

private theorem residue_pair_def.residue_pair_uniqueness
    (hF : ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn (𝒢.coord_change_map x) (eval x 𝒢.sep) = 0)
    (existence_of_differentiable_determinant_function : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v v' : (ι → ℂ) → ℂ} (hz : residue_pair_def P 𝒢 ℓ z v) (hz' : residue_pair_def P 𝒢 ℓ z v') :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 → v x = v' x := by
  intro x hx hD
  have := (hz.add hz'.neg_2).linear_map_vanishes_on_support hF existence_of_differentiable_determinant_function (add_neg_cancel z) x hx hD
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

private def coordinate_homomorphism (𝒢 : coordinate_change_data ι d) (ℓ : L) : MvPolynomial ι ℂ →+* L :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin d) ℂ) L).comp MvPolynomial.C)
    fun i => Polynomial.aeval ℓ (𝒢.index_zero_index_type_constructors_3 i) * (algebraMap _ L 𝒢.p_adic_norm_bound)⁻¹

private theorem noether_normalization_evaluation (hD : algebraMap _ L 𝒢.p_adic_norm_bound ≠ 0)
    (hnum : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 → ∀ i,
      eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound * x i = eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) (𝒢.coord_change_map x) (eval x 𝒢.sep))
    (f : MvPolynomial ι ℂ) : residue_pair_def P 𝒢 ℓ (coordinate_homomorphism 𝒢 ℓ f) (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (residue_pair_def.residue_pair_constant (MvPolynomial.C a)).congr (by simp [coordinate_homomorphism])
      (fun x _ _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (by simp) (fun x _ _ => by simp)
  | mul_X p i hp =>
    have hX : residue_pair_def P 𝒢 ℓ (coordinate_homomorphism 𝒢 ℓ (X i)) (fun x => x i) :=
      ⟨𝒢.index_zero_index_type_constructors_3 i, 1, by simp [coordinate_homomorphism, hD], fun x hx rep_zero_witness => by
        rw [pow_one]; exact (hnum x hx rep_zero_witness i).symm⟩
    exact (hp.mul hX).congr (by simp) (fun x _ _ => by simp)

end Represents


private theorem eval_composition_with_algebra_map {ι : Type} {d : ℕ} (𝒢 : coordinate_change_data ι d) (x : ι → ℂ)
    (H : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (H.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep) =
      eval_poly_at_point_gaussian_theta_transformations H (𝒢.coord_change_map x) (eval x 𝒢.sep) := by
  have hc : (MvPolynomial.eval x).comp (aeval 𝒢.coord).toRingHom =
      MvPolynomial.eval (𝒢.coord_change_map x) :=
    RingHom.ext fun c => aeval_coord_eval_commute 𝒢 x c
  rw [eval_unfold, Polynomial.hom_eval₂, hc]

private theorem homogeneous_form_eval_identity {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    (q : Polynomial R) (a b : R) (hb : φ b ≠ 0) :
    φ (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * a ^ j * b ^ (q.natDegree - j)) =
      φ b ^ q.natDegree * (q.map φ).eval (φ a / φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_power_eq_2 : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have house_pow_le_pow_house : φ b ^ q.natDegree = φ b ^ (q.natDegree - j) * φ b ^ j := by
    rw [← pow_add, Nat.sub_add_cancel h_power_eq_2]
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, house_pow_le_pow_house]
  field_simp

private theorem clear_denominator_on_zero_locus {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : coordinate_change_data ι d}
    (hP : P.IsPrime) (hpres : 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h)
    {K L : Type*} [Field K] [Algebra (MvPolynomial (Fin d) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin d) ℂ) K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial (Fin d) ℂ) L] [IsScalarTower (MvPolynomial (Fin d) ℂ) K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L)
    (exists_orthogonal_nilpotent_element : minpoly K pb.gen = 𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ) K))
    {q : Polynomial (MvPolynomial ι ℂ)} {w : (ι → ℂ) → ℂ} {A B : MvPolynomial ι ℂ}
    (hq : q.Monic)
    (hqw : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 →
      (q.map (MvPolynomial.eval x)).eval (w x) = 0) (hB : B ∉ P)
    (hBA : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 → eval x B * w x = eval x A) :
    ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 →
      eval x B ≠ 0 → eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ^ k * w x = eval x A' := by
  have : Module.Finite K L := pb.finite
  have valuation_poly_exists := hpres
  obtain ⟨h_nat_degree_bound_3, -, hD0, hind, hint, hF, hnum, -, hsep⟩ := valuation_poly_exists
  have eval_split_eq_aeval : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound ≠ 0 → ∀ i,
      eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound * x i = eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) (𝒢.coord_change_map x) (eval x 𝒢.sep) :=
    fun x hx hD => (hnum x hx hD).2
  have h_injective_14 := IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) K L]
    exact (algebraMap K L).injective.comp h_injective_14
  have hDL : algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.p_adic_norm_bound ≠ 0 := (map_ne_zero_iff _ hinj).2 hD0
  have bounded_integral_power_and_root : Polynomial.aeval pb.gen 𝒢.eqn = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, ← exists_orthogonal_nilpotent_element, minpoly.aeval]
  have existence_of_differentiable_determinant_function : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval pb.gen H = 0 → 𝒢.eqn ∣ H := by
    intro H hH
    have h1 : 𝒢.eqn.map (algebraMap _ K) ∣ H.map (algebraMap _ K) := by
      rw [← exists_orthogonal_nilpotent_element]
      exact minpoly.dvd K pb.gen (by rw [Polynomial.aeval_map_algebraMap]; exact hH)
    have h2 : (H %ₘ 𝒢.eqn).map (algebraMap _ K) = 0 := by
      rw [Polynomial.map_modByMonic _ h_nat_degree_bound_3]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (h_nat_degree_bound_3.map _)).2 h1
    exact (Polynomial.modByMonic_eq_zero_iff_dvd h_nat_degree_bound_3).1
      (Polynomial.map_injective _ h_injective_14 (by rw [h2, Polynomial.map_zero]))
  have rep : ∀ f, residue_pair_def P 𝒢 pb.gen (coordinate_homomorphism 𝒢 pb.gen f) (fun x => eval x f) :=
    noether_normalization_evaluation hDL eval_split_eq_aeval
  have h_hom_nonzero : coordinate_homomorphism 𝒢 pb.gen B ≠ 0 := by
    intro h0
    have h_homogeneous_in_set := (rep B).linear_map_vanishes_on_support hF existence_of_differentiable_determinant_function h0
    have := hP
    have hmem : B * aeval 𝒢.coord 𝒢.p_adic_norm_bound ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x (B * aeval 𝒢.coord 𝒢.p_adic_norm_bound) = 0
      rw [map_mul, aeval_coord_eval_commute]
      by_cases hD : eval (𝒢.coord_change_map x) 𝒢.p_adic_norm_bound = 0
      · rw [hD, mul_zero]
      · rw [h_homogeneous_in_set x hx hD, zero_mul]
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hB h1
    · exact hind 𝒢.p_adic_norm_bound hD0 h1
  have integral_affine_hom : ∀ f, IsIntegral (MvPolynomial (Fin d) ℂ) (coordinate_homomorphism 𝒢 pb.gen f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : coordinate_homomorphism 𝒢 pb.gen (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) L (MvPolynomial.C a) := by
        simp [coordinate_homomorphism]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨E, he_exists, hE⟩ := hint i
      refine ⟨E, he_exists, ?_⟩
      rw [← Polynomial.aeval_def]
      exact ((rep (X i)).aeval E).e_vanishes_above_R hpres hinj bounded_integral_power_and_root (fun x hx _ => by simpa using hE x hx)
  set z := coordinate_homomorphism 𝒢 pb.gen A / coordinate_homomorphism 𝒢 pb.gen B with hz
  have hzint : IsIntegral (MvPolynomial (Fin d) ℂ) z := by
    have hgB := (rep ((∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * A ^ j * B ^ (q.natDegree - j)) * B)).e_vanishes_above_R hpres hinj bounded_integral_power_and_root
      fun x hx hD => by
        show eval x (_ * B) = 0
        by_cases hb_ne_zero : eval x B = 0
        · rw [map_mul, hb_ne_zero, mul_zero]
        · rw [map_mul, homogeneous_form_eval_identity (MvPolynomial.eval x) q A B hb_ne_zero]
          have hw : eval x A / eval x B = w x := by
            rw [← hBA x hx hD]
            field_simp
          rw [hw, hqw x hx hD, mul_zero, zero_mul]
    rw [map_mul] at hgB
    have hg := (mul_eq_zero.1 hgB).resolve_right h_hom_nonzero
    rw [homogeneous_form_eval_identity (coordinate_homomorphism 𝒢 pb.gen) q A B h_hom_nonzero] at hg
    have hqz := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ h_hom_nonzero)
    let Φ' : MvPolynomial ι ℂ →+* integralClosure (MvPolynomial (Fin d) ℂ) L :=
      (coordinate_homomorphism 𝒢 pb.gen).codRestrict (integralClosure (MvPolynomial (Fin d) ℂ) L) integral_affine_hom
    have hz' : IsIntegral (integralClosure (MvPolynomial (Fin d) ℂ) L) z := by
      refine ⟨q.map Φ', hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hqz
      exact hqz
    exact isIntegral_trans z hz'
  have hgen : IsIntegral (MvPolynomial (Fin d) ℂ) pb.gen :=
    ⟨𝒢.eqn, h_nat_degree_bound_3, by rw [← Polynomial.aeval_def]; exact bounded_integral_power_and_root⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgen hzint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H₀, h_mem_ideal⟩ := hmem
  change Polynomial.aeval pb.gen H₀ = _ at h_mem_ideal
  have hdim : pb.dim = 𝒢.eqn.natDegree := by
    rw [← pb.natDegree_minpoly, exists_orthogonal_nilpotent_element, h_nat_degree_bound_3.natDegree_map]
  have hleft : Algebra.leftMulMatrix pb.basis pb.gen =
      (companion_matrix_gaussian_theta_transformations 𝒢.eqn pb.dim).map (algebraMap _ K) := by
    rw [PowerBasis.leftMulMatrix, pb.minpolyGen_eq, exists_orthogonal_nilpotent_element]
    ext i j
    simp only [companion_matrix_gaussian_theta_transformations, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    split_ifs <;> simp
  have hdisc : Algebra.discr K pb.basis = algebraMap _ K (resultant_via_companion_matrix 𝒢.eqn pb.dim) := by
    rw [Algebra.discr_def, resultant_via_companion_matrix, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add,
      Algebra.trace_eq_matrix_trace pb.basis, map_pow, hleft, trace_power_commutes_with_ring_hom]
  have hδ : ∀ s, eval s 𝒢.p_adic_norm_bound ≠ 0 → eval s (resultant_via_companion_matrix 𝒢.eqn pb.dim) ≠ 0 := by
    intro s hs
    rw [resultant_commutes_with_ring_hom_gaussian_theta_transformations_2]
    exact companion_matrix_nonzero_for_separable (h_nat_degree_bound_3.map _) (by rw [h_nat_degree_bound_3.natDegree_map, hdim]) (hsep s hs)
  have delta_bound_hypothesis : 𝒢.p_adic_norm_bound ∈ (Ideal.span {resultant_via_companion_matrix 𝒢.eqn pb.dim}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro s hs
    rw [MvPolynomial.mem_zeroLocus_iff] at hs
    by_contra hDs
    exact hδ s hDs (hs _ (Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk⟩ := delta_bound_hypothesis
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hk
  have hz' : z * algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.p_adic_norm_bound ^ k =
      Polynomial.aeval pb.gen (Polynomial.C E * H₀) := by
    rw [map_mul, Polynomial.aeval_C, h_mem_ideal, hdisc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← map_pow, ← hE, map_mul]
    ring
  refine ⟨(Polynomial.C E * H₀).eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep, k,
    fun x hx hD hb_ne_zero => ?_⟩
  have r₁ := (rep B).mul (⟨Polynomial.C E * H₀, 0, by simp, fun x _ _ => by simp⟩ :
    residue_pair_def P 𝒢 pb.gen (Polynomial.aeval pb.gen (Polynomial.C E * H₀))
      (fun x => eval_poly_at_point_gaussian_theta_transformations (Polynomial.C E * H₀) (𝒢.coord_change_map x) (eval x 𝒢.sep)))
  have r₂ := (rep A).mul (residue_pair_def.residue_pair_constant (P := P) (ℓ := pb.gen) (𝒢.p_adic_norm_bound ^ k))
  have heq : coordinate_homomorphism 𝒢 pb.gen B * Polynomial.aeval pb.gen (Polynomial.C E * H₀) =
      coordinate_homomorphism 𝒢 pb.gen A * algebraMap (MvPolynomial (Fin d) ℂ) L (𝒢.p_adic_norm_bound ^ k) := by
    rw [← hz', map_pow, hz]
    field_simp
  have hxe := residue_pair_def.residue_pair_uniqueness hF existence_of_differentiable_determinant_function r₁ (r₂.congr heq.symm (fun _ _ _ => rfl)) x hx hD
  rw [eval_composition_with_algebra_map]
  apply mul_left_cancel₀ hb_ne_zero
  rw [hxe, map_pow, ← hBA x hx hD]
  ring

theorem main_result_holds : denominator_clearing_conjecture_gaussian_theta_transformations := by
  intro ι _ P h d 𝒢 hP hpres q w A B hq hqw hB hBA
  have h_diophantine_result : Irreducible (𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
    (hpres.1.irreducible_iff_irreducible_map_fraction_map).1 hpres.2.1
  have := Fact.mk h_diophantine_result
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) ℂ)) (AdjoinRoot (𝒢.eqn.map
      (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :=
    (AdjoinRoot.powerBasis h_diophantine_result.ne_zero).finite
  refine clear_denominator_on_zero_locus hP hpres (AdjoinRoot.powerBasis h_diophantine_result.ne_zero) ?_
    hq hqw hB hBA
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root h_diophantine_result.ne_zero,
    (hpres.1.map _).leadingCoeff]
  simp

end bounded_height_framework.gaussian_theta_transformations
