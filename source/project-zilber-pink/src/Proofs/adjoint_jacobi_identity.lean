import Mathlib
import Proofs.lie_algebra_derivation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix
open matrix_degree_bounded (le_pow_base_bound)

section
variable {n : ℕ} (L : structure_alt_jac n) {R : Type} [CommRing R]

theorem ad_additive_frame_derivation_lift (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_subtractive_frame_derivation_lift (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := by
  simp [ad, sub_smul, Finset.sum_sub_distrib]

theorem ad_smul_frame_derivation_lift (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem structure_constant_anticommutator_identity (i j a b : Fin n) :
    ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) =
      ∑ m, ((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R) - ∑ m, ((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R) := by
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [← h']

theorem finsum_triple_swap {M : Type} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → M) :
    ∑ k, ∑ i, ∑ j, F k i j = ∑ i, ∑ j, ∑ k, F k i j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem ad_jacobi_identity_frame_derivation_lift (z x : Fin n → R) :
    ad L R (ad L R z *ᵥ x) = ad L R z * ad L R x - ad L R x * ad L R z := by
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    mulVec, dotProduct, smul_eq_mul]
  have e1 : ∀ m, (∑ i, z i * ((L.c i a m : ℤ) : R)) * (∑ j, x j * ((L.c j m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ m, (∑ j, x j * ((L.c j a m : ℤ) : R)) * (∑ i, z i * ((L.c i m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have g_inverse_lipschitz : ∀ k, (∑ j, (∑ i, z i * ((L.c i k j : ℤ) : R)) * x j) * ((L.c k a b : ℤ) : R) =
      ∑ i, ∑ j, z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R)) := by
    intro k; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2, g_inverse_lipschitz]
  rw [finsum_triple_swap (fun k i j => z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R))),
    finsum_triple_swap (fun m i j => z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R))),
    finsum_triple_swap (fun m i j => z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, structure_constant_anticommutator_identity]
end

section
variable {n : ℕ} (L : structure_alt_jac n)

theorem ad_zero_frame_derivation_lift (R : Type) [CommRing R] : ad L R (0 : Fin n → R) = 0 := by simp [ad]

theorem ad_nilpotent_implies_lie_property (Z : Fin n → ℂ) (h3 : ad L ℂ Z ^ 3 = 0) : Lie.is_good_transform L (Lie.nat_mul_exp_sub_one_le L Z) := by
  unfold Lie.nat_mul_exp_sub_one_le
  set D := ad L ℂ Z with hD
  have d3 : D * (D * D) = 0 := by rw [← h3, pow_succ, pow_two, mul_assoc]
  have h_triple_product_zero : ∀ X : sq_matrix n ℂ, D * (D * (D * X)) = 0 := fun X => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc D D D, d3, zero_mul]
  have d3_trans : D * D * D = 0 := by rw [mul_assoc, d3]
  have boolean_component_weight : ∀ y, ad L ℂ (D *ᵥ y) = D * ad L ℂ y - ad L ℂ y * D := fun y => ad_jacobi_identity_frame_derivation_lift L Z y
  constructor
  · refine ⟨⟨1 + D + (2:ℂ)⁻¹ • D ^ 2, 1 - D + (2:ℂ)⁻¹ • D ^ 2, ?_, ?_⟩, rfl⟩ <;>
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc, d3, h_triple_product_zero, smul_zero, mul_zero, zero_mul, add_zero] <;> module
  · intro x
    have h0 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ x))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, d3_trans, zero_mulVec, ad_zero_frame_derivation_lift]
    have h1 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ (D *ᵥ x)))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, d3_trans, zero_mul, zero_mulVec, ad_zero_frame_derivation_lift]
    rw [boolean_component_weight, boolean_component_weight, boolean_component_weight] at h0
    rw [boolean_component_weight, boolean_component_weight, boolean_component_weight, boolean_component_weight] at h1
    have a3 : D * (D * (ad L ℂ x * D)) = D * (ad L ℂ x * (D * D)) := by
      have e : (3:ℂ) • (D * (ad L ℂ x * (D * D)) - D * (D * (ad L ℂ x * D))) = 0 := by
        rw [← h0]; simp only [mul_sub, sub_mul, mul_assoc, d3, h_triple_product_zero, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact (sub_eq_zero.mp e).symm
    have D4_vec_mul_injective : D * (D * (ad L ℂ x * (D * D))) = 0 := by
      have e : (6:ℂ) • (D * (D * (ad L ℂ x * (D * D)))) = 0 := by
        rw [← h1]; simp only [mul_sub, sub_mul, mul_assoc, d3, h_triple_product_zero, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact e
    have H_satisfies_conditions : (1 + D + (2:ℂ)⁻¹ • D ^ 2) *ᵥ x = x + D *ᵥ x + (2:ℂ)⁻¹ • (D *ᵥ (D *ᵥ x)) := by
      rw [add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
    rw [H_satisfies_conditions, ad_additive_frame_derivation_lift, ad_additive_frame_derivation_lift, ad_smul_frame_derivation_lift, boolean_component_weight, boolean_component_weight, boolean_component_weight]
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_sub, smul_add, mul_assoc, d3, h_triple_product_zero, D4_vec_mul_injective, a3, smul_zero, mul_zero, zero_mul]
    module
end

section
theorem lie_property_of_inverse {N : ℕ} (L : structure_alt_jac N) {R : Type} [CommRing R] (g : sq_matrix N R) (hg : Lie.is_good_transform L g) :
    Lie.is_good_transform L g⁻¹ := by
  obtain ⟨hu, hc⟩ := hg
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hu
  have e : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu, fun x => ?_⟩
  have h1 := hc (g⁻¹ *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at h1
  calc g⁻¹ * ad L R x = g⁻¹ * (ad L R x * g) * g⁻¹ := by simp only [mul_assoc, e, mul_one]
    _ = g⁻¹ * (g * ad L R (g⁻¹ *ᵥ x)) * g⁻¹ := by rw [h1]
    _ = ad L R (g⁻¹ *ᵥ x) * g⁻¹ := by simp only [← mul_assoc, e', one_mul]

theorem element_in_top_subring_of_complex (m : ℕ) : algebraic_group_decomposition.base_change_data m (⊤ : Subring ℂ) :=
  ⟨((m.factorial : ℂ))⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m)⟩

theorem finite_decomposition_of_lie_elements (hR : algebraic_group_decomposition.definable_lattice_transfer) (hA : algebraic_group_decomposition.structural_axioms) {N l : ℕ} (H : frobenius_lift_framework.graded_structure N l) (hs : algebraic_group_decomposition.Std H) :
    ∃ S : Finset (sq_matrix N ℚ), ∀ g : sq_matrix N ℂ, Lie.is_good_transform H.L g → ∃ δ ∈ S, ∃ k ∈ algebraic_group_decomposition.G H ⊤ ⊤, g = k * le_pow_base_bound δ := by
  classical
  obtain ⟨c, -, hc⟩ := hR N l H hs
  obtain ⟨c', -, hc'⟩ := hA N l H hs
  obtain ⟨𝒟, -, h_lambda_decay⟩ := hc' ⊤
  refine ⟨𝒟.image fun δ => ((c'.factorial : ℚ)) • (δ.map (Int.cast : ℤ → ℚ))⁻¹, fun g hg => ?_⟩
  obtain ⟨δ, ⟨hδ, k, hk, e⟩, -⟩ := (h_lambda_decay ℂ (element_in_top_subring_of_complex c') g⁻¹).mp (lie_property_of_inverse H.L g hg)
  obtain ⟨hKG, hG, -⟩ := hc ⊤ ℂ ⊤ (element_in_top_subring_of_complex c)
  rw [hKG] at hk
  obtain ⟨-, -, k', hk', hkk'⟩ := hG k hk
  have h_le_k : k' * k = 1 := mul_eq_one_comm.mp hkk'
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg.1
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  set h_main_bound_3 : sq_matrix N ℚ := δ.map (Int.cast : ℤ → ℚ) with delta_g_bound
  have hC : h_main_bound_3.map (Rat.cast : ℚ → ℂ) = δ.map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [delta_g_bound]
  set f : ℂ := (c'.factorial : ℂ) with hf
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rw [hf]; exact_mod_cast Nat.factorial_ne_zero c'
  have hB : δ.map (Int.cast : ℤ → ℂ) * (k * g) = f • 1 := by
    rw [← mul_assoc, ← e, smul_mul_assoc, e']
  have h_det_map : (δ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ rational_in_zmultiples_implies_zero this.symm
  have h_det_ne_zero_2 : IsUnit h_main_bound_3.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => h_det_map ?_
    have hm := RingHom.map_det (Rat.castHom ℂ) h_main_bound_3
    rw [RingHom.mapMatrix_apply, Rat.coe_castHom, hC] at hm
    rw [← hm, h0, Rat.cast_zero]
  refine ⟨(c'.factorial : ℚ) • h_main_bound_3⁻¹, Finset.mem_image.mpr ⟨δ, hδ, rfl⟩, k', hk', ?_⟩
  have hq : le_pow_base_bound ((c'.factorial : ℚ) • h_main_bound_3⁻¹) = k * g := by
    have hu : IsUnit (δ.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr h_det_map
    have h2 : δ.map (Int.cast : ℤ → ℂ) * le_pow_base_bound ((c'.factorial : ℚ) • h_main_bound_3⁻¹) = f • 1 := by
      have : le_pow_base_bound ((c'.factorial : ℚ) • h_main_bound_3⁻¹) = f • (h_main_bound_3⁻¹).map (Rat.cast : ℚ → ℂ) := by
        ext i j; simp [le_pow_base_bound, hf]
      have hmul : (h_main_bound_3 * h_main_bound_3⁻¹).map (Rat.castHom ℂ) = h_main_bound_3.map (Rat.castHom ℂ) * (h_main_bound_3⁻¹).map (Rat.castHom ℂ) :=
        Matrix.map_mul
      rw [Matrix.mul_nonsing_inv _ h_det_ne_zero_2, Matrix.map_one _ (map_zero _) (map_one _)] at hmul
      simp only [Rat.coe_castHom] at hmul
      rw [this, mul_smul_comm, ← hC, ← hmul]
    calc le_pow_base_bound ((c'.factorial : ℚ) • h_main_bound_3⁻¹) = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * le_pow_base_bound ((c'.factorial : ℚ) • h_main_bound_3⁻¹)) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * (k * g)) := by rw [h2, hB]
      _ = k * g := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [hq, ← mul_assoc, h_le_k, one_mul]
end

section
variable {N l : ℕ} (H : frobenius_lift_framework.graded_structure N l) {R : Type} [CommRing R] (μ : Fin l → ℤ)

def weight_compatible_matrix (g : sq_matrix N R) : Prop := ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ

variable {H μ}

theorem weight_compatible_mul {g h : sq_matrix N R} (hg : weight_compatible_matrix H μ g) (hh : weight_compatible_matrix H μ h) : weight_compatible_matrix H μ (g * h) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk), hh k j (right_ne_zero_of_mul hk)]

theorem weight_compatible_add {g h : sq_matrix N R} (hg : weight_compatible_matrix H μ g) (hh : weight_compatible_matrix H μ h) : weight_compatible_matrix H μ (g + h) := by
  intro i j hij
  by_cases hgij : g i j = 0
  · exact hh i j (by simpa [hgij] using hij)
  · exact hg i j hgij

theorem weight_compatible_smul (a : R) {g : sq_matrix N R} (hg : weight_compatible_matrix H μ g) : weight_compatible_matrix H μ (a • g) := by
  intro i j hij
  exact hg i j (right_ne_zero_of_mul (by simpa using hij))

theorem diagonal_weight_compatible (d : Fin N → R) : weight_compatible_matrix H μ (diagonal d) := by
  intro i j hij
  by_cases e : i = j
  · rw [e]
  · exact absurd (diagonal_apply_ne d e) hij

theorem identity_weight_compatible : weight_compatible_matrix H μ (1 : sq_matrix N R) := by
  rw [← diagonal_one]; exact diagonal_weight_compatible _

theorem ad_single_formula (L : structure_alt_jac N) (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

theorem ad_zero_weight_compatible (i : Fin N) (hi : H.wt i ⬝ᵥ μ = 0) : weight_compatible_matrix H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [ad_single_formula, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.to_onnf_abbrev i j k hc, add_dotProduct, hi, zero_add]

variable (H μ R) in
def weight_compatible_submonoid : Submonoid (sq_matrix N R) where
  carrier := {g | weight_compatible_matrix H μ g}
  one_mem' := identity_weight_compatible
  mul_mem' := weight_compatible_mul

theorem group_le_weight_compatible_submonoid (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) (A : Subring R) (hΛ : ∀ v ∈ Λ, v ⬝ᵥ μ = 0) :
    algebraic_group_decomposition.G H Λ A ≤ weight_compatible_submonoid H R μ := by
  unfold algebraic_group_decomposition.G algebraic_group_decomposition.T algebraic_group_decomposition.U
  refine sup_le (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro g ⟨ν, u, -, -, rfl⟩
    unfold frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates
    exact diagonal_weight_compatible _
  · rintro g ⟨i, -, h_index, a, -, rfl⟩
    have h0 := ad_zero_weight_compatible (R := R) i (hΛ _ h_index)
    unfold algebraic_group_decomposition.x
    exact weight_compatible_add (weight_compatible_add identity_weight_compatible (weight_compatible_smul _ h0)) (weight_compatible_smul _ (show weight_compatible_matrix H μ (ad H.L R (Pi.single i 1) ^ 2) by rw [pow_two]; exact weight_compatible_mul h0 h0))

theorem group_monotone_in_lattice {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} (h : Λ ≤ Λ') (A : Subring R) : algebraic_group_decomposition.G H Λ A ≤ algebraic_group_decomposition.G H Λ' A := by
  unfold algebraic_group_decomposition.G algebraic_group_decomposition.U
  refine sup_le_sup_left (Submonoid.closure_mono ?_) _
  rintro g ⟨i, h1, h2, def_complement_element⟩
  exact ⟨i, h1, h h2, def_complement_element⟩

theorem filtered_group_membership_decomposition (A : Subring R) (g : sq_matrix N R) (hg : g ∈ algebraic_group_decomposition.G H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) A) :
    g ∈ algebraic_group_decomposition.G H ⊤ A ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := by
  refine ⟨group_monotone_in_lattice le_top A hg, group_le_weight_compatible_submonoid (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) A ?_ hg⟩
  intro v boolean_component_weight
  have := (AddSubgroup.mem_inf.mp boolean_component_weight).2
  simpa using this
end

section
theorem eval_matrix_polynomial_identity {N : ℕ} {k : Type} [CommRing k] (g : sq_matrix N k) (Q : MvPolynomial (Fin N) ℤ) (y : Fin N → k) :
    MvPolynomial.eval y (block_extract_lower_right (Int.castRingHom k) g Q) = MvPolynomial.aeval (g *ᵥ y) Q := by
  unfold block_extract_lower_right
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    simp [mulVec, dotProduct, Matrix.map_apply, map_sum]

theorem matrix_polynomial_invariance_iff {N : ℕ} {k : Type} [Field k] [Infinite k] (g : sq_matrix N k) (Q : MvPolynomial (Fin N) ℤ) :
    block_extract_lower_right (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q ↔
      ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q := by
  have hm : ∀ y, MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom k) Q) = MvPolynomial.aeval y Q := by
    intro y; rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; congr 1
  constructor
  · intro h y
    rw [← eval_matrix_polynomial_identity, h, hm]
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [eval_matrix_polynomial_identity, hm, h]

theorem isIntRing_antitone_in_bound {c c' : ℕ} (h : c ≤ c') {R : Type} [CommRing R] {A : Subring R} (hc : algebraic_group_decomposition.base_change_data c' A) : algebraic_group_decomposition.base_change_data c A := by
  obtain ⟨b, hb, e⟩ := hc
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  refine ⟨b * m, A.mul_mem hb (natCast_mem A m), ?_⟩
  rw [hm, Nat.cast_mul] at e
  rw [← e]; ring

theorem finite_gen_set_with_polynomials (hR : algebraic_group_decomposition.definable_lattice_transfer) (hI : algebraic_group_decomposition.product_in_number_field) {N l : ℕ} (H : frobenius_lift_framework.graded_structure N l) (hs : algebraic_group_decomposition.Std H) :
    ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)), ∀ (k : Type) [Field k] [Infinite k], algebraic_group_decomposition.base_change_data c (⊤ : Subring k) →
      ∀ g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k), Lie.is_good_transform H.L g ∧
        ∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, norm_inv_two_complex_le_one⟩ := hI N l H hs
  obtain ⟨𝒬, valuation_matrix⟩ := norm_inv_two_complex_le_one ⊤
  refine ⟨max c1 c2, 𝒬, fun k _ _ h_theta_param g hg => ?_⟩
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ (isIntRing_antitone_in_bound (le_max_left _ _) h_theta_param)
  refine ⟨(hG g hg).1, fun Q hQ => (matrix_polynomial_invariance_iff g Q).mpr fun y => ?_⟩
  exact (valuation_matrix k (isIntRing_antitone_in_bound (le_max_right _ _) h_theta_param)).1 Q hQ g (hKG ▸ hg) y
end

section
variable {N l : ℕ} {H : frobenius_lift_framework.graded_structure N l} {R : Type} [CommRing R] {μ : Fin l → ℤ}

variable (H μ) in
def strictly_lower_weight (X : sq_matrix N R) : Prop := ∀ i j, X i j ≠ 0 → H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ

theorem zero_is_strictly_lower : strictly_lower_weight H μ (0 : sq_matrix N R) := fun _ _ h => absurd rfl h

theorem strictly_lower_add {X Y : sq_matrix N R} (hX : strictly_lower_weight H μ X) (hY : strictly_lower_weight H μ Y) : strictly_lower_weight H μ (X + Y) := by
  intro i j hij
  by_cases h : X i j = 0
  · exact hY i j (by simpa [h] using hij)
  · exact hX i j h

theorem strictly_lower_smul (a : R) {X : sq_matrix N R} (hX : strictly_lower_weight H μ X) : strictly_lower_weight H μ (a • X) :=
  fun i j hij => hX i j (right_ne_zero_of_mul (by simpa using hij))

theorem strictly_lower_mul {X Y : sq_matrix N R} (hX : strictly_lower_weight H μ X) (hY : strictly_lower_weight H μ Y) : strictly_lower_weight H μ (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (hY k j (right_ne_zero_of_mul hk)).trans (hX i k (left_ne_zero_of_mul hk))

theorem strictly_lower_left_mul_by_upper {g X : sq_matrix N R} (hg : weight_compatible_matrix H μ g) (hX : strictly_lower_weight H μ X) : strictly_lower_weight H μ (g * X) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk)]; exact hX k j (right_ne_zero_of_mul hk)

theorem strictly_lower_right_mul_by_upper {g X : sq_matrix N R} (hX : strictly_lower_weight H μ X) (hg : weight_compatible_matrix H μ g) : strictly_lower_weight H μ (X * g) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [← hg k j (right_ne_zero_of_mul hk)]; exact hX i k (left_ne_zero_of_mul hk)

theorem ad_single_is_strictly_lower (i : Fin N) (hi : 0 < H.wt i ⬝ᵥ μ) : strictly_lower_weight H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [ad_single_formula, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.to_onnf_abbrev i j k hc, add_dotProduct]; linarith

theorem unit_minus_one_strictly_lower (A : Subring R) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) (ν : Fin l → ℤ) (u : sq_matrix N R) (hu : u ∈ algebraic_group_decomposition.p_adic_field_data H Λ A ν) :
    strictly_lower_weight H ν (u - 1) := by
  unfold algebraic_group_decomposition.p_adic_field_data algebraic_group_decomposition.U at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, -, ⟨-, hpos⟩, a, -, rfl⟩ := hx
    have h0 := ad_single_is_strictly_lower (R := R) (μ := ν) (H := H) i hpos
    unfold algebraic_group_decomposition.x
    rw [show ∀ (X : sq_matrix N R) (b : R), 1 + a • X + b • X ^ 2 - 1 = a • X + b • (X * X) from
      fun X b => by rw [pow_two]; abel]
    exact strictly_lower_add (strictly_lower_smul _ h0) (strictly_lower_smul _ (strictly_lower_mul h0 h0))
  | one => simpa using (zero_is_strictly_lower : strictly_lower_weight H ν (0 : sq_matrix N R))
  | mul x y _ _ hx hy =>
    rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
    exact strictly_lower_add (strictly_lower_add hx hy) (strictly_lower_mul hx hy)

theorem filtered_element_has_inverse (hx : ∀ i, H.wt i ≠ 0 → ∀ a b : R, algebraic_group_decomposition.x H i a * algebraic_group_decomposition.x H i b = algebraic_group_decomposition.x H i (a + b))
    (A : Subring R) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) (ν : Fin l → ℤ) (u : sq_matrix N R) (hu : u ∈ algebraic_group_decomposition.p_adic_field_data H Λ A ν) :
    ∃ v ∈ algebraic_group_decomposition.p_adic_field_data H Λ A ν, v * u = 1 := by
  unfold algebraic_group_decomposition.p_adic_field_data algebraic_group_decomposition.U at hu ⊢
  induction hu using Submonoid.closure_induction with
  | mem x hx' =>
    obtain ⟨i, hi, hΨ, a, ha, rfl⟩ := hx'
    refine ⟨algebraic_group_decomposition.x H i (-a), Submonoid.subset_closure ⟨i, hi, hΨ, -a, A.neg_mem ha, rfl⟩, ?_⟩
    rw [hx i hi, neg_add_cancel]
    simp [algebraic_group_decomposition.x]
  | one => exact ⟨1, one_mem _, one_mul 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v1, hv1, e1⟩ := hx
    obtain ⟨v2, global_presentation_existence_conjecture_trivial, e2⟩ := hy
    exact ⟨v2 * v1, mul_mem global_presentation_existence_conjecture_trivial hv1, by rw [mul_assoc, ← mul_assoc v1, e1, one_mul, e2]⟩

theorem lead_is_unit_of_unit_det (ν : Fin l → ℤ) (g : sq_matrix N R) (hg : weight_compatible_matrix H ν g) (hu : IsUnit g.det) :
    IsUnit (algebraic_group_decomposition.lead H ν g) := by
  classical
  have e := Matrix.twoBlockTriangular_det g (fun i => 0 ≤ H.wt i ⬝ᵥ ν) (fun i hi j hj => by
    by_contra h
    exact hi (hg i j h ▸ hj))
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem weight_grading_preserves_G (hR : algebraic_group_decomposition.definable_lattice_transfer) (hB : algebraic_group_decomposition.prime_field_extension) (H : frobenius_lift_framework.graded_structure N l) (hs : algebraic_group_decomposition.Std H) :
    ∃ c : ℕ, ∀ (k : Type) [Field k], algebraic_group_decomposition.base_change_data c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : sq_matrix N k),
      g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k) → weight_compatible_matrix H μ g → g ∈ algebraic_group_decomposition.G H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, norm_inv_two_complex_le_one⟩ := hB N l H hs
  refine ⟨max c1 c2, fun k _ h_theta_param μ g hg hgr => ?_⟩
  have commutation_relation_equality_condition := isIntRing_antitone_in_bound (le_max_left _ _) h_theta_param
  have term_iyyhuq := isIntRing_antitone_in_bound (le_max_right _ _) h_theta_param
  obtain ⟨-, wronskian_valuation_bounds, hx1⟩ := hc1 ⊤ k ⊤ commutation_relation_equality_condition
  obtain ⟨-, h_last_component_5, -⟩ := hc1 (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) k ⊤ commutation_relation_equality_condition
  obtain ⟨height_galois_inv, -, g', -, hgg'⟩ := wronskian_valuation_bounds g hg
  have differentiability_of_matrix_determinant : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, h_estimate⟩ := (norm_inv_two_complex_le_one ⊤ k term_iyyhuq μ g height_galois_inv).2 inferInstance hg (lead_is_unit_of_unit_det μ g hgr differentiability_of_matrix_determinant)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, algebraic_group_decomposition.x H i a * algebraic_group_decomposition.x H i b = algebraic_group_decomposition.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, boolean_component_weight, valuation_increase⟩ := filtered_element_has_inverse hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp valuation_increase
  obtain ⟨-, -, m', hm', hmm'⟩ := h_last_component_5 m hm
  have m_mul_one : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have h_weight_compat_2 : weight_compatible_matrix H μ m' := (filtered_group_membership_decomposition ⊤ m' hm').2
  have surj_witness_2 : strictly_lower_weight H (-μ) (u - 1) := unit_minus_one_strictly_lower ⊤ ⊤ (-μ) u hu
  have h_matrix_identity_2 : strictly_lower_weight H μ (v - 1) := unit_minus_one_strictly_lower ⊤ ⊤ μ v boolean_component_weight
  have u_expression : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [h_estimate]; simp only [mul_assoc]
  have poly_nonvanishing : strictly_lower_weight H μ (g * (v - 1) * m') := strictly_lower_right_mul_by_upper (strictly_lower_left_mul_by_upper hgr h_matrix_identity_2) h_weight_compat_2
  have e : u = g * m' + g * (v - 1) * m' := by rw [u_expression]; noncomm_ring
  have hg' : weight_compatible_matrix H μ (g * m') := weight_compatible_mul hgr h_weight_compat_2
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := surj_witness_2 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := poly_nonvanishing i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, m_mul_one, mul_one]
  rw [this]; exact hm
end

def alg_closed_G_characterization : Prop := ∀ N l (H : frobenius_lift_framework.graded_structure N l), algebraic_group_decomposition.Std H → ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k],
  algebraic_group_decomposition.base_change_data c (⊤ : Subring k) → ∀ ψ : sq_matrix N k, Lie.is_good_transform H.L ψ → (∀ y, algebraic_group_decomposition.cartan_involution_structure H y → ψ *ᵥ y = y) → ψ ∈ algebraic_group_decomposition.G H ⊤ ⊤

section
variable {N l : ℕ} {H : frobenius_lift_framework.graded_structure N l}

theorem Lie_condition_mul {R : Type} [CommRing R] {g h : sq_matrix N R} (hg : Lie.is_good_transform H.L g) (hh : Lie.is_good_transform H.L h) :
    Lie.is_good_transform H.L (g * h) := by
  refine ⟨hg.1.mul hh.1, fun x => ?_⟩
  rw [mul_assoc, hh.2 x, ← mul_assoc, hg.2 (h *ᵥ x), mulVec_mulVec, mul_assoc]

theorem weight_vector_dot_one_zero_implies_zero (hs : algebraic_group_decomposition.Std H) (i : Fin N) (h : H.wt i ⬝ᵥ 1 = 0) : H.wt i = 0 := by
  have hsum : ∑ k, H.wt i k = 0 := by simpa [dotProduct] using h
  rcases hs.base.2 i with hp | hn
  · funext k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hsum k (Finset.mem_univ k)
  · funext k
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp hsum k (Finset.mem_univ k)
    simpa using this

theorem matrix_preserves_weight_condition (hs : algebraic_group_decomposition.Std H) {R : Type} [CommRing R] (φ : sq_matrix N R)
    (hφ : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) (y : vec_2 N R) (hy : algebraic_group_decomposition.cartan_involution_structure H y) : algebraic_group_decomposition.cartan_involution_structure H (φ *ᵥ y) := by
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h_rxj_in_o : y j = 0
  · rw [h_rxj_in_o, mul_zero]
  · have w_nonzero : H.wt j = 0 := by by_contra h; exact h_rxj_in_o (hy j h)
    by_cases h_phi_zero_2 : φ i j = 0
    · rw [h_phi_zero_2, zero_mul]
    · exact absurd (weight_vector_dot_one_zero_implies_zero hs i     (by rw [hφ i j h_phi_zero_2, w_nonzero, zero_dotProduct])) hi

theorem torus_element_acting_trivially {R : Type} [CommRing R] (A : Subring R) (t : sq_matrix N R) (ht : t ∈ algebraic_group_decomposition.T H A) (y : vec_2 N R)
    (hy : algebraic_group_decomposition.cartan_involution_structure H y) : t *ᵥ y = y := by
  unfold algebraic_group_decomposition.T at ht
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨ν, u, -, -, rfl⟩ := hx
    funext i
    unfold frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates
    rw [mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [hi, zero_dotProduct, zpow_zero, Units.val_one, one_mul]
    · rw [hy i hi, mul_zero]
  | one => exact one_mulVec y
  | mul x x' _ _ hx hx' => rw [← mulVec_mulVec, hx', hx]

theorem existence_of_defining_polynomials_for_group (hR : algebraic_group_decomposition.definable_lattice_transfer) (hA : algebraic_group_decomposition.structural_axioms) (hI : algebraic_group_decomposition.product_in_number_field) (log_height_bound_10 : algebraic_group_decomposition.Weyl_group_bounded_transversal) (hF : alg_closed_G_characterization)
    (H : frobenius_lift_framework.graded_structure N l) (hs : algebraic_group_decomposition.Std H) : ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)),
      ∀ (k : Type) [Field k] [IsAlgClosed k], algebraic_group_decomposition.base_change_data c (⊤ : Subring k) → ∀ g : sq_matrix N k,
        (g ∈ algebraic_group_decomposition.G H ⊤ ⊤ ↔ Lie.is_good_transform H.L g ∧ ∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, norm_inv_two_complex_le_one⟩ := hA N l H hs
  obtain ⟨abs_le_one_cases, -, hc3⟩ := hI N l H hs
  obtain ⟨main_result_step_three, -, h_c_sq_bound⟩ := log_height_bound_10 N l H hs
  obtain ⟨linear_bound_coefficient, h_applied_10⟩ := hF N l H hs
  obtain ⟨𝒟, h_norm_bound_6, h_lambda_decay⟩ := norm_inv_two_complex_le_one ⊤
  obtain ⟨𝒬, valuation_matrix⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max abs_le_one_cases main_result_step_three)) linear_bound_coefficient, 𝒬, fun k _ _ h_theta_param g => ?_⟩
  have commutation_relation_equality_condition : algebraic_group_decomposition.base_change_data c1 (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  have term_iyyhuq : algebraic_group_decomposition.base_change_data c2 (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  have encoding_structure_2 : algebraic_group_decomposition.base_change_data abs_le_one_cases (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  have encoding_structure : algebraic_group_decomposition.base_change_data main_result_step_three (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  have ad_polynomial_vanishes : algebraic_group_decomposition.base_change_data linear_bound_coefficient (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ commutation_relation_equality_condition
  obtain ⟨h_rat_in_o, h_sign_map⟩ := valuation_matrix k encoding_structure_2
  have term_osxqzu : ∀ h ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => h_rat_in_o Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (matrix_polynomial_invariance_iff g Q).mpr (term_osxqzu g hg Q hQ)⟩
  rintro ⟨height_galois_inv, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (matrix_polynomial_invariance_iff g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, ceil_t_pow, degree_le_x, e⟩, -⟩ := (h_lambda_decay k term_iyyhuq g).mp height_galois_inv
  rw [hKG] at degree_le_x
  obtain ⟨-, -, nonneg_kk, hkk', ceil_t_pow_result⟩ := hG ceil_t_pow degree_le_x
  have h_le_k : nonneg_kk * ceil_t_pow = 1 := mul_eq_one_comm.mp ceil_t_pow_result
  set φ := g * nonneg_kk with hφ
  have hφg : φ * ceil_t_pow = g := by rw [hφ, mul_assoc, h_le_k, mul_one]
  have h_lie_descent : Lie.is_good_transform H.L φ := Lie_condition_mul height_galois_inv (hG nonneg_kk hkk').1
  have phi_property_2 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q h_witness_exists_2 y
    rw [hφ, ← mulVec_mulVec, hQ' Q h_witness_exists_2, term_osxqzu nonneg_kk hkk' Q h_witness_exists_2]
  obtain ⟨b, -, hb⟩ := term_iyyhuq
  have h_phi_ne_zero_2 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, ceil_t_pow_result, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have h_wt_dot_eq : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [h_phi_ne_zero_2] at hij
    refine h_norm_bound_6 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, h_n_exists, h_up_result⟩ := (h_c_sq_bound ⊤ k encoding_structure).2.2
  have existence_special_eigenvector : ∀ y, algebraic_group_decomposition.cartan_involution_structure H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, h_eval_eq_one, hw⟩ := h_sign_map y (φ *ᵥ y) hy (matrix_preserves_weight_condition hs φ h_wt_dot_eq y hy) fun P hP => (phi_property_2 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := h_up_result w h_eval_eq_one
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, torus_element_acting_trivially ⊤ t ht y hy]⟩
  set P : sq_matrix N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, algebraic_group_decomposition.cartan_involution_structure H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have h_deriv_approx : ∀ y, algebraic_group_decomposition.cartan_involution_structure H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, h_w_exists_3⟩ : ∃ w ∈ 𝒩, ∀ y, algebraic_group_decomposition.cartan_involution_structure H y → φ *ᵥ y = w *ᵥ y := by
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, y_ne_zero⟩ := kernel_nonzero w.1 w.2
      apply y_ne_zero
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, h_deriv_approx y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := existence_special_eigenvector (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have h_mem_decomp : w₀ ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k) := (h_n_exists hw₀).1
  obtain ⟨h_first_component_3, -, w₀', h_fifth_component, h_galois_result_2⟩ := hG w₀ h_mem_decomp
  have h_mul_eq_one_3 : w₀' * w₀ = 1 := mul_eq_one_comm.mp h_galois_result_2
  have hψ : w₀' * φ ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k) := by
    refine h_applied_10 k ad_polynomial_vanishes (w₀' * φ) (Lie_condition_mul (hG w₀' h_fifth_component).1 h_lie_descent) fun y hy => ?_
    rw [← mulVec_mulVec, h_w_exists_3 y hy, mulVec_mulVec, h_mul_eq_one_3, one_mulVec]
  have : g = w₀ * (w₀' * φ) * ceil_t_pow := by rw [← mul_assoc, h_galois_result_2, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem h_mem_decomp hψ) degree_le_x
end

section
variable {N l : ℕ}

theorem aeval_eval_commute_frame_derivation_lift (Q : MvPolynomial (Fin N) ℤ) (v : Fin N → Polynomial ℂ) (t : ℂ) :
    (MvPolynomial.aeval v Q).eval t = MvPolynomial.aeval (fun i => (v i).eval t) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

theorem ad_cubed_zero_implies_group_membership (hR : algebraic_group_decomposition.definable_lattice_transfer) (hA : algebraic_group_decomposition.structural_axioms) (hI : algebraic_group_decomposition.product_in_number_field) (log_height_bound_10 : algebraic_group_decomposition.Weyl_group_bounded_transversal) (hF : alg_closed_G_characterization)
    (H : frobenius_lift_framework.graded_structure N l) (hs : algebraic_group_decomposition.Std H) : ∀ Z : vec_2 N ℂ, ad H.L ℂ Z ^ 3 = 0 → Lie.nat_mul_exp_sub_one_le H.L Z ∈ algebraic_group_decomposition.G H ⊤ ⊤ := by
  classical
  obtain ⟨c, 𝒬, hsep⟩ := existence_of_defining_polynomials_for_group hR hA hI log_height_bound_10 hF H hs
  obtain ⟨S, hS⟩ := finite_decomposition_of_lie_elements hR hA H hs
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  have hiff := hsep ℂ (element_in_top_subring_of_complex c)
  refine (hiff _).mpr ⟨ad_nilpotent_implies_lie_property H.L Z one_point_weighted_sum_probabilistic_independence_bounds, fun Q hQ => (matrix_polynomial_invariance_iff _ Q).mpr fun y => ?_⟩
  have term_osxqzu : ∀ h ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh y => (matrix_polynomial_invariance_iff h Q).mp (((hiff h).mp hh).2 Q hQ) y
  set D := ad H.L ℂ Z with hD
  set v : Fin N → Polynomial ℂ := fun i => Polynomial.C (y i) + Polynomial.X * Polynomial.C ((D *ᵥ y) i) +
    Polynomial.X ^ 2 * Polynomial.C ((2:ℂ)⁻¹ * ((D * D) *ᵥ y) i) with boolean_component_weight
  set F := MvPolynomial.aeval v Q with h_theta_zero_linear
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ t : ℂ, F.eval t = MvPolynomial.aeval (Lie.nat_mul_exp_sub_one_le H.L (t • Z) *ᵥ y) Q := by
    intro t
    rw [h_theta_zero_linear, aeval_eval_commute_frame_derivation_lift]
    refine congrArg (fun w => MvPolynomial.aeval w Q) (funext fun i => ?_)
    simp only [boolean_component_weight, Lie.nat_mul_exp_sub_one_le, ad_smul_frame_derivation_lift, smul_pow, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, pow_two, smul_smul, smul_mul_assoc, mul_smul_comm, ← hD]
    ring
  have complex_sign_to_zmod2 : ∀ t : ℂ, F.eval t ∈ S.image fun δ => MvPolynomial.aeval (le_pow_base_bound δ *ᵥ y) Q := by
    intro t
    have height_galois_inv : Lie.is_good_transform H.L (Lie.nat_mul_exp_sub_one_le H.L (t • Z)) :=
      ad_nilpotent_implies_lie_property H.L (t • Z) (by rw [ad_smul_frame_derivation_lift, smul_pow, one_point_weighted_sum_probabilistic_independence_bounds, smul_zero])
    obtain ⟨δ, hδ, ceil_t_pow, degree_le_x, e⟩ := hS _ height_galois_inv
    rw [homogeneous_form_eval_diophantine_approximation_main_2, e, ← mulVec_mulVec, term_osxqzu ceil_t_pow degree_le_x]
    exact Finset.mem_image_of_mem _ hδ
  have H_product_rule : ∏ s ∈ S.image (fun δ => MvPolynomial.aeval (le_pow_base_bound δ *ᵥ y) Q), (F - Polynomial.C s) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert Set.infinite_univ (α := ℂ)
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    exact Finset.prod_eq_zero (complex_sign_to_zmod2 t) (sub_self _)
  obtain ⟨s, -, hs0⟩ := Finset.prod_eq_zero_iff.mp H_product_rule
  have hFc : F = Polynomial.C s := sub_eq_zero.mp hs0
  have h1 := homogeneous_form_eval_diophantine_approximation_main_2 1
  have h0 := homogeneous_form_eval_diophantine_approximation_main_2 0
  rw [one_smul] at h1
  have e0 : Lie.nat_mul_exp_sub_one_le H.L ((0 : ℂ) • Z) = 1 := by
    simp [Lie.nat_mul_exp_sub_one_le, ad_zero_frame_derivation_lift]
  rw [e0, one_mulVec] at h0
  rw [← h1, ← h0, hFc, Polynomial.eval_C, Polynomial.eval_C]

theorem standard_implies_polynomial_bound (hR : algebraic_group_decomposition.definable_lattice_transfer) (hB : algebraic_group_decomposition.prime_field_extension) (log_height_bound_10 : algebraic_group_decomposition.Weyl_group_bounded_transversal) (hA : algebraic_group_decomposition.structural_axioms) (hI : algebraic_group_decomposition.product_in_number_field) (hF : alg_closed_G_characterization) :
    standard_implies_polys := by
  intro N l H hs
  obtain ⟨c, 𝒬, hsep⟩ := existence_of_defining_polynomials_for_group hR hA hI log_height_bound_10 hF H hs
  obtain ⟨c', h_main_hypothesis⟩ := weight_grading_preserves_G hR hB H hs
  obtain ⟨S, hS⟩ := finite_decomposition_of_lie_elements hR hA H hs
  refine ⟨𝒬, ⟨max c c', fun k _ _ h_theta_param g => ⟨hsep k (isIntRing_antitone_in_bound (le_max_left _ _) h_theta_param) g, fun μ =>
    ⟨fun h => filtered_group_membership_decomposition ⊤ g h, fun h => h_main_hypothesis k (isIntRing_antitone_in_bound (le_max_right _ _) h_theta_param) μ g h.1 h.2⟩⟩⟩,
    ⟨S, hS⟩, ad_cubed_zero_implies_group_membership hR hA hI log_height_bound_10 hF H hs⟩
end

end almost_complex_lattice_automorphic.evaluation_subspace
