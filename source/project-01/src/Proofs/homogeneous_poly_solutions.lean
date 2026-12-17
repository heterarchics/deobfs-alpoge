import Proofs.antisym_commutator_jacobian
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace height_chain_conjectures.frame_data_structures
open MvPolynomial hiding funext
open IntermediateField Matrix reduction_valuation_roth
noncomputable section

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
omit [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] in
theorem homogeneous_component_of_homogeneous {P : MvPolynomial ι k} {n : ℕ} (h : P.IsHomogeneous n) : homogeneousComponent n P = P :=
  (homogeneousComponent_of_mem ((mem_homogeneousSubmodule n P).2 h)).trans (if_pos rfl)
omit [IsAlgClosed k] [CharZero k] [DecidableEq ι] in
theorem decompose_homogeneous_matrix_step {n : ℕ} (h : homogeneous_injective_system (n + 1) F) (B w : Matrix ι ι (MvPolynomial ι k)) (c : k) (cayley_transform_cayley_transform_exponential : w ∈ permutation_coding_structure X)
    (hB : ∀ i j, (B i j).IsHomogeneous ((n + 1) * 2)) (e : w.map (bind₁ F) = B + c • (valuation_ratio_of_bases F * w * (valuation_ratio_of_bases F)ᵀ)) :
    ∃ w : Matrix ι ι (MvPolynomial ι k), (∀ i j, (w i j).IsHomogeneous 2) ∧ w ∈ permutation_coding_structure X ∧
      w.map (bind₁ F) = B + c • (valuation_ratio_of_bases F * w * (valuation_ratio_of_bases F)ᵀ) := by
  have J_preserves_adjoint_product : ∀ i j, (valuation_ratio_of_bases F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  refine ⟨of fun i j => homogeneousComponent 2 (w i j), fun i j => homogeneousComponent_isHomogeneous _ _,
    ⟨fun i j => ?_, fun i j l => ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, of_apply, cayley_transform_cayley_transform_exponential.1 i j, map_neg]
  · have : homogeneousComponent (1 + 2) (X i * w j l + X l * w i j) = homogeneousComponent (1 + 2) (X j * w i l) := by
      rw [cayley_transform_cayley_transform_exponential.2 i j l]
    rw [map_add, homogeneous_component_rename_mul_pow (isHomogeneous_X k i), homogeneous_component_rename_mul_pow (isHomogeneous_X k l), homogeneous_component_rename_mul_pow (isHomogeneous_X k j)] at this
    exact this
  · have e1 : bind₁ F (w i j) = _ := (congrFun₂ e i j).trans (zero_adjoined_range c _ _ _ i j)
    rw [zero_adjoined_range, Matrix.map_apply, of_apply, ← h.poly_norm, e1, map_add, homogeneous_component_of_homogeneous (hB i j), map_smul, map_sum]
    refine congrArg (fun t => B i j + c • t) (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (n + 1) * 2 = n + n + 2 by ring]
    exact homogeneous_component_rename_mul_pow ((J_preserves_adjoint_product i a).mul (J_preserves_adjoint_product j b)) _ 2
omit [IsAlgClosed k] in
theorem homogeneous_degree2_matrix_is_bilinear [Nonempty ι] (w : Matrix ι ι (MvPolynomial ι k)) (one_point_to_flag : ∀ i j, (w i j).IsHomogeneous 2) (cayley_transform_cayley_transform_exponential : w ∈ permutation_coding_structure X) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ w = antisymmetric_commutator X η := by
  have n0 : (Fintype.card ι : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have nat_index_eq : ∀ (a : ι) (u : ι → MvPolynomial ι k), ∑ i, pderiv i (X a * u i) = X a * ∑ i, pderiv i (u i) + u a := fun a u => by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine ⟨fun j => (Fintype.card ι : k)⁻¹ • ∑ i, pderiv i (w i j), fun j => (homogeneousSubmodule ι k 1).smul_mem _
    (Submodule.sum_mem _ fun i _ => (one_point_to_flag i j).pderiv), Matrix.ext fun j l => ?_⟩
  have pair_two_eq_add : ∑ i, pderiv i (X i * w j l) = 2 * w j l + (Fintype.card ι : MvPolynomial ι k) * w j l := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X_self, mul_one, (one_point_to_flag j l).sum_X_mul_pderiv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  have pair_three_eq_mul : ∑ i, pderiv i (X i * w j l) + ∑ i, pderiv i (X l * w i j) = ∑ i, pderiv i (X j * w i l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_add, cayley_transform_cayley_transform_exponential.2 i j l]
  rw [pair_two_eq_add, nat_index_eq l fun i => w i j, nat_index_eq j fun i => w i l] at pair_three_eq_mul
  have pair_four_eq_neg : w l j = -w j l := cayley_transform_cayley_transform_exponential.1 j l
  rw [antisymmetric_commutator_entry, mul_smul_comm, smul_mul_assoc, ← smul_sub, eq_inv_smul_iff₀ n0, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  linear_combination pair_three_eq_mul - pair_four_eq_neg
theorem solve_linear_system_homogeneous [Nontrivial ι] {n : ℕ} (h : homogeneous_injective_system (n + 1) F) (B η : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous (n + 1))
    (h1 : ∀ i, (η i).IsHomogeneous 1) (e : (antisymmetric_commutator X η).map (bind₁ F) = antisymmetric_commutator F (B + valuation_ratio_of_bases F *ᵥ η)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (valuation_ratio_of_bases F *ᵥ η) i = bind₁ F (η i) := by
  have J_preserves_adjoint_product : ∀ i j, (valuation_ratio_of_bases F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  obtain ⟨G, hG⟩ : ∃ G : ι → MvPolynomial ι k, ∀ i, G i = B i + (valuation_ratio_of_bases F *ᵥ η) i - bind₁ F (η i) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ i j, F i * G j = G i * F j := fun i j => by
    have := congrFun₂ e i j
    simp only [Matrix.map_apply, antisymmetric_commutator_entry, map_sub, map_mul, bind₁_X_right, Pi.add_apply] at this
    rw [hG, hG]
    linear_combination -this
  obtain ⟨i, j, nat_log_eval⟩ := exists_pair_ne ι
  have c := h.frobenius_composition (a := X i) (b := X j) ((X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 nat_log_eval))
  rw [bind₁_X_right, bind₁_X_right] at c
  obtain ⟨r, hr⟩ : F i ∣ G i := c.dvd_of_dvd_mul_right ⟨_, (g1 i j).symm⟩
  have transformed_cubic : (G i).IsHomogeneous (n + 1 + 0) := by
    have a1 : ((valuation_ratio_of_bases F *ᵥ η) i).IsHomogeneous (n + 1) :=
      IsHomogeneous.sum Finset.univ (fun l => valuation_ratio_of_bases F i l * η l) _ fun l _ => (J_preserves_adjoint_product i l).mul (h1 l)
    have a2 := (h1 i).aeval F h.hom
    rw [mul_one] at a2
    rw [hG]
    exact ((hB i).add a1).sub a2
  have g2 := homogeneous_component_rename_mul_pow (h.hom i) r 0
  rw [← hr, homogeneous_component_of_homogeneous transformed_cubic, homogeneousComponent_zero] at g2
  have n1 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.two; omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : k, r.coeff 0 = ρ * n := ⟨r.coeff 0 / n, (div_mul_cancel₀ _ n1).symm⟩
  rw [hρ] at g2
  have pair_zero_eq_eq : F i ≠ 0 := by
    have := h.map_ne_zero_2 (X_ne_zero i)
    rwa [bind₁_X_right] at this
  refine ⟨η - ρ • (X : ι → MvPolynomial ι k), fun l => (homogeneousSubmodule ι k 1).sub_mem (h1 l)
    (Submodule.smul_mem _ _ (isHomogeneous_X k l)), fun l => ?_⟩
  have eta2_over_eta3_cubed : G l = C (ρ * n) * F l := mul_left_cancel₀ pair_zero_eq_eq (by rw [g1 i l, g2, mul_assoc])
  rw [hG] at eta2_over_eta3_cubed
  rw [mulVec_sub, mulVec_smul, jacobian_homogeneous_euler h.hom]
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, bind₁_X_right]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one, Nat.cast_succ] at eta2_over_eta3_cubed ⊢
  linear_combination eta2_over_eta3_cubed
theorem homogeneous_injective_system.height_aeval_T [Nontrivial ι] (h : homogeneous_injective_system d F) (B : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous d)
    (w : Matrix ι ι (MvPolynomial ι k)) (cayley_transform_cayley_transform_exponential : w ∈ permutation_coding_structure X) (e : w.map (bind₁ F) = antisymmetric_commutator F B + (d : k)⁻¹ • (valuation_ratio_of_bases F * w * (valuation_ratio_of_bases F)ᵀ)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (valuation_ratio_of_bases F *ᵥ η) i = bind₁ F (η i) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := h.two; omega⟩
  obtain ⟨w, one_point_to_flag, cayley_transform_cayley_transform_exponential, e⟩ := decompose_homogeneous_matrix_step h _ w _ cayley_transform_cayley_transform_exponential (fun i j => by
    rw [mul_two, antisymmetric_commutator_entry]
    exact ((h.hom i).mul (hB j)).sub ((hB i).mul (h.hom j))) e
  obtain ⟨η, h1, rfl⟩ := homogeneous_degree2_matrix_is_bilinear w one_point_to_flag cayley_transform_cayley_transform_exponential
  exact solve_linear_system_homogeneous h B η hB h1 (e.trans (commutator_jacobian_identity n.succ_ne_zero (jacobian_homogeneous_euler h.hom) B η))

end
end height_chain_conjectures.frame_data_structures
