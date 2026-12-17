import Proofs.dual_pair_diagonalization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms Polynomial
open Lie (commutator_x)
open scoped ComplexOrder
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n}
theorem matrix_vecMul_coe_commute {a b : Type} [Fintype b] (K : Type) [Field K] [CharZero K] (p : Matrix a b ℚ) (x : b → ℚ) :
    mod_p_map K p *ᵥ (fun i => (x i : K)) = fun i => ((p *ᵥ x) i : K) := funext fun i => ((Rat.castHom K).map_mulVec p x i).symm
theorem dL_coe_commute (K : Type) [Field K] [CharZero K] : transpose_relation D.L K = mod_p_map K (transpose_relation D.L ℚ) := by ext; simp [transpose_relation]
theorem orthogonality_transfer_integer_matrix_properties {κ : Type} [Fintype κ] {x x' : κ → vec_2 D.n ℝ} (m : ∀ j, x j ∈ real_span_lie U ∧ x' j ∈ real_span_lie U) (e : ∀ a ∈ U,
    ∑ j, (int_to_rat_coe a ⬝ᵥ transpose_relation D.L ℝ *ᵥ x' j) • x j = int_to_rat_coe a ∧ ∑ j, (int_to_rat_coe a ⬝ᵥ transpose_relation D.L ℝ *ᵥ x j) • x' j = int_to_rat_coe a) :
    frobenius_good_structure U (fun j => unit_conjugate (x j)) fun j => unit_conjugate (x' j) := by
  have : ∀ {x x' : κ → vec_2 D.n ℝ}, (∀ a ∈ U, ∑ j, (int_to_rat_coe a ⬝ᵥ transpose_relation D.L ℝ *ᵥ x' j) • x j = int_to_rat_coe a) →
      ∀ a ∈ cons_bit U, ∑ j, (a ⬝ᵥ transpose_relation D.L ℂ *ᵥ unit_conjugate (x' j)) • unit_conjugate (x j) = a := fun {x x'} h a b => by
    have k : ∀ a, (∑ j, ((dotProductBilin ℂ ℂ).flip (transpose_relation D.L ℂ *ᵥ unit_conjugate (x' j))).smulRight (unit_conjugate (x j))) a =
      ∑ j, (a ⬝ᵥ transpose_relation D.L ℂ *ᵥ unit_conjugate (x' j)) • unit_conjugate (x j) := fun a => by simp
    rw [← k]
    refine span_le_iff (W := LinearMap.eqLocus _ LinearMap.id) (fun a b => (k _).trans ?_) b
    conv_rhs => rw [← h a b]
    ext i; simp [complex_set_is_real_embedding, unit_conjugate, dotProduct, mulVec]
  exact ⟨fun j => ⟨maps_into.2 (m j).1, maps_into.2 (m j).2⟩, fun a b => ⟨this (fun a b => (e a b).1) a b, this (fun a b => (e a b).2) a b⟩⟩
theorem dL_adjoint_identity (x z : vec_2 D.n ℝ) : x ⬝ᵥ transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L y *ᵥ z = (left_mult_conjugation D.L y *ᵥ x) ⬝ᵥ transpose_relation D.L ℝ *ᵥ z := by
  simp only [ad_L_action_identity, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, ad_skew_orthogonality, neg_neg]
theorem negative_orbit_decomposition (t : D.compatible_tau_lie U y) : ∃ (k : ℕ) (b : Fin k → vec_2 D.n ℝ), (∀ j, b j ∈ real_span_lie U) ∧
    frobenius_good_structure U (fun j => unit_conjugate (-(left_mult_conjugation D.L y *ᵥ b j))) fun j => unit_conjugate (b j) := by
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (real_span_lie U), ∀ x z, B x z = x.1 ⬝ᵥ transpose_relation D.L ℝ *ᵥ -(left_mult_conjugation D.L y *ᵥ z) :=
    ⟨(Matrix.toBilin' (transpose_relation D.L ℝ * -left_mult_conjugation D.L y)).restrict _, fun x z => (Matrix.toBilin'_apply' _ x.1 z.1).trans (by
      rw [← mulVec_mulVec, neg_mulVec])⟩
  obtain ⟨k, b, h⟩ := exists_beta_in B (fun x z => by rw [hB, hB, mulVec_neg, mulVec_neg, dotProduct_neg, dotProduct_neg, dL_adjoint_identity, dot_product_symmetry])
    fun x n => by rw [hB, mulVec_neg, dotProduct_neg, neg_pos]; exact negative_definiteness_on_X t.1 fun o => n (Subtype.ext o)
  have e : ∀ a ∈ real_span_lie U, ∑ j, (a ⬝ᵥ transpose_relation D.L ℝ *ᵥ -(left_mult_conjugation D.L y *ᵥ b j)) • (b j).1 = a := fun a m => by
    simpa only [h, hB, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨a, m⟩)
  have tt : ∀ x, left_mult_conjugation D.L y *ᵥ left_mult_conjugation D.L y *ᵥ x = x := fun x => by rw [mulVec_mulVec, left_mult_involution (pt_maps_omega_to_X t.1).1, one_mulVec]
  refine ⟨k, fun j => b j, fun j => (b j).2, orthogonality_transfer_integer_matrix_properties (fun j => ⟨neg_mem (ad_L_preserves_subspace t _ (b j).2), (b j).2⟩) fun a m =>
    ⟨?_, e _ (coe_mem_real_span m)⟩⟩
  simpa only [mulVec_sum, mulVec_smul, tt, mulVec_neg, dotProduct_neg, ← dL_adjoint_identity, neg_smul, smul_neg] using
    congrArg (left_mult_conjugation D.L y *ᵥ ·) (e _ (ad_L_preserves_subspace t _ (coe_mem_real_span m)))
structure good_pair_structure_good_pair_approximation (U : nat_le_mul_class D.n) (p k : sq_matrix D.n ℚ) : Prop where
  m : ∀ x, p *ᵥ x ∈ U
  fix : ∀ x ∈ U, p *ᵥ x = x
  ad : ∀ x ∈ U, ∀ z, x ⬝ᵥ transpose_relation D.L ℚ *ᵥ p *ᵥ z = x ⬝ᵥ transpose_relation D.L ℚ *ᵥ z
  inv : transpose_relation D.L ℚ * k = 1
theorem projection_biorthogonality {p k : sq_matrix D.n ℚ} (h : good_pair_structure_good_pair_approximation U p k) :
    frobenius_good_structure U (fun j => unit_conjugate (int_to_rat_coe (p *ᵥ Pi.single j 1))) fun j => unit_conjugate (int_to_rat_coe (p *ᵥ k *ᵥ Pi.single j 1)) := by
  have c : ∀ {x x' : Fin D.n → vec_2 D.n ℚ} {a}, ∑ j, (a ⬝ᵥ transpose_relation D.L ℚ *ᵥ x' j) • x j = a →
      ∑ j, (int_to_rat_coe a ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe (x' j)) • int_to_rat_coe (x j) = int_to_rat_coe a := fun e => by
    conv_rhs => rw [← e]
    ext i; simp [dL_coe_commute ℝ, int_to_rat_coe, dotProduct, mulVec]
  refine orthogonality_transfer_integer_matrix_properties (fun j => ⟨coe_mem_real_span (h.m _), coe_mem_real_span (h.m _)⟩) fun a m => ⟨c ?_, c ?_⟩ <;>
    simp only [h.ad a m, ← mulVec_smul, ← mulVec_sum]
  · simp only [mulVec_mulVec, h.inv, one_mulVec, dotProduct_single_one, ← pi_eq_sum_univ', h.fix a m]
  · simp only [dot_product_symmetry a, single_one_dotProduct, ← pi_eq_sum_univ']
    rw [mulVec_mulVec a, mul_eq_one_comm.1 h.inv, one_mulVec, h.fix a m]
theorem lie_bracket_span_extension {ι : Type} [Fintype ι] {R : vec_2 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {s : Set (vec_2 D.n ℂ)}
    (h : ∀ x ∈ s, ∀ z ∈ s, R (commutator_x D.L ℂ x z) = R x * R z - R z * R x) :
    ∀ x ∈ Submodule.span ℂ s, ∀ z ∈ Submodule.span ℂ s, R (commutator_x D.L ℂ x z) = R x * R z - R z * R x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    exact LinearMap.eqOn_span' (f := R ∘ₗ (ad D.L ℂ x).mulVecLin)
      (g := (LinearMap.mulLeft ℂ (R x) - LinearMap.mulRight ℂ (R x)) ∘ₗ R) (fun z c => h x a z c) b
  | zero => simp [commutator_x, ad_zero_simultaneous_diagonalization_lie]
  | add _ _ _ _ p q =>
    rw [commutator_x] at p q ⊢; rw [ad_additive_adjoint_structure_constants, add_mulVec, map_add, map_add, p, q, add_mul, mul_add]; abel
  | smul c _ _ p =>
    rw [commutator_x] at p ⊢; rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, map_smul, map_smul, p, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : vec_2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
theorem matrix_cast_injective (K : Type) [Field K] [CharZero K] {a b : Type} : Function.Injective (mod_p_map (a := a) (b := b) K) :=
  Matrix.map_injective Rat.cast_injective
theorem X_coe_commute (x : vec_2 D.n ℚ) : block_embed X ℂ (unit_conjugate (int_to_rat_coe x)) = mod_p_map ℂ (X x) := by rw [cast_hom_composition, representation_to_matrix_rational]
theorem lie_bracket_span_complex (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) :
    ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit U, block_embed X ℂ (commutator_x D.L ℂ x z) = block_embed X ℂ x * block_embed X ℂ z - block_embed X ℂ z * block_embed X ℂ x := lie_bracket_span_extension (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← adjoint_action_complex_compat, ad_real_mulVec_coe, X_coe_commute, X_coe_commute, X_coe_commute, r x a z b, ← rat_matrix_det_mul, ← rat_matrix_det_mul]; exact Matrix.map_sub _ Rat.cast_sub _ _)
def C_map_subtype_commutes (n m : ℕ) := n * (c_n_le_D_n m * n.factorial ^ 2 * (c_n_le_D_n n).factorial) * m.factorial
theorem double_ad_action_sum (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.stewart_theorem_identity U y) (d : D.shift_deriv U = U) {a : vec_2 D.n ℝ}
    (a1 : a ∈ real_span_lie U) (a2 : ∀ x ∈ real_span_lie U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {p k : sq_matrix D.n ℚ} (h : good_pair_structure_good_pair_approximation U p k)
    (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) {H : Matrix ι ι ℝ} (hp : H.PosDef)
    (hH : ∀ x ∈ real_span_lie U, (block_embed X ℝ x)ᵀ * H = -(H * block_embed X ℝ (left_mult_conjugation D.L y *ᵥ x))) (Γ : Subring ℚ)
    (u : ∀ a : ℕ, a ≤ C_map_subtype_commutes D.n (Fintype.card ι) → (a : ℚ)⁻¹ ∈ Γ)
    (m : ∀ j, X (p *ᵥ Pi.single j 1) ∈ Γ.matrix ∧ X (p *ᵥ k *ᵥ Pi.single j 1) ∈ Γ.matrix) :
    ∃ π ∈ Γ.matrix, (∀ x ∈ U, X x * π = 0) ∧ ∀ ψ, (∀ x ∈ U, ψ ᵥ* X x = 0) → ψ ᵥ* π = ψ := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, X (p *ᵥ Pi.single j 1) * X (p *ᵥ k *ᵥ Pi.single j 1) := ⟨_, rfl⟩
  have f := projection_biorthogonality h
  have rc := lie_bracket_span_complex r
  have block_extract_lower_right := lie_sub_of_sub t.1.2.1
  have c1 : mod_p_map ℂ C = ∑ j, block_embed X ℂ (unit_conjugate (int_to_rat_coe (p *ᵥ Pi.single j 1))) * block_embed X ℂ (unit_conjugate (int_to_rat_coe (p *ᵥ k *ᵥ Pi.single j 1))) := by
    simp only [hC, X_coe_commute, ← rat_matrix_det_mul]; exact map_sum (Rat.castHom ℂ).mapMatrix _ _
  have root_group_element := X_coe_commute (X := X)
  replace hH : ∀ x ∈ real_span_lie U, (block_embed X ℂ (unit_conjugate x))ᴴ * real_to_complex_matrix_algebra_map_integer_matrix_properties H = real_to_complex_matrix_algebra_map_integer_matrix_properties H * block_embed X ℂ (unit_conjugate (-(left_mult_conjugation D.L y *ᵥ x))) := fun x b => by
    rw [representation_to_matrix_complex, representation_to_matrix_complex, map_neg]
    exact (congrArg (· * _) (hermitian_conjugate_equals_conjugate_transpose (block_embed X ℝ x))).trans (by rw [← map_mul, hH x b, ← mul_neg, map_mul]; rfl)
  replace hp := posdef_preserved_by_transform hp
  generalize block_embed X ℂ = R, real_to_complex_matrix_algebra_map_integer_matrix_properties H = G at rc c1 root_group_element hH hp
  obtain ⟨l, b, bound_iterated, g⟩ := negative_orbit_decomposition t.1
  have c2 : G * mod_p_map ℂ C = ∑ j, (R (unit_conjugate (b j)))ᴴ * G * R (unit_conjugate (b j)) := by
    rw [c1.trans (f.swap_flag g ((LinearMap.mul ℂ _).compl₁₂ R R) (A := id) (B := id) (fun _ a => ⟨a, a⟩) dot_product_symmetry),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hH _ (bound_iterated j), mul_assoc]; rfl
  have abs_le_one_cases : ∀ v, mod_p_map ℂ C *ᵥ v = 0 → ∀ x ∈ cons_bit U, R x *ᵥ v = 0 := fun v z x e => by
    have : ∑ j, star (R (unit_conjugate (b j)) *ᵥ v) ⬝ᵥ G *ᵥ R (unit_conjugate (b j)) *ᵥ v = 0 := by
      simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, ← dotProduct_sum, ← sum_mulVec, ← c2]
      rw [← mulVec_mulVec, z, mulVec_zero, dotProduct_zero]
    have o : ∀ j, R (unit_conjugate (b j)) *ᵥ v = 0 := fun j => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg _).1 this j (Finset.mem_univ _))
    rw [← (g.e x e).2]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, o, smul_zero, Finset.sum_const_zero]
  have main_result_step_three : (mod_p_map ℂ C)ᴴ * G = G * mod_p_map ℂ C := by
    rw [← hp.1.eq, ← conjTranspose_mul, hp.1.eq, c2]
    simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hp.1.eq, mul_assoc]
  have linear_bound_coefficient : ∀ z ∈ cons_bit U, R z * mod_p_map ℂ C = mod_p_map ℂ C * R z := fun z e => by
    have := f.swap_flag f ((LinearMap.mul ℂ _).compl₁₂ R R) (A := commutator_x D.L ℂ z) (B := fun x => -commutator_x D.L ℂ z x)
      (fun x a => ⟨block_extract_lower_right z e x a, neg_mem (block_extract_lower_right z e x a)⟩) fun a b => by rw [commutator_x, commutator_x, ad_skew_orthogonality, neg_dotProduct, dot_product_symmetry]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_neg, rc z e _ (f.m _).1, rc z e _ (f.m _).2, neg_sub, sub_mul,
      mul_sub, mul_assoc, Finset.sum_sub_distrib, sub_left_inj] at this
    simpa only [c1, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this
  have q0 : mod_p_map ℂ (0 : Matrix ι ι ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have col : ∀ {A B w : Matrix ι ι ℚ}, (∀ v, mod_p_map ℂ A *ᵥ v = 0 → mod_p_map ℂ B *ᵥ v = 0) → A * w = 0 → B * w = 0 := fun {A B w} s z =>
    matrix_cast_injective ℂ (ext_of_mulVec_single fun i => by
      rw [rat_matrix_det_mul, ← mulVec_mulVec, s _ (by rw [mulVec_mulVec, ← rat_matrix_det_mul, z, q0, zero_mulVec]), q0, zero_mulVec])
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := inverse_p_less_than_one (x := C) (fun l v v0 e => by
      obtain ⟨P, p1, p2⟩ := existence_of_commuting_projection (Module.End.eigenspace (mod_p_map ℂ C).toLin' l)
      have q := trace_nonneg_from_posdef p1 p2
      simp only [Module.End.mem_eigenspace_iff, toLin'_apply] at p1 p2
      have st : ∀ x, ∀ z ∈ cons_bit U, R x * P * (R z * P) = R x * R z * P := fun x z e => ext_of_mulVec_single fun i => by
        simp only [← mulVec_mulVec]
        rw [p2 _ (by rw [mulVec_mulVec, ← linear_bound_coefficient z e, ← mulVec_mulVec, p1, mulVec_smul])]
      have := trace_divisibility_bound fx t d a1 a2 f (R := LinearMap.mulRight ℂ P ∘ₗ R) fun x a z b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ a, st _ _ b, rc x a z b, sub_mul]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ (f.m _).2, ← Finset.sum_mul, ← c1] at this
      rw [show mod_p_map ℂ C * P = l • P from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p1, smul_mulVec], trace_smul, q] at this
      exact scale_bounded_rational_multiple this (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 ((Submodule.ne_bot_iff _).2
        ⟨v, Module.End.mem_eigenspace_iff.2 e, v0⟩))) (by simpa using Submodule.finrank_le (Module.End.eigenspace (mod_p_map ℂ C).toLin' l)))
    (by positivity) (fun w z => col (A := C * C) (fun v e => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, main_result_step_three, ← mulVec_mulVec, mulVec_mulVec v, ← rat_matrix_det_mul, e]; simp))
      (by rw [mul_assoc, z])) Γ (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  refine ⟨1 - w * C, sub_mem (one_mem _) (mul_mem w_of_EE_identity (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2)),
    fun x e => col (fun v z => root_group_element x ▸ abs_le_one_cases v z _ (maps_into.2 (coe_mem_real_span e))) W_cubed_zero, fun ψ z => ?_⟩
  rw [commute_with_adjoin_element w_of_WEx_identity (by rintro _ rfl; rfl), vecMul_sub, vecMul_one, ← vecMul_vecMul, hC]
  simp only [vecMul_sum, ← vecMul_vecMul, z _ (h.m _), zero_vecMul, Finset.sum_const_zero, sub_zero]

end almost_complex_lattice_automorphic.integer_matrix_properties
