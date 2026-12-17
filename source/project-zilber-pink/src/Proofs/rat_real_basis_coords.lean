import Mathlib
import Proofs.idempotent_filtration_decomposition
import Proofs.adjoint_trace_form
import Proofs.rational_span_subset

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix

section section_main_5
variable {n : ℕ}

def rat_real_basis : Module.Basis (Module.Free.ChooseBasisIndex ℚ ℝ) ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

def coord_to_rat (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : vec_2 n ℝ) : vec_2 n ℚ := fun i => rat_real_basis.repr (z i) k

theorem coord_to_rat_zero (k : Module.Free.ChooseBasisIndex ℚ ℝ) : coord_to_rat k (0 : vec_2 n ℝ) = 0 := by
  funext i; simp [coord_to_rat]

theorem coord_to_rat_neg (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : vec_2 n ℝ) : coord_to_rat k (-z) = -coord_to_rat k z := by
  funext i; simp [coord_to_rat]

theorem coord_to_rat_matrix_mul (k : Module.Free.ChooseBasisIndex ℚ ℝ) (M : sq_matrix n ℚ) (z : vec_2 n ℝ) :
    coord_to_rat k (M.map (Rat.cast : ℚ → ℝ) *ᵥ z) = M *ᵥ coord_to_rat k z := by
  funext i
  simp only [coord_to_rat, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Rat.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem coord_to_rat_mem_span {U : nat_le_mul_class n} {z : vec_2 n ℝ} (hz : z ∈ real_span_lie U) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    coord_to_rat k z ∈ U := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose u hu hcu using fun l => (g l).2
  have e : coord_to_rat k (∑ l, f l • (g l : vec_2 n ℝ)) = ∑ l, (rat_real_basis.repr (f l) k) • u l := by
    funext i
    simp only [coord_to_rat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hcu l]
    simp only [int_to_rat_coe]
    rw [show f l * ((u l i : ℚ) : ℝ) = (u l i) • f l by rw [Rat.smul_def, mul_comm], map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact U.sum_mem fun l _ => U.smul_mem _ (hu l)

theorem mem_span_of_coord {U : nat_le_mul_class n} {z : vec_2 n ℝ} (h : ∀ k, coord_to_rat k z ∈ U) : z ∈ real_span_lie U := by
  classical
  let F := Finset.univ.biUnion fun i => (rat_real_basis.repr (z i)).support
  have hz : z = ∑ k ∈ F, rat_real_basis k • int_to_rat_coe (coord_to_rat k z) := by
    funext i
    have e := rat_real_basis.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (rat_real_basis.repr (z i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (rat_real_basis k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, int_to_rat_coe, coord_to_rat, smul_eq_mul, Rat.smul_def]
    ring
  rw [hz]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h k, rfl⟩)

theorem ad_scalar_cast_commute (L : structure_alt_jac n) (a : vec_2 n ℚ) : ad L ℝ (int_to_rat_coe a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, int_to_rat_coe, Matrix.sum_apply]

theorem ad_coord_mul_compat (L : structure_alt_jac n) (y : vec_2 n ℝ) (a : vec_2 n ℚ) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    coord_to_rat k (ad L ℝ y *ᵥ int_to_rat_coe a) = ad L ℚ (coord_to_rat k y) *ᵥ a := by
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie y (int_to_rat_coe a), ad_scalar_cast_commute, coord_to_rat_neg, coord_to_rat_matrix_mul, ← almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie (coord_to_rat k y) a]

theorem scalar_cast_ne_zero {e : vec_2 n ℚ} (h : e ≠ 0) : int_to_rat_coe e ≠ 0 := fun h0 => h (funext fun i => by
  have := congrFun h0 i; simpa [int_to_rat_coe] using this)

theorem dot_adjoint_cast (L : structure_alt_jac n) (e v : vec_2 n ℚ) :
    int_to_rat_coe e ⬝ᵥ transpose_relation L ℝ *ᵥ int_to_rat_coe v = ((e ⬝ᵥ transpose_relation L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [int_to_rat_coe, dotProduct, Matrix.mulVec, transpose_relation]

theorem rat_vec_int_clear_denom (v : vec_2 n ℚ) : ∃ (d : ℕ) (a : vec_2 n ℤ), 0 < d ∧ cast_vec_int_to_rat a = (d : ℚ) • v := by
  classical
  refine ⟨∏ i, (v i).den, fun i => (((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => (v i).den_pos
  · funext i
    have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h0 : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    show (((((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num : ℤ) : ℚ) = ((∏ j, (v j).den : ℕ) : ℚ) * v i
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0, ← Rat.mul_den_eq_num]
    field_simp

theorem exists_bound_e7_padic_matrix_and_dense_action (V : nat_le_mul_class n) : ∃ B : ℕ, transfer_structure_congruence.bounded_rational_submodule V B := by
  classical
  let bV := Module.finBasis ℚ V
  choose d a hd ha using fun j => rat_vec_int_clear_denom ((bV j : V) : vec_2 n ℚ)
  let B : ℕ := (Finset.univ : Finset (Fin (Module.finrank ℚ V) × Fin n)).sup fun p => (a p.1 p.2).natAbs
  have hB : ∀ j i, |a j i| ≤ (B : ℤ) := fun j i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun p : Fin (Module.finrank ℚ V) × Fin n => (a p.1 p.2).natAbs)
      (Finset.mem_univ (j, i))
  refine ⟨B, fun w hw => ?_⟩
  have hmem : ∀ j, ((bV j : V) : vec_2 n ℚ) ∈
      Submodule.span ℚ {x ∈ V | ∃ a', x = cast_vec_int_to_rat a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} := by
    intro j
    have hcz : cast_vec_int_to_rat (a j) ∈ V := by rw [ha j]; exact V.smul_mem _ (bV j).2
    have opaque_X_property_from_group_data : cast_vec_int_to_rat (a j) ∈ Submodule.span ℚ {x ∈ V | ∃ a', x = cast_vec_int_to_rat a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} :=
      Submodule.subset_span ⟨hcz, a j, rfl, hB j⟩
    have e : ((bV j : V) : vec_2 n ℚ) = ((d j : ℚ))⁻¹ • cast_vec_int_to_rat (a j) := by
      rw [ha j, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hd j).ne'), one_smul]
    rw [e]; exact Submodule.smul_mem _ _ opaque_X_property_from_group_data
  have hw' := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hw'
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
end section_main_5

section section_name_15
variable (D : data_bundle_almost_complex_lattice_automorphic)

def invariant_subspace_intersection (U : nat_le_mul_class D.n) : nat_le_mul_class D.n := ⨅ b ∈ U, U.comap (-(ad D.L ℚ b)).mulVecLin

theorem mem_invariant_subspace_iff {U : nat_le_mul_class D.n} {a : vec_2 D.n ℚ} : a ∈ invariant_subspace_intersection D U ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U := by
  simp only [invariant_subspace_intersection, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact forall₂_congr fun b _ => by rw [← almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie a b]

theorem sub_closure_is_sub {U : nat_le_mul_class D.n} (hU : D.Sub U) : D.Sub (invariant_subspace_intersection D U) := by
  intro a ha a' ha'
  rw [mem_invariant_subspace_iff] at ha ha' ⊢
  intro b hb
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact U.sub_mem (ha _ (ha' b hb)) (ha' _ (ha b hb))

theorem le_closure_x {U : nat_le_mul_class D.n} (hU : D.Sub U) : U ≤ invariant_subspace_intersection D U := fun a ha =>
  (mem_invariant_subspace_iff D).2 fun b hb => hU a ha b hb

theorem mem_annihilator_iff_e7_padic_matrix_and_dense_action {U : nat_le_mul_class D.n} {c : vec_2 D.n ℚ} : c ∈ D.exists_commute U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ c = 0 := by
  simp [data_bundle_almost_complex_lattice_automorphic.exists_commute, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem annihilator_le_closure (U : nat_le_mul_class D.n) : D.exists_commute U ≤ invariant_subspace_intersection D U := fun c hc => (mem_invariant_subspace_iff D).2 fun b hb => by
  rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie c b, (mem_annihilator_iff_e7_padic_matrix_and_dense_action D).1 hc b hb, neg_zero]; exact U.zero_mem

def kernel_ad (t : vec_2 D.n ℚ) : nat_le_mul_class D.n := LinearMap.ker (ad D.L ℚ t).mulVecLin

theorem mem_kernel_ad_iff {t w : vec_2 D.n ℚ} : w ∈ kernel_ad D t ↔ ad D.L ℚ t *ᵥ w = 0 := by
  simp [kernel_ad, Matrix.mulVecLin_apply]

def joint_kernel_e7_padic_matrix_and_dense_action (A : nat_le_mul_class D.n) : nat_le_mul_class D.n := A ⊓ ⨅ c ∈ A, LinearMap.ker (ad D.L ℚ c).mulVecLin

theorem mem_joint_kernel_iff_e7_padic_matrix_and_dense_action {A : nat_le_mul_class D.n} {a : vec_2 D.n ℚ} : a ∈ joint_kernel_e7_padic_matrix_and_dense_action D A ↔ a ∈ A ∧ ∀ c ∈ A, ad D.L ℚ c *ᵥ a = 0 := by
  simp [joint_kernel_e7_padic_matrix_and_dense_action, Submodule.mem_inf, Submodule.mem_iInf, Matrix.mulVecLin_apply]
end section_name_15

section section_start_28
variable {D : data_bundle_almost_complex_lattice_automorphic} (V : nat_le_mul_class D.n)

def quotient_dim : ℕ := Module.finrank ℚ (vec_2 D.n ℚ ⧸ V)
def quotient_basis : Module.Basis (Fin (quotient_dim V)) ℚ (vec_2 D.n ℚ ⧸ V) := Module.finBasis ℚ _
def lift_basis_element_e7_padic_matrix_and_dense_action (j : Fin (quotient_dim V)) : vec_2 D.n ℚ := Classical.choose (Submodule.Quotient.mk_surjective V (quotient_basis V j))
theorem lift_projects_to_basis (j : Fin (quotient_dim V)) : Submodule.Quotient.mk (lift_basis_element_e7_padic_matrix_and_dense_action V j) = quotient_basis V j :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective V (quotient_basis V j))
def quotient_coord_map : vec_2 D.n ℚ →ₗ[ℚ] (Fin (quotient_dim V) → ℚ) := (quotient_basis V).equivFun.toLinearMap ∘ₗ V.mkQ
def quotient_section : (Fin (quotient_dim V) → ℚ) →ₗ[ℚ] vec_2 D.n ℚ :=
  ∑ j, (LinearMap.proj j : (Fin (quotient_dim V) → ℚ) →ₗ[ℚ] ℚ).smulRight (lift_basis_element_e7_padic_matrix_and_dense_action V j)

theorem kernel_coord_map {w : vec_2 D.n ℚ} : quotient_coord_map V w = 0 ↔ w ∈ V := by
  simp only [quotient_coord_map, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem coord_map_section (c : Fin (quotient_dim V) → ℚ) : quotient_coord_map V (quotient_section V c) = c := by
  have : V.mkQ (quotient_section V c) = (quotient_basis V).equivFun.symm c := by
    simp only [quotient_section, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, Submodule.mkQ_apply, lift_projects_to_basis, Module.Basis.equivFun_symm_apply]
  simp only [quotient_coord_map, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
    LinearEquiv.apply_symm_apply]

def ad_matrix_repr (a : vec_2 D.n ℚ) : Matrix (Fin (quotient_dim V)) (Fin (quotient_dim V)) ℚ :=
  LinearMap.toMatrix' (quotient_coord_map V) * ad D.L ℚ a * LinearMap.toMatrix' (quotient_section V)

theorem ad_matrix_vec_mul (a : vec_2 D.n ℚ) (c : Fin (quotient_dim V) → ℚ) :
    ad_matrix_repr V a *ᵥ c = quotient_coord_map V (ad D.L ℚ a *ᵥ quotient_section V c) := by
  simp only [ad_matrix_repr, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

theorem ad_kernel_implies_membership (hS : D.Sub V) {t : vec_2 D.n ℚ} (ht : t ∈ V) (h : (ad_matrix_repr V t).det ≠ 0) {w : vec_2 D.n ℚ}
    (hw : ad D.L ℚ t *ᵥ w = 0) : w ∈ V := by
  have boolean_component_weight : w - quotient_section V (quotient_coord_map V w) ∈ V := (kernel_coord_map V).1 (by rw [map_sub, coord_map_section, sub_self])
  have h1 : ad_matrix_repr V t *ᵥ quotient_coord_map V w = 0 := by
    rw [ad_matrix_vec_mul, kernel_coord_map]
    have e : ad D.L ℚ t *ᵥ quotient_section V (quotient_coord_map V w) = -(ad D.L ℚ t *ᵥ (w - quotient_section V (quotient_coord_map V w))) := by
      rw [Matrix.mulVec_sub, hw, zero_sub, neg_neg]
    rw [e]; exact V.neg_mem (hS t ht _ boolean_component_weight)
  exact (kernel_coord_map V).1 (Matrix.eq_zero_of_mulVec_eq_zero h h1)

theorem ad_preservation_implies_nonsingular {a : vec_2 D.n ℚ} (hc : ∀ w, ad D.L ℚ a *ᵥ w ∈ V → w ∈ V) : (ad_matrix_repr V a).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hermitian_matrix_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [ad_matrix_vec_mul, kernel_coord_map] at hermitian_matrix_eq
  have := (kernel_coord_map V).2 (hc _ hermitian_matrix_eq)
  rw [coord_map_section] at this
  exact hc0 this

def ad_matrix_polynomial : Matrix (Fin (quotient_dim V)) (Fin (quotient_dim V)) (MvPolynomial (Fin D.n) ℚ) :=
  Matrix.map (LinearMap.toMatrix' (quotient_coord_map V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ) *
    ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ) *
    Matrix.map (LinearMap.toMatrix' (quotient_section V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ)

def ad_det_polynomial : MvPolynomial (Fin D.n) ℚ := (ad_matrix_polynomial V).det

theorem ad_det_poly_eval (a : vec_2 D.n ℚ) : MvPolynomial.eval a (ad_det_polynomial V) = (ad_matrix_repr V a).det := by
  have e1 : Matrix.map (Matrix.map (LinearMap.toMatrix' (quotient_coord_map V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (quotient_coord_map V) := by ext i j; simp
  have g_inverse_lipschitz : Matrix.map (Matrix.map (LinearMap.toMatrix' (quotient_section V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (quotient_section V) := by ext i j; simp
  have e2 : Matrix.map (ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = ad D.L ℚ a := by
    ext i j; simp [ad, Matrix.sum_apply]
  rw [ad_det_polynomial, RingHom.map_det, RingHom.mapMatrix_apply, ad_matrix_polynomial, Matrix.map_mul, Matrix.map_mul, e1, e2, g_inverse_lipschitz]
  rfl
end section_start_28

section section_name_4
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem orthogonal_complement_trivial_e7_padic_matrix_and_dense_action_3 {V : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} (hy : y ∈ special_mu_set D.L)
    (h_busemann_retraction : ∀ z ∈ real_span_lie V, ad D.L ℝ y *ᵥ z ∈ real_span_lie V) (e : vec_2 D.n ℚ) (he : e ∈ V)
    (h : ∀ v ∈ V, e ⬝ᵥ transpose_relation D.L ℚ *ᵥ v = 0) : e = 0 := by
  by_contra h0
  let φ : vec_2 D.n ℝ →ₗ[ℝ] ℝ := Matrix.toBilin' (transpose_relation D.L ℝ) (int_to_rat_coe e)
  have hφ : ∀ z, φ z = int_to_rat_coe e ⬝ᵥ transpose_relation D.L ℝ *ᵥ z := fun z => Matrix.toBilin'_apply' _ _ _
  have existence_of_differentiable_determinant_function : real_span_lie V ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨v, boolean_component_weight, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, dot_adjoint_cast, h v boolean_component_weight, Rat.cast_zero])
  have hz : int_to_rat_coe e ∈ real_span_lie V := Submodule.subset_span ⟨e, he, rfl⟩
  have h2 := h_busemann_retraction _ (h_busemann_retraction _ hz)
  have hθ : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ int_to_rat_coe e ∈ real_span_lie V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (real_span_lie V).add_mem hz ((real_span_lie V).smul_mem _ h2)
  have hpos := hy.2.dotProduct_mulVec_pos (scalar_cast_ne_zero h0)
  have h3 : φ ((1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ int_to_rat_coe e) = 0 := existence_of_differentiable_determinant_function hθ
  rw [hφ] at h3
  have hs : star (int_to_rat_coe e) = int_to_rat_coe e := star_trivial _
  rw [hs, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, h3, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem ad_preimage_in_V {V : nat_le_mul_class D.n} (hS : D.Sub V) {y : vec_2 D.n ℝ} (hy : y ∈ special_mu_set D.L)
    (h_busemann_retraction : ∀ z ∈ real_span_lie V, ad D.L ℝ y *ᵥ z ∈ real_span_lie V) {a : vec_2 D.n ℚ} (ha : a ∈ V)
    (hz : ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ V) (w : vec_2 D.n ℚ) (hw : ad D.L ℚ a *ᵥ w ∈ V) : w ∈ V := by
  let B : LinearMap.BilinForm ℚ (vec_2 D.n ℚ) := Matrix.toBilin' (transpose_relation D.L ℚ)
  have hB : ∀ u v, B u v = u ⬝ᵥ transpose_relation D.L ℚ *ᵥ v := fun u v => Matrix.toBilin'_apply' _ u v
  have refl : B.IsRefl := fun u v h => by rw [hB] at h ⊢; rwa [almost_complex_lattice_automorphic.L.dot_product_symmetry]
  have restrict_nondegenerate_x : (B.restrict V).Nondegenerate := by
    refine ⟨fun x hx => Subtype.ext (orthogonal_complement_trivial_e7_padic_matrix_and_dense_action_3 hy h_busemann_retraction x x.2 fun v boolean_component_weight => ?_),
      fun x hx => Subtype.ext (orthogonal_complement_trivial_e7_padic_matrix_and_dense_action_3 hy h_busemann_retraction x x.2 fun v boolean_component_weight => ?_)⟩
    · have := hx ⟨v, boolean_component_weight⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      exact this
    · have := hx ⟨v, boolean_component_weight⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      rw [almost_complex_lattice_automorphic.L.dot_product_symmetry]; exact this
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl restrict_nondegenerate_x
  have hw' : w ∈ V ⊔ B.orthogonal V := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨v, boolean_component_weight, u, hu, rfl⟩ := Submodule.mem_sup.1 hw'
  have hu' : ∀ e ∈ V, e ⬝ᵥ transpose_relation D.L ℚ *ᵥ u = 0 := fun e he => by
    rw [← hB]; exact (LinearMap.BilinForm.mem_orthogonal_iff).1 hu e he
  have h1 : ad D.L ℚ a *ᵥ u ∈ V := by
    have e : ad D.L ℚ a *ᵥ u = ad D.L ℚ a *ᵥ (v + u) - ad D.L ℚ a *ᵥ v := by
      rw [Matrix.mulVec_add, add_sub_cancel_left]
    rw [e]; exact V.sub_mem hw (hS a ha v boolean_component_weight)
  have h2 : ad D.L ℚ a *ᵥ u ∈ B.orthogonal V := (LinearMap.BilinForm.mem_orthogonal_iff).2 fun e he => by
    rw [hB]
    have := almost_complex_lattice_automorphic.L.ad_skew_orthogonality (L := D.L) a e u
    rw [hu' _ (hS a ha e he)] at this
    linarith
  have h3 : ad D.L ℚ a *ᵥ u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨h1, h2⟩
    exact (Submodule.mem_bot ℚ).1 this
  have h4 : u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hz u h3, hu⟩
    exact (Submodule.mem_bot ℚ).1 this
  rw [h4, add_zero]; exact boolean_component_weight
end section_name_4

theorem rational_orthogonal_decomposition_result : refinement_existence := by
  intro D U y hN h_integral
  obtain ⟨h_dist, hUS, hUy⟩ := hN
  obtain ⟨a₀, h_a_zero, ha₀⟩ := h_integral
  have h_moment_condition : D.Sub (invariant_subspace_intersection D U) := sub_closure_is_sub D hUS
  have hUV : U ≤ invariant_subspace_intersection D U := le_closure_x D hUS
  have sym_index_var : ∀ k, coord_to_rat k y ∈ invariant_subspace_intersection D U := fun k => (mem_invariant_subspace_iff D).2 fun b hb => by
    rw [← ad_coord_mul_compat]; exact coord_to_rat_mem_span (hUy b hb) k
  have hyV : y ∈ real_span_lie (invariant_subspace_intersection D U) := mem_span_of_coord sym_index_var
  have ad_d_apply_mem_int_to_zmod_reduction : ∀ a ∈ invariant_subspace_intersection D U, ad D.L ℝ y *ᵥ int_to_rat_coe a ∈ real_span_lie (invariant_subspace_intersection D U) := fun a ha => mem_span_of_coord fun k => by
    rw [ad_coord_mul_compat]; exact h_moment_condition _ (sym_index_var k) _ ha
  have h_busemann_retraction : ∀ z ∈ real_span_lie (invariant_subspace_intersection D U), ad D.L ℝ y *ᵥ z ∈ real_span_lie (invariant_subspace_intersection D U) := fun z hz => by
    have : real_span_lie (invariant_subspace_intersection D U) ≤ (real_span_lie (invariant_subspace_intersection D U)).comap (ad D.L ℝ y).mulVecLin := Submodule.span_le.2 (by
      rintro _ ⟨v, boolean_component_weight, rfl⟩; exact ad_d_apply_mem_int_to_zmod_reduction v boolean_component_weight)
    exact this hz
  have strong_approximation : D.compatible_tau_lie (invariant_subspace_intersection D U) y := ⟨h_dist, h_moment_condition, ad_d_apply_mem_int_to_zmod_reduction⟩
  have y_in_component : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h_dist
  have h_invariant_subspace : a₀ ∈ invariant_subspace_intersection D U := hUV h_a_zero
  have hz₀ : ∀ b, ad D.L ℚ a₀ *ᵥ b = 0 → b ∈ invariant_subspace_intersection D U := fun b hb =>
    sup_le hUV (annihilator_le_closure D U) (ha₀ b hb)
  have differentiability_of_matrix_determinant : (ad_matrix_repr (invariant_subspace_intersection D U) a₀).det ≠ 0 := ad_preservation_implies_nonsingular _ (ad_preimage_in_V h_moment_condition y_in_component h_busemann_retraction h_invariant_subspace hz₀)
  obtain ⟨B, hB⟩ := exists_bound_e7_padic_matrix_and_dense_action (invariant_subspace_intersection D U)
  obtain ⟨c, hc⟩ := almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives.exists_integer_vector_sequence D
  obtain ⟨t, x, h_det_bound_3, h_witt_vector_prop_3, h_bound_61, -⟩ := hc (invariant_subspace_intersection D U) y B (ad_det_polynomial (invariant_subspace_intersection D U)).totalDegree
    (ad_det_polynomial (invariant_subspace_intersection D U)) strong_approximation hB le_rfl ⟨a₀, h_invariant_subspace, by rw [ad_det_poly_eval]; exact differentiability_of_matrix_determinant⟩
  rw [ad_det_poly_eval] at h_bound_61
  obtain ⟨htV, h_witt_vector_prop_3⟩ := h_witt_vector_prop_3
  have h_kernel_le : kernel_ad D (cast_vec_int_to_rat t) ≤ invariant_subspace_intersection D U := fun w hw =>
    ad_kernel_implies_membership _ h_moment_condition htV h_bound_61 ((mem_kernel_ad_iff D).1 hw)
  have h_mem_joint_kernel : cast_vec_int_to_rat t ∈ joint_kernel_e7_padic_matrix_and_dense_action D (kernel_ad D (cast_vec_int_to_rat t)) := (mem_joint_kernel_iff_e7_padic_matrix_and_dense_action D).2 ⟨(mem_kernel_ad_iff D).2 (almost_complex_lattice_automorphic.L.ad_self_zero _),
    fun c hc => by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie c (cast_vec_int_to_rat t), (mem_kernel_ad_iff D).1 hc, neg_zero]⟩
  have h_is_integral_18 : x ∈ real_span_lie (joint_kernel_e7_padic_matrix_and_dense_action D (kernel_ad D (cast_vec_int_to_rat t))) := mem_span_of_coord fun k => (mem_joint_kernel_iff_e7_padic_matrix_and_dense_action D).2
    ⟨(mem_kernel_ad_iff D).2 (by
      rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie (cast_vec_int_to_rat t) (coord_to_rat k x), ← ad_coord_mul_compat, h_witt_vector_prop_3 _ htV (almost_complex_lattice_automorphic.L.ad_self_zero _), coord_to_rat_zero, neg_zero]),
    fun c hc => by
      rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie c (coord_to_rat k x), ← ad_coord_mul_compat, h_witt_vector_prop_3 c (h_kernel_le hc) (by
        rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie c (cast_vec_int_to_rat t), (mem_kernel_ad_iff D).1 hc, neg_zero]), coord_to_rat_zero, neg_zero]⟩
  obtain ⟨T, ⟨hZT, submodule_property, h_card_two⟩, hmax⟩ := (set_has_maximal_iff_noetherian (R := ℚ) (M := vec_2 D.n ℚ)).2
    inferInstance {A : nat_le_mul_class D.n | joint_kernel_e7_padic_matrix_and_dense_action D (kernel_ad D (cast_vec_int_to_rat t)) ≤ A ∧ A ≤ kernel_ad D (cast_vec_int_to_rat t) ∧
      ∀ a ∈ A, ∀ b ∈ A, ad D.L ℚ a *ᵥ b = 0}
    ⟨joint_kernel_e7_padic_matrix_and_dense_action D (kernel_ad D (cast_vec_int_to_rat t)), le_rfl, inf_le_left, fun a ha b hb => by
      rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie a b, ((mem_joint_kernel_iff_e7_padic_matrix_and_dense_action D).1 ha).2 b ((mem_joint_kernel_iff_e7_padic_matrix_and_dense_action D).1 hb).1, neg_zero]⟩
  have center_eq_comap : D.exists_commute T = T := by
    apply le_antisymm
    · intro c hc
      rw [mem_annihilator_iff_e7_padic_matrix_and_dense_action] at hc
      have h_in_kernel_2 : c ∈ kernel_ad D (cast_vec_int_to_rat t) := (mem_kernel_ad_iff D).2 (hc _ (hZT h_mem_joint_kernel))
      by_contra h_case
      refine hmax (T ⊔ Submodule.span ℚ {c}) ⟨le_sup_of_le_left hZT,
        sup_le submodule_property ((Submodule.span_singleton_le_iff_mem _ _).2 h_in_kernel_2), ?_⟩
        (lt_of_le_of_ne le_sup_left fun h => h_case (by
          rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)))
      intro a ha b hb
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hq
      obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hq'
      simp only [almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, h_card_two p hp p' hp', hc p hp, almost_complex_lattice_automorphic.L.ad_self_zero, almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie c p', hc p' hp', neg_zero,
        smul_zero, add_zero]
    · intro a ha; rw [mem_annihilator_iff_e7_padic_matrix_and_dense_action]; exact fun x hx => h_card_two x hx a ha
  refine ⟨invariant_subspace_intersection D U, x, T, ⟨h_dist, h_moment_condition, hyV⟩, fun a ha b hb => (mem_invariant_subspace_iff D).1 ha b hb, h_det_bound_3,
    ⟨h_det_bound_3.1, fun a ha b hb => by rw [h_card_two a ha b hb]; exact T.zero_mem,
      Submodule.span_mono (Set.image_mono (f := int_to_rat_coe) (SetLike.coe_subset_coe.2 hZT)) h_is_integral_18⟩, center_eq_comap, submodule_property.trans h_kernel_le⟩

end almost_complex_lattice_automorphic.E7
