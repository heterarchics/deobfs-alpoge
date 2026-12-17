module
public import Proofs.schwarz_lemma_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

section basis_representation_type
variable {F L : Type} [Field F] [Field L]

private lemma val_coe_eq_phi (z : valuation_data_diophantine_approximation_framework_2 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  simp [valuation_data_diophantine_approximation_framework_2.val]

private lemma val_mul_sum_multiplicative (z : valuation_data_diophantine_approximation_framework_2 L F) {ι : Type} [Fintype ι] (f g : ι → L)
    (hf : ∀ b, f b ∈ z.A) (hg : ∀ b, g b ∈ z.A) :
    (∑ b, f b * g b) ∈ z.A ∧ z.val (∑ b, f b * g b) = ∑ b, z.val (f b) * z.val (g b) := by
  have h : ∑ b, f b * g b = ((∑ b, (⟨f b, hf b⟩ : z.A) * ⟨g b, hg b⟩ : z.A) : L) := by
    simp
  rw [h, val_coe_eq_phi, map_sum]
  refine ⟨SetLike.coe_mem _, Finset.sum_congr rfl fun b _ => ?_⟩
  rw [map_mul, ← val_coe_eq_phi z, ← val_coe_eq_phi z]

private lemma val_matrix_inverse (z : valuation_data_diophantine_approximation_framework_2 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A)
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι L) (hV : ∀ a b, V a b ∈ z.A)
    (det_bound_divisibility : (V.map z.val).det ≠ 0) (a b : ι) :
    V⁻¹ a b ∈ z.A ∧ z.val (V⁻¹ a b) = (V.map z.val)⁻¹ a b := by
  let define_val_composition : Matrix ι ι z.A := Matrix.of fun a b => ⟨V a b, hV a b⟩
  have hVs : V = define_val_composition.map (fun a : z.A => (a : L)) := by ext; rfl
  have hW : V.map z.val = define_val_composition.map z.φ := by
    ext c e
    exact val_coe_eq_phi z ⟨V c e, hV c e⟩
  have h_det_eq_8 : (define_val_composition.map z.φ).det = z.φ define_val_composition.det := (RingHom.map_det z.φ define_val_composition).symm
  have h_adj_map_commute : (define_val_composition.map z.φ).adjugate = define_val_composition.adjugate.map z.φ :=
    (RingHom.map_adjugate z.φ define_val_composition).symm
  have diag_det_is_unit : V.det = (define_val_composition.det : L) := by
    rw [hVs]
    exact (RingHom.map_det z.A.subtype define_val_composition).symm
  have h_adj_map : V.adjugate = define_val_composition.adjugate.map (fun a : z.A => (a : L)) := by
    rw [hVs]
    exact (RingHom.map_adjugate z.A.subtype define_val_composition).symm
  have hd : z.φ define_val_composition.det ≠ 0 := by rwa [hW, h_det_eq_8] at det_bound_divisibility
  have moller_character_formula : (define_val_composition.det : L) ≠ 0 := fun h =>
    hd (by rw [show define_val_composition.det = 0 from Subtype.ext h, map_zero])
  have hmem : (define_val_composition.det : L)⁻¹ ∈ z.A := hinv _ define_val_composition.det.2 (by rwa [val_coe_eq_phi])
  let e : z.A := ⟨(define_val_composition.det : L)⁻¹, hmem⟩
  have he : z.φ e = (z.φ define_val_composition.det)⁻¹ := by
    have h1 : e * define_val_composition.det = 1 := Subtype.ext (by simp [e, moller_character_formula])
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h1, map_one])
  have hentry : V⁻¹ a b = ((e * define_val_composition.adjugate a b : z.A) : L) := by
    rw [Matrix.inv_def, Matrix.smul_apply, diag_det_is_unit, h_adj_map, Matrix.map_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
    rfl
  refine ⟨hentry ▸ SetLike.coe_mem _, ?_⟩
  rw [hentry, val_coe_eq_phi, map_mul, he, hW, Matrix.inv_def, h_det_eq_8, h_adj_map_commute, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']

private def basis_from_matrix_inverse {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) : Basis ι F (ι → F) :=
  Basis.ofEquivFun (LinearEquiv.ofLinearMap (Matrix.toLin' W⁻¹) (Matrix.toLin' W)
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one]))

private lemma basis_from_matrix_col {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (b : ι) : basis_from_matrix_inverse W hW b = fun a => W a b := by
  ext a
  simp [basis_from_matrix_inverse, Basis.coe_ofEquivFun, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma basis_repr_via_inverse {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (u : ι → F) (a : ι) :
    (basis_from_matrix_inverse W hW).repr u a = ∑ b, W⁻¹ a b * u b := by
  simp [basis_from_matrix_inverse, Basis.ofEquivFun_repr_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]

end basis_representation_type

theorem basis_representation_type_holds : basis_representation_type := by
  intro _ F K _ _ _ _ 𝓑 y H q M _ _ P j x z hx hz det_bound_divisibility
  classical
  set W : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type F := Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b)
  let V : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type P.L := Matrix.of fun b c => one_point_coords P (.inr (j c)) b
  have hs : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem ((hx i).2.2 _ (Or.inl rfl)).1 _)
      ((hx i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have discrete_gaussian_lattice : ∀ i b,
      one_point_coords P (.inr i) b ∈ z.A ∧ z.val (one_point_coords P (.inr i) b) = valuation_apply_x (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) (𝓑.s b) (hs i b)
  have hVW : V.map z.val = W := by
    ext b c
    exact (discrete_gaussian_lattice _ _).2
  have hinv := val_matrix_inverse z hz.inv V (fun b c => (discrete_gaussian_lattice _ _).1) (by rwa [hVW])
  rw [hVW] at hinv
  refine ⟨basis_from_matrix_inverse W det_bound_divisibility, fun b => basis_from_matrix_col W det_bound_divisibility b, fun a b => ?_,
    fun a i => ?_⟩
  · refine ⟨(hinv a b).1, ?_⟩
    rw [basis_repr_via_inverse]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hinv a b).2
  · have h := val_mul_sum_multiplicative z (fun b => matrix_entry_inverse P j a b) (fun b => one_point_coords P (.inr i) b)
      (fun b => (hinv a b).1) (fun b => (discrete_gaussian_lattice i b).1)
    refine ⟨h.1, ?_⟩
    rw [matrix_vector_product_heights_valuations_kahler, h.2, basis_repr_via_inverse]
    exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hinv a b).2 (discrete_gaussian_lattice i b).2

end valuation_height_bounds_4.heights_valuations_kahler
