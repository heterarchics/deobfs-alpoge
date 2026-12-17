import Proofs.kernel_determinant_symmetry
import Proofs.witt_determinant_quadratic_form

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ}

def basis_expansion_function (e : Bool) (x : Fin g → ℂ) : extended_index_type_matrix_quadratic_forms_3 g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def weighted_series_sum (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g →
    ℂ) (b : phase_space_pair (Fin g))
    (t : extended_index_type_matrix_quadratic_forms_3 g) : ℂ :=
  ∑' l, basis_expansion_function e (shifted_polynomial_map b l) t * (complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ z)) * term Ω b l)

def block_det_condition (c : ℂ) (B : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧
    Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure surjective_phase_structure (g M : ℕ) where
  left : pair_of_fin_functions (Fin g) M → pair_of_fin_functions (Fin g) M
  right : pair_of_fin_functions (Fin g) M → pair_of_fin_functions (Fin g) M
  phase : doubled_state_space g M → ℂ
  left_surjective : Function.Surjective left
  right_surjective : Function.Surjective right
  root_of_unity_inner_product : ∀ r, phase r ^ (4 * M ^ 2) = 1
  symmetric_approximation_existence : ∀ χ, covering_condition_matrix_quadratic_forms_3 χ → covering_condition_matrix_quadratic_forms_3 (left ∘ χ)

namespace surjective_phase_structure

variable (s : surjective_phase_structure g M)

noncomputable def prodLift_x (P : matrix_vector_pair g) (r : doubled_state_space g M) : extended_index_type_matrix_quadratic_forms_3 g → ℂ :=
  s.phase r • witt_vector_component M P (r.map s.left s.right)

def related_by_block_matrix (c d : ℂ) (P Q : matrix_vector_pair g) : Prop := ∃ B, block_det_condition c B ∧
  ∀ r, witt_vector_component M P r = (if r.isRight then d else c) • s.prodLift_x Q r ᵥ* B

def perm_preserves_agreement_sets (P Q : matrix_vector_pair g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.related_by_block_matrix c d P Q

def bidirectional_relation : Prop :=
  (∀ P, valid_kahler_potential P.1 → ∃ Q, valid_kahler_potential Q.1 ∧ s.perm_preserves_agreement_sets P Q) ∧ ∀ Q, valid_kahler_potential Q.1 →
    ∃ P, valid_kahler_potential P.1 ∧ s.perm_preserves_agreement_sets P Q

end surjective_phase_structure

noncomputable def real_valued_function (P : matrix_vector_pair g) (x : Fin g → ℝ) : ℝ :=
  imaginary_quadratic_form_matrix_quadratic_forms P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure reduced_nonnegative_structure (M : ℕ) (P : matrix_vector_pair g) : Prop where
  reduced : hermite_reduction_conditions P.1
  re_bound : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ real_valued_function P fun i => l i / M

structure bounded_below_structure (M R : ℕ) (P : matrix_vector_pair g) : Prop where
  imaginary_part_bound : imaginary_part_coercivity (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ real_valued_function P fun i => l i / M

noncomputable def construct_lattice_from_symmetric_data (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : matrix_vector_pair g :=
  (scaled_symmetric_matrix M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def sym2_finsupp_zero_or_m_sq (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem map_add_smul_linearity (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    construct_lattice_from_symmetric_data M (ξ + t • v) = construct_lattice_from_symmetric_data M ξ + t • construct_lattice_from_symmetric_data M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change scaled_symmetric_matrix M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [matrix_map_linearity]
    ext i j
    simp only [construct_lattice_from_symmetric_data, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [construct_lattice_from_symmetric_data, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem map_output_is_symmetric (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (construct_lattice_from_symmetric_data M ξ).1.IsSymm := by
  exact (operator_symmetry _).add (isSymm_diagonal _)

private noncomputable def linear_map_from (g M : ℕ) :
    (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] matrix_vector_pair g where
  toFun := construct_lattice_from_symmetric_data M
  map_add' ξ v := by simpa using map_add_smul_linearity ξ v 1
  map_smul' t v := by
    have h0 : construct_lattice_from_symmetric_data M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [construct_lattice_from_symmetric_data, scaled_symmetric_matrix]
    simpa [h0] using map_add_smul_linearity (M := M) 0 v t

private theorem positivity_iff_quadratic_form :
    valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < imaginary_quadratic_form_matrix_quadratic_forms (construct_lattice_from_symmetric_data M ξ).1 x := by
  refine ⟨fun h x hx => by
    simpa [imaginary_quadratic_form_matrix_quadratic_forms] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨map_output_is_symmetric ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [imaginary_quadratic_form_matrix_quadratic_forms] using h x hx
  exact isHermitian_iff_isSymm.2 ((map_output_is_symmetric ξ).map _)

private theorem quadratic_form_shift_formula_matrix_quadratic_forms_3 (t : ℂ) (x : Fin g → ℝ) :
    imaginary_quadratic_form_matrix_quadratic_forms (construct_lattice_from_symmetric_data M fun j => ξ j + t).1 x = imaginary_quadratic_form_matrix_quadratic_forms (construct_lattice_from_symmetric_data M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (construct_lattice_from_symmetric_data M fun j => ξ j + t).1.map Complex.im = (construct_lattice_from_symmetric_data M ξ).1.map Complex.im
    +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [construct_lattice_from_symmetric_data, scaled_symmetric_matrix, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [imaginary_quadratic_form_matrix_quadratic_forms, imaginary_quadratic_form_matrix_quadratic_forms, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem shift_formula_matrix_quadratic_forms_3 (t : ℂ) (x : Fin g → ℝ) :
    real_valued_function (construct_lattice_from_symmetric_data M fun j => ξ j + t) x = real_valued_function (construct_lattice_from_symmetric_data M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [real_valued_function, real_valued_function, quadratic_form_shift_formula_matrix_quadratic_forms_3]
  simp only [construct_lattice_from_symmetric_data, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add,
    Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem map_injective_when_M_nonzero (hM : M ≠ 0) (h : construct_lattice_from_symmetric_data M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 :=
    fun i => by simpa [construct_lattice_from_symmetric_data, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : scaled_symmetric_matrix M (ξ ∘ .inl) = 0 := by simpa [construct_lattice_from_symmetric_data, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (sym2_to_matrix_injective hM h1) j
  · exact h2 i

theorem surjective_onto_symmetric (hM : M ≠ 0) {P : matrix_vector_pair g} (h : P.1.IsSymm) :
    ∃ ξ, construct_lattice_from_symmetric_data M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := surjectivity_of_matrix_map hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [construct_lattice_from_symmetric_data, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη,
    sub_add_cancel]

theorem positivity_set_is_open_matrix_quadratic_forms_3 :
    IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
    imaginary_quadratic_form_matrix_quadratic_forms (construct_lattice_from_symmetric_data M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
      (construct_lattice_from_symmetric_data M z.1).1 :=
      ((linear_map_from g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < imaginary_quadratic_form_matrix_quadratic_forms (construct_lattice_from_symmetric_data M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (positivity_iff_quadratic_form.1 h x (by
        rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine positivity_iff_quadratic_form.2 fun x hx => ?_
  have poly_f : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [imaginary_quadratic_form_matrix_quadratic_forms, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left poly_f).1 ((mul_pos_iff_of_pos_left poly_f).1 h3)

theorem positivity_set_is_preconnected_matrix_quadratic_forms_3 :
    IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => positivity_iff_quadratic_form.2 fun x hx => ?_
  have e : (construct_lattice_from_symmetric_data M (a • ξ + b • η)).1.map Complex.im =
      a • (construct_lattice_from_symmetric_data M ξ).1.map Complex.im + b • (construct_lattice_from_symmetric_data M η).1.map Complex.im := by
    have e1 : construct_lattice_from_symmetric_data M (a • ξ + b • η) = (a : ℂ) • construct_lattice_from_symmetric_data M ξ +
      (b : ℂ) • construct_lattice_from_symmetric_data M η := by
      have := (linear_map_from g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [imaginary_quadratic_form_matrix_quadratic_forms, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (positivity_iff_quadratic_form.1 hξ x hx) (positivity_iff_quadratic_form.1 hη x hx) ha hb
    hab

theorem preimage_of_compact_is_compact_matrix_quadratic_forms_2 (hM : M ≠ 0) {K : Set (matrix_vector_pair g)} (hK : IsCompact K) :
    IsCompact {ξ | construct_lattice_from_symmetric_data M ξ ∈ K} := by
  exact ((linear_map_from g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => map_injective_when_M_nonzero hM h)).isCompact_preimage hK

theorem positivity_preserved_under_upward_shift_matrix_quadratic_forms_3 (h : valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    valid_kahler_potential (construct_lattice_from_symmetric_data M fun j => ξ j + t).1 := by
  refine positivity_iff_quadratic_form.2 fun x hx => ?_
  rw [quadratic_form_shift_formula_matrix_quadratic_forms_3]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (positivity_iff_quadratic_form.1 h x hx) (by positivity)

theorem bounded_below_structure.sign_of_bool {R : ℕ} (hR : R ≠ 0) (h : bounded_below_structure M R (construct_lattice_from_symmetric_data M ξ)) :
    valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine positivity_iff_quadratic_form.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.imaginary_part_bound x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem bounded_below_structure.predicate_doubling {R : ℕ} (hR : R ≠ 0) {P : matrix_vector_pair g} (h : bounded_below_structure M R P) :
    bounded_below_structure M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.imaginary_part_bound x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem bounded_below_structure.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B)
    (h : bounded_below_structure M R (construct_lattice_from_symmetric_data M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : bounded_below_structure M (2 * R) (construct_lattice_from_symmetric_data M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x :=
    fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have half_r_s_eq : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have reduction_coordinate_height_dichotomy := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by
      linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ imaginary_quadratic_form_matrix_quadratic_forms (construct_lattice_from_symmetric_data M ξ).1 x := h.imaginary_part_bound x
    change _ ≤ imaginary_quadratic_form_matrix_quadratic_forms _ x
    rw [quadratic_form_shift_formula_matrix_quadratic_forms_3]
    rw [one_div_mul_eq_div, half_r_s_eq] at h7
    rw [add_zero] at reduction_coordinate_height_dichotomy
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have z_sub_x_ne_zero : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by
        nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have reduction_coordinate_height_dichotomy := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have h_sub_ne_zero : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, half_r_s_eq] at h7
    rw [add_div] at reduction_coordinate_height_dichotomy
    rw [e, shift_formula_matrix_quadratic_forms_3]
    push_cast
    linarith

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g} {s : surjective_phase_structure g M}
    {c d : ℂ}

private theorem option_matrix_det_equals_original (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem surjective_phase_structure.related_by_block_matrix.gen_element_of_index_schanuel_main_existence (h : s.related_by_block_matrix c d P Q) (r : doubled_state_space g M)
    (e : Bool) :
    witt_vector_component M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.prodLift_x Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem surjective_phase_structure.related_by_block_matrix.lead_from_matrix (h : s.related_by_block_matrix c d P Q) (f : Option (Fin g) →
    pair_of_fin_functions (Fin g) M) :
    witt_determinant_matrix_quadratic_forms M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) =>
        s.prodLift_x Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) =>
    witt_vector_component M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.prodLift_x Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.prodLift_x Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [surjective_phase_structure.prodLift_x, witt_vector_component]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply,
      Fintype.sum_option, zero]
  rw [witt_determinant_matrix_quadratic_forms, e, det_smul, det_mul, option_matrix_det_equals_original, mul_pow, mul_pow, hA,
    Fintype.card_option, Fintype.card_fin]
  ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

private theorem symmetric_quadratic_form_additivity (h : Ω.IsSymm) (v x : Fin g → ℝ) :
    imaginary_quadratic_form_matrix_quadratic_forms Ω (v + x) = imaginary_quadratic_form_matrix_quadratic_forms Ω v + 2 * ∑ j, x j * (Ω.map im *ᵥ v) j + imaginary_quadratic_form_matrix_quadratic_forms Ω x := by
  have hs : v ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [imaginary_quadratic_form_matrix_quadratic_forms, mulVec_add, add_dotProduct, dotProduct_add, hs]
  rw [two_mul, dotProduct.eq_1 x (Ω.map im *ᵥ v)]
  ring

private theorem hermite_reduction_conditions.imaginary_part_bound_matrix_quadratic_forms (h : hermite_reduction_conditions Ω) {v : Fin g → ℝ} {r : ℝ} (boolean_component_weight : ∀ i,
    |v i| ≤ r) (j : Fin g) :
    |(Ω.map im *ᵥ v) j| ≤ g ^ 2 * r * (Ω j j).im := by
  rw [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (g * (Ω j j).im * r) fun i _ => ?_).trans_eq ?_)
  · have h₁ : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [abs_mul, map_apply, ← h.symm.apply j i]
    exact mul_le_mul h₁ (boolean_component_weight i) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem exists_power_bracketing {L : ℝ} (hL : 1 ≤ L) (u : Fin g → ℝ) :
    ∃ k ≤ g, ∀ i, L ^ k < u i → L ^ (k + 1) < u i := by
  by_contra! n
  choose f h₁ h₂ using fun k : Fin (g + 1) => n k (Nat.lt_succ_iff.1 k.2)
  have key (k k' : Fin (g + 1)) (e : f k = f k') : k ≤ k' := not_lt.1 fun l =>
    ((h₁ k).trans_le (e ▸ h₂ k')).not_ge (pow_le_pow_right₀ hL l)
  simpa using Fintype.card_le_of_injective f fun k k' e =>
    le_antisymm (key k k' e) (key k' k e.symm)

theorem lattice_approximation_bound_matrix_quadratic_forms (g : ℕ) : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, hermite_reduction_conditions Ω → ∀ u : Fin g → ℝ,
    ∃ n : Fin g → ℤ,
    (∀ i, |u i - n i| ≤ (4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ∧
      (imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => u i - n i) + (∑ i,
        (n i : ℝ) ^ 2) / (4 * (g + 1).factorial) ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω u := by
  let K : ℝ := (g + 1).factorial
  have K₀ : 0 < K := Nat.cast_pos.2 (g + 1).factorial_pos
  have L₁ : 1 ≤ 4 * K * g ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
  intro Ω h u
  obtain ⟨k, hk, hu⟩ := exists_power_bracketing L₁ fun i => |u i|
  have r₁ := one_le_pow₀ (n := k) L₁
  have r₂ := pow_le_pow_right₀ L₁ hk
  simp only [pow_succ _ k] at hu
  generalize (4 * K * g ^ 2 + 1) ^ k = r at hu r₁ r₂
  let n : Fin g → ℤ := fun i => if r < |u i| then ⌊u i⌋ else 0
  have hn (i) : |u i - n i| ≤ r ∧ 4 * K * g ^ 2 * r * |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := by
    simp only [n]
    split_ifs with c
    · have e : |u i - ⌊u i⌋| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one _).le
      have e' := (abs_sub_abs_le_abs_sub _ _).trans e
      refine ⟨e.trans r₁, ?_⟩
      rw [← sq_abs (⌊u i⌋ : ℝ), sq |_|]
      exact mul_le_mul_of_nonneg_right (by linarith [hu i c]) (abs_nonneg _)
    · simpa using c
  refine ⟨n, fun i => (hn i).1.trans r₂, ?_⟩
  have e := symmetric_quadratic_form_additivity h.symm (fun i => u i - n i) fun i => n i
  rw [show ((fun i => u i - n i) + fun i => (n i : ℝ)) = u from funext fun i =>
    sub_add_cancel _ _] at e
  have form : ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ K * imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => n i := h.hermite.form _
  have pair_to_index : ∑ i, (n i : ℝ) ^ 2 ≤ 2 * ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h.half_sum_bounded_by_top i, sq_nonneg (n i : ℝ)]
  have cross : -∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ 4 * K * ∑ j, n j * (Ω.map im *ᵥ fun i =>
    u i - n i) j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := mul_le_mul_of_nonneg_left (h.imaginary_part_bound_matrix_quadratic_forms (fun i => (hn i).1) j)
      (abs_nonneg (n j : ℝ))
    have b := mul_le_mul_of_nonneg_left (hn j).2 (le_trans (by norm_num) (h.half_sum_bounded_by_top j))
    rw [← abs_mul] at a
    have c := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a) (show 0 ≤ 4 * K by positivity)
    linarith
  rw [e, add_assoc, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  change _ ≤ _ * (4 * K)
  linarith

theorem nonzero_discriminant_and_specialization (g : ℕ) : factorial_bound_g g ≠ 0 ∧
    ∀ M ≠ 0, ∀ P : matrix_vector_pair g, reduced_nonnegative_structure M P → bounded_below_structure M (factorial_bound_g g) P := by
  have hρ := lattice_approximation_bound_matrix_quadratic_forms g
  have hR : 8 * ((g + 1).factorial : ℝ) + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2 ≤
    factorial_bound_g g := by
    exact_mod_cast le_rfl
  generalize ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g : ℝ) = ρ at hρ hR
  generalize factorial_bound_g g = R at hR ⊢
  let K : ℝ := (g + 1).factorial
  have K₁ : 1 ≤ K := Nat.one_le_cast.2 (g + 1).factorial_pos
  change 8 * K + _ ≤ _ at hR
  have ρ₀ : 0 ≤ 8 * g * ρ ^ 2 := by positivity
  have R₀ : (0 : ℝ) < R := by linarith
  refine ⟨(Nat.cast_pos.1 R₀).ne', fun M hM P h => ⟨fun x => ?_, fun l => ?_⟩⟩
  · have a := h.reduced.gen_set_at_j x
    have b : 0 ≤ imaginary_quadratic_form_matrix_quadratic_forms P.1 x := h.reduced.symmetric_implies.2.posSemidef.dotProduct_mulVec_nonneg x
    push_cast at a
    rw [one_div, inv_mul_le_iff₀ R₀, dotProduct]
    simp only [← sq]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) b)
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 h.reduced.symmetric_implies.2.isUnit fun i => (P.2 i).im
  have form (x) : real_valued_function P x = imaginary_quadratic_form_matrix_quadratic_forms P.1 (a + x) - imaginary_quadratic_form_matrix_quadratic_forms P.1 a := by
    rw [symmetric_quadratic_form_additivity h.reduced.symm, ha, real_valued_function]
    ring
  have distance_p1X_2L (l : Fin g → ℤ) : ∃ n : Fin g → ℤ, (∀ i, |a i + l i / M - n i| ≤ ρ) ∧
      (∑ i, (n i : ℝ) ^ 2) / (4 * K) ≤ real_valued_function P fun i => l i / M := by
    obtain ⟨n, h₁, h₂⟩ := hρ P.1 h.reduced (a + fun i => (l i : ℝ) / M)
    have h₃ := h.nonneg fun i => l i - M * n i
    rw [form, show (a + fun i => ((l i - M * n i : ℤ) : ℝ) / M) = fun i =>
      (a + fun i => (l i : ℝ) / M) i - n i by
      funext i
      simp only [Pi.add_apply]
      push_cast
      field_simp
      ring] at h₃
    exact ⟨n, h₁, by rw [form]; linarith⟩
  have small (i) : |a i| ≤ ρ := by
    obtain ⟨n, h₁, h₂⟩ := distance_p1X_2L 0
    have z : (n i : ℝ) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (by
        simpa [real_valued_function, imaginary_quadratic_form_matrix_quadratic_forms, dotProduct, div_le_iff₀ (show 0 < 4 * K by positivity)] using h₂)
    simpa [eq_zero_of_pow_eq_zero (le_antisymm z (sq_nonneg _))] using h₁ i
  obtain ⟨n, h₁, h₂⟩ := distance_p1X_2L l
  have sum : ∑ i, ((l i : ℝ) / M) ^ 2 ≤ 2 * ∑ i, (n i : ℝ) ^ 2 + 8 * g * ρ ^ 2 := by
    calc _ ≤ ∑ i, (2 * (n i : ℝ) ^ 2 + 8 * ρ ^ 2) := Finset.sum_le_sum fun i _ => by
          have u := abs_le.1 (h₁ i)
          have v := abs_le.1 (small i)
          have w : ((l i : ℝ) / M - n i) ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          nlinarith [sq_nonneg ((l i : ℝ) / M - 2 * n i)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin,
            nsmul_eq_mul]
          ring
  refine le_trans ?_ h₂
  have n₀ : 0 ≤ (∑ i, (n i : ℝ) ^ 2) / (4 * K) := by positivity
  have n₁ := div_mul_cancel₀ (∑ i, (n i : ℝ) ^ 2) (show 4 * K ≠ 0 by positivity)
  rw [sub_le_iff_le_add, div_le_iff₀ R₀]
  generalize (∑ i, (n i : ℝ) ^ 2) / (4 * K) = q at n₀ n₁
  nlinarith [mul_le_mul_of_nonneg_left (show 8 * K ≤ R by linarith) n₀]

theorem compact_sublevel_set_matrix_quadratic_forms (hM : M ≠ 0) (r : ℝ) : ∃ K : Set (matrix_vector_pair g), IsCompact K ∧
    (∀ P ∈ K, valid_kahler_potential P.1) ∧ ∀ P, reduced_nonnegative_structure M P → trace_imaginary P.1 ≤ r → P ∈ K := by
  refine ⟨_, (set_property_bounded_compact g r).prod (isCompact_closedBall (0 : Fin g → ℂ) (1 + |r|)),
    fun P hP => hP.1.1.symmetric_implies, fun P h hr => ⟨⟨h.reduced, hr⟩, ?_⟩⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have key (ε : ℤ) : 0 ≤ ε * (P.1 i i).im * ε + 2 * (ε * (P.2 i).im) := by
    have e := h.nonneg (Pi.single i (ε * M))
    rw [show (fun j => ((Pi.single i (ε * M) : Fin g → ℤ) j : ℝ) / M) = Pi.single i (ε : ℝ) by
      funext j
      by_cases c : j = i <;> simp [c, M₀]] at e
    simpa [real_valued_function, imaginary_quadratic_form_matrix_quadratic_forms, Pi.single_apply] using e
  have h₁ := key 1
  have h₂ := key (-1)
  have h₃ : (P.1 i i).im ≤ r := (Finset.single_le_sum (f := fun i => (P.1 i i).im)
    (fun i _ => le_trans (by norm_num) (h.reduced.half_sum_bounded_by_top i)) (Finset.mem_univ i)).trans hr
  have h₄ := h.reduced.half_sum_bounded_by_top i
  have h₅ := le_abs_self r
  push_cast at h₁ h₂
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.re_bound i) (abs_le.2 ⟨by
    linarith, by linarith⟩))

end matrix_quadratic_forms

end
