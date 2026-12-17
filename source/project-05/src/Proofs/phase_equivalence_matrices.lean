import Proofs.mv_power_series_system
import Proofs.quadratic_form_lattice_matrix

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def determinant_of_submatrix (Ω : Matrix ν ν ℂ) (A : Option ν → phase_space_pair ν) : ℂ :=
  (of fun i j => gaussian_sum_kernel Ω (A i) j).det

def congruent_mod_lattice_matrix_quadratic_forms_3 (n : ℕ) (a a' : phase_space_pair ν) : Prop := ∃ l, a - a' = scaled_lattice_vector_matrix_quadratic_forms_3 n l

noncomputable def matrix_invert_step (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive matrix_reduction_step : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : matrix_reduction_step Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) :
      matrix_reduction_step Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : matrix_reduction_step Ω (matrix_invert_step i Ω)

structure phase_map_structure_matrix_quadratic_forms_3 (ν : Type) where
  map : phase_space_pair ν ≃ phase_space_pair ν
  phase : phase_space_pair ν → ℂ
  congruence_iff_mapped : ∀ n a a', congruent_mod_lattice_matrix_quadratic_forms_3 n (map a) (map a') ↔ congruent_mod_lattice_matrix_quadratic_forms_3 n a a'
  map_zero : congruent_mod_lattice_matrix_quadratic_forms_3 2 (map 0) 0
  phase_norm_one : ∀ a, ‖phase a‖ = 1
  root_of_unity_inner_product : ∀ M l, Even M → phase (scaled_lattice_vector_matrix_quadratic_forms_3 M l) ^ (4 * M) = 1

def phase_map_structure_matrix_quadratic_forms_3.perm_preserves_agreement_sets (γ : phase_map_structure_matrix_quadratic_forms_3 ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, gauss_sum_shifted Ω a = c * γ.phase a * gauss_sum_shifted Ω' (γ.map a)) ∧ ∀ A, determinant_of_submatrix Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * determinant_of_submatrix Ω' fun i => γ.map (A i)) ^ 4

def phase_map_structure_matrix_quadratic_forms_3.bidirectional_relation (γ : phase_map_structure_matrix_quadratic_forms_3 ν) : Prop :=
  (∀ Ω, valid_kahler_potential Ω → ∃ Ω', valid_kahler_potential Ω' ∧ γ.perm_preserves_agreement_sets Ω Ω') ∧ ∀ Ω', valid_kahler_potential Ω' →
    ∃ Ω, valid_kahler_potential Ω ∧ γ.perm_preserves_agreement_sets Ω Ω'

def imaginary_part_coercivity (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop :=
  ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def scaled_symmetric_matrix (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure reduction_set_properties_matrix_quadratic_forms_3 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  symmetric_implies : ∀ Ω ∈ F, valid_kahler_potential Ω
  reduce : ∀ Ω, valid_kahler_potential Ω → ∃ Ω' ∈ F, Relation.ReflTransGen matrix_reduction_step Ω Ω'
  imaginary_part_bound : ∀ Ω ∈ F, imaginary_part_coercivity (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, valid_kahler_potential Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r →
    Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : pair_of_fin_functions ν N, 1 / 2 ≤ ‖gauss_sum_shifted Ω (scale_lattice_point b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → pair_of_fin_functions ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖determinant_of_submatrix Ω fun i =>
      a + scale_lattice_point (I i)‖) ∧
      ∃ q, congruent_mod_lattice_matrix_quadratic_forms_3 4 q 0 ∧ ∀ a, congruent_mod_lattice_matrix_quadratic_forms_3 2 a q → ‖gauss_sum_shifted Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  fderiv_condition : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : pair_of_fin_functions ν N, HasDerivAt (fun t : ℂ => gauss_sum_shifted (Ω + t • Z) (scale_lattice_point b))
      (c * gauss_sum_shifted Ω (scale_lattice_point b)) 0) → Z = 0

end

def theta_function_recurrence : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), valid_kahler_potential Ω → ∀ a,
  gaussian_sum_kernel Ω a none = gauss_sum_shifted Ω a ∧
  ∀ m j, gaussian_sum_kernel Ω (a + cast_integer_to_real_pair m) j = complex_exponential_factor (symplectic_form_gaussian_sum_identities a (cast_integer_to_real_pair m) +
    (m.1 ⬝ᵥ m.2 : ℤ)) * gaussian_sum_kernel Ω a j

def reduction_preserves_phase_equivalence : Prop :=
  ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), valid_kahler_potential Ω → Relation.ReflTransGen matrix_reduction_step Ω Ω' →
  ∃ γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g), γ.bidirectional_relation ∧ γ.perm_preserves_agreement_sets Ω Ω'

def nonvanishing_theta_entry : Prop :=
  ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), valid_kahler_potential Ω → ∀ q, ∃ a, congruent_mod_lattice_matrix_quadratic_forms_3 2 a q ∧
  gauss_sum_shifted Ω a ≠ 0

def reduction_map_structure : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), reduction_set_properties_matrix_quadratic_forms_3 (N g) (R g) F

def theta_function_polynomial_bound_matrix_quadratic_forms_2 : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → imaginary_part_coercivity (1 / R) Ω →
  ∀ a j, ‖gaussian_sum_kernel Ω a j‖ ≤ (10 * R) ^ (g + 1)

def theta_modular_invariance : Prop := ∀ (g M : ℕ) (b : pair_of_fin_functions (Fin g) M) (j : Option (Fin g)),
  multivariable_power_series_bounds.bounded_order_power_series_expansion {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)} (2 * g + 2) fun ξ =>
    j.elim 1 (fun _ => (M : ℂ)) * gaussian_sum_kernel (scaled_symmetric_matrix M ξ) (scale_lattice_point b) j

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g M : ℕ} {ξ : Sym2 (Fin g) → ℂ}

theorem matrix_map_linearity (ξ v : Sym2 (Fin g) → ℂ) (t : ℂ) :
    scaled_symmetric_matrix M (ξ + t • v) = scaled_symmetric_matrix M ξ + t • scaled_symmetric_matrix M v := by
  ext i j
  simp only [scaled_symmetric_matrix, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs <;> ring

theorem operator_symmetry (ξ : Sym2 (Fin g) → ℂ) : (scaled_symmetric_matrix M ξ).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp only [scaled_symmetric_matrix, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h), Sym2.eq_swap (a := j)]

private noncomputable def lattice_equiv_real_map (g M : ℕ) :
    (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun := scaled_symmetric_matrix M
  map_add' ξ v := by simpa using matrix_map_linearity ξ v 1
  map_smul' t v := by
    have h0 : scaled_symmetric_matrix M (0 : Sym2 (Fin g) → ℂ) = 0 := by
      ext i j
      simp [scaled_symmetric_matrix]
    simpa [h0] using matrix_map_linearity (M := M) 0 v t

private theorem validity_via_imaginary_positive_definiteness :
    valid_kahler_potential (scaled_symmetric_matrix M ξ) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (scaled_symmetric_matrix M ξ).map Complex.im *ᵥ x := by
  refine ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨operator_symmetry ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa using h x hx
  exact isHermitian_iff_isSymm.2 ((operator_symmetry ξ).map _)

private theorem imaginary_quadratic_form_shift (t : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (scaled_symmetric_matrix M fun j => ξ j + t).map Complex.im *ᵥ x = x ⬝ᵥ (scaled_symmetric_matrix M ξ).map Complex.im *ᵥ x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x))) := by
  have e : (scaled_symmetric_matrix M fun j => ξ j + t).map Complex.im = (scaled_symmetric_matrix M ξ).map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 2) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [scaled_symmetric_matrix, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, one_apply,
      smul_eq_mul, hM,
      Complex.im_ofReal_mul, Finset.sum_add_distrib]
    split_ifs
    · simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul,
    dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

theorem sym2_to_matrix_injective (hM : M ≠ 0) (h : scaled_symmetric_matrix M ξ = 0) : ξ = 0 := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : ∀ i j, i ≠ j → ξ s(i, j) = 0 := fun i j hij => by
    simpa [scaled_symmetric_matrix, hij, hM] using congrFun (congrFun h i) j
  funext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have h2 := congrFun (congrFun h i) i
      simp only [scaled_symmetric_matrix, of_apply, ite_true, Matrix.zero_apply] at h2
      rw [Finset.sum_eq_single i (fun k _ hk => h1 i k hk.symm) (by simp)] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left hM'
      rw [Pi.zero_apply]
      linear_combination h3 / 4
    · exact h1 i j hij

theorem surjectivity_of_matrix_map (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Ω.IsSymm) :
    ∃ ξ, scaled_symmetric_matrix M ξ = Ω := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine ⟨Sym2.lift ⟨fun i j => (if i = j then (Ω i i - ∑ k ∈ Finset.univ.erase i,
    Ω i k) / 4 else Ω i j) / M ^ 2,
    fun i j => ?_⟩, ?_⟩
  · by_cases hij : i = j
    · rw [hij]
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), h.apply i j]
  · ext i j
    simp only [scaled_symmetric_matrix, of_apply, Sym2.lift_mk]
    by_cases hij : i = j
    · subst hij
      have e : ∑ k ∈ Finset.univ.erase i,
          (if i = k then (Ω i i - ∑ k ∈ Finset.univ.erase i, Ω i k) / 4 else Ω i k) / (M : ℂ) ^ 2 =
          (∑ k ∈ Finset.univ.erase i, Ω i k) / M ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => (if i = k then _ else Ω i k) / (M : ℂ) ^ 2)
        (Finset.mem_univ i), e]
      simp only [ite_true]
      field_simp
      ring
    · simp only [ite_eq_right hij]
      field_simp
      ring

theorem is_open_positive_definite_set : IsOpen {ξ : Sym2 (Fin g) → ℂ | valid_kahler_potential (scaled_symmetric_matrix M ξ)} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) =>
    z.2 ⬝ᵥ (scaled_symmetric_matrix M z.1).map Complex.im *ᵥ z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) → ℂ) × (Fin g → ℝ) => scaled_symmetric_matrix M z.1 :=
      (lattice_equiv_real_map g M).continuous_of_finiteDimensional.comp continuous_fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < x ⬝ᵥ (scaled_symmetric_matrix M η).map Complex.im *ᵥ x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (validity_via_imaginary_positive_definiteness.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine validity_via_imaginary_positive_definiteness.2 fun x hx => ?_
  have poly_f : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left poly_f).1 ((mul_pos_iff_of_pos_left poly_f).1 h3)

theorem is_preconnected_positive_definite_set :
    IsPreconnected {ξ : Sym2 (Fin g) → ℂ | valid_kahler_potential (scaled_symmetric_matrix M ξ)} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => validity_via_imaginary_positive_definiteness.2 fun x hx => ?_
  have e : (scaled_symmetric_matrix M (a • ξ + b • η)).map Complex.im =
      a • (scaled_symmetric_matrix M ξ).map Complex.im + b • (scaled_symmetric_matrix M η).map Complex.im := by
    have e1 : scaled_symmetric_matrix M (a • ξ + b • η) = (a : ℂ) • scaled_symmetric_matrix M ξ + (b : ℂ) • scaled_symmetric_matrix M η := by
      have := (lattice_equiv_real_map g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (validity_via_imaginary_positive_definiteness.1 hξ x hx) (validity_via_imaginary_positive_definiteness.1 hη x hx) ha hb hab

theorem is_compact_preimage_under_map (hM : M ≠ 0) {K : Set (Matrix (Fin g) (Fin g) ℂ)}
    (hK : IsCompact K) :
    IsCompact {ξ : Sym2 (Fin g) → ℂ | scaled_symmetric_matrix M ξ ∈ K} := by
  exact ((lattice_equiv_real_map g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => sym2_to_matrix_injective hM h)).isCompact_preimage hK

theorem positivity_preserved_under_imaginary_shift (h : valid_kahler_potential (scaled_symmetric_matrix M ξ)) {t : ℂ} (ht : 0 ≤ t.im) :
    valid_kahler_potential (scaled_symmetric_matrix M fun j => ξ j + t) := by
  refine validity_via_imaginary_positive_definiteness.2 fun x hx => ?_
  rw [imaginary_quadratic_form_shift]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (validity_via_imaginary_positive_definiteness.1 h x hx) (by positivity)

theorem imaginary_part_coercivity.sign_of_bool {ε : ℝ} (hε : 0 < ε) (h : imaginary_part_coercivity ε (scaled_symmetric_matrix M ξ)) :
    valid_kahler_potential (scaled_symmetric_matrix M ξ) := by
  refine validity_via_imaginary_positive_definiteness.2 fun x hx => lt_of_lt_of_le (mul_pos hε ?_) (h x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem imaginary_part_coercivity.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (2 * g + 2) * R ≤ B)
    (h : imaginary_part_coercivity (2 / R) (scaled_symmetric_matrix M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : imaginary_part_coercivity (1 / R) (scaled_symmetric_matrix M fun j => ξ j + t) := by
  intro x
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h3 : (M : ℝ) ^ 2 * (2 * g + 2) / B ≤ 1 / R := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) hR', one_mul]
      exact_mod_cast hB
  have h4 : (M : ℝ) ^ 2 * ((∑ i, x i) ^ 2 + (g + 2) * (x ⬝ᵥ x)) / B ≤ 1 / R * (x ⬝ᵥ x) :=
    calc _ ≤ (M : ℝ) ^ 2 * ((2 * g + 2) * (x ⬝ᵥ x)) / B := by
          gcongr
          linarith
      _ = (M : ℝ) ^ 2 * (2 * g + 2) / B * (x ⬝ᵥ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h1
  rw [imaginary_quadratic_form_shift, ht]
  have h5 := h x
  have e : (2 : ℝ) / R = 1 / R + 1 / R := by ring
  rw [e, add_mul] at h5
  rw [div_mul_eq_mul_div (-1 : ℝ), neg_one_mul, neg_div]
  linarith

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

abbrev phase_space_sum_type (g N M : ℕ) : Type :=
  pair_of_fin_functions (Fin g) M ⊕ pair_of_fin_functions (Fin g) M ⊕ (Option (Fin g) → pair_of_fin_functions (Fin g) N) × pair_of_fin_functions
    (Fin g) M

variable {g : ℕ}

noncomputable def phase_map_structure_matrix_quadratic_forms_3.phase_weighted_matrix_entry_matrix_quadratic_forms_3 (γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (a : phase_space_pair (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * gaussian_sum_kernel Ω (γ.map a) j

noncomputable def tree_eval (N M : ℕ) (a : phase_space_pair (Fin g)) (χ : pair_of_fin_functions (Fin g) 2 →
    pair_of_fin_functions (Fin g) M)
    (ρ : phase_space_pair (Fin g) → Option (Fin g) → ℂ) : phase_space_sum_type g N M → ℂ
  | .inl b => ρ (scale_lattice_point b) none ^ linear_times_four_times_four_pow_g_plus_one g
  | .inr (.inl b) =>
    (∏ c, ρ (scale_lattice_point (χ c)) none) ^ 4 * ρ
      (scale_lattice_point b) none ^ ((g + 2) * four_times_four_pow_g g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (I i)) a) * ρ
      (a + scale_lattice_point (I i)) j).det) ^ four_times_four_pow_g g * ρ (scale_lattice_point b) none

def covering_condition_matrix_quadratic_forms_3 {M : ℕ} (χ : pair_of_fin_functions (Fin g) 2 → pair_of_fin_functions (Fin g) M) : Prop :=
  ∀ q : phase_space_pair (Fin g), congruent_mod_lattice_matrix_quadratic_forms_3 4 q 0 → ∃ c, congruent_mod_lattice_matrix_quadratic_forms_3 2 (scale_lattice_point (χ c)) q

end matrix_quadratic_forms

end
