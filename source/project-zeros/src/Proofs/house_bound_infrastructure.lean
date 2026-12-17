module
public import Proofs.evaluation_subspace_matrix
public import Proofs.block_matrix_valuation
public import Proofs.coeff_vector_degree_bound
public import Proofs.pi_map_submodule_rank
public import Proofs.submodule_matrix_action

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space

namespace house_bound_infrastructure

variable {L : Type} [Field L] [NumberField L]

theorem house_neg_eq_house_house_bound_infrastructure (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem house_one_eq_one_house_bound_infrastructure : NumberField.house (1 : L) = 1 := by
  simpa using NumberField.house_pow (1 : L) 0

def poly_bounded_house (c : ℝ) (F : (𝓞 L)[X]) : Prop :=
  ∀ n, NumberField.house (algebraMap (𝓞 L) L (F.coeff n)) ≤ c

theorem poly_bounded_house_one : poly_bounded_house (L := L) 1 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs
  · simp [house_one_eq_one_house_bound_infrastructure]
  · simp [NumberField.house]

theorem poly_bounded_house_linear_mul {c H : ℝ} {F : (𝓞 L)[X]} (hF : poly_bounded_house c F) {a b : 𝓞 L}
    (ha : NumberField.house (algebraMap (𝓞 L) L a) ≤ H) (hb : NumberField.house (algebraMap (𝓞 L) L b) ≤ H) :
    poly_bounded_house (2 * H * c) ((C a * X + C b) * F) := by
  have hc : 0 ≤ c := le_trans (NumberField.house_nonneg _) (hF 0)
  have hH : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have key : ∀ (x : 𝓞 L) (m : ℕ), NumberField.house (algebraMap (𝓞 L) L x) ≤ H →
      NumberField.house (algebraMap (𝓞 L) L (x * F.coeff m)) ≤ H * c := by
    intro x m hx
    rw [map_mul]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (hF m) (NumberField.house_nonneg _) hH)
  intro n
  rcases n with _ | n
  · have e : ((C a * X + C b) * F).coeff 0 = b * F.coeff 0 := by
      simp [add_mul, mul_assoc, coeff_C_mul]
    rw [e]; nlinarith [key b 0 hb]
  · have e : ((C a * X + C b) * F).coeff (n + 1) = a * F.coeff n + b * F.coeff (n + 1) := by
      simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [e, map_add]
    have h1 := key a n ha; have h2 := key b (n + 1) hb
    have := NumberField.house_add_le (algebraMap (𝓞 L) L (a * F.coeff n)) (algebraMap (𝓞 L) L (b * F.coeff (n + 1)))
    linarith

theorem poly_bounded_house_matrix_power {c H : ℝ} {F : (𝓞 L)[X]} (hF : poly_bounded_house c F) {g : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    {i : Fin 2} (hg : ∀ j, NumberField.house (algebraMap (𝓞 L) L (g i j)) ≤ H) (n : ℕ) :
    poly_bounded_house ((2 * H) ^ n * c) (matrix_step_filtration_foundations.matrix_row_to_poly g i ^ n * F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have := poly_bounded_house_linear_mul ih (hg 0) (hg 1)
    have e1 : (2 * H) ^ (n + 1) * c = 2 * H * ((2 * H) ^ n * c) := by ring
    have e2 : matrix_step_filtration_foundations.matrix_row_to_poly g i ^ (n + 1) * F = (C (g i 0) * X + C (g i 1)) * (matrix_step_filtration_foundations.matrix_row_to_poly g i ^ n * F) := by
      rw [pow_succ', mul_assoc]
      rfl
    rw [e1, e2]
    exact this

end house_bound_infrastructure

namespace house_bound_infrastructure

theorem coeff_sum_shift_identity_house_bound_infrastructure {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem resultant_multiplicative {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations Q n n * matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations R n n = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations]
  rw [coeff_sum_shift_identity_house_bound_infrastructure Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem resultant_invertible {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations Q n n * matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [resultant_multiplicative]
  have one_minus_eps_commutes_with_ad : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, Matrix.one_apply]
  rw [one_minus_eps_commutes_with_ad, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

variable {L : Type} [Field L] {k m : ℕ}

def block_diagonal_matrix_house_bound_infrastructure (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem block_diag_mul_house_bound_infrastructure (f g : Fin k → Matrix (Fin m) (Fin m) L) : block_diagonal_matrix_house_bound_infrastructure f * block_diagonal_matrix_house_bound_infrastructure g = block_diagonal_matrix_house_bound_infrastructure fun v => f v * g v := by
  ext p p'
  simp only [block_diagonal_matrix_house_bound_infrastructure, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem block_diag_one_house_bound_infrastructure : block_diagonal_matrix_house_bound_infrastructure (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [block_diagonal_matrix_house_bound_infrastructure, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end house_bound_infrastructure

namespace house_bound_infrastructure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem inverse_equals_adjugate (E : h.matrix_family_structure k) (v : Fin k) : (E.parameterized_level_map v)⁻¹ = (E.parameterized_level_map v).adjugate := by
  rw [Matrix.inv_def, E.one v]
  simp

theorem house_bound_matrix_entries (E : h.matrix_family_structure k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L (E.parameterized_level_map v i j)) ≤ (E.H : ℝ) := by
  simpa using E.bound v i j

theorem house_bound_inverse_entries (E : h.matrix_family_structure k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L ((E.parameterized_level_map v)⁻¹ i j)) ≤ (E.H : ℝ) := by
  rw [inverse_equals_adjugate, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [house_neg_eq_house_house_bound_infrastructure, house_bound_matrix_entries]

theorem product_house_bound_house_bound_infrastructure (E : h.matrix_family_structure k) (b : ℕ) (s : Finset (Fin k)) :
    poly_bounded_house ((2 * (E.H : ℝ)) ^ (2 * b * s.card)) (∏ w ∈ s, cross_rel E w ^ (2 * b)) := by
  induction s using Finset.induction_on with
  | empty => simpa using poly_bounded_house_one (L := L)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := poly_bounded_house_matrix_power ih (g := E.parameterized_level_map a) (i := 0) (fun j => house_bound_matrix_entries E a 0 j) (2 * b)
    rw [show 2 * b * (s.card + 1) = 2 * b + 2 * b * s.card by ring, pow_add]
    exact this

theorem two_H_ge_one (E : h.matrix_family_structure k) : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
  have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  linarith

theorem house_bound_house_bound_infrastructure_2 (E : h.matrix_family_structure k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (matrix_dim k b)) :
    NumberField.house (algebraMap (𝓞 L) L (swap_limit E b p j)) ≤ (2 * (E.H : ℝ)) ^ matrix_dim k b := by
  have h1 := poly_bounded_house_matrix_power (poly_bounded_house_one (L := L)) (g := (E.parameterized_level_map p.1)⁻¹) (i := 1)
    (fun j => house_bound_inverse_entries E p.1 1 j) (matrix_dim k b - 1 - j)
  have h2 := poly_bounded_house_matrix_power h1 (g := (E.parameterized_level_map p.1)⁻¹) (i := 0) (fun j => house_bound_inverse_entries E p.1 0 j) j
  simp only [mul_one, ← pow_add] at h2
  refine (h2 p.2).trans (pow_le_pow_right₀ (two_H_ge_one E) ?_)
  have := j.2; omega

theorem house_bound_house_bound_infrastructure_3 (E : h.matrix_family_structure k) (b : ℕ) (r : Fin (matrix_dim k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house (algebraMap (𝓞 L) L (dual_matrix E b r p)) ≤ (2 * (E.H : ℝ)) ^ matrix_dim k b := by
  have h0 := product_house_bound_house_bound_infrastructure E b (Finset.univ.erase p.1)
  have h1 := poly_bounded_house_matrix_power h0 (g := E.parameterized_level_map p.1) (i := 1) (fun j => house_bound_matrix_entries E p.1 1 j) (2 * b - 1 - p.2)
  have h2 := poly_bounded_house_matrix_power h1 (g := E.parameterized_level_map p.1) (i := 0) (fun j => house_bound_matrix_entries E p.1 0 j) p.2
  simp only [← mul_assoc, ← pow_add] at h2
  refine (h2 r).trans (pow_le_pow_right₀ (two_H_ge_one E) ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2b := p.2.2; have hk := p.1.2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold matrix_dim; simp only [Nat.add_sub_cancel]
  rw [show 2 * (k' + 1) * b = 2 * b * k' + 2 * b by ring]
  generalize 2 * b * k' = t; omega

theorem map_block_diag_factorization (E : h.matrix_family_structure k) (b : ℕ) :
    (block_matrix_valuation.block_matrix_def_block_matrix_valuation E b).map (algebraMap (𝓞 L) L) =
      block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((block_matrix_valuation.option_elim_nat E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [block_matrix_valuation.block_matrix_def_block_matrix_valuation, block_diagonal_matrix_house_bound_infrastructure, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem matrix_product_equals_block_diag (E : h.matrix_family_structure k) (b : ℕ) :
    (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
      (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) =
      block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((block_matrix_valuation.option_elim_nat E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, block_matrix_valuation.product_of_constructions_equals_block_matrix, map_block_diag_factorization]

theorem sub_module_map_bound (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (q v) (2 * b) (2 * b)) (evaluation_subspace h z b) ≤ evaluation_subspace h z b := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
  unfold evaluation_subspace at hx ⊢
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hx ⊢
  intro p
  rw [mulVec_apply_x]
  have e : (fun _ : Unit => ∑ p', (block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp hle (hx p')
  · have h0 : (block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [block_diagonal_matrix_house_bound_infrastructure, Matrix.of_apply, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

def box_eqv (k b : ℕ) : Fin k × Fin (2 * b) ≃ Fin (matrix_dim k b) :=
  finProdFinEquiv.trans (finCongr (by unfold matrix_dim; ring))

theorem injective_mulvec_adjugate_exists (E : h.matrix_family_structure k) (b : ℕ) :
    ∃ D : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L,
      (∀ z : Fin k → h.W.M.F, matroid_structure_entropy_decomposition_determinant_4.Sub.map D (evaluation_subspace h z b) ≤ evaluation_subspace h z b) ∧
      (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) * D * (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) = 1 := by
  choose R hR using fun v => resultant_invertible ((block_matrix_valuation.option_elim_nat E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (block_matrix_valuation.block_polynomial_constant_nonzero E b v))
    (2 * b)
  refine ⟨block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (R v) (2 * b) (2 * b), fun z => sub_module_map_bound z b R, ?_⟩
  have h1 : (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
      ((toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) *
        block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (R v) (2 * b) (2 * b)) = 1 := by
    rw [← Matrix.mul_assoc, matrix_product_equals_block_diag, block_diag_mul_house_bound_infrastructure]
    simp only [hR]
    exact block_diag_one_house_bound_infrastructure
  exact (Matrix.mul_eq_one_comm_of_equiv (box_eqv k b)).mp h1

theorem map_inverse_det_one (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) :
    (g.map (algebraMap (𝓞 L) L))⁻¹ = g⁻¹.map (algebraMap (𝓞 L) L) := by
  have h1 : (g.map (algebraMap (𝓞 L) L)).det = 1 := by
    have := RingHom.map_det (algebraMap (𝓞 L) L) g
    rw [hg, map_one] at this
    exact this.symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem index_identity (E : h.matrix_family_structure k) (b : ℕ) (x : Fin (matrix_dim k b) → h.W.M.W) (p : Fin k × Fin (2 * b))
    (hp : (p.2 : ℕ) < matrix_dim k b) :
    base_tag_true _ (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) x p = base_tag_true _ (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g p.1)⁻¹ (matrix_dim k b)) x ⟨p.2, hp⟩ := by
  rw [mulVec_apply_x, mulVec_apply_x]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [E.cast p.1, map_inverse_det_one _ (E.one p.1), ← matrix_step_filtration_foundations.charpoly_coeff_vector_truncation.matrix_fn_commutes_with_map]
  rfl

end house_bound_infrastructure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)
variable {k : ℕ}

theorem house_bound_evaluation_subspace_2 (E : h.matrix_family_structure k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (matrix_dim k b)) :
    NumberField.house ((swap_limit E b p j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ matrix_dim k b := by
  simpa using house_bound_infrastructure.house_bound_house_bound_infrastructure_2 E b p j

theorem house_bound_evaluation_subspace_3 (E : h.matrix_family_structure k) (b : ℕ) (r : Fin (matrix_dim k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house ((dual_matrix E b r p : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ matrix_dim k b := by
  simpa using house_bound_infrastructure.house_bound_house_bound_infrastructure_3 E b r p

theorem mulvec_injective_evaluation_subspace (E : h.matrix_family_structure k) (b : ℕ) : Function.Injective (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L).mulVec := by
  obtain ⟨D, -, h_injective_exists⟩ := house_bound_infrastructure.injective_mulvec_adjugate_exists E b
  intro x y hxy
  have := congrArg (fun w => Matrix.mulVec ((toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) * D) w) hxy
  simpa [Matrix.mulVec_mulVec, h_injective_exists] using this

theorem eq_submap_composition (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (b : ℕ) :
    combined_subspace h E z b = matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF (dual_matrix E b)) (evaluation_subspace h z b) := by
  obtain ⟨D, hD, h_injective_exists⟩ := house_bound_infrastructure.injective_mulvec_adjugate_exists E b
  apply le_antisymm
  · calc combined_subspace h E z b = matroid_structure_entropy_decomposition_determinant_4.Sub.map ((toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) * D * (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L)) (combined_subspace h E z b) := by
          rw [h_injective_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
      _ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF (dual_matrix E b)) (matroid_structure_entropy_decomposition_determinant_4.Sub.map D (matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF (swap_limit E b)) (combined_subspace h E z b))) := by
          simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, Matrix.mul_assoc]
      _ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF (dual_matrix E b)) (matroid_structure_entropy_decomposition_determinant_4.Sub.map D (evaluation_subspace h z b)) :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.mpr le_rfl))
      _ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF (dual_matrix E b)) (evaluation_subspace h z b) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (hD z)
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
    unfold combined_subspace
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, ← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, house_bound_infrastructure.matrix_product_equals_block_diag]
    exact house_bound_infrastructure.sub_module_map_bound z b _

theorem eq_infimum (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (b : ℕ) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) b) :
    combined_subspace h E z b = ⨅ v, subspace_from_step_function E z v b (matrix_dim k b) := by
  have hnd : ∀ v, subspace_from_step_function E z v b (matrix_dim k b) = matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v)⁻¹ (matrix_dim k b))
      (matrix_step_filtration_foundations.singletons_iInf fun i : Fin (matrix_dim k b) => (z v).step ((b : ℝ) - (i : ℝ))) := by
    intro v
    unfold subspace_from_step_function
    rw [matrix_step_filtration_foundations.step_data_invariance_submodule.submodule_map_inverse_relation (E.det v)]
    simp only [Int.cast_natCast]
  have htop : ∀ v (i : Fin (matrix_dim k b)), 2 * b ≤ (i : ℕ) → (z v).step ((b : ℝ) - (i : ℝ)) = ⊤ := by
    intro v i hi
    apply top_unique
    rw [← (hz v).2.1]
    apply (z v).anti
    have : ((2 * b : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at this
    linarith
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [hnd v, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    unfold combined_subspace evaluation_subspace at hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_step_filtration_foundations.pi_mem_iff_forall] at hx ⊢
    intro i
    by_cases hi : (i : ℕ) < 2 * b
    · have := hx (v, ⟨i, hi⟩)
      rw [house_bound_infrastructure.index_identity E b x (v, ⟨i, hi⟩) i.2] at this
      simpa using this
    · rw [htop v i (by omega), matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier]
      exact Submodule.mem_top
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    have boolean_component_weight : ∀ v, x ∈ (subspace_from_step_function E z v b (matrix_dim k b)).1 := fun v => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp (iInf_le _ v) hx
    unfold combined_subspace evaluation_subspace
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_step_filtration_foundations.pi_mem_iff_forall]
    intro p
    have hp : (p.2 : ℕ) < matrix_dim k b := by
      have := p.2.2; have := p.1.2; unfold matrix_dim; nlinarith
    have h3 := boolean_component_weight p.1
    rw [hnd, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_step_filtration_foundations.pi_mem_iff_forall] at h3
    have h4 := h3 ⟨p.2, hp⟩
    rw [house_bound_infrastructure.index_identity E b x p hp]
    simpa using h4

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
