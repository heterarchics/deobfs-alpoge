module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.matrix_dot_product_modular

open Matrix Complex

variable {g : ℕ}

lemma exp_eq_one_of_integer_multiple_of_pi_i {z : ℂ} {N : ℕ} (k : ℤ)
    (h : (N : ℂ) * z = k * (2 * Real.pi * I)) : exp z ^ N = 1 := by
  rw [← Complex.exp_nat_mul, h, Complex.exp_int_mul_two_pi_mul_I]

lemma int_matrix_map_mul_matrix_quadratic_forms_2 {R : Type*} [Ring R] {m n o : Type*} [Fintype n]
    (X : Matrix m n ℤ) (Y : Matrix n o ℤ) :
    (X * Y).map (Int.cast : ℤ → R) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

lemma mat_vec_div_compat {m : Type*} (X : Matrix m (Fin g) ℤ) (a : Fin g → ℤ) (M : ℕ) :
    X.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (a j : ℝ) / M) = fun i => ((X *ᵥ a) i : ℝ) / M := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dot_product_div_both_sides (a b : Fin g → ℤ) (M : ℕ) :
    ((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (b j : ℝ) / M) = ((a ⬝ᵥ b : ℤ) : ℝ) / (M : ℝ) ^ 2 := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dot_product_div_one_side (a k : Fin g → ℤ) (M : ℕ) :
    ((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (k j : ℝ)) = ((a ⬝ᵥ k : ℤ) : ℝ) / M := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma exp_dot_product_power_is_one (M : ℕ) (a k : Fin g → ℤ) :
    exp (2 * Real.pi * I * (((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ)) ^
      (8 * M ^ 2) = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine exp_eq_one_of_integer_multiple_of_pi_i (8 * M * (a ⬝ᵥ k)) ?_
  rw [dot_product_div_one_side]
  push_cast
  field_simp

def int_vec_to_fin_vec (M : ℕ) (hM : 0 < M) (p : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(p j % M).toNat, by
    have h1 := Int.emod_nonneg (p j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (p j) (by exact_mod_cast hM : (0 : ℤ) < M)
    generalize p j % (M : ℤ) = r at h1 h2
    omega⟩

lemma int_vec_to_fin_vec_cast_eq_mod {M : ℕ} (hM : 0 < M) (p : Fin g → ℤ) (j : Fin g) :
    ((int_vec_to_fin_vec M hM p j : ℕ) : ℤ) = p j % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

lemma fin_eq_of_int_diff_div_M {M : ℕ} {x y : Fin M} (h : (M : ℤ) ∣ ((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) :
    x = y := by
  have h' : ((y : ℕ) : ℤ) % M = ((x : ℕ) : ℤ) % M := Int.modEq_iff_dvd.mpr h
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast y.2),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.2)] at h'
  exact Fin.ext (by exact_mod_cast h'.symm)

lemma gaussian_sum_decomposition_matrix_dot_product_modular (hsym : theta_quasi_periodicity_and_lattice_sum) {M : ℕ} (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) :
    theta_series_with_shift_gaussian_theta_transformations_2 τ (fun j => (p j : ℝ) / M) (fun j => (q j : ℝ) / M) =
      exp (2 * Real.pi * I * (((fun j => ((p j % M : ℤ) : ℝ) / M) ⬝ᵥ
          fun j => ((q j / M : ℤ) : ℝ) : ℝ) : ℂ)) *
        theta_series_zero_linear_term M τ (int_vec_to_fin_vec M hM p, int_vec_to_fin_vec M hM q) := by
  obtain ⟨h1, -, h3⟩ := hsym g
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have split : ∀ x : Fin g → ℤ, (fun j => (x j : ℝ) / M) =
      (fun j => ((x j % M : ℤ) : ℝ) / M) + fun j => ((x j / M : ℤ) : ℝ) := by
    intro x
    funext j
    have := congrArg (Int.cast : ℤ → ℝ) (Int.emod_def (x j) M)
    push_cast at this
    simp only [Pi.add_apply]
    field_simp
    linarith
  have e1 := (h1 τ (fun j => ((p j % M : ℤ) : ℝ) / M) (fun j => (q j : ℝ) / M)
    (fun j => p j / M)).1
  have e2 := (h1 τ (fun j => ((p j % M : ℤ) : ℝ) / M) (fun j => ((q j % M : ℤ) : ℝ) / M)
    (fun j => q j / M)).2
  rw [split p, e1, split q, e2, h3]
  have phi_preserves_sum_condition : ∀ x : Fin g → ℤ, (fun j => ((int_vec_to_fin_vec M hM x j : ℕ) : ℝ) / M) =
      fun j => ((x j % M : ℤ) : ℝ) / M := by
    intro x
    funext j
    rw [← Int.cast_natCast, int_vec_to_fin_vec_cast_eq_mod]
  rw [phi_preserves_sum_condition, phi_preserves_sum_condition]

lemma matrix_vecmul_divisibility (X : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℤ} {m : ℤ}
    (h : ∀ j, m ∣ x j) (i : Fin g) : m ∣ (X *ᵥ x) i := by
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => (h k).mul_left _

lemma left_inverse_mod_cancel (X V : Matrix (Fin g) (Fin g) ℤ) (poly_inequality : V * X = 1)
    {x y : Fin g → ℤ} {m : ℤ} (h : ∀ j, m ∣ (X *ᵥ x) j - (X *ᵥ y) j) (j : Fin g) :
    m ∣ x j - y j := by
  have e : x - y = V *ᵥ (X *ᵥ x - X *ᵥ y) := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, poly_inequality, one_mulVec, one_mulVec]
  have := congrFun e j
  simp only [Pi.sub_apply] at this
  rw [this]
  exact matrix_vecmul_divisibility V (fun i => by simpa only [Pi.sub_apply] using h i) j

lemma matrix_vecmul_scalar_commute (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) (c : ℤ)
    (j : Fin g) : c * (X *ᵥ v) j = (X *ᵥ fun k => c * v k) j := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma matrix_vecmul_div_commute (X : Matrix (Fin g) (Fin g) ℤ) {v : Fin g → ℤ} {m : ℤ} (hm : m ≠ 0)
    (h : ∀ k, m ∣ v k) (j : Fin g) : (X *ᵥ v) j / m = (X *ᵥ fun k => v k / m) j := by
  have e : (X *ᵥ v) j = m * (X *ᵥ fun k => v k / m) j := by
    rw [matrix_vecmul_scalar_commute]
    exact congrFun (congrArg (X *ᵥ ·) (funext fun k => (Int.mul_ediv_cancel' (h k)).symm)) j
  rw [e, Int.mul_ediv_cancel_left _ hm]

lemma fst_component_formula {M : ℕ} (c : derivation_rank_kernel_structure g M) (j : Fin g) :
    (((mod2_reduction M c).1 j : ℕ) : ℤ) = 4 * ((c.1 j : ℕ) : ℤ) / M % 2 := by
  simp [mod2_reduction]

lemma snd_component_formula {M : ℕ} (c : derivation_rank_kernel_structure g M) (j : Fin g) :
    (((mod2_reduction M c).2 j : ℕ) : ℤ) = 4 * ((c.2 j : ℕ) : ℤ) / M % 2 := by
  simp [mod2_reduction]

lemma eq_iff_componentwise_parity {M : ℕ} (c c' : derivation_rank_kernel_structure g M) :
    mod2_reduction M c = mod2_reduction M c' ↔
      (∀ j, (2 : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) / M - 4 * ((c'.1 j : ℕ) : ℤ) / M) ∧
        ∀ j, (2 : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) / M - 4 * ((c'.2 j : ℕ) : ℤ) / M := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have e := congrArg (fun e => ((e.1 j : ℕ) : ℤ)) h
      simp only [fst_component_formula] at e
      exact Int.ModEq.dvd e.symm
    · have e := congrArg (fun e => ((e.2 j : ℕ) : ℤ)) h
      simp only [snd_component_formula] at e
      exact Int.ModEq.dvd e.symm
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · have e : (4 * ((c'.1 j : ℕ) : ℤ) / M) % 2 = (4 * ((c.1 j : ℕ) : ℤ) / M) % 2 :=
        Int.modEq_iff_dvd.mpr (h1 j)
      have := (fst_component_formula c j).trans (e.symm.trans (fst_component_formula c' j).symm)
      exact_mod_cast this
    · have e : (4 * ((c'.2 j : ℕ) : ℤ) / M) % 2 = (4 * ((c.2 j : ℕ) : ℤ) / M) % 2 :=
        Int.modEq_iff_dvd.mpr (h2 j)
      have := (snd_component_formula c j).trans (e.symm.trans (snd_component_formula c' j).symm)
      exact_mod_cast this

lemma four_mul_mod_parity_invariant {M : ℕ} (hM : 0 < M) {p : ℤ} (h : (M : ℤ) ∣ 4 * p) :
    (M : ℤ) ∣ 4 * (p % M) ∧ 4 * (p % M) / M % 2 = 4 * p / M % 2 := by
  obtain ⟨t, ht⟩ := h
  have omega1_relation : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : 4 * (p % M) = M * (t - 4 * (p / M)) := by
    rw [Int.emod_def]
    linear_combination ht
  refine ⟨⟨_, e⟩, ?_⟩
  rw [e, ht, Int.mul_ediv_cancel_left _ omega1_relation, Int.mul_ediv_cancel_left _ omega1_relation]
  omega

lemma injective_preserves_property_image {M : ℕ} (f : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g M)
    (finj : Function.Injective f) (hq : ∀ c, divisibility_condition_gaussian_theta_transformations M c → divisibility_condition_gaussian_theta_transformations M (f c))
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ c c', divisibility_condition_gaussian_theta_transformations M c → divisibility_condition_gaussian_theta_transformations M c' → mod2_reduction M (f c) = mod2_reduction M (f c') →
      mod2_reduction M c = mod2_reduction M c')
    (T : Finset (derivation_rank_kernel_structure g M)) (hT : good_finset_gaussian_theta_transformations M T) :
    good_finset_gaussian_theta_transformations M (T.image f) := by
  obtain ⟨h_witness_17, h_t_upper⟩ := hT
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    exact hq c (h_witness_17 c hc)
  rw [Finset.coe_image]
  have hinj : Set.InjOn (mod2_reduction M) (f '' T) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
    rw [h_t_upper.injOn hc hc' (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c c' (h_witness_17 c hc) (h_witness_17 c' hc') h)]
  have hmaps : Set.MapsTo (mod2_reduction M) (f '' T) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun e _ j => ⟨Nat.mod_lt _ two_pos, Nat.mod_lt _ two_pos⟩
  refine ⟨hmaps, hinj, ?_⟩
  have hS := h_t_upper.image_eq
  have hfin : ({e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} : Set ((Fin g → ℕ) × (Fin g → ℕ))).Finite :=
    hS ▸ (T.finite_toSet.image _)
  have heq := Set.eq_of_subset_of_ncard_le hmaps.image_subset (by
    rw [← hS, h_t_upper.injOn.ncard_image, hinj.ncard_image, Set.ncard_image_of_injective _ finj])
    hfin
  intro e he
  rw [← heq] at he
  exact he

lemma equiv_preserves_property_symm {M : ℕ} (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (hσ : ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
      good_finset_gaussian_theta_transformations M (T.map σ.toEmbedding))
    (T : Finset (derivation_rank_kernel_structure g M)) (hT : good_finset_gaussian_theta_transformations M T) :
    good_finset_gaussian_theta_transformations M (T.map σ.symm.toEmbedding) := by
  let F : {T : Finset (derivation_rank_kernel_structure g M) // good_finset_gaussian_theta_transformations M T} →
      {T : Finset (derivation_rank_kernel_structure g M) // good_finset_gaussian_theta_transformations M T} :=
    fun T => ⟨T.1.map σ.toEmbedding, hσ T.1 T.2⟩
  have hF : Function.Injective F := fun T T' h =>
    Subtype.ext (Finset.map_injective σ.toEmbedding (congrArg Subtype.val h))
  obtain ⟨T', hT'⟩ := Finite.injective_iff_surjective.mp hF ⟨T, hT⟩
  have e : T.map σ.symm.toEmbedding = T'.1 := by
    have ratio_le_sum_cross : T'.1.map σ.toEmbedding = T := congrArg Subtype.val hT'
    rw [← ratio_le_sum_cross]
    ext x
    simp [Finset.mem_map_equiv]
  rw [e]
  exact T'.2

lemma block21_of_product (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₁ = γ'.toBlocks₂₁ * γ.toBlocks₁₁ + γ'.toBlocks₂₂ * γ.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

lemma block22_of_product (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₂ = γ'.toBlocks₂₁ * γ.toBlocks₁₂ + γ'.toBlocks₂₂ * γ.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

lemma linear_fraction_identity_matrix_dot_product_modular (A B C D C' D' τ : Matrix (Fin g) (Fin g) ℂ)
    (h : (C * τ + D)⁻¹ * (C * τ + D) = 1) :
    (C' * A + D' * C) * τ + (C' * B + D' * D) =
      (C' * ((A * τ + B) * (C * τ + D)⁻¹) + D') * (C * τ + D) := by
  have e : C' * ((A * τ + B) * (C * τ + D)⁻¹) * (C * τ + D) = C' * (A * τ + B) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [Matrix.add_mul _ D', e]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

lemma automorphy_factor_cocycle (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : IsUnit (lower_block_linear_action γ τ).det) :
    lower_block_linear_action (γ' * γ) τ =
      lower_block_linear_action γ' (fractional_linear_transformation γ τ) * lower_block_linear_action γ τ := by
  have hinv := nonsing_inv_mul _ hτ
  simp only [lower_block_linear_action, fractional_linear_transformation, upper_block_linear_action] at hinv ⊢
  rw [block21_of_product, block22_of_product, Matrix.map_add, Matrix.map_add, int_matrix_map_mul_matrix_quadratic_forms_2,
    int_matrix_map_mul_matrix_quadratic_forms_2, int_matrix_map_mul_matrix_quadratic_forms_2, int_matrix_map_mul_matrix_quadratic_forms_2]
  exact linear_fraction_identity_matrix_dot_product_modular _ _ _ _ _ _ _ hinv
  all_goals exact fun a b => Int.cast_add a b

lemma automorphy_factor_identity (τ : Matrix (Fin g) (Fin g) ℂ) :
    lower_block_linear_action 1 τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have blocks_eq : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [lower_block_linear_action, h21, blocks_eq]

lemma nat_int_real_cast_eq {M : ℕ} (a : Fin g → Fin M) :
    (fun j => ((a j : ℕ) : ℝ) / M) = fun j => (((a j : ℕ) : ℤ) : ℝ) / M := by
  simp only [Int.cast_natCast]

lemma root_of_unity_power_bound {M : ℕ} (hM : 0 < M) (a b : Fin g → ℤ) :
    exp (2 * Real.pi * I * (((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (b j : ℝ) / M : ℝ) : ℂ)) ^
      (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine exp_eq_one_of_integer_multiple_of_pi_i (8 * (a ⬝ᵥ b)) ?_
  rw [dot_product_div_both_sides]
  push_cast
  field_simp

end bounded_height_framework_2.gaussian_theta_transformations.matrix_dot_product_modular
