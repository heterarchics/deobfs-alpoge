import Proofs.root_of_unity_weights

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry
open Matrix

section ring
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜]

def peirce_condition (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) : Prop := ∀ Y,
  (U * Y * (1 - U) = 0 → U * φ Y * (1 - U) = 0) ∧
  (U * Y = 0 ∧ Y * (1 - U) = 0 → U * φ Y = 0 ∧ φ Y * (1 - U) = 0)

def mapped_G_satisfies_condition (φ : 𝒜 →ₗ[ℂ] 𝒜) : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.mk₂ ℂ (fun N Y => φ (N * Y - Y * N) - (N * φ Y - φ Y * N))
    (fun N N' Y => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])
    (fun N Y Y' => by simp only [add_mul, mul_add, map_sub, map_add]; abel)
    (fun a N Y => by simp only [smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_sub])

theorem commutator_bracket_expansion (φ : 𝒜 →ₗ[ℂ] 𝒜) (N Y : 𝒜) :
    mapped_G_satisfies_condition φ N Y = φ (N * Y - Y * N) - (N * φ Y - φ Y * N) := rfl

theorem unit_factor_two {x : 𝒜} (h : x + x = 0) : x = 0 := by
  have : x = (2⁻¹ : ℂ) • (x + x) := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  rw [this, h, smul_zero]

theorem preserves_property_subtract_idempotent (φ : 𝒜 →ₗ[ℂ] 𝒜) (U E : 𝒜) (hE : E * E = 0) (h_bound_91 : U * E = E) (e_mul_u_eq_zero : E * U = 0)
    (hc : ∀ Y, mapped_G_satisfies_condition φ E Y = 0) (h : peirce_condition φ U) : peirce_condition φ (U - E) := by
  have hb : ∀ Y, φ (E * Y - Y * E) = E * φ Y - φ Y * E := fun Y => sub_eq_zero.1 (hc Y)
  have h1 : ∀ Y, φ (E * Y * E) = E * φ Y * E := by
    intro Y
    have a := hb (E * Y - Y * E)
    have e : E * (E * Y - Y * E) - (E * Y - Y * E) * E = -(E * Y * E + E * Y * E) := by
      linear_combination (norm := noncomm_ring) hE * Y + Y * hE
    rw [e, map_neg, map_add, hb] at a
    refine sub_eq_zero.1 (unit_factor_two ?_)
    linear_combination (norm := noncomm_ring) -a - hE * φ Y - φ Y * hE
  have h2 : ∀ Y, φ ((1 - E) * Y * (1 + E)) = (1 - E) * φ Y * (1 + E) := by
    intro Y
    have e : (1 - E) * Y * (1 + E) = Y - (E * Y - Y * E) - E * Y * E := by noncomm_ring
    rw [e, map_sub, map_sub, hb, h1]
    noncomm_ring
  have e1 : U - E = U * (1 - E) := by linear_combination (norm := noncomm_ring) h_bound_91
  have e2 : 1 - (U - E) = (1 + E) * (1 - U) := by linear_combination (norm := noncomm_ring) e_mul_u_eq_zero
  intro Y
  obtain ⟨a, b⟩ := h ((1 - E) * Y * (1 + E))
  rw [h2] at a b
  rw [e2, e1]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := a (by linear_combination (norm := noncomm_ring) k)
    linear_combination (norm := noncomm_ring) this
  · obtain ⟨bound_iterated, k_leq_R_bound⟩ := b ⟨by linear_combination (norm := noncomm_ring) k.1 * (1 + E),
      by linear_combination (norm := noncomm_ring) (1 - E) * k.2⟩
    exact ⟨by linear_combination (norm := noncomm_ring) bound_iterated * (1 - E) + U * (1 - E) * φ Y * hE,
      by linear_combination (norm := noncomm_ring) (1 + E) * k_leq_R_bound + hE * (φ Y * (1 + E) * (1 - U))⟩

theorem preserves_property_under_involution (φ : 𝒜 →ₗ[ℂ] 𝒜) (σ : 𝒜 →+* 𝒜) (hσ : ∀ Y, σ (σ Y) = Y) (hφ : ∀ Y, φ (σ Y) = σ (φ Y))
    (U : 𝒜) (h : peirce_condition φ U) : peirce_condition φ (σ U) := by
  intro Y
  obtain ⟨a, b⟩ := h (σ Y)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := congrArg σ (a (by simpa [hσ] using congrArg σ k))
    simpa [hσ, hφ] using this
  · obtain ⟨bound_iterated, k_leq_R_bound⟩ := b ⟨by simpa [hσ] using congrArg σ k.1, by simpa [hσ] using congrArg σ k.2⟩
    exact ⟨by simpa [hσ, hφ] using congrArg σ bound_iterated, by simpa [hσ, hφ] using congrArg σ k_leq_R_bound⟩

theorem bracket_vanishes_for_peirce_decomposition (φ : 𝒜 →ₗ[ℂ] 𝒜) (U U' G N : 𝒜) (hU : U * U = U) (hU' : U' * U' = U')
    (ha : 1 + N = (1 - U) * G * U') (hb : 1 - N = -((1 - U') * G * U)) (h : peirce_condition φ U) (h' : peirce_condition φ U')
    (Y : 𝒜) : mapped_G_satisfies_condition φ N Y = 0 := by
  have u1 : U * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(hU * (G * U'))
  have double_submodule_via_product : (1 - N) * (1 - U) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) ((1 - U') * G) * hU
  have triple_product_of_t_minus_one_is_zero : U' * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) hU' * (G * U)
  have u4 : (1 + N) * (1 - U') = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * hU')
  obtain ⟨p1, p2⟩ := (h ((1 + N) * Y * (1 - N))).2
    ⟨by linear_combination (norm := noncomm_ring) u1 * (Y * (1 - N)),
      by linear_combination (norm := noncomm_ring) ((1 + N) * Y) * double_submodule_via_product⟩
  obtain ⟨q_bracket_bound, pm_identity⟩ := (h' ((1 - N) * Y * (1 + N))).2
    ⟨by linear_combination (norm := noncomm_ring) triple_product_of_t_minus_one_is_zero * (Y * (1 + N)),
      by linear_combination (norm := noncomm_ring) ((1 - N) * Y) * u4⟩
  have r1 := (h ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) u1 * (Y * (1 + N) * (1 - U)) + (U * (1 - N) * Y) * double_submodule_via_product)
  have r2 := (h' ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N))).1 (by
    linear_combination (norm := noncomm_ring) triple_product_of_t_minus_one_is_zero * (Y * (1 - N) * (1 - U')) + (U' * (1 + N) * Y) * u4)
  have e1 : φ Y + φ Y + φ Y + φ Y = φ ((1 + N) * Y * (1 - N)) + φ ((1 - N) * Y * (1 + N)) +
      φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) := by
    simp only [← map_add]
    congr 1
    noncomm_ring
  have e2 : φ (N * Y - Y * N) + φ (N * Y - Y * N) =
      φ ((1 + N) * Y * (1 - N)) - φ ((1 - N) * Y * (1 + N)) := by
    rw [← map_add, ← map_sub]
    congr 1
    noncomm_ring
  generalize φ ((1 + N) * Y * (1 - N)) = bounded_height_and_index at *
  generalize φ ((1 - N) * Y * (1 + N)) = flattening_exists at *
  generalize φ ((1 + N) * Y * (1 + N) + (1 - N) * Y * (1 - N)) = edge_valuation_dichotomy at *
  have a1 : (1 - N) * bounded_height_and_index = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * p1)
  have a2 : bounded_height_and_index * (1 + N) = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) p2 * (G * U')
  have bound_iterated : (1 + N) * flattening_exists = 0 := by
    rw [ha]; linear_combination (norm := noncomm_ring) ((1 - U) * G) * q_bracket_bound
  have k_leq_R_bound : flattening_exists * (1 - N) = 0 := by
    rw [hb]; linear_combination (norm := noncomm_ring) -(pm_identity * (G * U))
  have c1 : (1 - N) * edge_valuation_dichotomy * (1 + N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U') * G) * r1 * (G * U'))
  have c2 : (1 + N) * edge_valuation_dichotomy * (1 - N) = 0 := by
    rw [ha, hb]; linear_combination (norm := noncomm_ring) -(((1 - U) * G) * r2 * (G * U))
  have abs_le_one_cases : N * edge_valuation_dichotomy - edge_valuation_dichotomy * N = 0 := unit_factor_two (by linear_combination (norm := noncomm_ring) c2 - c1)
  refine unit_factor_two (unit_factor_two ?_)
  rw [commutator_bracket_expansion]
  linear_combination (norm := noncomm_ring) e2 + e2 - N * e1 + e1 * N + a1 + a2 - bound_iterated - k_leq_R_bound - abs_le_one_cases

theorem stabilizer_char (φ : 𝒜 →ₗ[ℂ] 𝒜) (U : 𝒜) (hU : U * U = U) : peirce_condition φ U ↔
    ∀ Y, U * φ (Y - U * Y * (1 - U)) * (1 - U) = 0 ∧ U * φ ((1 - U) * Y * U) = 0 ∧
      φ ((1 - U) * Y * U) * (1 - U) = 0 := by
  refine ⟨fun h Y => ⟨(h _).1 ?_, (h _).2 ⟨?_, ?_⟩⟩, fun h Y => ⟨fun k => ?_, fun k => ?_⟩⟩
  · linear_combination (norm := noncomm_ring) -(hU * (Y * (1 - U) * (1 - U))) - (U * Y) * hU
  · linear_combination (norm := noncomm_ring) -(hU * (Y * U))
  · linear_combination (norm := noncomm_ring) -(((1 - U) * Y) * hU)
  · have := (h Y).1
    rwa [k, sub_zero] at this
  · have e : (1 - U) * Y * U = Y := by linear_combination (norm := noncomm_ring) -(k.1 * U) - k.2
    have := (h Y).2
    rwa [e] at this

end ring

section mat
variable {n : Type} [Fintype n] [DecidableEq n]

def twisted_product_property (d : (n × n) × (n × n) → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := Matrix.of fun i j => ∑ q : n × n, d ((i, j), q) * Y q.1 q.2
  map_add' Y Y' := by
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    ext i j
    simp [Finset.mul_sum, mul_left_comm]

theorem matrix_property_by_entrywise_induction (P : Matrix n n ℂ → Prop) (bound_add_diophantine_approximation_bounds_7 : ∀ Y Y', P Y → P Y' → P (Y + Y'))
    (P_holds_for_algebra_map : ∀ (a : ℂ) Y, P Y → P (a • Y)) (h0 : P 0) (h : ∀ q : n × n, P (single q.1 q.2 1))
    (Y : Matrix n n ℂ) : P Y := by
  refine Matrix.induction_on' Y h0 bound_add_diophantine_approximation_bounds_7 fun i j x => ?_
  have := P_holds_for_algebra_map x _ (h (i, j))
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

def shift_le_out (A : Matrix n n ℂ) (x : ℝ) : Prop := 0 ≤ x ∧ ∀ i j, ‖A i j‖ ≤ x

omit [DecidableEq n] in
theorem shift_le_out.mul {A B : Matrix n n ℂ} {x y : ℝ} (h : shift_le_out A x) (h' : shift_le_out B y) :
    shift_le_out (A * B) (Fintype.card n * (x * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.1 h'.1), fun i j => ?_⟩
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, x * y := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (h.2 i k) (h'.2 k j) (norm_nonneg _) h.1
    _ = _ := by simp

omit [Fintype n] [DecidableEq n] in
theorem shift_le_out.sub_2 {A B : Matrix n n ℂ} {x y : ℝ} (h : shift_le_out A x) (h' : shift_le_out B y) : shift_le_out (A - B) (x + y) :=
  ⟨add_nonneg h.1 h'.1, fun i j => (norm_sub_le _ _).trans (add_le_add (h.2 i j) (h'.2 i j))⟩

omit [DecidableEq n] in
theorem shift_le_out.primrec_fst_of_tuple {d : (n × n) × (n × n) → ℂ} {Y : Matrix n n ℂ} {T y : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : shift_le_out Y y) : shift_le_out (twisted_product_property d Y) (Fintype.card (n × n) * (T * y)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hT h.1), fun i j => ?_⟩
  calc _ ≤ ∑ q : n × n, ‖d ((i, j), q) * Y q.1 q.2‖ := norm_sum_le _ _
    _ ≤ ∑ _q : n × n, T * y := Finset.sum_le_sum fun q _ => by
        rw [norm_mul]
        exact mul_le_mul (hd _) (h.2 _ _) (norm_nonneg _) hT
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

omit [Fintype n] [DecidableEq n] in
theorem zero_one_matrix_entrywise_bound {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : shift_le_out A 1 :=
  ⟨zero_le_one, fun i j => by rcases h i j with e | e <;> simp [e]⟩

omit [Fintype n] in
theorem matrix_unit_entries_are_zero_or_one (q : n × n) (i j : n) :
    (single q.1 q.2 1 : Matrix n n ℂ) i j = 0 ∨ (single q.1 q.2 1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

omit [Fintype n] in
theorem identity_matrix_entries_are_zero_or_one (i j : n) : (1 : Matrix n n ℂ) i j = 0 ∨ (1 : Matrix n n ℂ) i j = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem bracket_entrywise_norm_bound {d : (n × n) × (n × n) → ℂ} {N : Matrix n n ℂ} {T b : ℝ} (hT : 0 ≤ T)
    (hd : ∀ e, ‖d e‖ ≤ T) (h : shift_le_out N b) (q : n × n) (i j : n) :
    ‖mapped_G_satisfies_condition (twisted_product_property d) N (single q.1 q.2 1) i j‖ ≤ 4 * Fintype.card (n × n) * Fintype.card n * b * T := by
  have hY := zero_one_matrix_entrywise_bound (matrix_unit_entries_are_zero_or_one q)
  have := (((h.mul hY).sub_2 (hY.mul h)).primrec_fst_of_tuple hT hd).sub_2
    ((h.mul (hY.primrec_fst_of_tuple hT hd)).sub_2 ((hY.primrec_fst_of_tuple hT hd).mul h))
  exact (this.2 i j).trans_eq (by ring)

variable {X : Type} (𝓡 : Subring (X → ℂ))

def matrix_entrywise_polynomial_growth_bound (A : X → Matrix n n ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡

variable {𝓡}

omit [DecidableEq n] in
theorem matrix_entrywise_polynomial_growth_bound.mul {A B : X → Matrix n n ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) (h' : matrix_entrywise_polynomial_growth_bound 𝓡 B) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => A x * B x := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j)
  convert this using 1
  funext x
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem matrix_entrywise_polynomial_growth_bound.sub_2 {A B : X → Matrix n n ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) (h' : matrix_entrywise_polynomial_growth_bound 𝓡 B) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => A x - B x :=
  fun i j => sub_mem (h i j) (h' i j)

omit [DecidableEq n] in
theorem matrix_entrywise_polynomial_growth_bound.primrec_fst_of_tuple {d : X → (n × n) × (n × n) → ℂ} {Y : X → Matrix n n ℂ}
    (hd : ∀ e, (fun x => d x e) ∈ 𝓡) (h : matrix_entrywise_polynomial_growth_bound 𝓡 Y) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => twisted_product_property (d x) (Y x) := by
  intro i j
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun (q : n × n) _ => mul_mem (hd ((i, j), q)) (h q.1 q.2)
  convert this using 1
  funext x
  simp [twisted_product_property]

omit [Fintype n] [DecidableEq n] in
theorem constant_binary_matrix_regulated {A : Matrix n n ℂ} (h : ∀ i j, A i j = 0 ∨ A i j = 1) : matrix_entrywise_polynomial_growth_bound 𝓡 fun _ => A := by
  intro i j
  rcases h i j with e | e <;> simp only [e]
  · exact zero_mem 𝓡
  · exact one_mem 𝓡

end mat

variable {g K : ℕ}

abbrev doubled_fin (g : ℕ) := Fin g ⊕ Fin g
abbrev doubled_fin_pair (g : ℕ) := (doubled_fin g × doubled_fin g) × (doubled_fin g × doubled_fin g)

def unitary_embedding : Matrix (Fin g) (Fin g) ℂ →ₗ[ℂ] Matrix (doubled_fin g) (doubled_fin g) ℂ where
  toFun s := fromBlocks 0 s 0 0
  map_add' s t := by simp [fromBlocks_add]
  map_smul' a s := by simp [fromBlocks_smul]

def lie_ideal_dimension_bounds (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (doubled_fin g) (doubled_fin g) ℂ := fromBlocks 1 (-τ) 0 0

theorem embed_lower_right_apply (s : Matrix (Fin g) (Fin g) ℂ) : unitary_embedding s = fromBlocks 0 s 0 0 := rfl

theorem embed_upper_left_neg_add (τ s : Matrix (Fin g) (Fin g) ℂ) : lie_ideal_dimension_bounds (τ + s) = lie_ideal_dimension_bounds τ - unitary_embedding s := by
  rw [eq_sub_iff_add_eq, lie_ideal_dimension_bounds, lie_ideal_dimension_bounds, embed_lower_right_apply, fromBlocks_add]
  simp

theorem embed_upper_left_neg_mul_self (τ σ : Matrix (Fin g) (Fin g) ℂ) : lie_ideal_dimension_bounds τ * lie_ideal_dimension_bounds σ = lie_ideal_dimension_bounds σ := by
  simp [lie_ideal_dimension_bounds, fromBlocks_multiply]

theorem embed_upper_left_neg_mul_lower_right (τ s : Matrix (Fin g) (Fin g) ℂ) : lie_ideal_dimension_bounds τ * unitary_embedding s = unitary_embedding s := by
  simp [lie_ideal_dimension_bounds, embed_lower_right_apply, fromBlocks_multiply]

theorem embed_lower_right_mul_embed_upper_left_neg (τ s : Matrix (Fin g) (Fin g) ℂ) : unitary_embedding s * lie_ideal_dimension_bounds τ = 0 := by
  simp [lie_ideal_dimension_bounds, embed_lower_right_apply, fromBlocks_multiply]

theorem embed_lower_right_mul_self (s t : Matrix (Fin g) (Fin g) ℂ) : unitary_embedding s * unitary_embedding t = 0 := by
  simp [embed_lower_right_apply, fromBlocks_multiply]

theorem embed_upper_left_neg_zero_binary (i j : doubled_fin g) : lie_ideal_dimension_bounds (0 : Matrix (Fin g) (Fin g) ℂ) i j = 0 ∨
    lie_ideal_dimension_bounds (0 : Matrix (Fin g) (Fin g) ℂ) i j = 1 := by
  rcases i with i | i <;> rcases j with j | j
  · exact identity_matrix_entries_are_zero_or_one i j
  all_goals simp [lie_ideal_dimension_bounds]

theorem pred_preserved_under_conj_transpose {s : Matrix (Fin g) (Fin g) ℂ} {x : ℝ} (h : shift_le_out s x) : shift_le_out (unitary_embedding s) x := by
  refine ⟨h.1, ?_⟩
  rintro (i | i) (j | j) <;> simp [embed_lower_right_apply, h.1, h.2]

theorem family_pred_preserved_under_conj_transpose {X : Type} {𝓡 : Subring (X → ℂ)} {s : X → Matrix (Fin g) (Fin g) ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 s) :
    matrix_entrywise_polynomial_growth_bound 𝓡 fun x => unitary_embedding (s x) := by
  rintro (i | i) (j | j)
  · exact zero_mem 𝓡
  · exact h i j
  · exact zero_mem 𝓡
  · exact zero_mem 𝓡

theorem det_norm_mul_vec_bound (y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m) :
    ∃ y' : Matrix (Fin g) (Fin g) ℝ, y * y' = 1 ∧ y' * y = 1 ∧ ∀ a b, |y' a b| ≤ 1 / c := by
  have hs : ∀ (m : Fin g → ℝ) a, c * m a ^ 2 ≤ m ⬝ᵥ y *ᵥ m := fun m a =>
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => m a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hc.le).trans (h m)
  have differentiability_of_matrix_determinant : IsUnit y.det := by
    refine Ne.isUnit fun h0 => ?_
    obtain ⟨m, hm, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hm
    funext a
    have := hs m a
    rw [hz, dotProduct_zero] at this
    have h2 : m a ^ 2 ≤ 0 := by
      by_contra h3
      nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  refine ⟨y⁻¹, mul_nonsing_inv y differentiability_of_matrix_determinant, nonsing_inv_mul y differentiability_of_matrix_determinant, fun a b => ?_⟩
  have e : (y⁻¹ *ᵥ Pi.single b 1) ⬝ᵥ y *ᵥ (y⁻¹ *ᵥ Pi.single b 1) = y⁻¹ b b := by
    rw [mulVec_mulVec, mul_nonsing_inv y differentiability_of_matrix_determinant, one_mulVec, dotProduct_single]
    simp
  have h1 := hs (y⁻¹ *ᵥ Pi.single b 1) a
  have h2 := hs (y⁻¹ *ᵥ Pi.single b 1) b
  rw [e] at h1 h2
  simp only [mulVec_single_one, col_apply] at h1 h2
  have h3 : c * y⁻¹ b b ≤ 1 := by
    by_contra h4
    have : 0 < y⁻¹ b b := by
      by_contra h5
      nlinarith
    nlinarith
  rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, ← sq_le_one_iff_abs_le_one]
  nlinarith

theorem existence_of_bounded_approximation_commutator_idempotent_and_matrix_bounds (d : doubled_fin_pair g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℝ) (hc : 0 < c)
    (hasFDeriv_re_of_hasDerivAt : ∀ a b, |(τ a b).re| ≤ 1)
    (hasFDeriv_im_of_hasDerivAt : ∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m)
    (h : peirce_condition (twisted_product_property fun e => (d e : ℂ)) (lie_ideal_dimension_bounds τ)) :
    ∃ N, shift_le_out N (1 + Fintype.card (doubled_fin g) * (Fintype.card (doubled_fin g) * (3 * (1 / c)) * 2)) ∧
      ∀ Y, mapped_G_satisfies_condition (twisted_product_property fun e => (d e : ℂ)) (unitary_embedding τ) Y = mapped_G_satisfies_condition (twisted_product_property fun e => (d e : ℂ)) N Y := by
  obtain ⟨y', h1, h2, h3⟩ := det_norm_mul_vec_bound _ c hc hasFDeriv_im_of_hasDerivAt
  let x : Matrix (Fin g) (Fin g) ℂ := (τ.map Complex.re).map Complex.ofRealHom
  let H : Matrix (Fin g) (Fin g) ℂ := Complex.I • (τ.map Complex.im).map Complex.ofRealHom
  let H' : Matrix (Fin g) (Fin g) ℂ := (-Complex.I) • y'.map Complex.ofRealHom
  have hH : H * H' = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h1]
    simp
  have h_apply_11 : H' * H = 1 := by
    simp only [H, H', smul_mul_assoc, mul_smul_comm, smul_smul, ← Matrix.map_mul, h2]
    simp
  have e1 : τ = x + H := by
    ext a b
    simp [x, H, mul_comm Complex.I]
  have e2 : (starRingEnd ℂ).mapMatrix (lie_ideal_dimension_bounds τ) = lie_ideal_dimension_bounds (x + -H) := by
    ext (a | a) (b | b)
    · simp [lie_ideal_dimension_bounds, one_apply, apply_ite]
    · apply Complex.ext <;> simp [lie_ideal_dimension_bounds, x, H]
    · simp [lie_ideal_dimension_bounds]
    · simp [lie_ideal_dimension_bounds]
  have h' := preserves_property_under_involution _ (starRingEnd ℂ).mapMatrix (fun Y => by ext a b; simp)
    (fun Y => by ext a b; simp [twisted_product_property]) _ h
  rw [e2] at h'
  let G : Matrix (doubled_fin g) (doubled_fin g) ℂ := fromBlocks 0 0 H' 0
  have g1 : unitary_embedding H * G = lie_ideal_dimension_bounds 0 := by simp [G, lie_ideal_dimension_bounds, embed_lower_right_apply, fromBlocks_multiply, hH]
  have g2 : G * unitary_embedding H = 1 - lie_ideal_dimension_bounds 0 := by
    rw [eq_sub_iff_add_eq, ← fromBlocks_one]
    simp [G, lie_ideal_dimension_bounds, embed_lower_right_apply, fromBlocks_multiply, h_apply_11, fromBlocks_add]
  have matrix_right_inverse := embed_upper_left_neg_mul_self 0 x
  have matrix_left_inverse := embed_upper_left_neg_mul_self x 0
  have unit_shift_lemma := embed_upper_left_neg_mul_lower_right 0 H
  have hz := bracket_vanishes_for_peirce_decomposition _ (lie_ideal_dimension_bounds τ) (lie_ideal_dimension_bounds (x + -H)) G ((1 - lie_ideal_dimension_bounds x) * G * lie_ideal_dimension_bounds x + unitary_embedding H) (embed_upper_left_neg_mul_self _ _) (embed_upper_left_neg_mul_self _ _)
    (by
      rw [e1, embed_upper_left_neg_add, embed_upper_left_neg_add, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - lie_ideal_dimension_bounds x) * g2) - g1 * (lie_ideal_dimension_bounds x + unitary_embedding H) - matrix_right_inverse - matrix_left_inverse - unit_shift_lemma)
    (by
      rw [e1, embed_upper_left_neg_add, embed_upper_left_neg_add, map_neg]
      linear_combination (norm := noncomm_ring)
        -((1 - lie_ideal_dimension_bounds x) * g2) - g1 * (lie_ideal_dimension_bounds x - unitary_embedding H) - matrix_right_inverse - matrix_left_inverse + unit_shift_lemma) h h'
  have pair_set_bounded_dependence_structure : shift_le_out (unitary_embedding x) 1 := pred_preserved_under_conj_transpose ⟨zero_le_one, fun a b => by simpa [x] using hasFDeriv_re_of_hasDerivAt a b⟩
  have h_shift_le_out : shift_le_out (lie_ideal_dimension_bounds x) (1 + 1) := by
    rw [← zero_add x, embed_upper_left_neg_add]
    exact (zero_one_matrix_entrywise_bound embed_upper_left_neg_zero_binary).sub_2 pair_set_bounded_dependence_structure
  have bG : shift_le_out G (1 / c) := by
    refine ⟨by positivity, ?_⟩
    rintro (a | a) (b | b)
    · simp [G, hc.le]
    · simp [G, hc.le]
    · simpa [G, H'] using h3 a b
    · simp [G, hc.le]
  refine ⟨unitary_embedding x - (1 - lie_ideal_dimension_bounds x) * G * lie_ideal_dimension_bounds x, ?_, fun Y => ?_⟩
  · have := pair_set_bounded_dependence_structure.sub_2 (((((zero_one_matrix_entrywise_bound identity_matrix_entries_are_zero_or_one).sub_2 h_shift_le_out)).mul bG).mul h_shift_le_out)
    convert this using 1
    ring
  · have : unitary_embedding τ = (unitary_embedding x - (1 - lie_ideal_dimension_bounds x) * G * lie_ideal_dimension_bounds x) + ((1 - lie_ideal_dimension_bounds x) * G * lie_ideal_dimension_bounds x + unitary_embedding H) := by
      rw [e1, map_add]
      abel
    rw [this, map_add, LinearMap.add_apply, hz, add_zero]

theorem quadratic_form_expansion_commutator_idempotent_and_matrix_bounds (w : Fin K → Fin g → ℤ) (s : Fin K → ℂ) :
    delta_i w s = ∑ j, s j • Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ) := by
  ext a b
  simp [delta_i, Matrix.sum_apply]

theorem diagonal_torus_mul (w : Fin K → Fin g → ℤ) (s t : Fin K → ℂ) : delta_i w (s + t) = delta_i w s + delta_i w t := by
  simp only [quadratic_form_expansion_commutator_idempotent_and_matrix_bounds, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem bounded_integer_decomposition_commutator_idempotent_and_matrix_bounds (w : Fin K → Fin g → ℤ) (c : ℝ) (hc : 0 < c) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ (d : doubled_fin_pair g → ℤ) (T : ℝ), 1 ≤ T → (∀ e, |(d e : ℝ)| ≤ T) → ∃ A : doubled_fin_pair g → Fin K → ℤ,
      (∀ k j, |(A k j : ℝ)| ≤ c₁ * T) ∧
      (∀ s ζ, linear_combination_of_evaluations A s = 0 → peirce_condition (twisted_product_property fun e => (d e : ℂ)) (lie_ideal_dimension_bounds (delta_i w ζ)) →
        peirce_condition (twisted_product_property fun e => (d e : ℂ)) (lie_ideal_dimension_bounds (delta_i w (ζ + s)))) ∧
      ∀ ζ, (∀ a b, |(delta_i w ζ a b).re| ≤ 1) →
        (∀ m : Fin g → ℝ, c * ∑ a, m a ^ 2 ≤ m ⬝ᵥ (delta_i w ζ).map Complex.im *ᵥ m) →
        peirce_condition (twisted_product_property fun e => (d e : ℂ)) (lie_ideal_dimension_bounds (delta_i w ζ)) → ‖linear_combination_of_evaluations A ζ‖ ≤ c₁ * T := by
  let W : Fin K → Matrix (Fin g) (Fin g) ℂ := fun j => Matrix.of fun a b => (w j a : ℂ) * (w j b : ℂ)
  obtain ⟨b₁, hb₁, hW⟩ : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ j a b, ‖W j a b‖ ≤ b₁ :=
    ⟨‖fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2‖, norm_nonneg _, fun j a b =>
      norm_le_pi_norm (fun p : Fin K × Fin g × Fin g => W p.1 p.2.1 p.2.2) (j, a, b)⟩
  obtain ⟨b₂, hb₂, prime_bound⟩ : ∃ b₂ : ℝ, 0 ≤ b₂ ∧
    1 + Fintype.card (doubled_fin g) * (Fintype.card (doubled_fin g) * (3 * (1 / c)) * 2) = b₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨n₀, hn₀, en⟩ : ∃ n₀ : ℝ, 0 ≤ n₀ ∧
    4 * Fintype.card (doubled_fin g × doubled_fin g) * Fintype.card (doubled_fin g) = n₀ := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ n₀ * b₁ := by positivity
  have p2 : 0 ≤ n₀ * b₂ := by positivity
  refine ⟨1 + n₀ * b₁ + n₀ * b₂, by linarith, fun d T hT hd => ?_⟩
  have valuation_subring_integral : 0 ≤ T := by linarith
  have hd' : ∀ e, ‖(d e : ℂ)‖ ≤ T := fun e => by simpa [Complex.norm_intCast] using hd e
  have hint : ∀ (k : doubled_fin_pair g) j, ∃ z : ℤ, (z : ℂ) =
      mapped_G_satisfies_condition (twisted_product_property fun e => (d e : ℂ)) (unitary_embedding (W j)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro k j
    let 𝓡 : Subring (Unit → ℂ) := (Int.castRingHom (Unit → ℂ)).range
    have a1 : matrix_entrywise_polynomial_growth_bound 𝓡 fun _ => unitary_embedding (W j) := family_pred_preserved_under_conj_transpose fun a b => ⟨w j a * w j b, by funext u; simp [W]⟩
    have a2 : matrix_entrywise_polynomial_growth_bound 𝓡 fun _ => (single k.1.1 k.1.2 1 : Matrix (doubled_fin g) (doubled_fin g) ℂ) := constant_binary_matrix_regulated (matrix_unit_entries_are_zero_or_one k.1)
    have a3 : ∀ e, (fun _ : Unit => (d e : ℂ)) ∈ 𝓡 := fun e => ⟨d e, rfl⟩
    obtain ⟨z, hz⟩ := (matrix_entrywise_polynomial_growth_bound.primrec_fst_of_tuple a3 ((a1.mul a2).sub_2 (a2.mul a1))).sub_2
      ((a1.mul (matrix_entrywise_polynomial_growth_bound.primrec_fst_of_tuple a3 a2)).sub_2 ((matrix_entrywise_polynomial_growth_bound.primrec_fst_of_tuple a3 a2).mul a1)) k.2.1 k.2.2
    exact ⟨z, congrFun hz ()⟩
  choose A hA using hint
  have hl : ∀ s k, linear_combination_of_evaluations A s k =
      mapped_G_satisfies_condition (twisted_product_property fun e => (d e : ℂ)) (unitary_embedding (delta_i w s)) (single k.1.1 k.1.2 1) k.2.1 k.2.2 := by
    intro s k
    simp only [linear_combination_of_evaluations, hA, quadratic_form_expansion_commutator_idempotent_and_matrix_bounds, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨A, fun k j => ?_, fun s ζ hs h => ?_, fun ζ h1 h2 h3 => ?_⟩
  · have := bracket_entrywise_norm_bound valuation_subring_integral hd' (pred_preserved_under_conj_transpose (s := W j) ⟨hb₁, hW j⟩) k.1 k.2.1 k.2.2
    rw [← hA, Complex.norm_intCast, en] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral)
  · rw [diagonal_torus_mul, embed_upper_left_neg_add]
    refine preserves_property_subtract_idempotent _ _ _ (embed_lower_right_mul_self _ _) (embed_upper_left_neg_mul_lower_right _ _) (embed_lower_right_mul_embed_upper_left_neg _ _) ?_ h
    refine matrix_property_by_entrywise_induction _ (fun Y Y' a b => by rw [map_add, a, b, add_zero])
      (fun a Y b => by rw [map_smul, b, smul_zero]) (map_zero _) fun q => ?_
    ext i j
    exact (hl s (q, (i, j))).symm.trans (congrFun hs _)
  · obtain ⟨N, hN, e⟩ := existence_of_bounded_approximation_commutator_idempotent_and_matrix_bounds d _ c hc h1 h2 h3
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [hl, e]
    have := bracket_entrywise_norm_bound valuation_subring_integral hd' hN k.1 k.2.1 k.2.2
    rw [en, prime_bound] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral)

theorem multivariate_polynomial_encoding_commutator_idempotent_and_matrix_bounds (w : Fin K → Fin g → ℤ) :
    ∃ R : Fin 3 × doubled_fin_pair g → MvPolynomial (doubled_fin_pair g ⊕ Fin K) ℂ,
      ∀ d ζ, projection_pair_data R d ζ ↔ peirce_condition (twisted_product_property d) (lie_ideal_dimension_bounds (delta_i w ζ)) := by
  let ev : MvPolynomial (doubled_fin_pair g ⊕ Fin K) ℂ →+* ((doubled_fin_pair g → ℂ) × (Fin K → ℂ) → ℂ) :=
    RingHom.pi fun x => MvPolynomial.eval (Sum.elim x.1 x.2)
  have a0 : ∀ e, (fun x : (doubled_fin_pair g → ℂ) × (Fin K → ℂ) => x.1 e) ∈ ev.range := fun e =>
    ⟨MvPolynomial.X (Sum.inl e), by funext x; simp [ev]⟩
  have a1 : matrix_entrywise_polynomial_growth_bound ev.range fun x => lie_ideal_dimension_bounds (delta_i w x.2) := by
    have : matrix_entrywise_polynomial_growth_bound ev.range fun x => lie_ideal_dimension_bounds 0 - unitary_embedding (delta_i w x.2) := (constant_binary_matrix_regulated embed_upper_left_neg_zero_binary).sub_2 (family_pred_preserved_under_conj_transpose fun a b =>
      ⟨∑ j, MvPolynomial.X (Sum.inr j) * MvPolynomial.C ((w j a : ℂ) * (w j b : ℂ)), by
        funext x
        simp [ev, delta_i]⟩)
    simpa only [← embed_upper_left_neg_add, zero_add] using this
  have a2 := (constant_binary_matrix_regulated identity_matrix_entries_are_zero_or_one).sub_2 a1
  have a3 : ∀ q : doubled_fin g × doubled_fin g, matrix_entrywise_polynomial_growth_bound ev.range fun _ => (single q.1 q.2 1 : Matrix (doubled_fin g) (doubled_fin g) ℂ) :=
    fun q => constant_binary_matrix_regulated (matrix_unit_entries_are_zero_or_one q)
  choose pair_relation_def h0 using fun k : doubled_fin_pair g =>
    (a1.mul (matrix_entrywise_polynomial_growth_bound.primrec_fst_of_tuple a0 ((a3 k.1).sub_2 ((a1.mul (a3 k.1)).mul a2)))).mul a2 k.2.1 k.2.2
  choose bad_reduction_condition h1 using fun k : doubled_fin_pair g => a1.mul (matrix_entrywise_polynomial_growth_bound.primrec_fst_of_tuple a0 ((a2.mul (a3 k.1)).mul a1)) k.2.1 k.2.2
  choose galois_root_adjoin h2 using fun k : doubled_fin_pair g => (matrix_entrywise_polynomial_growth_bound.primrec_fst_of_tuple a0 ((a2.mul (a3 k.1)).mul a1)).mul a2 k.2.1 k.2.2
  refine ⟨fun l => ![pair_relation_def l.2, bad_reduction_condition l.2, galois_root_adjoin l.2] l.1, fun d ζ => ?_⟩
  rw [stabilizer_char _ _ (embed_upper_left_neg_mul_self _ _)]
  constructor
  · intro h
    refine matrix_property_by_entrywise_induction _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q => ⟨?_, ?_, ?_⟩
    · have e : Y + Y' - lie_ideal_dimension_bounds (delta_i w ζ) * (Y + Y') * (1 - lie_ideal_dimension_bounds (delta_i w ζ)) =
          (Y - lie_ideal_dimension_bounds (delta_i w ζ) * Y * (1 - lie_ideal_dimension_bounds (delta_i w ζ))) +
            (Y' - lie_ideal_dimension_bounds (delta_i w ζ) * Y' * (1 - lie_ideal_dimension_bounds (delta_i w ζ))) := by noncomm_ring
      rw [e]
      simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
    · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero,
        and_self]
    · ext i j
      exact (congrFun (h0 (q, (i, j))) (d, ζ)).symm.trans (h (0, (q, (i, j))))
    · ext i j
      exact (congrFun (h1 (q, (i, j))) (d, ζ)).symm.trans (h (1, (q, (i, j))))
    · ext i j
      exact (congrFun (h2 (q, (i, j))) (d, ζ)).symm.trans (h (2, (q, (i, j))))
  · rintro h ⟨l, k⟩
    have := h (single k.1.1 k.1.2 1)
    fin_cases l
    · exact (congrFun (h0 k) (d, ζ)).trans (congrFun (congrFun this.1 _) _)
    · exact (congrFun (h1 k) (d, ζ)).trans (congrFun (congrFun this.2.1 _) _)
    · exact (congrFun (h2 k) (d, ζ)).trans (congrFun (congrFun this.2.2 _) _)

end matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry
