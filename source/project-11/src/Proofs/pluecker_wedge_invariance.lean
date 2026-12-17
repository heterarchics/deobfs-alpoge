import Proofs.minkowski_lattice_bound
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem scalar_mul_height_and_lattice_definitions_2 {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    max_minors_matrix (fun a => c a • u a) = (∏ a, c a) • max_minors_matrix u := by
  funext I
  simp only [max_minors_matrix, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem matrix_det_height_and_lattice_definitions {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    max_minors_matrix (fun b => ∑ a, P a b • u a) = P.det • max_minors_matrix u := by
  funext I
  simp only [max_minors_matrix, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (index_to_s_subset n s I a)) =
      (Matrix.of fun a b => u b (index_to_s_subset n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem scalar_mul_height_and_lattice_definitions_3 {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    reindex_max_minors (fun r => m r • L r) J = (∏ a, m (J a)) • reindex_max_minors L J :=
  scalar_mul_height_and_lattice_definitions_2 (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem invariant_row_scaling {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    orthogonality_submodule (fun r => m r • L r) om = orthogonality_submodule L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext subspace_membership_implies_domain
  show (∀ J : Fin k → Fin R, reindex_max_minors (fun r => m r • L r) J ⬝ᵥ om = 0 →
      reindex_max_minors (fun r => m r • L r) J ⬝ᵥ subspace_membership_implies_domain = 0) ↔
    ∀ J : Fin k → Fin R, reindex_max_minors L J ⬝ᵥ om = 0 → reindex_max_minors L J ⬝ᵥ subspace_membership_implies_domain = 0
  simp only [scalar_mul_height_and_lattice_definitions_3, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem invariant_form_scaling {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : orthogonality_submodule L (c • om) = orthogonality_submodule L om := by
  ext subspace_membership_implies_domain
  show (∀ J : Fin k → Fin R, reindex_max_minors L J ⬝ᵥ (c • om) = 0 → reindex_max_minors L J ⬝ᵥ subspace_membership_implies_domain = 0) ↔
    ∀ J : Fin k → Fin R, reindex_max_minors L J ⬝ᵥ om = 0 → reindex_max_minors L J ⬝ᵥ subspace_membership_implies_domain = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem pluecker_condition_from_submodule {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : orthogonality_submodule L (max_minors_matrix u) = Submodule.span K {max_minors_matrix u}) : is_special_submodule L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have h_ring_extension : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ h_ring_extension (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : submodule_basis_vectors T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc submodule_basis_vectors T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have det_bound_divisibility : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, matrix_det_height_and_lattice_definitions, invariant_form_scaling L det_bound_divisibility.ne_zero, hE,
    Submodule.span_singleton_smul_eq det_bound_divisibility]

omit [NumberField K] in
theorem span_of_eq (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (restrict_columns x k hk)) = bool_injection x k := by
  unfold bool_injection restrict_columns
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

omit [NumberField K] in
theorem finrank_eq_k {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (bool_injection x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← span_of_eq x hk, finrank_span_eq_card (b := restrict_columns x k hk) h, Fintype.card_fin]

omit [NumberField K] in
theorem monotone_height_and_lattice_definitions_3 (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : bool_injection x k ≤ bool_injection x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem zero_eq_bot_height_and_lattice_definitions (x : Fin n → Fin n → K) : bool_injection x 0 = ⊥ := by
  simp [bool_injection]

theorem n_eq_top {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : bool_injection x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [bool_injection, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem mem_height_and_lattice_definitions (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    restrict_columns x k hk a ∈ bool_injection x k := by
  rw [← span_of_eq x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem pluecker_from {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (from_membership : 1 ≤ k)
    (hE : orthogonality_submodule L (max_minors_matrix (restrict_columns x k hk.le)) =
      Submodule.span K {max_minors_matrix (restrict_columns x k hk.le)}) : is_special_submodule L (bool_injection x k) := by
  have hfr := finrank_eq_k hli hk.le
  refine pluecker_condition_from_submodule L hfr (mem_height_and_lattice_definitions x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem log_sum_bound_polynomial_system_degree_bounds {n drop_first_var_aeval : ℕ} (lam : Fin n → ℝ) (ring_equiv_mul_div_identity : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (drop_first_var_ge_one : 1 ≤ drop_first_var_aeval) (h_drop_le : drop_first_var_aeval ≤ n) (h_lambda_le_one : ∀ h : drop_first_var_aeval - 1 < n, lam ⟨drop_first_var_aeval - 1,
        h⟩ ≤ 1)
    {q : ℝ} (zero_character_bounded_denominator : 0 ≤ q)
    (hE : ∀ k (hk : k < n), drop_first_var_aeval ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have nonvanishing_log_representation : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (h_lambda_le_one (by omega))
      simpa using Real.log_nonpos (ring_equiv_mul_div_identity _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < drop_first_var_aeval
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (h_lambda_le_one (by omega))
        have h2 := Real.log_nonpos (ring_equiv_mul_div_identity _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) zero_character_bounded_denominator
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (ring_equiv_mul_div_identity _).ne' (ring_equiv_mul_div_identity _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have h_summable_norm : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => nonvanishing_log_representation j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [h_summable_norm n]
  rw [h2] at h1
  linarith

theorem bound_product_lower_bounds (c₃ c7_nonneg computable_cs h_computable_5 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + c7_nonneg + h_computable_5 + 1) * ((computable_cs : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (computable_cs : ℝ) + 1 + R * (n + computable_cs + h_computable_5) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((c7_nonneg : ℝ) * ((computable_cs : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (h_computable_5 + computable_cs + 1) + (c₃ : ℝ) * ((computable_cs : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_matrix_eq : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_integrally_closed : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ h_matrix_eq (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ c7_nonneg := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ computable_cs := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ h_computable_5 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_prod_bound_2 : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have norm_sum_eq_m : M = ((c₃ : ℝ) + c7_nonneg + h_computable_5 + 1) * ((computable_cs : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + c7_nonneg + h_computable_5 + 1 → a * ((computable_cs : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((computable_cs : ℝ) + 1) ≤ ((c₃ : ℝ) + c7_nonneg + h_computable_5 + 1) * ((computable_cs : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have eval_rename_sum_inr_eq_aeval_map : ((c₃ : ℝ) + c7_nonneg + h_computable_5 + 1) * ((computable_cs : ℝ) + 1) ≤ M := by
      rw [norm_sum_eq_m]
      exact le_mul_of_one_le_right (by positivity) h_prod_bound_2
    linarith
  have omega1_relation : ((c₃ : ℝ) + h_computable_5 + 1) * ((computable_cs : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have poly_bound : (c7_nonneg : ℝ) * ((computable_cs : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have m_pos_x : 0 ≤ M := le_trans (by positivity) omega1_relation
  have h_product_lower_bound_2 : (computable_cs : ℝ) + 1 + R * (n + computable_cs + h_computable_5) ≤ M := by
    have e1 : 0 ≤ ((computable_cs : ℝ) + 1) * ((h_computable_5 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((computable_cs : ℝ) + 1 + R * (n + computable_cs + h_computable_5)) := by
      ring_nf
      positivity
    have g1 : ((h_computable_5 : ℝ) + 1) * ((computable_cs : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + c7_nonneg + h_computable_5 + 1) * ((computable_cs : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((computable_cs : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (h_computable_5 : ℝ) + 1 ≤ (c₃ : ℝ) + c7_nonneg + h_computable_5 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have eta2_over_eta3_cubed := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have z_sub_x_ne_zero : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg m_pos_x (by linarith)) z_sub_x_ne_zero
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨m_pos_x, h_product_lower_bound_2, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) m_pos_x
    linarith
  · have e1 := mul_le_mul_of_nonneg_left poly_bound
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have choice_I2_lower_bound : (n : ℝ) * (h_computable_5 + computable_cs + 1) + (c₃ : ℝ) * ((computable_cs : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + h_computable_5 + 1) * ((computable_cs : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + h_computable_5 + 1) * ((computable_cs : ℝ) + 1)) -
          ((n : ℝ) * (h_computable_5 + computable_cs + 1) + (c₃ : ℝ) * ((computable_cs : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have choice_alpha_exponential_bound := mul_le_mul_of_nonneg_left omega1_relation (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have choice_lower_bound : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have choice_K_times_bound_choice_cardinality_bounds_2 := mul_le_mul_of_nonneg_right choice_lower_bound m_pos_x
    have choice_K_times_bound_choice_cardinality_bounds_3 := mul_le_mul_of_nonneg_left (choice_I2_lower_bound.trans (choice_alpha_exponential_bound.trans choice_K_times_bound_choice_cardinality_bounds_2))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
