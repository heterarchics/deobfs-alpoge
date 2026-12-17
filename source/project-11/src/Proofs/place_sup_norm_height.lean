import Proofs.compound_matrix_bounds
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.adjoin_derivation_lift
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem infinite_place_norm_nonneg (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infinite_place_sup_norm_height_and_lattice_definitions w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem finite_place_max_nonneg_minkowski_bound_3 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finite_place_sup_norm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem infinite_place_coord_le_max_height_bounds_and_product_formulas (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infinite_place_sup_norm_height_and_lattice_definitions w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem finite_place_max_ge_component (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finite_place_sup_norm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem finite_place_mul_support {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => finite_place_sup_norm v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v boolean_component_weight
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply boolean_component_weight
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (finite_place_max_ge_component v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem finite_place_integral_le_one_place_height_bounds (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem place_le_house_height_and_lattice_definitions (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem finite_place_norm_integral_bound (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    finite_place_sup_norm v x ≤ 1 :=
  Real.iSup_le (fun i => finite_place_integral_le_one_place_height_bounds v (hx i)) zero_le_one

theorem infinite_place_mult_product_bound {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem finite_support_extension {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, finite_place_sup_norm v x) = ∏ v ∈ F, finite_place_sup_norm v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := finite_place_mul_support hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v boolean_component_weight => by simp [boolean_component_weight], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v boolean_component_weight => by simp [boolean_component_weight]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v boolean_component_weight => by simp [boolean_component_weight]

open Classical in
theorem place_product_inequality {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * infinite_place_sup_norm_height_and_lattice_definitions w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ finite_place_sup_norm v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ v ∈ B, finite_place_sup_norm v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * height_product_height_and_lattice_definitions x) := by
  classical
  obtain ⟨F, effective_transfer_property_holds, pair_weight_measure_pos, h_nonzero_3⟩ := finite_support_extension hx hy B
  have hP := prod_abs_eq_one hy
  rw [pair_weight_measure_pos, ← Finset.prod_sdiff effective_transfer_property_holds, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : height_product_height_and_lattice_definitions x = ((∏ w ∈ Finset.univ \ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ w ∈ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) *
      ((∏ v ∈ F \ B, finite_place_sup_norm v x) * ∏ v ∈ B, finite_place_sup_norm v x) := by
    rw [height_product_height_and_lattice_definitions, h_nonzero_3, Finset.prod_sdiff effective_transfer_property_holds, Finset.prod_sdiff (Finset.subset_univ A)]
  have main_implication_one_holds_number_theoretic_transfer : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, finite_place_sup_norm v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ v ∈ B, finite_place_sup_norm v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_place_norm_nonneg w x) _)
      (Finset.prod_nonneg fun v _ => finite_place_max_nonneg_minkowski_bound_3 v x)
  have imaginary_part_inequality : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w
      y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have norm_inv_two_complex_le_one : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (infinite_place_norm_nonneg w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) *
        ∏ v ∈ F \ B, finite_place_sup_norm v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, finite_place_sup_norm v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right main_implication_one_holds_number_theoretic_transfer imaginary_part_inequality) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg norm_inv_two_complex_le_one hX2) imaginary_part_inequality)
      _ = _ := by ring
  calc (∏ w ∈ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ v ∈ B, finite_place_sup_norm v x
      = ((∏ w ∈ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ v ∈ B, finite_place_sup_norm v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ v ∈ B, finite_place_sup_norm v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) *
            ∏ v ∈ F \ B, finite_place_sup_norm v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem infinite_place_norm_one (w : InfinitePlace K) : infinite_place_sup_norm_height_and_lattice_definitions w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [infinite_place_sup_norm_height_and_lattice_definitions]

theorem finite_place_norm_one (v : FinitePlace K) : finite_place_sup_norm v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [finite_place_sup_norm]

theorem global_height_one : height_product_height_and_lattice_definitions (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [height_product_height_and_lattice_definitions, infinite_place_norm_one, finite_place_norm_one]

open Classical in
theorem integral_element_product_lower_bound_determinant_compound_bounds {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := place_product_inequality (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero
      (congrFun h 0)) hz hc
    (fun w => by rw [infinite_place_norm_one, mul_one]; exact hinf w)
    (fun v => by rw [finite_place_norm_one]; exact finite_place_integral_le_one_place_height_bounds v hzi) A B
  simpa [infinite_place_norm_one, finite_place_norm_one, global_height_one] using h

theorem global_height_upper_bound {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    height_product_height_and_lattice_definitions x ≤ (∏ w, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ∏ v ∈ B, finite_place_sup_norm v x := by
  classical
  obtain ⟨F, effective_transfer_property_holds, -, h_nonzero_3⟩ := finite_support_extension hx one_ne_zero B
  rw [height_product_height_and_lattice_definitions, h_nonzero_3, ← Finset.prod_sdiff effective_transfer_property_holds]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_place_norm_nonneg w x) _)
  calc (∏ v ∈ F \ B, finite_place_sup_norm v x) * ∏ v ∈ B, finite_place_sup_norm v x ≤ 1 * ∏ v ∈ B, finite_place_sup_norm v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => finite_place_max_nonneg_minkowski_bound_3 v x)
          fun v _ => finite_place_norm_integral_bound v hxi) (Finset.prod_nonneg fun v _ => finite_place_max_nonneg_minkowski_bound_3 v x)
    _ = _ := one_mul _


omit [NumberField K] in
theorem schwarz_lemma_with_adjugate_bound {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (boolean_component_weight : bounded_sum_property v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : max_minors_matrix (restrict_columns x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, reindex_max_minors L J ⬝ᵥ max_minors_matrix (restrict_columns x k hk) = 0 →
      reindex_max_minors L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      reindex_max_minors L (fun a => f (index_to_s_subset n k J a)) ⬝ᵥ max_minors_matrix (restrict_columns x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((compound_matrix k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (reindex_max_minors L (fun a => f (index_to_s_subset n k J a)) ⬝ᵥ max_minors_matrix (restrict_columns x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (index_to_s_subset n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with b_def
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h_ratio_quantity_eq
  set ω := max_minors_matrix (restrict_columns x k hk) with h_omega_def
  set Y := ⨆ l, v (y l) with h_y_def_3
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have term_tsywvi : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [b_def, h_ratio_quantity_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, reindex_max_minors L (fun a => f (index_to_s_subset n k J a)) ⬝ᵥ ω = (compound_matrix k B *ᵥ ω) J :=
    fun J => (compound_matrix_of_rows_eval L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (index_to_s_subset n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have product_bound_pow : ∀ J : Fin (n.choose k), 0 < ∏ b, β (index_to_s_subset n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have kernel_nonzero : (Finset.univ.filter fun J : Fin (n.choose k) => (compound_matrix k B *ᵥ ω) J ≠
      0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (compound_matrix_injective hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (index_to_s_subset n k J b)) kernel_nonzero
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ exists_orthogonal_nilpotent_element
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((compound_matrix k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [compound_matrix_of_rows_eval, dotProduct]
    have h := boolean_component_weight (Fin (n.choose k))
      (fun I' => reindex_max_minors L (fun a => f (index_to_s_subset n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (term_tsywvi I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := det_bound_from_entry_bounds boolean_component_weight
          (Matrix.of fun a b => L (f (index_to_s_subset n k J b)) (index_to_s_subset n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [reindex_max_minors, max_minors_matrix] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have h_e_eq_zero : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set valuation_subring_integral := (κ k.factorial * E ^ k * ((∏ a, β (index_to_s_subset n k I a))⁻¹ * (∏ b, α (index_to_s_subset n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with valuation_subring_integral_2
  have log_lower_bound : 0 ≤ valuation_subring_integral :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h_e_eq_zero _))
      (mul_nonneg (inv_nonneg.mpr (product_bound_pow I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have log_height_bound : ∀ J, v (compound_matrix k (adjugate (B * X)) I J * (compound_matrix k B *ᵥ y) J) ≤ valuation_subring_integral := by
    intro J
    by_cases left_kernel_of_one_minus_eps : (compound_matrix k B *ᵥ ω) J = 0
    · have h0 : (compound_matrix k B *ᵥ y) J = 0 := by
        rw [compound_matrix_of_rows_eval]
        exact hy _ (by rw [hθ]; exact left_kernel_of_one_minus_eps)
      rw [h0, mul_zero, map_zero]
      exact log_lower_bound
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h_e_eq_zero _))
          (mul_nonneg (inv_nonneg.mpr (product_bound_pow I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (compound_matrix_entry_bound boolean_component_weight hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (product_bound_pow I).le)) (mul_nonneg (hκ _) (pow_nonneg h_e_eq_zero _))
      exact inv_anti₀ (hPα J₀) (exists_orthogonal_nilpotent_element J left_kernel_of_one_minus_eps)
  have hδ : B.det ^ k * (compound_matrix k (adjugate X) *ᵥ y) I =
      ∑ J, compound_matrix k (adjugate (B * X)) I J * (compound_matrix k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (compound_adjugate_product_identity k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (compound_matrix k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * valuation_subring_integral := by
    rw [hδ]
    simpa [Fintype.card_fin] using boolean_component_weight (Fin (n.choose k)) _ valuation_subring_integral log_lower_bound log_height_bound
  have theta_shift_ne_zero : v ((compound_matrix k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (index_to_s_subset n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [h_omega_def, ← (implies_polynomial_system_degree_bounds K n k B B).2.2 (restrict_columns x k hk)]
    exact det_bound_from_entry_bounds boolean_component_weight _ (fun a => α (index_to_s_subset n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [restrict_columns] using hG _ _)
  have h_ne_2 := (hPα J₀).ne'
  have h_mem_dual := (product_bound_pow I).ne'
  calc v B.det ^ k * v ((compound_matrix k (adjugate X) *ᵥ y) I) *
        v (reindex_max_minors L (fun a => f (index_to_s_subset n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (compound_matrix k (adjugate X) *ᵥ y) I) * v ((compound_matrix k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * valuation_subring_integral) *
        (κ k.factorial * ((∏ a, α (index_to_s_subset n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum theta_shift_ne_zero (v.nonneg _) (mul_nonneg (hκ _) log_lower_bound)
    _ = _ := by
        rw [valuation_subring_integral_2, hE]
        field_simp
        ring

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.adjoin_derivation_lift
