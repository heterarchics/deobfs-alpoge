import Proofs.log_factorial_inequality
import Proofs.place_sup_norm_bounds
import Proofs.finite_place_product_formula
import Proofs.degree_growth_bounds
section

noncomputable section

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix adjoin_derivation_lift

theorem derived_function_has_property {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : log_product_bound_property C₃) : span_equality_bound (cubic_exp_bound
    C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T h_infinite_place main_upper_bound_expression hF a b x lam exists_orthogonal_nilpotent_element k hk from_membership sieve_nonzero_cond
  by_contra kernel_nonzero
  set ω := max_minors_matrix (restrict_columns x k hk.le) with h_omega_def
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h_ratio_quantity_eq
  set I₀ := canonical_k_subset_fin n k hk.le with hI₀
  have moller_character_formula : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨is_homogeneous_2, hmono⟩ := main_result_height_axioms_conjunction.2.2.2.2.2.2.2 K n R L T h_infinite_place main_upper_bound_expression hF a b x lam exists_orthogonal_nilpotent_element
  have h_extra_16 : 0 ≤ Real.log |(discr K : ℝ)| := (main_result_height_axioms_conjunction.2.2.2.2.2.2.1 K n R L T).1
  have h_is_integral_3 : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (exists_orthogonal_nilpotent_element.2 j).1.1 i
  have integral_product_lift : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have term_pyyjrw : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have h_det_ne_zero_3 : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp exists_orthogonal_nilpotent_element.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have h_weighted_monomial_bound : compound_matrix k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← pi_single_via_embedding hk.le, ← (implies_polynomial_system_degree_bounds K n k X X).2.2, h_omega_def]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    intro h
    have h2 := congrFun (compound_matrix_injective h_det_ne_zero_3 (h_weighted_monomial_bound.trans h)) I₀
    simp at h2
  have omega_in_orthogonal : ω ∈ orthogonality_submodule L ω := membership_in_orthogonal_complement.mpr fun J left_kernel_of_one_minus_eps => left_kernel_of_one_minus_eps
  obtain ⟨ω₁, h_omega1_notin_span, hω₁⟩ : ∃ ω₁ ∈ orthogonality_submodule L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push_neg at h
    exact kernel_nonzero (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr omega_in_orthogonal)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp h_orthogonal_nilpotent
  let φ : ({g : Fin k → Fin R // reindex_max_minors L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => reindex_max_minors L g.1) (fun _ => Pi.single c₀ 1)
  have h_deformation : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have omega_in_submodule : ω₂ ∈ orthogonality_submodule L ω := Submodule.sub_mem _ h_omega1_notin_span (Submodule.smul_mem _ _ omega_in_orthogonal)
    have h_deriv_bound_3 : ω c₀ ≠ 0 := hc₀
    have h_omega2_zero : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h_deriv_bound_3, sub_self]
    have h_omega2_ne_zero : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have h_trace_zero : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact membership_in_orthogonal_complement.mp omega_in_submodule g hg
        · simp [φ, single_dotProduct, h_omega2_zero]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply h_omega2_ne_zero
    funext l
    have := h_trace_zero (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have reindex_max_minors_mem : ∀ (g : Fin k → Fin R) l, reindex_max_minors L g l ∈ S := fun g l =>
    det_mem_subring_height_bounds_and_product_formulas S _ fun a b => (term_pyyjrw _).mpr (integral_product_lift _ _)
  have quasiconvex_descendant : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact reindex_max_minors_mem g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have h_infinite_place_bound : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (reindex_max_minors L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := det_bound_from_entry_bounds (identity_bound_for_absolute_value w.1) (Matrix.of fun a b => L (g b) (index_to_s_subset n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (adjoin_derivation_lift.place_le_house_height_and_lattice_definitions w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact h_infinite_place_bound w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, h_witness_28, hyS, hyv⟩ := hilbert_null_vector_bound (Nat.choose_pos hk.le) φ h_deformation
  have h_y_witness : ∀ g : Fin k → Fin R, reindex_max_minors L g ⬝ᵥ ω = 0 → reindex_max_minors L g ⬝ᵥ y = 0 :=
    fun g hg => h_witness_28 (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using h_witness_28 (Sum.inr ())
  have h_decomp_2 : ∀ l, IsIntegral ℤ (y l) := fun l => (term_pyyjrw _).mp (hyS S quasiconvex_descendant l)
  set bounded_by_m : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with h_l1_norm_height
  have shift_le_nonneg : 0 ≤ bounded_by_m := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ bounded_by_m := fun w l =>
    hyv w.1 _ (identity_bound_for_absolute_value w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := compound_matrix k (adjugate X) *ᵥ y with h_det_eq_4
  obtain ⟨I, h_interval_ne_zero, h_witness_22⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push_neg at h
    have h_exp_eq : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have h_x_eq_four_y_sq : X.det ^ k • y = δ I₀ • ω := by
      have h1 : compound_matrix k X *ᵥ δ = X.det ^ k • y := by
        have intro_hypothesis_4 := compound_matrix_right_inverse k X
        calc compound_matrix k X *ᵥ δ = (compound_matrix k X * compound_matrix k (adjugate X)) *ᵥ y := by
              rw [h_det_eq_4, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [intro_hypothesis_4, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = compound_matrix k X *ᵥ δ := h1.symm
        _ = compound_matrix k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ h_exp_eq
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, h_weighted_monomial_bound]
    have h2 := congrFun h_x_eq_four_y_sq c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at h_x_eq_four_y_sq
    exact hy0 ((smul_eq_zero.mp h_x_eq_four_y_sq).resolve_left (pow_ne_zero _ h_det_ne_zero_3))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine det_mem_subring_height_bounds_and_product_formulas S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (term_pyyjrw _).mpr (h_is_integral_3 c r)
  have h_det_integral_2 : IsIntegral ℤ (δ I) := by
    rw [← term_pyyjrw, h_det_eq_4]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (det_mem_subring_height_bounds_and_product_formulas S _ fun a b => hadj _ _) (hyS S quasiconvex_descendant J)
  have omega_integral : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (term_pyyjrw _).mp (det_mem_subring_height_bounds_and_product_formulas S _ fun a b => (term_pyyjrw _).mpr (h_is_integral_3 _ _))
  have submatrix_det_ne_zero : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (h_infinite_place w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (h_infinite_place w i) j)).mp (hF.1 w))).ne_zero
  have h_matrix_prop : ∀ v ∈ T, (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det ≠ 0 := fun v boolean_component_weight =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (main_upper_bound_expression v i) j)).mp (hF.2 v boolean_component_weight))).ne_zero
  have scalar_point_eq_zero : ∀ v : FinitePlace K, 0 < finite_place_abs_norm_height_and_lattice_definitions v := fun v => by
    unfold finite_place_abs_norm_height_and_lattice_definitions
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have h_poly_weight_bounded : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (h_infinite_place w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_infinite_place w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(exists_orthogonal_nilpotent_element.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_infinite_place w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h_group : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (main_upper_bound_expression v i) j) *ᵥ x j) i) ≤ finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ)) * 1 := by
    intro v boolean_component_weight i j
    rw [mul_one]
    exact (exists_orthogonal_nilpotent_element.2 j).1.2 v boolean_component_weight i
  have hinf := fun w : InfinitePlace K => schwarz_lemma_with_adjugate_bound (identity_bound_for_absolute_value w.1)
    (fun m => Nat.cast_nonneg m) L (h_infinite_place w) (submatrix_det_ne_zero w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) is_homogeneous_2 (h_poly_weight_bounded w) (Real.exp_pos h₁).le
    (fun r l => (adjoin_derivation_lift.place_le_house_height_and_lattice_definitions w _).trans (hL r l).2) hk.le h_orthogonal_nilpotent y h_y_witness I
  choose log_frame_det h_choose_6 j_eq_formula using hinf
  have hfin := fun (v : FinitePlace K) (boolean_component_weight : v ∈ T) => schwarz_lemma_with_adjugate_bound
    (ultrametric_bounded_sum_property v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (main_upper_bound_expression v) (h_matrix_prop v boolean_component_weight) x
    (fun i => finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (scalar_point_eq_zero v) _)
    (fun _ => one_pos) (h_group v boolean_component_weight) zero_le_one (fun r l => finite_place_integral_le_one_place_height_bounds v (integral_product_lift r l))
    hk.le h_orthogonal_nilpotent y h_y_witness I
  choose! index_set_from_subset index_set h_index_set_def using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => is_homogeneous_2 j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (index_to_s_subset n k I b))⁻¹ with hρ
  have h_delta_bound_2 : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (is_homogeneous_2 _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (is_homogeneous_2 _).le))
  have h_pos_n : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set idempotent_decomposition_properties : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with solution_bundle_eq
  have solution_bundle_nonneg : 0 < idempotent_decomposition_properties := by rw [solution_bundle_eq]; positivity
  have h_shift_le_out : 0 < bounded_by_m := by rw [h_l1_norm_height]; positivity
  have h_lies_over : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (h_infinite_place w i) j).det ^ k * w (δ I) *
        w (reindex_max_minors L (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) ⬝ᵥ ω) ≤
      idempotent_decomposition_properties * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * bounded_by_m * ρ := fun w =>
    (j_eq_formula w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) shift_le_nonneg) (mul_nonneg solution_bundle_nonneg.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) h_delta_bound_2)
  have h_q_exists_4 : ∀ v ∈ T,
      v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det ^ k * v (δ I) *
        v (reindex_max_minors L (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) ⬝ᵥ ω) ≤
      (∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ))) ^ k := by
    intro v boolean_component_weight
    have h_r_bound_le_qy : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => finite_place_integral_le_one_place_height_bounds v (h_decomp_2 l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (scalar_point_eq_zero v) _).le) _
    refine (h_index_set_def v boolean_component_weight).trans ?_
    calc _ = (∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left h_r_bound_le_qy hP0
      _ = _ := mul_one _
  have log_bound := product_power_inequality_height_bounds_and_product_formulas (k := k) T
    (fun w => w (Matrix.of fun i j => L (h_infinite_place w i) j).det) (fun w => w (δ I))
    (fun w => w (reindex_max_minors L (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) ⬝ᵥ ω))
    (fun w => idempotent_decomposition_properties * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * bounded_by_m * ρ)
    (fun v => v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det) (fun v => v (δ I))
    (fun v => v (reindex_max_minors L (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    h_lies_over h_q_exists_4
  have hU : (∏ w : InfinitePlace K,
        (idempotent_decomposition_properties * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * bounded_by_m * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ))) ^ k =
      idempotent_decomposition_properties ^ d * bounded_by_m ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (idempotent_decomposition_properties * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * bounded_by_m * ρ) ^ w.mult =
        (idempotent_decomposition_properties * bounded_by_m * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (idempotent_decomposition_properties * bounded_by_m * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, product_formula_exp_identity]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T h_infinite_place main_upper_bound_expression hF a b x lam exists_orthogonal_nilpotent_element
  have hbound_3 : (∏ j, lam j) ^ d * Real.exp (lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * minkowski_bound_constant K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := integral_element_product_lower_bound_determinant_compound_bounds h_witness_22 h_det_integral_2 (house_nonneg (δ I))
      (fun w => adjoin_derivation_lift.place_le_house_height_and_lattice_definitions w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set evaluation_construction_data : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with h_finrank_bound_2
  have h_one_le_interp : 1 ≤ evaluation_construction_data := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have h_gamma : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => h_infinite_place w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => main_upper_bound_expression v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => h_infinite_place w = γ),
          w (Matrix.of fun i j => L (h_infinite_place w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => main_upper_bound_expression v = γ), v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det) *
        evaluation_construction_data ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have h_c_times_e_ne_zero : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => h_infinite_place w = γ),
          w (Matrix.of fun i j => L (h_infinite_place w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => main_upper_bound_expression v = γ), v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases kernel_nonzero : (Finset.univ.filter fun w => h_infinite_place w = γ).Nonempty ∨
        (T.filter fun v => main_upper_bound_expression v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases kernel_nonzero with ⟨w, hw⟩ | ⟨v, boolean_component_weight⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact submatrix_det_ne_zero w
        · rw [Finset.mem_filter] at boolean_component_weight
          rw [← boolean_component_weight.2]
          exact h_matrix_prop v boolean_component_weight.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (term_pyyjrw _).mp (det_mem_subring_height_bounds_and_product_formulas S _ fun i j => (term_pyyjrw _).mpr (integral_product_lift _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ evaluation_construction_data := fun w =>
        (det_bound_from_entry_bounds (identity_bound_for_absolute_value w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (adjoin_derivation_lift.place_le_house_height_and_lattice_definitions w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [h_finrank_bound_2]))
      have h1 := integral_element_product_lower_bound_determinant_compound_bounds hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => h_infinite_place w = γ) (T.filter fun v => main_upper_bound_expression v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => h_infinite_place w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => h_infinite_place w = γ),
            w (Matrix.of fun i j => L (h_infinite_place w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => main_upper_bound_expression v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => main_upper_bound_expression v = γ), v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det :=
        Finset.prod_congr rfl fun v boolean_component_weight => by rw [(Finset.mem_filter.mp boolean_component_weight).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((infinite_place_mult_product_bound h_one_le_interp _).trans_eq (by rw [hd])) h_c_times_e_ne_zero)
    · rw [not_or] at kernel_nonzero
      rw [Finset.not_nonempty_iff_eq_empty.mp kernel_nonzero.1, Finset.not_nonempty_iff_eq_empty.mp kernel_nonzero.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ h_one_le_interp
  have product_ineq_places := product_inequality_over_place_classes h_infinite_place T main_upper_bound_expression (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (h_infinite_place w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det) h_gamma (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at product_ineq_places
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have c2_ge_one : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨h_rel_bound_3, exists_uniform_rank_bound⟩ := main_result_height_axioms_conjunction.2.2.1 K _ ω h_orthogonal_nilpotent
  have h_det_ne_zero_4 : (d : ℝ) ≠ 0 := moller_character_formula.ne'
  have h_log_height_eq : Real.log (height_product_height_and_lattice_definitions ω) = (d : ℝ) * degree_weight_finsupp ω := by
    rw [degree_weight_finsupp, hd]
    field_simp
  have homogeneous_eval : 1 ≤ height_product_height_and_lattice_definitions ω := by
    have h0 : 0 ≤ Real.log (height_product_height_and_lattice_definitions ω) := by rw [h_log_height_eq]; exact mul_nonneg moller_character_formula.le exists_uniform_rank_bound
    exact (Real.log_nonneg_iff h_rel_bound_3).mp h0
  have forall_gamma : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) = γ),
          infinite_place_sup_norm_height_and_lattice_definitions w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) = γ), finite_place_sup_norm v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) = γ),
          w (reindex_max_minors L (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) = γ),
          v (reindex_max_minors L (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) ⬝ᵥ ω)) * (c₂ ^ d * height_product_height_and_lattice_definitions ω) := by
    intro γ
    by_cases kernel_nonzero : (Finset.univ.filter fun w => (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) =
        γ).Nonempty ∨
        (T.filter fun v => (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) = γ).Nonempty
    · have h_dist_bound : reindex_max_minors L γ ⬝ᵥ ω ≠ 0 := by
        rcases kernel_nonzero with ⟨w, hw⟩ | ⟨v, boolean_component_weight⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h_choose_6 w
        · rw [Finset.mem_filter] at boolean_component_weight
          rw [← boolean_component_weight.2]
          exact index_set v boolean_component_weight.1
      have h_place_bound_7 : ∀ w : InfinitePlace K, w (reindex_max_minors L γ ⬝ᵥ ω) ≤ c₂ * infinite_place_sup_norm_height_and_lattice_definitions w ω := by
        intro w
        have h := identity_bound_for_absolute_value w.1 (Fin (n.choose k)) (fun l => reindex_max_minors L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * infinite_place_sup_norm_height_and_lattice_definitions w ω)
          (mul_nonneg (by positivity) (adjoin_derivation_lift.infinite_place_norm_nonneg w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (h_infinite_place_bound w γ l) (infinite_place_coord_le_max_height_bounds_and_product_formulas w ω l) (apply_nonneg _ _) (by positivity))
        calc w (reindex_max_minors L γ ⬝ᵥ ω) = w.1 (∑ l, reindex_max_minors L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * infinite_place_sup_norm_height_and_lattice_definitions w ω := by rw [Fintype.card_fin, hc₂]; ring
      have place_norm_bound : ∀ v : FinitePlace K, v (reindex_max_minors L γ ⬝ᵥ ω) ≤ finite_place_sup_norm v ω := by
        intro v
        have h := ultrametric_bounded_sum_property v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => reindex_max_minors L γ l * ω l) (finite_place_sup_norm v ω) (adjoin_derivation_lift.finite_place_max_nonneg_minkowski_bound_3 v ω) (fun l => by
            rw [map_mul]
            calc v.1 (reindex_max_minors L γ l) * v.1 (ω l) ≤ 1 * finite_place_sup_norm v ω :=
                  mul_le_mul (finite_place_integral_le_one_place_height_bounds v ((term_pyyjrw _).mp (reindex_max_minors_mem γ l))) (finite_place_max_ge_component v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = finite_place_sup_norm v ω := one_mul _)
        calc v (reindex_max_minors L γ ⬝ᵥ ω) = v.1 (∑ l, reindex_max_minors L γ l * ω l) := rfl
          _ ≤ 1 * finite_place_sup_norm v ω := h
          _ = finite_place_sup_norm v ω := one_mul _
      have h1 := place_product_inequality h_orthogonal_nilpotent h_dist_bound (by linarith) h_place_bound_7 place_norm_bound
        (Finset.univ.filter fun w => (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) = γ)
        (T.filter fun v => (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) = γ),
            w (reindex_max_minors L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) = γ),
            w (reindex_max_minors L (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) = γ),
            v (reindex_max_minors L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) = γ),
            v (reindex_max_minors L (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v boolean_component_weight => by rw [(Finset.mem_filter.mp boolean_component_weight).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((infinite_place_mult_product_bound c2_ge_one _).trans_eq (by rw [hd])) h_rel_bound_3.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at kernel_nonzero
      rw [Finset.not_nonempty_iff_eq_empty.mp kernel_nonzero.1, Finset.not_nonempty_iff_eq_empty.mp kernel_nonzero.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ c2_ge_one) homogeneous_eval
  have h_product_ineq := product_inequality_over_place_classes (fun w => fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) T
    (fun v => fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) (fun w => infinite_place_sup_norm_height_and_lattice_definitions w ω)
    (fun w => w (reindex_max_minors L (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) ⬝ᵥ ω)) (fun v => finite_place_sup_norm v ω)
    (fun v => v (reindex_max_minors L (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) ⬝ᵥ ω)) forall_gamma
    (fun w => adjoin_derivation_lift.infinite_place_norm_nonneg w ω) (fun v => adjoin_derivation_lift.finite_place_max_nonneg_minkowski_bound_3 v ω)
  have h_iterated_eval := global_height_upper_bound h_orthogonal_nilpotent omega_integral T
  have h_distance_nonneg : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (is_homogeneous_2 _) (is_homogeneous_2 _)
  have h_rho_ratio_le_one : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have local_hyp : 0 < ∏ b, lam (index_to_s_subset n k I b) := Finset.prod_pos fun b _ => is_homogeneous_2 _
    have hl := is_homogeneous_2 ⟨k - 1, by omega⟩
    have h := monotone_weight_product_inequality is_homogeneous_2 hmono hk from_membership h_interval_ne_zero
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (index_to_s_subset n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos local_hyp hl)).mpr h
  have h_cast_nonneg_4 : 0 ≤ (∏ w : InfinitePlace K,
        w (reindex_max_minors L (fun a => h_infinite_place w (index_to_s_subset n k (log_frame_det w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (reindex_max_minors L (fun a => main_upper_bound_expression v (index_to_s_subset n k (index_set_from_subset v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (h_infinite_place w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (main_upper_bound_expression v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have det_ratio_ne_zero : 0 ≤ (∏ j, lam j) ^ d * Real.exp (lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b) := by positivity
  have nonvanishing_log_representation := logarithmic_parametric_inequality h_rel_bound_3 h_distance_nonneg solution_bundle_nonneg h_shift_le_out h_delta_bound_2 det_ratio_ne_zero (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < evaluation_construction_data) h_cast_nonneg_4 hD0 h_iterated_eval h_product_ineq hΔ product_ineq_places
    (log_bound.trans_eq hU) hbound_3 h_rho_ratio_le_one
  rw [Real.log_exp] at nonvanishing_log_representation
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at nonvanishing_log_representation
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (h_infinite_place w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := log_factorial_exp_bound_height_bounds_and_product_formulas hk.le hR1 hh₁
  rw [← solution_bundle_eq, ← h_l1_norm_height, ← hc₂, ← h_finrank_bound_2] at hconst
  have hs : 1 + h₁ ≤ minkowski_bound_constant K h₁ := by unfold minkowski_bound_constant; linarith
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have valuation_subring_matrix_transfer := mul_le_mul_of_nonneg_left hconst moller_character_formula.le
  have lie_adjoint_and_bilinear_forms := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h_log_height_nonneg_2) moller_character_formula.le
  have h_intro_var_17 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have gaussian_sum_period_domain := mul_le_mul_of_nonneg_right h_intro_var_17 (mul_nonneg moller_character_formula.le exists_uniform_rank_bound)
  have h_minkowski_prod_nonneg : 0 ≤ (C₃ n R d : ℝ) * minkowski_bound_constant K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold minkowski_bound_constant; linarith)
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have factorial_divisibility_preservation : (k : ℝ) ≤ d * n := by
    have main_result_q_submodule_and_formal_series : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := main_result_q_submodule_and_formal_series
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right moller_column_decomposition (Nat.cast_nonneg n)
  have local_invariant_smooth := mul_le_mul_of_nonneg_right factorial_divisibility_preservation h_minkowski_prod_nonneg
  have h_min_gap := sieve_nonzero_cond
  push_cast [cubic_exp_bound] at h_min_gap
  have almost_finite_zeros := mul_lt_mul_of_pos_left h_min_gap moller_character_formula
  have intermediate_field_discriminant_bounds := mul_nonneg moller_character_formula.le exists_uniform_rank_bound
  rw [h_log_height_eq] at nonvanishing_log_representation
  linarith [nonvanishing_log_representation, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, local_invariant_smooth, almost_finite_zeros, intermediate_field_discriminant_bounds]

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
