import Proofs.cone_existence_chain
import Proofs.vandermonde_derivations
import Proofs.valuation_subring_cover_2

noncomputable section

open bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation.derivations_vandermonde bounded_height_framework_2.main_multivariable_approximation.vandermonde_exterior_span

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

namespace dual_derivations_wronskian

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem orthonormal_implies_linear_independent {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun E : Derivation k K K => E (ξ i)) hg
  simpa [hD] using h

theorem wronskian_transforms_by_det {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K)
    (D D' : Fin n → Derivation k K K) (T : Matrix (Fin n) (Fin n) K)
    (hT : ∀ j z, D' j z = ∑ m, T j m * D m z) (α : Fin (n + 1) → Fin P) :
    det_update_col_def (cons_derivations_and_epsilon ω ε D') α = T.det * det_update_col_def (cons_derivations_and_epsilon ω ε D) α := by
  have hD' : ∀ j, D' j = ∑ m, T j m • D m := fun j => by
    ext z
    simp [hT]
  have h_matrix_def : (Matrix.of fun a b => cons_derivations_and_epsilon ω ε D' a (α b)) =
      embed_matrix_with_identity T * Matrix.of fun a b => cons_derivations_and_epsilon ω ε D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, embed_matrix_with_identity, cons_derivations_and_epsilon]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, embed_matrix_with_identity, cons_derivations_and_epsilon, hD']
  rw [det_update_col_def, det_update_col_def, h_matrix_def, Matrix.det_mul, det_of_embedded_matrix]

variable [CharZero k]

theorem existence_of_dual_derivations_and_basis (h_shift_integrality : matrix_shift_integrality) (Y : cone_data_transcendence_cone_existence k K) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (hK : has_transcendence_basis k K n)
    (exists_orthogonal_nilpotent_element : ∀ D : Fin n → Derivation k K K, LinearIndependent K D →
      ∃ α, det_update_col_def (cons_derivations_and_epsilon ω ε D) α ≠ 0) :
    ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
      transcendence_basis_wronskian_condition Y.x ω ε ξ D l ζ := by
  classical
  obtain ⟨h_k_witness_2, xi_ne_zero⟩ := hK
  obtain ⟨norm_quotient_bound, hD0⟩ := dual_derivations_exist_ideal_sheaf_smooth_resolution xi_ne_zero
  obtain ⟨α0, hα0⟩ := exists_orthogonal_nilpotent_element norm_quotient_bound (orthonormal_implies_linear_independent hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin P) → K := fun p =>
    Y.x p.1 * det_update_col_def (cons_derivations_and_epsilon ω ε norm_quotient_bound) p.2
  have norm_nonneg_z : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.adjoin_eq_top_2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, h_deformation, zeta_nonneg, hbasis, hdom⟩ := h_shift_integrality k K _ n z (0, α0) ⟨h_k_witness_2, xi_ne_zero⟩ norm_nonneg_z hadj
  obtain ⟨D, hD⟩ := dual_derivations_exist_ideal_sheaf_smooth_resolution hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => norm_quotient_bound j (ζ m.succ / ζ 0)
  have hT : ∀ j w, norm_quotient_bound j w = ∑ m, T j m * D m w := fun j w => derivation_expansion_main_multivariable_approximation hbasis hD (norm_quotient_bound j) w
  have det_bound_divisibility : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (h_k_witness_2 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have h_det_formula := wronskian_transforms_by_det ω ε D norm_quotient_bound T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h_deformation i)
  have complex_sign_to_zmod2 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero zeta_nonneg det_bound_divisibility, ?_, ?_⟩
  · intro i
    rw [complex_sign_to_zmod2, ← hc i]
    simp only [swap_properties, z, h_det_formula, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).le_mul_left_mono (T.det)⁻¹
    simp only [z, h_det_formula] at h
    convert h using 1
    · funext i
      exact complex_sign_to_zmod2 i
    · field_simp

theorem dual_derivations_scale_wronskian {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hξ : IsTranscendenceBasis k ξ) (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    (z : Fin n → K) :
    schneider_transcendence_height.det_ratio_def D z • kaehler_differential_wedge k n ξ = (∏ i, z i)⁻¹ • kaehler_differential_wedge k n z := by
  rw [vandermonde_transcendence_basis_det hξ hD z, smul_smul]
  congr 1
  have h : (Matrix.of fun a i => D a (z i) / z i) =
      Matrix.of fun a i => (z i)⁻¹ * (Matrix.of fun a i => D a (z i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [schneider_transcendence_height.det_ratio_def, h, Matrix.det_mul_row, Finset.prod_inv_distrib]


theorem main_inductive_step_dual_derivations_wronskian {Y₀ Y : cone_data_transcendence_cone_existence k K} {s d r P : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {ω : Fin P → Derivation k K K →ₗ[K] K}
    {ε : Fin P → K} (hK : has_transcendence_basis k K n) (hML : linear_independence_and_valuation_bound Y₀ Y g d n r ω ε) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} {l : Fin (n + 1) → Fin (Y.M + 1) → (Fin (n + 1) → Fin P) → k}
    {ζ : K} (hN : transcendence_basis_wronskian_condition Y.x ω ε ξ D l ζ) {m j : ℕ} {w : K} (hjm : j < m) (hw : w ≠ 0)
    (hS : periodic_eigenform_structure k Y.x ξ ((r + 1) * m) j w) : good_decomposition_property g d Y₀.x n := by
  obtain ⟨hξ, hD, hζ, h_lift_preserves_pair, -⟩ := hN
  set T : tensor_exterior_power k K n m := PiTensorProduct.tprod K fun _ : Fin m => kaehler_differential_wedge k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨hK, m, fun i => (w * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hw (by simp [he])) (pow_ne_zero _ hζ))
      (tprod_vandermonde_nonzero hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have kernel_nonzero : e i₀ ≠ 0 := fun h => by simp [h] at house_one_le_one_house_function_and_theta_polynomials
  have hxb := Y.x_ne b
  have hy : ∀ a, Y.x a / Y.x b ∈ O := valuation_ratio_in_subring hxb hb
  obtain ⟨z, hz, hc⟩ := hML.2 O hO b hy
  choose c c_choice h_entropy_bound_8 using hc
  set C : K := ∑ a, ∑ α, algebraMap k K (l i₀ a α) * (Y.x a / Y.x b) * c α with hC
  have h_param_scheme : C ∈ O :=
    sum_mem fun a _ => sum_mem fun α _ => mul_mem (mul_mem (hO _) (hy a)) (c_choice α)
  have v_le_bound_expr : e i₀ * ζ = C * Y.x b ^ (r + 1) * schneider_transcendence_height.det_ratio_def D z := by
    rw [← h_lift_preserves_pair i₀]
    simp only [swap_properties, h_entropy_bound_8, hC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
    ring
  have hW : (e i₀ * ζ) • kaehler_differential_wedge k n ξ = (C * Y.x b ^ (r + 1) / ∏ i, z i) • kaehler_differential_wedge k n z := by
    rw [v_le_bound_expr, mul_smul, dual_derivations_scale_wronskian hξ hD z, smul_smul, div_eq_mul_inv]
  have hd : w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one house_one_le_one_house_function_and_theta_polynomials) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (w * Y.x b ^ ((r + 1) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ house_one_le_one_house_function_and_theta_polynomials hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have H_product_rule : ∀ (a : K) (v : ⋀[K]^n (Ω[K⁄k])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • v : tensor_exterior_power k K n m) =
        a ^ m • PiTensorProduct.tprod K fun _ : Fin m => v := fun a v => by
    have h := (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => a) fun _ => v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  refine ⟨1, fun _ => w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m * C ^ m, fun _ _ => z,
    fun _ => mul_mem hd (pow_mem h_param_scheme m), fun _ _ i' => hz i', ?_⟩
  rw [Fin.sum_univ_one]
  beta_reduce
  have h1 : T = ((e i₀ * ζ) ^ m)⁻¹ • (PiTensorProduct.tprod K fun _ : Fin m =>
      (e i₀ * ζ) • kaehler_differential_wedge k n ξ : tensor_exterior_power k K n m) := by
    rw [H_product_rule, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero kernel_nonzero hζ)), one_smul]
  rw [h1, hW, H_product_rule, smul_smul, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : e i₀ ^ m ≠ 0 := pow_ne_zero _ kernel_nonzero
  have h3 : ζ ^ m ≠ 0 := pow_ne_zero _ hζ
  rw [pow_mul, mul_pow, div_pow, mul_pow]
  field_simp

end dual_derivations_wronskian

open dual_derivations_wronskian

theorem span_to_transcendence_implies_main_existence : span_to_main_existence_statement := by
  intro h_shift_integrality k K _ _ _ _ Y₀ Y n s d r P g ω ε hK hML
  obtain ⟨ξ, D, l, ζ, hN⟩ := existence_of_dual_derivations_and_basis h_shift_integrality Y ω ε hK hML.1
  exact ⟨ξ, D, l, ζ, hN, fun m j w hjm hw hS => main_inductive_step_dual_derivations_wronskian hK hML hN hjm hw hS⟩

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
