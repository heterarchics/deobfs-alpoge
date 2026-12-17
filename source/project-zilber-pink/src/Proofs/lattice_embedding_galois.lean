import Proofs.complex_embedding_compat
import Proofs.sl2_complexification_structure
import Proofs.eigenvalue_bilinear_form
import Proofs.lie_algebra_ad_stability

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
open NormedSpace (exp)
variable {n m r : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : vec_2 n ℝ}
  {J' : vec_2 m ℝ} {U : nat_le_mul_class n}

theorem maps_into_submodule {y : vec_2 n ℝ} : unit_conjugate y ∈ cons_bit U ↔ y ∈ real_span_lie U :=
  ⟨fun a => toR_mem_span_toR.2 fun φ => lie_algebra_galois_descent.1 a (φ ∘ₗ reLm.restrictScalars ℚ),
    fun a => lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem linear_map_preserves_set (σ : fixed_weight_structure) : ∀ v ∈ cons_bit U, S σ v ∈ cons_bit U := fun _ u => Submodule.mem_comap.1 ((Submodule.span_le (p := (cons_bit U).comap (S σ))).2
  (by rintro _ ⟨x, a, rfl⟩; exact Submodule.mem_comap.2 (Submodule.subset_span ⟨x, a, (conjugate_rational_is_id σ x).symm⟩)) u)
open scoped Matrix.Norms.Operator in
theorem matrix_intertwines_exp {φ : Matrix (Fin n) (Fin m) ℝ} {M : sq_matrix m ℝ} {N : sq_matrix n ℝ} (h : φ * M = N * φ) : φ * exp M = exp N * φ := by
  have p : ∀ s : ℕ, φ * M ^ s = N ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (Matrix.addMonoidHomMulLeft φ)
    (continuous_const.matrix_mul continuous_id)
  refine a.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).map (Matrix.addMonoidHomMulRight φ)
    (continuous_id.matrix_mul continuous_const) using 1
  exacts [funext fun s => by simp [p], rfl]

theorem at_J0_eq_one {Φ : Matrix (Fin n) (Fin m) ℝ} (h : J ∈ special_mu_set L) (h' : J' ∈ special_mu_set L') (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad L ℝ (Φ *ᵥ x) * Φ) (z : ad L ℝ (J - Φ *ᵥ J') * Φ = 0) {q : ℝ} (q0 : 0 < q)
    (k : Φᵀ * transpose_relation L ℝ * Φ = q • transpose_relation L' ℝ) {V : Submodule ℝ (vec_2 n ℝ)} (uniform_exponent_for_power_equality_in_number_fields : ∀ x, x ∈ V ↔ ∃ y, Φ *ᵥ y = x) :
    (fun y => J + Φ *ᵥ (y - J')) '' affine_set L' J' = {x ∈ affine_set L J | x - J ∈ V} := by
  have hb : ∀ x y, Φ *ᵥ ad L' ℝ x *ᵥ y = ad L ℝ (Φ *ᵥ x) *ᵥ Φ *ᵥ y := fun x y => by rw [mulVec_mulVec, hr, mulVec_mulVec]
  have z' : ∀ x, ad L ℝ (Φ *ᵥ x) *ᵥ (J - Φ *ᵥ J') = 0 := fun x => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, z, zero_mulVec, neg_zero]
  have e : Φ * ad L' ℝ J' = ad L ℝ J * Φ := by rwa [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have etale_and_subring : Φ * left_mult_conjugation L' J' = left_mult_conjugation L J * Φ := by
    rw [left_mult_conjugation, left_mult_conjugation, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
      e, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ fun x ⟨a, b⟩ => ?_
  · rintro _ ⟨y, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (complexify_cone_eq_image h').1.le a
    obtain ⟨Y, -, d, -⟩ := exp_map_from_set_membership h' c
    refine ⟨?_, (uniform_exponent_for_power_equality_in_number_fields _).2 ⟨_, (add_sub_cancel_left _ _).symm⟩⟩
    have := exp_eigenvector_central_idempotent_decomposition ((z' Y).trans (zero_smul ℝ _).symm)
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← matrix_intertwines_exp (hr Y), ← mulVec_mulVec, ← d] at this
    convert exp_ad_preserves_set (Φ *ᵥ Y) (mem_connectedComponentIn h : J ∈ affine_set L J) using 1
    beta_reduce
    rw [mulVec_sub, eq_add_of_sub_eq this]; abel
  · obtain ⟨c, d, rfl⟩ := (complexify_cone_eq_image h).1.le a
    obtain ⟨c, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields c).1 ((ad_stability_submodule_membership (D := ⟨n, L, J, h⟩) h d (fun u s v t => by
      obtain ⟨u, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields u).1 s
      obtain ⟨v, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields v).1 t
      exact (uniform_exponent_for_power_equality_in_number_fields _).2 ⟨_, hb u v⟩) fun u s => by
      obtain ⟨u, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields u).1 s
      exact (uniform_exponent_for_power_equality_in_number_fields _).2 ⟨ad L' ℝ J' *ᵥ u, by rw [mulVec_mulVec, e, mulVec_mulVec]⟩).1 b)
    obtain ⟨w, hw⟩ := (uniform_exponent_for_power_equality_in_number_fields _).1 b
    have m : c ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L' J' := ⟨inj (by rw [mulVec_mulVec, etale_and_subring, ← mulVec_mulVec, d.1, mulVec_neg]), by
      have := (d.2.conjTranspose_mul_mul_same inj).smul (inv_pos.2 q0)
      rwa [conjTranspose_eq_transpose_of_trivial, almost_complex_lattice_automorphic.L.neg_j_times_tau, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, ← hr, Matrix.one_mul,
        show Φ - Φ * ad L' ℝ c = Φ * (1 - ad L' ℝ c) by rw [Matrix.mul_sub, Matrix.mul_one], ← Matrix.mul_assoc _ Φ, Matrix.neg_mul,
        Matrix.mul_assoc _ _ Φ, ← etale_and_subring, ← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k, smul_mul_assoc,
        ← smul_neg, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
    refine ⟨J' + w, (complexify_cone_eq_image h').1.ge ⟨c, m, ((cayley_transform_equation m).2 (inj ?_)).symm⟩, by simp [hw]⟩
    have s := (cayley_transform_equation (z := J) d).1 rfl
    have t := z' c
    simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sub, hb, hw] at s t ⊢
    linear_combination (norm := module) s + (2 : ℝ) • t

theorem sesqilin_bilinear_form (σ : fixed_weight_structure) (x y : vec_2 n ℂ) : S σ x ⬝ᵥ transpose_relation L ℂ *ᵥ S σ y = σ (x ⬝ᵥ transpose_relation L ℂ *ᵥ y) :=
  show (σ ∘ x) ⬝ᵥ transpose_relation L ℂ *ᵥ (σ ∘ y) = _ by simp [transpose_relation, mulVec, dotProduct]
theorem real_bilinear_form_complex_coeq (x y : vec_2 n ℝ) : ((x ⬝ᵥ transpose_relation L ℝ *ᵥ y : ℝ) : ℂ) = unit_conjugate x ⬝ᵥ transpose_relation L ℂ *ᵥ unit_conjugate y := by simp [unit_conjugate, transpose_relation, mulVec, dotProduct]
theorem growth_factor_growth_sequence_moments (P : root_data_structure L' J' E A ⊤) {φ : Matrix (Fin n) (Fin m) ℤ} (inj : Function.Injective (complex_exponential_at_rational φ).mulVec)
    (hm : ∀ x y, complex_exponential_at_rational φ *ᵥ B L' x y = B L (complex_exponential_at_rational φ *ᵥ x) (complex_exponential_at_rational φ *ᵥ y)) : ∃ q : ℚ, 0 < q ∧ (delta_to_real_matrix φ)ᵀ * transpose_relation L ℝ * delta_to_real_matrix φ = q • transpose_relation L' ℝ := by
  have t := three_way_shifted_sum P
  let o : Fin r := ⟨0, P.eval_shift_hom.2⟩
  have hf : B L' (B L' (P.e o) (P.f o)) (P.f o) = -(2 : ℂ) • P.f o := by rw [t.unit_factor_of_two, t.two]; simp
  obtain ⟨N', a⟩ := quadratic_form_natural_value rfl (t.ad_B_E_L_identity o) hf (t.e0 o)
  obtain ⟨N, b⟩ := quadratic_form_natural_value (hm (P.e o) (P.f o)).symm (by rw [← hm, t.ad_B_E_L_identity, mulVec_smul]) (by rw [← hm, hf, mulVec_smul])
    fun z => t.e0 o (inj (z.trans (mulVec_zero _).symm))
  obtain ⟨q, q0, hq⟩ : ∃ q : ℚ, 0 < q ∧ (q : ℂ) * (N' + 4 : ℕ) = (N + 4 : ℕ) := ⟨(N + 4 : ℕ) / (N' + 4 : ℕ), by positivity, by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]⟩
  obtain ⟨β, hβ⟩ : ∃ β : vec_2 m ℂ →ₗ[ℂ] vec_2 m ℂ →ₗ[ℂ] ℂ, ∀ x y,
      β x y = (complex_exponential_at_rational φ *ᵥ x) ⬝ᵥ transpose_relation L ℂ *ᵥ complex_exponential_at_rational φ *ᵥ y - q * x ⬝ᵥ transpose_relation L' ℂ *ᵥ y :=
    ⟨toBilin' ((complex_exponential_at_rational φ)ᵀ * transpose_relation L ℂ * complex_exponential_at_rational φ - (q : ℂ) • transpose_relation L' ℂ), fun x y => by
      rw [toBilin'_apply', sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x, vecMul_transpose, smul_eq_mul]⟩
  have := trace_vanishing_condition (β := β) (fun x u v => by rw [hβ, hβ, hm, hm, b_eq_ad_mul_vec, b_eq_ad_mul_vec, b_eq_ad_mul_vec, b_eq_ad_mul_vec, ad_skew_orthogonality, ad_skew_orthogonality]; ring) P
    (fun x y => by rw [hβ, hβ, dot_product_symmetry, dot_product_symmetry x]) (fun σ x z => LinearMap.ext fun y => by
      rw [← s_symm_inverse_left σ y, hβ, ← integer_matrix_commutes_with_conjugation, ← integer_matrix_commutes_with_conjugation, sesqilin_bilinear_form, sesqilin_bilinear_form, ← map_ratCast σ q, ← map_mul, ← map_sub, ← hβ, z]; simp) (o := o)
    (by rw [hβ, a, b, hq, sub_self])
  refine ⟨q, q0, almost_complex_lattice_automorphic.L.matrix_bilinear_form_injective fun u v => ofReal_injective ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, Rat.smul_def, ofReal_mul,
    real_bilinear_form_complex_coeq, real_bilinear_form_complex_coeq, int_matrix_mul_real_compat_complex, int_matrix_mul_real_compat_complex, ofReal_ratCast, ← sub_eq_zero, ← hβ, this, LinearMap.zero_apply]

theorem sublattice_embedding_existence (s : Lie.Sub L (cons_bit U)) : ∃ (m : ℕ) (L' : structure_alt_jac m) (φ : Matrix (Fin n) (Fin m) ℤ) (ψ : vec_2 n ℂ →ₗ[ℂ] vec_2 m ℂ),
    (∀ x y, complex_exponential_at_rational φ *ᵥ B L' x y = B L (complex_exponential_at_rational φ *ᵥ x) (complex_exponential_at_rational φ *ᵥ y)) ∧ (∀ x, cast_vec_int_to_rat x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (∀ x, complex_exponential_at_rational φ *ᵥ x ∈ cons_bit U) ∧
      (∀ x, ψ (complex_exponential_at_rational φ *ᵥ x) = x) ∧ (∀ v ∈ cons_bit U, complex_exponential_at_rational φ *ᵥ ψ v = v) ∧ (∀ σ v, S σ (ψ v) = ψ (S σ v)) ∧ ∀ v, monotone_predicate_le E v → monotone_predicate_le E (ψ v) := by
  let ι : vec_2 n ℤ →ₗ[ℤ] vec_2 n ℂ := ((Int.castAddHom ℂ).compLeft (Fin n)).toIntLinearMap
  have map_int_to_rat : ∀ x : vec_2 n ℤ, integer_cast_bound_at_level x ∈ cons_bit U ↔ cast_vec_int_to_rat x ∈ U := fun x => by
    rw [← coe_mem_real_span_iff, ← maps_into_submodule, show unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat x)) = integer_cast_bound_at_level x from funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat, integer_cast_bound_at_level]]
  obtain ⟨m, L', Θ, a, b, c⟩ := energy_vector (L' := L) (Λ := (((cons_bit U).restrictScalars ℤ).comap ι).map ι)
    ((IsNoetherian.noetherian _).map _) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, show integer_cast_bound_at_level (ad L ℤ x *ᵥ y) ∈ cons_bit U by rw [int_ad_mul_compat_complex]; exact s _ u _ v, int_ad_mul_compat_complex x y⟩)
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (fixes_standard_basis_polarization_weight_structure_2 j)⟩
  obtain ⟨φ, hφ⟩ := of_entries (Θ := 1) Θ.mulVecLin fun j => (d j).imp fun x u => (one_mulVec _).trans u.2
  obtain rfl : complex_exponential_at_rational φ = Θ := ext_iff_mulVec.2 fun v => (one_mulVec _).symm.trans (hφ v)
  have gamma_in_level3_implies : Function.Injective (integer_cast_bound_at_level (n := n)) := fun _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have la : ∀ x, cast_vec_int_to_rat x ∈ U ↔ ∃ y, x = φ *ᵥ y := fun x => ⟨fun u => ((b _).1 ⟨x, (map_int_to_rat x).2 u, rfl⟩).imp fun y e =>
    gamma_in_level3_implies (e.symm.trans (int_matrix_mul_compat_complex φ y).symm), fun ⟨y, e⟩ => by
      obtain ⟨z, u, v⟩ := (b _).2 ⟨y, rfl⟩
      exact (map_int_to_rat x).1 (by rw [e, int_matrix_mul_compat_complex, ← v]; exact u)⟩
  obtain ⟨ψ, hψ⟩ := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin.exists_leftInverse_of_injective (eq_bot_iff.2 fun x (u : _ *ᵥ x = 0) => by
    obtain ⟨e, y, e0, one_le_y_x, y2⟩ := den x
    obtain rfl : y = 0 := a (show complex_exponential_at_rational φ *ᵥ integer_cast_bound_at_level y = complex_exponential_at_rational φ *ᵥ integer_cast_bound_at_level 0 by
      rw [y2, mulVec_smul, ← mul_integral_extension_automorphism_4, u, ← int_matrix_mul_compat_complex, mulVec_zero]; exact funext fun i => by simp [le_pow_base_bound, integer_cast_bound_at_level])
    exact funext fun i => by simpa [cast_vec_int_to_rat, e0] using congrFun one_le_y_x i)
  have k : ∀ x, (LinearMap.toMatrix' ψ).map (Rat.castHom ℂ) *ᵥ complex_exponential_at_rational φ *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, show complex_exponential_at_rational φ = (φ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      ← Matrix.map_mul, ← LinearMap.toMatrix'_toLin' (φ.map _), ← LinearMap.toMatrix'_comp, toLin'_apply', hψ]
    simp
  refine ⟨m, L', φ, mulVecLin _, c, la, fun x => ?_, k, fun v u => ?_, fun σ v => (s_matrix_compat σ v _).trans
    (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _)), fun v u i => show ∑ j, ((_ : ℚ) : ℂ) * v j ∈ E from
      sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem E _) (u j)⟩
  · exact matrix_image_in_submodule (fun j => (d j).elim fun _ u => Set.mem_of_eq_of_mem u.2.symm u.1) x
  · obtain ⟨x, rfl⟩ := (Submodule.span_le (p := LinearMap.range (complex_exponential_at_rational φ).mulVecLin)).2 (Set.image_subset_iff.2 fun x u => by
      obtain ⟨e, y, e0, one_le_y_x, y2⟩ := den x
      obtain ⟨z, rfl⟩ := (la y).1 (one_le_y_x ▸ U.smul_mem _ u)
      exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 e0)).1 ⟨integer_cast_bound_at_level z, (int_matrix_mul_compat_complex φ z).symm.trans y2⟩) u
    exact congrArg _ (k x)

theorem lattice_reduction_main_polarization_weight_structure (h : J ∈ special_mu_set L) (P : root_data_structure L J E A U) : ∃ (m : ℕ) (L' : structure_alt_jac m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ special_mu_set L',
    (embedding_data_automorphic_transfer_framework L L' φ ∧ ad L ℝ (J - delta_to_real_matrix φ *ᵥ J') * delta_to_real_matrix φ = 0 ∧ (∀ x, cast_vec_int_to_rat x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧
      (fun y => J + delta_to_real_matrix φ *ᵥ (y - J')) '' affine_set L' J' = {x ∈ affine_set L J | x - J ∈ real_span_lie U} ∧
      (∃ q : ℚ, 0 < q ∧ (delta_to_real_matrix φ)ᵀ * transpose_relation L ℝ * delta_to_real_matrix φ = q • transpose_relation L' ℝ) ∧ ∃ P' : root_data_structure L' J' E A ⊤, P'.μ = P.μ ∧ (P.normalization_structure → P'.normalization_structure)) ∧
    Function.Injective (complex_exponential_at_rational φ).mulVec ∧ (∀ x y, complex_exponential_at_rational φ *ᵥ B L' x y = B L (complex_exponential_at_rational φ *ᵥ x) (complex_exponential_at_rational φ *ᵥ y)) ∧
      (∀ y, complex_exponential_at_rational φ *ᵥ B L' (unit_conjugate J') y = B L (unit_conjugate J) (complex_exponential_at_rational φ *ᵥ y)) ∧ ∀ v, v ∈ cons_bit U ↔ ∃ x, complex_exponential_at_rational φ *ᵥ x = v := by
  have t := three_way_shifted_sum P
  have s : Lie.Sub L (cons_bit U) := P.gen.1.1
  have spectral_sum_mul_e := fun σ i => linear_map_preserves_set σ _ (span_le_subalgebra P (e_i_in_minimal_lie_sub i))
  have auxiliary_complex_matrix_G_result := fun i => span_le_subalgebra P (f_i_in_minimal_lie_sub i)
  have excluded_index : ∀ w ∈ cons_bit U, B L (unit_conjugate J) w ∈ cons_bit U := fun w a => (gen P (shift_deriv s s (unit_conjugate J)) (fun σ i => ⟨spectral_sum_mul_e σ i,
    Submodule.mem_comap.2 (by rw [eigenvalue_equation_for_P_e]; exact Submodule.smul_mem _ _ (spectral_sum_mul_e σ i))⟩) a).2
  have exists_commute : ∀ w ∈ cons_bit U, (∀ x ∈ cons_bit U, B L w x = 0) → w = 0 := fun w a b => Q_to_B h (linear_map_preserves_set matrix_conjugate) excluded_index w a fun x c => by
    have k : ∀ x ∈ cons_bit U, ∀ y, toBilin' (transpose_relation L ℂ) w (B L x y) = 0 := fun x c y => by
      rw [toBilin'_apply', b_eq_ad_mul_vec, ← neg_eq_zero, ← ad_skew_orthogonality, ← b_eq_ad_mul_vec, b_antisymmetric, b x c, neg_zero, zero_dotProduct]
    refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := cons_bit U ⊓ LinearMap.ker (toBilin' (transpose_relation L ℂ) w))
      (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨spectral_sum_mul_e σ i, ?_⟩) c).2
    have := k _ (linear_map_preserves_set σ _ (span_le_subalgebra P (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)))) (S σ (P.e i))
    rw [← s_preserves_b, t.ad_B_E_L_identity, s_smul_compat, map_smul, map_ofNat] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨u, u1, double_submodule_via_product⟩ := c_vertex_element h (linear_map_preserves_set matrix_conjugate) excluded_index s excluded_index
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at double_submodule_via_product
  obtain ⟨m, L', φ, ψ, hm, la, mU, combined_map_normalized_theta_component, psi_natAdd_succ_eq, combined_map_second_block, h_sublattice_emb⟩ := sublattice_embedding_existence (E := E) s
  have inj : Function.Injective (complex_exponential_at_rational φ).mulVec := Function.LeftInverse.injective combined_map_normalized_theta_component
  obtain ⟨J', left_kernel_of_one_minus_eps⟩ := exp_action_on_X ((combined_map_second_block matrix_conjugate u).trans (congrArg ψ (sub_eq_zero.1 (exists_commute _ (sub_mem (linear_map_preserves_set matrix_conjugate u u1) u1) fun x a => by
    rw [map_sub, LinearMap.sub_apply, ← double_submodule_via_product x a, ← s_conj_involution x, ← s_preserves_b, ← double_submodule_via_product _ (linear_map_preserves_set matrix_conjugate x a), s_preserves_b, s_fixes_real, sub_self]))))
  have hj : ∀ y, complex_exponential_at_rational φ *ᵥ B L' (unit_conjugate J') y = B L (unit_conjugate J) (complex_exponential_at_rational φ *ᵥ y) := fun y => by rw [hm, left_kernel_of_one_minus_eps, psi_natAdd_succ_eq u u1, double_submodule_via_product _ (mU y)]
  have h' : J' ∈ special_mu_set L' := jordan_decomposition_complex_pullback {()} (Θ := fun _ => complex_exponential_at_rational φ) h (fun _ _ _ => star_intCast _) (fun _ => hm) (fun _ => hj)
    (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans (mulVec_zero _).symm)) fun x a => inj ((exists_commute _ (mU x) fun v b => by
      rw [← psi_natAdd_succ_eq v b, ← hm, a, mulVec_zero]).trans (mulVec_zero _).symm)
  have be : ∀ σ i, complex_exponential_at_rational φ *ᵥ S σ (ψ (P.e i)) = S σ (P.e i) := fun σ i => by rw [combined_map_second_block, psi_natAdd_succ_eq _ (spectral_sum_mul_e σ i)]
  have bound_iterated : ∀ i, complex_exponential_at_rational φ *ᵥ ψ (P.e i) = P.e i := be (.refl ℂ)
  have k_leq_R_bound := fun i => psi_natAdd_succ_eq _ (auxiliary_complex_matrix_G_result i)
  have i0 : ∀ x, complex_exponential_at_rational φ *ᵥ x = 0 → x = 0 := fun x a => inj (a.trans (mulVec_zero _).symm)
  have submatrix_2 : ∀ W : Submodule ℂ (vec_2 m ℂ), Lie.Sub L' W → Lie.Sub L (W.map (complex_exponential_at_rational φ).mulVecLin) := by
    rintro W w _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, w x a y b, hm x y⟩
  have make_tuple : ∀ (W : Submodule ℂ (vec_2 m ℂ)) x, complex_exponential_at_rational φ *ᵥ x ∈ W.map (complex_exponential_at_rational φ).mulVecLin → x ∈ W := fun W x ⟨y, a, b⟩ => inj b ▸ a
  have top_level_sigma_equals_base : ∀ x, x ∈ cons_bit (⊤ : nat_le_mul_class m) := fun x => lie_algebra_galois_descent.2 fun _ => trivial
  let P' : root_data_structure L' J' E A ⊤ := ⟨ψ ∘ P.e, ψ ∘ P.f, P.c, P.μ, P.eval_shift_hom, fun i => ⟨fun z => t.e0 i ((bound_iterated i).symm.trans
      ((congrArg _ z).trans (mulVec_zero _))), fun k => ⟨h_sublattice_emb _ (t.spectral_sum_mul_e i) k, h_sublattice_emb _ (t.auxiliary_complex_matrix_G_result i) k⟩,
      (combined_map_second_block matrix_conjugate _).trans ((congrArg ψ (t.property_embedding_monotone_in_R i)).trans (map_smul _ _ _))⟩, fun i j => ⟨(inj (show _ *ᵥ B L' (B L' (ψ _) (ψ _)) (ψ _) = _ *ᵥ _ • ψ _ by
        rw [hm, hm, mulVec_smul, bound_iterated, bound_iterated, k_leq_R_bound, t.he])).trans (Int.cast_smul_eq_zsmul ℂ _ _),
      fun d => i0 (B L' (ψ _) (ψ _)) (by rw [hm, bound_iterated, k_leq_R_bound, t.eval_shifted i j d])⟩,
    fun σ i => inj (show _ *ᵥ B L' _ (S σ (ψ _)) = _ *ᵥ _ • S σ (ψ _) by rw [hj, mulVec_smul, be, eigenvalue_equation_for_P_e]),
    fun σ i j => i0 (B L' (S σ (B L' (ψ _) (ψ _))) (B L' (ψ _) (ψ _))) (by
      rw [hm, ← integer_matrix_commutes_with_conjugation, hm, hm, bound_iterated, bound_iterated, k_leq_R_bound, k_leq_R_bound]; exact P.tor σ i j), ⟨⟨fun _ _ _ _ => top_level_sigma_equals_base _, fun _ _ => top_level_sigma_equals_base _⟩,
    fun W w x _ => make_tuple W x (gen P (submatrix_2 W w.1) (fun σ i => ⟨_, w.2 σ i, be σ i⟩) (mU x))⟩,
    fun W w_of_EE_identity w_of_WEx_identity σ i j => make_tuple W (B L' (S σ (ψ _)) (ψ _)) (by
      rw [hm, be, bound_iterated]; exact P.witt_ideal _ (submatrix_2 W w_of_EE_identity) (fun i => ⟨⟨_, (w_of_WEx_identity i).1, bound_iterated i⟩, _, (w_of_WEx_identity i).2, k_leq_R_bound i⟩) σ i j)⟩
  obtain ⟨q, q0, hq⟩ := growth_factor_growth_sequence_moments P' inj hm
  have gamma_in_level3_implies : ∀ k, Function.Injective (integer_cast_bound_at_level (n := k)) := fun _ _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have z : ad L ℝ (J - delta_to_real_matrix φ *ᵥ J') * delta_to_real_matrix φ = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, zero_mulVec, sub_eq_zero]
    exact real_embed_injective (by simp only [real_embed_preserves_ad, int_matrix_mul_real_compat_complex, ← hm, hj])
  refine ⟨m, L', φ, J', h', ?_, inj, hm, hj, fun v => ⟨fun a => ⟨_, psi_natAdd_succ_eq v a⟩, fun ⟨x, a⟩ => by rw [← a]; exact mU x⟩⟩
  exact ⟨⟨(LinearMap.finrank_range_of_inj (f := φ.mulVecLin) fun x y e => gamma_in_level3_implies _ (inj ((int_matrix_mul_compat_complex φ x).symm.trans
    ((congrArg integer_cast_bound_at_level e).trans (int_matrix_mul_compat_complex φ y))))).trans (Module.finrank_fin_fun ℤ), fun x => ext_iff_mulVec.2 fun y => gamma_in_level3_implies _ (by
      simp only [← mulVec_mulVec, int_ad_mul_compat_complex, int_matrix_mul_compat_complex φ, hm])⟩, z, la, at_J0_eq_one h h' (fun x y e => real_embed_injective (inj ((int_matrix_mul_real_compat_complex φ x).symm.trans
    ((congrArg unit_conjugate e).trans (int_matrix_mul_real_compat_complex φ y))))) (fun x => ext_iff_mulVec.2 fun y => real_embed_injective (by simp only [← mulVec_mulVec, real_embed_preserves_ad, int_matrix_mul_real_compat_complex, hm]))
    z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) fun x => ⟨fun a => (exp_action_on_X ((combined_map_second_block matrix_conjugate _).trans
      (congrArg ψ (s_fixes_real x)))).imp fun y e => real_embed_injective (by rw [int_matrix_mul_real_compat_complex, e, psi_natAdd_succ_eq _ (maps_into_submodule.2 a)]), fun ⟨y, e⟩ => maps_into_submodule.1 (by rw [← e, int_matrix_mul_real_compat_complex]; exact mU _)⟩,
    ⟨q, q0, hq⟩, P', rfl, fun F σ => (F σ).imp_right fun a i j => ⟨i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, bound_iterated]; exact (a i j).1),
      i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, k_leq_R_bound]; exact (a i j).2)⟩⟩
theorem existence_of_integer_embedding : subalgebra_projection_property := fun _ _ _ h _ _ _ _ P _ =>
  let ⟨m, L', φ, J', a, b, _⟩ := lattice_reduction_main_polarization_weight_structure h P
  ⟨m, L', φ, J', a, b⟩

end almost_complex_lattice_automorphic.LT.A
