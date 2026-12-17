module
public import Proofs.galois_lattice_correspondence
public import Proofs.basis_matrix_lift_properties
public import Proofs.lattice_monotone_map_order
public import Proofs.norm_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace scalar_matrix_trace_form
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem det_of_scalar_matrix_nonzero (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (matrix_map_int_to_ring ℚ (at_4 ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj : Function.Injective (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))).mulVec := by
    refine injective_mulVec_preserved_under_map ω ?_
    intro x y h
    have e : ∀ z : κ → 𝓞 L, (a • (1 : Matrix κ κ (𝓞 L))).mulVec z = a • z := fun z => by
      rw [Matrix.smul_one_eq_diagonal]
      funext i
      simp [Matrix.mulVec_diagonal]
    have h' : a • x = a • y := by rw [← e, ← e]; exact h
    exact smul_right_injective _ ha h'
  have differentiability_of_matrix_determinant : (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))).det ≠ 0 := by
    intro h0
    obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact boolean_component_weight (hinj (by rw [cons_le_sum_pairs, Matrix.mulVec_zero]))
  have hc : (matrix_map_int_to_ring ℚ (at_4 ω (a • (1 : Matrix κ κ (𝓞 L))))).det =
      ((at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [hc]
  exact_mod_cast differentiability_of_matrix_determinant

omit [NumberField L] [Fintype κ] in
theorem toF_scalar_identity_matrix (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (algebraMap (𝓞 L) L a) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toF]
  · simp [toF, h]

end scalar_matrix_trace_form

namespace filter_extension_data
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

def local_valuation_weighted (ℓ : Nat.Primes) (a : 𝓞 L) (S : proj_omega_action.W.M.Sub κ) : ℝ≥0∞ :=
  A.local_relation_at_prime ℓ (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S)

theorem scalar_matrix_preserves_submodule_padic_valuation_submodule_lattice (c : L) (hc : c ≠ 0) (S : proj_omega_action.W.M.Sub κ) : S.map (c • (1 : Matrix κ κ L)) = S := by
  apply matroid_structure_entropy_decomposition_determinant_4.Sub.ext
  intro x
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matrix_to_linear_map_smul, group_action_identity_group_action_lie_algebra_3, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.1.smul_mem c hy
  · intro hx
    exact ⟨c⁻¹ • x, S.1.smul_mem _ hx, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem valuation_of_scalar_matrix_eq_original (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : proj_omega_action.W.M.Sub κ) :
    matroid_structure_entropy_decomposition_determinant_3.g_S_bound (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S) = proj_omega_action.e κ S := by
  have hc : matrix_map_int_to_ring ℚ (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))) = at_4 b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (field_matrix_toF_int_cast_map ω b hb _).symm
  have ha' : algebraMap (𝓞 L) L a ≠ 0 := by simpa using ha
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ (proj_omega_action.e κ S) = _
  rw [hc, ← proj_omega_action.e_map, scalar_matrix_trace_form.toF_scalar_identity_matrix, proj_omega_action.scalar_matrix_preserves_submodule_padic_valuation_submodule_lattice _ ha']

theorem valuation_of_scalar_matrix_is_trivial (a : 𝓞 L) (ha : a ≠ 0) (S : proj_omega_action.W.M.Sub κ) :
    matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S) = ⊥ := by
  have hu : IsUnit (matrix_map_int_to_ring ℚ (at_4 ω (a • (1 : Matrix κ κ (𝓞 L))))).det :=
    isUnit_iff_ne_zero.mpr (scalar_matrix_trace_form.det_of_scalar_matrix_nonzero ω a ha)
  show proj_omega_action.e κ S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ ⊥ = ⊥
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3,
    inf_bot_eq]

theorem local_valuation_additive (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : proj_omega_action.W.M.Sub κ) :
    proj_omega_action.local_valuation_weighted ω ℓ (a * a') S = proj_omega_action.local_valuation_weighted ω ℓ a S + proj_omega_action.local_valuation_weighted ω ℓ a' S := by
  have hm : (a * a') • (1 : Matrix κ κ (𝓞 L)) = (a • (1 : Matrix κ κ (𝓞 L))) * (a' • 1) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have key := matroid_structure_entropy_decomposition_determinant_3.measure_mul_eq_add ℓ (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))) (at_4 ω (a' • (1 : Matrix κ κ (𝓞 L))))
    (proj_omega_action.e κ S)
  rw [← map_multiplicative_on_matrix_product, ← hm, proj_omega_action.valuation_of_scalar_matrix_eq_original ω hb a' ha' S, proj_omega_action.valuation_of_scalar_matrix_is_trivial ω a ha S,
    proj_omega_action.valuation_of_scalar_matrix_is_trivial ω (a * a') (mul_ne_zero ha ha') S] at key
  unfold local_valuation_weighted
  simpa [matroid_structure_entropy_decomposition_determinant_3.lattice_map_bot_is_bot, distance_structure_entropy_decomposition_determinant.rel_self_zero_ultrafilter_limit_completeness] using key

theorem local_valuation_of_rational_integer (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : proj_omega_action.W.M.Sub κ) :
    proj_omega_action.local_valuation_weighted ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * finite_strict_complete_distance.theta_log_map S)) := by
  have hr : at_4 ω ((q : 𝓞 L) • (1 : Matrix κ κ (𝓞 L))) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    by_cases hki : k = i
    · subst hki
      by_cases hdc : d = c
      · subst hdc
        simp [at_4, ← zsmul_eq_mul]
      · simp [at_4, ← zsmul_eq_mul, Finsupp.single_apply, Ne.symm hdc, hdc]
    · simp [at_4, Matrix.one_apply, hki]
  have h1 : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (1 : Matrix (κ × D) (κ × D) ℤ) (proj_omega_action.e κ S) = proj_omega_action.e κ S := by
    show matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ 1) _ = _
    rw [matrix_map_int_to_ring, Matrix.map_one _ Int.cast_zero Int.cast_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  unfold local_valuation_weighted
  rw [hr, matroid_structure_entropy_decomposition_determinant_3.measure_smul_eq_add_scaled ℓ hq, matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero ℓ (s := 1) (Matrix.one_mul 1), h1, proj_omega_action.log_cubed_map, zero_add]

theorem exists_mul_eq_norm (a : 𝓞 L) (ha : a ≠ 0) : ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) :=
  norm_factorization.exists_mul_eq_norm a

theorem norm_factor_nonzero {a a' : 𝓞 L} (ha : a ≠ 0) (h : a * a' = (Algebra.norm ℤ a : 𝓞 L)) : a' ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) (by exact_mod_cast h.symm)

theorem valuation_sub_ne_top (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : proj_omega_action.W.M.Sub κ) : proj_omega_action.local_valuation_weighted ω ℓ a S ≠ ⊤ := by
  obtain ⟨a', ha'⟩ := exists_mul_eq_norm a ha
  have e := proj_omega_action.local_valuation_additive ω hb ℓ a a' ha (norm_factor_nonzero ha ha') S
  rw [ha', proj_omega_action.local_valuation_of_rational_integer ω ℓ _ ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) S] at e
  intro htop
  rw [htop, top_add] at e
  exact ENNReal.ofReal_ne_top e

theorem valuation_sub_monotone (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : proj_omega_action.W.M.Sub κ} (h : S ≤ S') : proj_omega_action.local_valuation_weighted ω ℓ a S ≤ proj_omega_action.local_valuation_weighted ω ℓ a S' :=
  lattice_monotone_map.lattice_monotone_map_preserves_order ℓ (scalar_matrix_trace_form.det_of_scalar_matrix_nonzero ω a ha)
    (OrderHomClass.mono (proj_omega_action.e κ) h) (proj_omega_action.valuation_of_scalar_matrix_eq_original ω hb a ha S) (proj_omega_action.valuation_of_scalar_matrix_eq_original ω hb a ha S')

theorem weight_nonneg_padic_valuation_submodule_lattice (S : proj_omega_action.W.M.Sub κ) : 0 ≤ finite_strict_complete_distance.theta_log_map S := by
  simpa [finite_strict_complete_distance.rank_bot_zero] using finite_strict_complete_distance.val_strictMono_x.monotone (bot_le : (⊥ : proj_omega_action.W.M.Sub κ) ≤ S)

theorem valuation_sub_upper_bound (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : proj_omega_action.W.M.Sub κ} (h : S ≤ S') :
    proj_omega_action.local_valuation_weighted ω ℓ a S' ≤ proj_omega_action.local_valuation_weighted ω ℓ a S +
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (finite_strict_complete_distance.theta_log_map S' - finite_strict_complete_distance.theta_log_map S)) := by
  obtain ⟨a', ha'⟩ := exists_mul_eq_norm a ha
  have h_a_ne_zero_3 := norm_factor_nonzero ha ha'
  have hN := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha
  have e1 := proj_omega_action.local_valuation_additive ω hb ℓ a a' ha h_a_ne_zero_3 S
  have e2 := proj_omega_action.local_valuation_additive ω hb ℓ a a' ha h_a_ne_zero_3 S'
  rw [ha', proj_omega_action.local_valuation_of_rational_integer ω ℓ _ hN] at e1 e2
  have hm := ENNReal.toReal_mono (proj_omega_action.valuation_sub_ne_top ω hb ℓ a' h_a_ne_zero_3 S')
    (proj_omega_action.valuation_sub_monotone ω hb ℓ a' h_a_ne_zero_3 h)
  have hl := finite_strict_complete_distance.val_strictMono_x.monotone h
  have boolean_component_weight : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have h0 := proj_omega_action.weight_nonneg_padic_valuation_submodule_lattice S
  have k_nonneg := proj_omega_action.weight_nonneg_padic_valuation_submodule_lattice S'
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal (mul_nonneg boolean_component_weight (mul_nonneg hd h0)),
    ENNReal.toReal_add (proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S) (proj_omega_action.valuation_sub_ne_top ω hb ℓ a' h_a_ne_zero_3 S)] at r1
  rw [ENNReal.toReal_ofReal (mul_nonneg boolean_component_weight (mul_nonneg hd k_nonneg)),
    ENNReal.toReal_add (proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S') (proj_omega_action.valuation_sub_ne_top ω hb ℓ a' h_a_ne_zero_3 S')] at r2
  rw [← ENNReal.ofReal_toReal (proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S'),
    ← ENNReal.ofReal_toReal (proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg boolean_component_weight hd) (sub_nonneg.mpr hl))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem valuation_toReal_sandwich (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : proj_omega_action.W.M.Sub κ} (h : S ≤ S') :
    (proj_omega_action.local_valuation_weighted ω ℓ a S).toReal ≤ (proj_omega_action.local_valuation_weighted ω ℓ a S').toReal ∧
      (proj_omega_action.local_valuation_weighted ω ℓ a S').toReal ≤ (proj_omega_action.local_valuation_weighted ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (finite_strict_complete_distance.theta_log_map S' - finite_strict_complete_distance.theta_log_map S) := by
  have boolean_component_weight : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl := finite_strict_complete_distance.val_strictMono_x.monotone h
  refine ⟨ENNReal.toReal_mono (proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S') (proj_omega_action.valuation_sub_monotone ω hb ℓ a ha h), ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S,
    ENNReal.ofReal_ne_top⟩) (proj_omega_action.valuation_sub_upper_bound ω hb ℓ a ha h)
  rwa [ENNReal.toReal_add (proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg boolean_component_weight hd) (sub_nonneg.mpr hl))] at this

theorem valuation_toReal_lipschitz (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S S' : proj_omega_action.W.M.Sub κ) :
    |(proj_omega_action.local_valuation_weighted ω ℓ a S).toReal - (proj_omega_action.local_valuation_weighted ω ℓ a S').toReal| ≤
      padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * valued_lattice.D1_lt_d S S' := by
  obtain ⟨h1, h2⟩ := proj_omega_action.valuation_toReal_sandwich ω hb ℓ a ha (inf_le_left : S ⊓ S' ≤ S)
  obtain ⟨h3, h4⟩ := proj_omega_action.valuation_toReal_sandwich ω hb ℓ a ha (inf_le_right : S ⊓ S' ≤ S')
  have infimum_related_value := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation S S'
  have moller_column_decomposition : valued_lattice.D1_lt_d S S' = finite_strict_complete_distance.theta_log_map (S ⊔ S') - finite_strict_complete_distance.theta_log_map (S ⊓ S') := by
    simp [valued_lattice.D1_lt_d, finite_strict_complete_distance.val_unfold]
  have boolean_component_weight : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have l_ne_one := finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_left : S ⊓ S' ≤ S)
  have linear_le_tower := finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_right : S ⊓ S' ≤ S')
  have h_val_lt_one_6 := mul_nonneg boolean_component_weight hd
  rw [moller_column_decomposition, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg h_val_lt_one_6 (sub_nonneg.mpr l_ne_one), mul_nonneg h_val_lt_one_6 (sub_nonneg.mpr linear_le_tower)]

end filter_extension_data

end additive_combinatorics_sieve.Field
