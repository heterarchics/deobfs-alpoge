module

public import Proofs.matrix_prime_defect
public import Proofs.shifted_submodule_sequence
import Proofs.integer_matrix_generation

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.shifted_submodule_shift
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable (A : adelic_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem scalar_matrix_inf_trivial_shifted_submodule_shift_2 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ reindex_T (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_map_2 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((shift_le_iff_le (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.cross_rel ℓ _ hK q hq, shift_bot_x]
  exact submodule_map_le_comap_iff.2 inf_le_right
theorem injective_matrix_inf_trivial {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ reindex_T t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := matrix_integer_inverse_scaling ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (scalar_matrix_inf_trivial_shifted_submodule_shift_2 A ℓ hq hX).le)
  rw [← e, ← sub_comap_comap]
  exact sub_comap_mono t bot_le
theorem relation_preserved_under_injective_map_shifted_submodule_shift {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_map_map_eq_rel_of_disjoint_ker t (injective_matrix_inf_trivial A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem nonsingular_matrix_injective {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem relation_additive_under_nonsingular_map {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (sub_map_mono p h) (sub_pow_map_le p _),
    relation_preserved_under_injective_map_shifted_submodule_shift A ℓ (nonsingular_matrix_injective hp) (pow_in_class _) hY]
theorem relation_scalar_equals_padic_valuation {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.cross_rel ℓ _ (pow_in_class _) q hq, rel_of_shifted_subobject _ (Nat.cast_nonneg _)]
  simp
theorem diagonal_map_inf_formula {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      base_tag_true M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [mulVec_apply_x, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (sub_pow_map_le _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, mem_sub_pow.2 fun _ => mem_sub_pow.1 hx i, ?_⟩
    funext u
    simp [matrix_toLin_smul_apply, mulVec_one_x, indicator_matrix_vec_mul, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), mem_sub_pow.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using mem_sub_pow.1 hz ()
      · simpa [hk] using mem_sub_pow.1 hy k
    · have := congrFun e ()
      simp only [matrix_toLin_smul_apply, mulVec_one_x, indicator_matrix_vec_mul, Pi.smul_apply] at this
      simp [hact, this]
theorem relation_nonsingular_equals_padic_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← map_map_composition_hahn_series_coefficients_and_embeddings, relation_additive_under_nonsingular_map A ℓ ha ((A.pl ℓ).T.map_preserves b _ (pow_in_class _)) (sub_pow_map_le b _)]
  refine integer_matrix_property_by_generation (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.sub_map_one, distance_structure_entropy_decomposition_determinant.rel_self_zero_submodule_relation_properties]
  · have hsplit : indicator_matrix_entropy_decomposition_determinant_2 ℤ (fun _ : Unit => i) * (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => i).transpose = 1 :=
      indicator_matrix_injective_left_inverse (Function.injective_of_subsingleton _)
    rw [diagonal_map_inf_formula, distance_structure_entropy_decomposition_determinant.rel_inf_eq_rel, ← distance_structure_entropy_decomposition_determinant.rel_map_adjunction, sub_pow_map_eq hsplit, relation_scalar_equals_padic_valuation A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [sub_pow_map_eq hinv, distance_structure_entropy_decomposition_determinant.rel_self_zero_submodule_relation_properties, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end entropy_decomposition_determinant.shifted_submodule_shift
