module

public import Proofs.matrix_prime_defect
public import Proofs.shifted_submodule_sequence_2
import Proofs.matrix_nonsingular_property

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.eigenvalue_scaling_condition_p_adic_valuation_galois_2
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable (A : matroid_structure_entropy_decomposition_determinant_3) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem scalar_matrix_inf_trivial_shifted_submodule_shift_3 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ preimage_2 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have h0 := (A.pl ℓ).T.bot_mem' ι
  have hK := (A.pl ℓ).T.inf_map_2 (q • (1 : Matrix ι ι ℤ)) X hX ⊥ h0
  refine le_bot_iff.1 ((shift_preserves_order (padicValInt ℓ q) hK h0).1 ?_)
  rw [← A.cross_rel ℓ _ hK q hq, shift_preserves_bot]
  exact (sub_map_mono _ inf_le_right).trans (submodule_preimage_map_le _ _)

theorem injective_mulvec_inf_trivial {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ preimage_2 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, hst⟩ := injective_mulvec_has_integer_adjugate ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (scalar_matrix_inf_trivial_shifted_submodule_shift_3 A ℓ hq hX).le)
  rw [← hst, ← sub_comap_compose]
  exact sub_comap_mono t bot_le

theorem rel_preserved_under_injective_map {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X Y : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_map_kernel_disjoint t (injective_mulvec_inf_trivial A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem nonsingular_matrix_mulvec_injective {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := by
  intro v w h
  by_contra hvw
  refine hp (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hvw, ?_⟩)
  rw [Matrix.mulVec_sub, h, sub_self]

theorem rel_pow_map_decomposition {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (hY : Y ∈ (A.pl ℓ).T.C ι) (h : Y ≤ (A.pl ℓ).T.o.pow ι) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) +
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (sub_map_mono p h) (pow_map_le_pow_interval_module_maps p _),
    rel_preserved_under_injective_map A ℓ (nonsingular_matrix_mulvec_injective hp) (pow_in_class _) hY]

theorem rel_unit_scalar_equals_padic_val {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.cross_rel ℓ _ (pow_in_class _) q hq, rel_of_shift_nonneg _ (Nat.cast_nonneg _)]
  simp

theorem diagonal_map_inf_decomposition {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 R fun _ => i) := by
  have hd : ∀ x : ι → M.W, multiplicative_action_instance M.W (Matrix.diagonal (Function.update 1 i q)) x =
      fun k => Function.update (1 : ι → R) i q k • x k := fun x => funext fun k => by
    simp [mulVec_apply_x, Matrix.diagonal_apply, ite_smul]
  refine sub_ext_submodule_lattice_operations fun y => ⟨?_, fun ⟨hy, u, hu, e⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨pow_map_le_pow_interval_module_maps _ U ⟨x, hx, rfl⟩, fun _ => x i, mem_sub_pow.2 fun _ => mem_sub_pow.1 hx i, ?_⟩
    funext; simp [matrix_vec_mul_smul, indicator_matrix_mulVec, hd]
  · refine ⟨Function.update y i (u ()), mem_sub_pow.2 fun k => ?_, funext fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using mem_sub_pow.1 hu ()
      · simpa [hk] using mem_sub_pow.1 hy k
    · by_cases hk : k = i
      · subst hk; simpa [hd, matrix_vec_mul_smul, indicator_matrix_mulVec] using congrFun e ()
      · simp [hd, hk]

theorem rel_pow_map_equals_padic_val_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let f (a : Matrix ι ι ℤ) := (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a)
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← sub_map_map_comp, (A.pl ℓ).T.rel_add (sub_map_mono a (pow_map_le_pow_interval_module_maps b _)) (pow_map_le_pow_interval_module_maps a _),
      rel_preserved_under_injective_map A ℓ (nonsingular_matrix_mulvec_injective ha) (pow_in_class _)
        ((A.pl ℓ).T.map_preserves b _ (pow_in_class _))]
  refine matrix_property_all_nonsingular (fun a => f a = (padicValInt ℓ a.det : ℕ)) ?_ (fun i q hq => ?_)
    (fun i j c hij => ?_) (fun a b ha hb idempotent_commutes_with_a prime_bound => ?_) (fun c a hc ha e_map_i_idempotent h_e_map_i_idempotent => ?_) hp
  · simp [f, (A.pl ℓ).T.rel_zero_of_le]
  · simp only [f]
    rw [diagonal_map_inf_decomposition, (A.pl ℓ).T.rel_inf_eq_rel, ← (A.pl ℓ).T.rel_map_commutation,
      Sub.pow_map_eq_pow_of_right_inverse (indicator_matrix_left_inverse fun _ _ _ => Subsingleton.elim _ _), rel_unit_scalar_equals_padic_val A ℓ hq]
    simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
  · have e : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      simp [Matrix.transvection_mul_transvection_same, hij]
    simp [f, Sub.pow_map_eq_pow_of_right_inverse e, (A.pl ℓ).T.rel_zero_of_le, Matrix.det_transvection_of_ne i j hij]
  · rw [split a b ha, idempotent_commutes_with_a, prime_bound, Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have h1 : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
    rw [← Matrix.one_mul a, ← Matrix.smul_mul, split _ _ h1, e_map_i_idempotent, Matrix.det_mul,
      padicValInt.mul h1 ha, Nat.cast_add] at h_e_map_i_idempotent
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h_e_map_i_idempotent

end entropy_decomposition_determinant.eigenvalue_scaling_condition_p_adic_valuation_galois_2
