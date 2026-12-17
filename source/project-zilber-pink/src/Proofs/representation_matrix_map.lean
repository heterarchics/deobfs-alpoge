import Proofs.bounded_degree_submodule
import Proofs.adic_embedding_rigidity
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Lie (commutator_x)
section
variable {n : ℕ} {ι : Type} (ρ : vec_2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {U : nat_le_mul_class n} {L : structure_alt_jac n}
def block_embed (K : Type) [Field K] [CharZero K] : vec_2 n K →ₗ[K] Matrix ι ι K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
theorem representation_to_matrix_rational (K : Type) [Field K] [CharZero K] (x : vec_2 n ℚ) : block_embed ρ K (fun i => x i) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [block_embed, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem representation_to_matrix_real (x : vec_2 n ℚ) : block_embed ρ ℝ (int_to_rat_coe x) = (ρ x).map Rat.cast := representation_to_matrix_rational ρ ℝ x
theorem representation_to_matrix_complex (x : vec_2 n ℝ) : block_embed ρ ℂ (unit_conjugate x) = (block_embed ρ ℝ x).map ofReal := by
  ext a b; simp [block_embed, Fintype.linearCombination_apply, Matrix.sum_apply, unit_conjugate]
theorem cast_hom_composition (x : vec_2 n ℚ) : unit_conjugate (int_to_rat_coe x) = fun i => (x i : ℂ) := funext fun _ => ofReal_ratCast _
theorem maps_into {x : vec_2 n ℝ} : unit_conjugate x ∈ cons_bit U ↔ x ∈ real_span_lie U :=
  ⟨fun h => toR_mem_span_toR.2 fun φ => lie_algebra_galois_descent.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
    fun h => lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem span_le_iff {W : Submodule ℂ (vec_2 n ℂ)} (h : ∀ x ∈ U, unit_conjugate (int_to_rat_coe x) ∈ W) : cons_bit U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem ring_equiv_preserves_span_integer_matrix_properties (τ : ℂ ≃+* ℂ) {x : vec_2 n ℂ} (h : x ∈ cons_bit U) : τ ∘ x ∈ cons_bit U :=
  lie_algebra_galois_descent.2 fun φ => lie_algebra_galois_descent.1 h (φ ∘ₗ τ.toAddMonoidHom.toRatLinearMap)
theorem group_action_preserves_bracket (τ : ℂ ≃+* ℂ) (x y : vec_2 n ℂ) : τ ∘ commutator_x L ℂ x y = commutator_x L ℂ (τ ∘ x) (τ ∘ y) := funext fun i => by
  simp [commutator_x, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem adjoint_action_complex_compat (u v : vec_2 n ℝ) : unit_conjugate (ad L ℝ u *ᵥ v) = commutator_x L ℂ (unit_conjugate u) (unit_conjugate v) := by rw [commutator_x, ad_complex_lifts_real, mat_vec_mul_commutes_real_embedding]
theorem bilinear_form_span_extension_integer_matrix_properties {s : Set (vec_2 n ℂ)} {W : Submodule ℂ (vec_2 n ℂ)} (h : ∀ x ∈ s, ∀ y ∈ s, commutator_x L ℂ x y ∈ W) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, commutator_x L ℂ x y ∈ W := fun x a y b => by
  induction a using Submodule.span_induction with
  | mem x a => exact Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin).2 (fun z c => h x a z c) b
  | zero => rw [commutator_x, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ p q => rw [commutator_x, ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem p q
  | smul c _ _ p => rw [commutator_x, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact W.smul_mem c p
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n}
theorem lie_sub_of_sub (h : D.Sub U) : Lie.Sub D.L (cons_bit U) := bilinear_form_span_extension_integer_matrix_properties (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← adjoint_action_complex_compat, ad_real_mulVec_coe]; exact maps_into.2 (coe_mem_real_span (h x a z b)))
theorem eigenvector_involution_dichotomy {z : vec_2 D.n ℂ} {s : ℂ} (s1 : s * s = 1) (h : D.embed_right_real y *ᵥ z = (I * s) • z) : D.filter_add_step y *ᵥ z = z ∨ D.pm y *ᵥ z = z := by
  refine (mul_self_eq_one_iff.1 s1).imp (fun e => ?_) fun e => ?_ <;> subst e <;>
    simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul] <;>
    match_scalars <;> linear_combination -I_mul_I

section
variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {P : Type} [Ring P] [Algebra ℂ P]
  (j : vec_2 D.n ℂ →ₗ[ℂ] P) (T : (ℂ ≃+* ℂ) → P →+* P) (T1 : ∀ τ x, T τ (j x) = j (τ ∘ x)) (t : D.stewart_theorem_identity U y)
  (hb : ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit U, j (commutator_x D.L ℂ x z) = j x * j z - j z * j x)
  (hs : ∀ x ∈ cons_bit U, D.filter_add_step y *ᵥ x = x ∨ D.pm y *ᵥ x = x → j x ^ 2 = 0)
include fx T1 t hb hs
theorem span_of_nilpotent_j_elements : cons_bit U = Submodule.span ℂ {x ∈ cons_bit U | j x ^ 2 = 0} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ a => a.1)
  generalize e : Submodule.span ℂ {x ∈ cons_bit U | j x ^ 2 = 0} = W
  have m : ∀ x ∈ cons_bit U, j x ^ 2 = 0 → x ∈ W := fun x a b => e ▸ Submodule.subset_span ⟨a, b⟩
  have s := lie_sub_of_sub t.1.2.1
  have a1 : ∀ x ∈ cons_bit U, j x ^ 2 = 0 → ∀ z ∈ cons_bit U, j z ^ 2 = 0 →
      z + commutator_x D.L ℂ x z + (2 : ℂ)⁻¹ • commutator_x D.L ℂ x (commutator_x D.L ℂ x z) ∈ W := fun x a b z c d => by
    refine m _ (add_mem (add_mem c (s x a z c)) (Submodule.smul_mem _ _ (s x a _ (s x a z c)))) ?_
    rw [map_add, map_add, map_smul, hb x a _ (s x a z c), hb x a z c]
    generalize j x = X, j z = Z at b d
    rw [show X * (X * Z - Z * X) - (X * Z - Z * X) * X = (2 : ℂ) • -(X * Z * X) by
      rw [two_smul]; linear_combination (norm := noncomm_ring) b * Z + Z * b, inv_smul_smul₀ two_ne_zero]
    linear_combination (norm := noncomm_ring) (1 + X) * d * (1 - X) - (1 + X) * Z * b * Z * (1 - X)
  have w : Lie.Sub D.L W := fun x a z b => bilinear_form_span_extension_integer_matrix_properties (by
    rintro x ⟨a, b⟩ z ⟨c, d⟩
    have := W.smul_mem 2⁻¹ (sub_mem (a1 x a b z c d) (a1 (-x) (neg_mem a) (by rw [map_neg, neg_sq, b]) z c d))
    simp only [commutator_x, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg, neg_neg] at this ⊢
    convert this using 1; module) x (e ▸ a) z (e ▸ b)
  obtain ⟨U', u⟩ : ∃ U' : nat_le_mul_class D.n, ∀ x, x ∈ U' ↔ unit_conjugate (int_to_rat_coe x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [cast_hom_composition]; rfl⟩
  have d : W ≤ cons_bit U' := hensel_lemma_style fx (fun τ x a => by
    rw [← e] at a
    induction a using Submodule.span_induction with
    | mem x a => exact m _ (ring_equiv_preserves_span_integer_matrix_properties τ a.1) (by rw [← T1, ← map_pow, a.2, map_zero])
    | zero => rw [show τ ∘ (0 : vec_2 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ a b => exact (show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _) ▸ add_mem a b
    | smul c x _ a => exact (show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _) ▸ W.smul_mem _ a)
    fun q a => by rw [← cast_hom_composition] at a ⊢; exact maps_into.2 (coe_mem_real_span ((u q).2 a))
  refine span_le_iff fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => maps_into.1 (d ?_)) a)
  · rw [← ad_real_mulVec_coe, adjoint_action_complex_compat]; exact w _ ((u x).1 a) _ ((u z).1 b)
  have k : ∀ s : ℂ, s * s = 1 → unit_conjugate x - (I * s) • unit_conjugate (ad D.L ℝ y *ᵥ x) ∈ W := fun s s1 => by
    have c := sub_mem (maps_into.2 a.1) (Submodule.smul_mem _ (I * s) (maps_into.2 (ad_real_span_closure t.1.2.2 x a.1)))
    refine m _ c (hs _ c (eigenvector_involution_dichotomy s1 ?_))
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, mulVec_sub, mulVec_smul, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, ad_y_squared_neg_one t.1.1 a.2,
      show unit_conjugate (-x) = -unit_conjugate x from funext fun _ => ofReal_neg _]
    match_scalars
    · linear_combination s * s * I_mul_I - s1
    · ring
  convert W.smul_mem 2⁻¹ (add_mem (k 1 (one_mul 1)) (k (-1) (by simp))) using 1; module
theorem existence_of_rational_basis_and_algebra_map (iterated_tower_bounds : ∀ τ (c : ℂ) a, T τ (c • a) = τ c • T τ a) : ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : vec_2 D.n ℚ →ₗ[ℚ] sq_matrix m ℚ)
    (v₀ : Fin m → ℂ) (Λ : Algebra.adjoin ℂ (j '' cons_bit U) →ₐ[ℂ] sq_matrix m ℂ), Function.Bijective (fun a => Λ a *ᵥ v₀) ∧
      ∀ x (h : x ∈ cons_bit U), block_embed ρ ℂ x = Λ ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := by
  classical
  obtain ⟨s, s1, s2, cancellation_mod_three⟩ := exists_linearIndependent ℂ {x ∈ cons_bit U | j x ^ 2 = 0}
  rw [← span_of_nilpotent_j_elements fx j T T1 t hb hs] at s2
  have := cancellation_mod_three.setFinite.fintype
  have k : Fintype.card s ≤ D.n := by simpa using cancellation_mod_three.fintype_card_le_finrank
  have case_bound : ∀ x ∈ cons_bit U, j x ∈ Submodule.span ℂ (Set.range fun i : s => j i) := fun x a => by
    rw [← Set.image_eq_range, ← Submodule.map_span, s2]; exact ⟨x, a, rfl⟩
  have le : (Algebra.adjoin ℂ (j '' cons_bit U)).toSubmodule ≤ _ := fun a h => adjoin_span_finite_products (x := fun i : s => j i) (e := 1)
    (fun i l => by rw [← hb _ (s1 i.2).1 _ (s1 l.2).1]; exact case_bound _ (lie_sub_of_sub t.1.2.1 _ (s1 i.2).1 _ (s1 l.2).1))
    (fun i => by rw [(s1 i.2).2]; exact zero_mem _)
    (Algebra.adjoin_le (by rintro _ ⟨x, a, rfl⟩; exact Algebra.span_le_adjoin _ _ (case_bound x a)) h)
  have f_i_nonzero := Module.Finite.span_of_finite ℂ (Set.finite_range fun f : Fin (Fintype.card s * 1) → Option s =>
    (List.ofFn fun l => (f l).elim 1 fun i : s => j i).prod)
  have : FiniteDimensional ℂ (Algebra.adjoin ℂ (j '' cons_bit U)) := Submodule.finiteDimensional_of_le le
  have rk : Module.finrank ℂ (Algebra.adjoin ℂ (j '' cons_bit U)) ≤ (D.n + 1) ^ D.n :=
    ((Submodule.finrank_mono le).trans (finrank_range_le_card _)).trans (by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, mul_one]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k))
  have q : ∀ τ x, T τ (j (unit_conjugate (int_to_rat_coe x))) = j (unit_conjugate (int_to_rat_coe x)) := fun τ x => by
    rw [T1, cast_hom_composition]; congr 1; exact funext fun _ => map_ratCast τ _
  let j' : cons_bit U →ₗ[ℂ] Algebra.adjoin ℂ (j '' cons_bit U) := (j ∘ₗ (cons_bit U).subtype).codRestrict
    (Algebra.adjoin ℂ (j '' cons_bit U)).toSubmodule fun x => Algebra.subset_adjoin ⟨x, x.2, rfl⟩
  obtain ⟨R, hR⟩ := j'.exists_extend
  replace hR : ∀ x (h : x ∈ cons_bit U), R x = ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := fun x h => LinearMap.congr_fun hR ⟨x, h⟩
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := exists_linearIndependent ℂ {a : Algebra.adjoin ℂ (j '' cons_bit U) | ∀ τ, T τ a = a}
  have top : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : F → _)) := by
    rw [Subtype.range_coe, f2]
    have g : ∀ a : Algebra.adjoin ℂ (j '' cons_bit U), (∀ τ, T τ a = a) →
      a ∈ Submodule.span ℂ {a : Algebra.adjoin ℂ (j '' cons_bit U) | ∀ τ, T τ a = a} := fun a h => Submodule.subset_span h
    rintro ⟨a, h⟩ -
    induction h using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨x, h, rfl⟩ := h
      rw [← hR x h]
      refine Submodule.mem_comap.1 (span_le_iff (fun x a => Submodule.mem_comap.2 (g _ fun τ => ?_)) h)
      rw [hR _ (maps_into.2 (coe_mem_real_span a))]; exact q τ x
    | algebraMap r =>
      have := Submodule.smul_mem _ r (g 1 fun τ => map_one (T τ))
      rwa [← Algebra.algebraMap_eq_smul_one] at this
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b =>
      have := Submodule.mul_mem_mul a b
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, c, b, d, rfl⟩ τ
      exact (map_mul (T τ) _ _).trans (congrArg₂ _ (c τ) (d τ))
  have := l_fixes_vector_c.setFinite.fintype
  obtain ⟨b, bound_iterated⟩ : ∃ b : Module.Basis (Fin (Fintype.card F)) ℂ (Algebra.adjoin ℂ (j '' cons_bit U)), ∀ i τ, T τ (b i) = b i :=
    ⟨(Module.Basis.mk l_fixes_vector_c top).reindex (Fintype.equivFin F), fun i => by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact f1 (Subtype.prop _)⟩
  have scaling_factor_existence : ∀ a : Algebra.adjoin ℂ (j '' cons_bit U), (∀ τ, T τ a = a) → ∀ i, ∃ r : ℚ, (r : ℂ) = b.repr a i := fun a h i =>
    fx _ fun τ => by
      have : ∑ i, τ (b.repr a i) • b i = a := Subtype.ext (by
        conv_rhs => rw [← h τ, ← b.sum_repr a]
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, iterated_tower_bounds, bound_iterated])
      conv_rhs => rw [← this, b.repr_sum_self]
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  refine ⟨_, l_fixes_vector_c.fintype_card_le_finrank.trans rk, φ.mapMatrix ∘ₗ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R).restrictScalars ℚ ∘ₗ
    (Algebra.linearMap ℚ ℂ).compLeft _, b.repr 1, Algebra.leftMulMatrix b, ?_, fun x h => ?_⟩
  · simp only [Algebra.leftMulMatrix_mulVec_repr, mul_one]; exact b.equivFun.bijective
  rw [← hR x h]
  refine span_le_iff (W := LinearMap.eqLocus _ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R)) (fun x a => ?_) h
  rw [LinearMap.mem_eqLocus, cast_hom_composition, representation_to_matrix_rational]
  ext r s
  change (φ (Algebra.leftMulMatrix b (R fun i => x i) r s) : ℂ) = Algebra.leftMulMatrix b (R fun i => x i) r s
  obtain ⟨c, e⟩ := scaling_factor_existence (R (unit_conjugate (int_to_rat_coe x)) * b s) (fun τ => by
    rw [hR _ (maps_into.2 (coe_mem_real_span a))]; exact (map_mul (T τ) _ _).trans (congrArg₂ _ (q τ x) (bound_iterated s τ))) r
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← cast_hom_composition, ← e]
  exact congrArg _ (LinearMap.congr_fun hφ c)
end

def iterated_power_tower_bounded_height_finiteness {m : ℕ} (τ : ℂ ≃+* ℂ) (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ) : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ where
  toFun x := τ.symm.mapMatrix (σ (τ ∘ x))
  map_add' x z := by rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, map_add, map_add]
  map_smul' c x := by
    rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, map_smul]; ext; simp
theorem twisted_map_preserves_property {m : ℕ} (τ : ℂ ≃+* ℂ) {σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ} (h : is_toric_image_set y U σ) : is_toric_image_set y U (iterated_power_tower_bounded_height_finiteness τ σ) := fun x a =>
  ⟨fun z b => by
    change τ.symm.mapMatrix (σ (τ ∘ _)) = _
    rw [group_action_preserves_bracket, (h _ (ring_equiv_preserves_span_integer_matrix_properties τ a)).1 _ (ring_equiv_preserves_span_integer_matrix_properties τ b), map_sub, map_mul, map_mul]; rfl, fun p τ' => by
    change τ.symm.mapMatrix (σ ((τ'.trans τ) ∘ x)) ^ 2 = 0
    rw [← map_pow, (h x a).2 p, map_zero]⟩
theorem convex_set_univ (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.stewart_theorem_identity U y) :
    ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : vec_2 D.n ℚ →ₗ[ℚ] sq_matrix m ℚ) (v₀ : Fin m → ℂ), is_toric_image_set y U (block_embed ρ ℂ) ∧
      Set.BijOn (fun A : sq_matrix m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (block_embed ρ ℂ '' cons_bit U)) Set.univ ∧
      ∀ m' (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m' ℂ), is_toric_image_set y U σ →
        ∃ f : Algebra.adjoin ℂ (block_embed ρ ℂ '' cons_bit U) →ₐ[ℂ] sq_matrix m' ℂ, ∀ x (h : x ∈ cons_bit U), f ⟨_, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ = σ x := by
  let S := Σ m, {σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ // is_toric_image_set y U σ}
  let j : vec_2 D.n ℂ →ₗ[ℂ] ∀ s : S, sq_matrix s.1 ℂ := LinearMap.pi fun s => s.2.1
  have hb : ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit U, j (commutator_x D.L ℂ x z) = j x * j z - j z * j x := fun x a z b =>
    funext fun s => (s.2.2 x a).1 z b
  obtain ⟨m, hm, ρ, v₀, Λ, l1, choice_q_H_pi_bound⟩ := existence_of_rational_basis_and_algebra_map fx j (fun τ => RingHom.pi fun s => τ.toRingHom.mapMatrix.comp
      (Pi.evalRingHom (fun s : S => sq_matrix s.1 ℂ) ⟨s.1, iterated_power_tower_bounded_height_finiteness τ s.2.1, twisted_map_preserves_property τ s.2.2⟩))
    (fun τ x => funext fun s => Matrix.ext fun _ _ => τ.apply_symm_apply _) t hb
    (fun x a p => funext fun s => (s.2.2 x a).2 p (.refl ℂ)) fun τ c a => funext fun s => Matrix.ext fun _ _ => map_mul τ _ _
  have i : Function.Injective Λ := fun a b e => l1.1 (congrArg (· *ᵥ v₀) e)
  have e : Algebra.adjoin ℂ (block_embed ρ ℂ '' cons_bit U) = Λ.range := by
    rw [← Algebra.map_top, ← Algebra.adjoin_adjoin_coe_preimage, AlgHom.map_adjoin]
    congr 1; ext A
    exact ⟨fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, (choice_q_H_pi_bound x a).symm.trans b⟩,
      fun ⟨_, ⟨x, a, b⟩, c⟩ => ⟨x, a, (choice_q_H_pi_bound x a).trans ((congrArg Λ (Subtype.ext b)).trans c)⟩⟩
  refine ⟨m, hm, ρ, v₀, fun x a => ⟨fun z b => ?_, fun p τ => ?_⟩, ?_, fun m' σ h => ⟨((Pi.evalAlgHom ℂ (fun s : S => sq_matrix s.1 ℂ)
    ⟨m', σ, h⟩).comp (Subalgebra.val _)).comp ((AlgEquiv.ofInjective Λ i).symm.toAlgHom.comp (Subalgebra.inclusion e.le)),
    fun x a => ?_⟩⟩
  · rw [choice_q_H_pi_bound x a, choice_q_H_pi_bound z b, choice_q_H_pi_bound _ (lie_sub_of_sub t.1.2.1 x a z b), ← map_mul, ← map_mul, ← map_sub]
    exact congrArg Λ (Subtype.ext (hb x a z b))
  · rw [choice_q_H_pi_bound _ (ring_equiv_preserves_span_integer_matrix_properties τ a), ← map_pow, ← map_zero Λ]
    exact congrArg Λ (Subtype.ext (funext fun s => (s.2.2 x a).2 p τ))
  · rw [e]
    refine ⟨fun _ _ => trivial, ?_, fun v _ => ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h; exact congrArg Λ (l1.1 h)
    · obtain ⟨a, h⟩ := l1.2 v; exact ⟨_, ⟨a, rfl⟩, h⟩
  · exact congrArg (fun a : Algebra.adjoin ℂ (j '' cons_bit U) => a.1 ⟨m', σ, h⟩)
      ((AlgEquiv.ofInjective Λ i).symm_apply_eq.2 (Subtype.ext (choice_q_H_pi_bound x a) :
        Subalgebra.inclusion e.le ⟨_, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩ = AlgEquiv.ofInjective Λ i ⟨j x, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩))

end almost_complex_lattice_automorphic.integer_matrix_properties
