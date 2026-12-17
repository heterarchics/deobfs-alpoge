module
public import Proofs.sieve_cone_construction
public import Proofs.binomial_cone_transform
public import Proofs.binomial_triangular_matrix
public import Proofs.triangularization_mod_power
public import Proofs.cone_module_rational_approx
public import Proofs.cone_algebra_closure
public import Proofs.cone_construction_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer.cone_sum_decomposition

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

theorem nested_sum_reindex_cone_sum_decomposition_2 {R : Type} [CommRing R] {r : ℕ} (a b : R) (v : Fin (r + 1) → R) :
    cone_evaluation_bounds.binomial_power_matrix a (fun i => cone_evaluation_bounds.binomial_power_matrix b v i) = cone_evaluation_bounds.binomial_power_matrix (a + b) v := by
  show (cone_evaluation_bounds.binomial_lower_triangular_matrix r a).mulVec ((cone_evaluation_bounds.binomial_lower_triangular_matrix r b).mulVec v) = (cone_evaluation_bounds.binomial_lower_triangular_matrix r (a + b)).mulVec v
  rw [Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3]

theorem zero_index_identity {R : Type} [CommRing R] {r : ℕ} (v : Fin (r + 1) → R) : cone_evaluation_bounds.binomial_power_matrix 0 v = v := by
  rw [cone_evaluation_bounds.binomial_power_matrix, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

theorem lower_triangular_mulvec_decomposition {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hM : ∀ i j, i < j → M i j = 0) (F c : Fin (r + 1) → R) (i : Fin (r + 1)) :
    M.mulVec (F + c) i = M i i * F i + ((∑ j, if j < i then M i j * F j else 0) + ∑ j, M i j * c j) := by
  have key : ∀ j, M i j * F j = (if j < i then M i j * F j else 0) + if i = j then M i j * F j else 0 := by
    intro j
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne']
    · simp
    · simp [hM i j h, not_lt.mpr h.le, h.ne]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

def prod_swap_equiv (r : ℕ) (ν Λ : Type) : (Fin (r + 1) × ν) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun b := ((b.2, b.1.1), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swap_prod_fin_right (r : ℕ) (ν Λ : Type) : (ν × Fin (r + 1)) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun y := ((y.1.1, y.2), y.1.2)
  invFun b := ((b.1.1, b.2), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem mulVec_preserves_vandermonde_type {R : Type} [CommRing R] [Fintype R] {r : ℕ} {σ σ' B : Type} [Fintype σ] [Fintype σ']
    [DecidableEq σ] [DecidableEq σ'] (e : σ ≃ B × Fin (r + 1)) (e' : σ' ≃ B × Fin (r + 1))
    (N : B → Matrix (Fin (r + 1)) (Fin (r + 1)) R) (hN : ∀ b, IsUnit (N b).det) {G : product_finite_type → σ → R}
    (hG : uniform_random_variable G) :
    uniform_random_variable fun ω (y : σ') => (N (e' y).1).mulVec (fun i => G ω (e.symm ((e' y).1, i))) (e' y).2 := by
  let f : (σ → R) →+ (σ' → R) :=
    { toFun := fun g y => (N (e' y).1).mulVec (fun i => g (e.symm ((e' y).1, i))) (e' y).2
      map_zero' := by
        funext y
        change (N (e' y).1).mulVec (0 : Fin (r + 1) → R) (e' y).2 = 0
        rw [Matrix.mulVec_zero]
        rfl
      map_add' := fun g g' => by
        funext y
        change (N (e' y).1).mulVec ((fun i => g (e.symm ((e' y).1, i))) + fun i => g' (e.symm ((e' y).1, i)))
          (e' y).2 = _
        rw [Matrix.mulVec_add]
        rfl }
  have hf : Function.Surjective f := fun g => by
    refine ⟨fun x => ((N (e x).1)⁻¹.mulVec fun i => g (e'.symm ((e x).1, i))) (e x).2, ?_⟩
    funext y
    change (N (e' y).1).mulVec (fun i => ((N (e (e.symm ((e' y).1, i))).1)⁻¹.mulVec
      fun k => g (e'.symm ((e (e.symm ((e' y).1, i))).1, k))) (e (e.symm ((e' y).1, i))).2) (e' y).2 = g y
    simp only [Equiv.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hN _), Matrix.one_mulVec]
    simp
  exact hG.comp (surjective_add_hom_is_measurable f hf)

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem triangularization_of_cone_sum (S : zeta_measure_structure D) {n r : ℕ} {a : cone_evaluation_bounds.mono_data r} (ha : cone_evaluation_bounds.all_satisfy_predicate n a) (hf : cone_evaluation_bounds.modulus_growth_condition_sieve_constructions p a)
    (t : ZMod (p ^ n)) (ht : IsUnit t) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → M i j = 0) ∧
      (∀ i, IsUnit (M i i)) ∧
      additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => cone_evaluation_bounds.binomial_power_matrix t (Z ω)) =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) fun ω => M.mulVec (Z ω) := by
  obtain ⟨T, valuation_subring_integral, analytic_approx, hT⟩ := triangularization_mod_p_power S ha hf (s := ((t.val : ℕ) : ℤ)) (s' := 0) (by simpa using ht) one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨T, valuation_subring_integral, analytic_approx, ?_⟩
  simp only [cone_evaluation_bounds.cone_with_integer_shift, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, zero_index_identity] at hT
  exact hT

theorem cone_sum_decomposition_cone_sum_decomposition_2 (S : zeta_measure_structure D) {n r : ℕ} {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]
    (e : σ ≃ B × Fin (r + 1)) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ x, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a x))
    {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n a E = span_of_finset_pairwise Finset.univ fun b =>
      additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun i => a (e.symm (b, i))) fun ω i => E ω (e.symm (b, i)) := by
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := S.existence_orthogonal_cone_family (n := n) (E := fun x ω => E ω x) hE
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family
  rw [← Finset.map_univ_equiv e.symm, convex_finset_sum_and_digit_independence.sum_embedding_map hfl, ← Finset.univ_product_univ,
    additive_combinatorics_sieve.Cone.sub_4.cone_finset_sum_product hfl]
  all_goals first
    | rfl
    | (intro q; exact hmem _ _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone _ (ha _)))
    | (intro q _; exact hmem _ _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone _ (ha _)))

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer.cone_sum_decomposition

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space cone_sum_decomposition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem existence_of_unit_and_phi_decomposition (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {ν Θ : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] (A : ν → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ κ, cone_evaluation_bounds.all_satisfy_predicate n (A κ))
    (max_reverse_upper_2 : ∀ κ, cone_evaluation_bounds.modulus_growth_condition_sieve_constructions (P : ℕ) (A κ)) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (τ : L ≃ₐ[ℚ] L)
    (hs : ∀ τ', τ' ≠ τ → IsUnit (s τ - s τ'))
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (T : product_finite_type → Θ)
    (ψ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (h_obtain_5 : uniform_random_variable (shifted_pair (fun o i => F i o) T)) :
    ∃ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      construct_modular_element w P n A (fun _ => s τ)
          (fun y o => cone_evaluation_bounds.binomial_power_matrix (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        w.omega_is_good.cone_module_from_family P n (fun x => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
          (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F x o + φ x (T o) fun j => F j o) := by
  classical
  haveI := (w.omega_is_good.core P).dense
  obtain ⟨G, h_zero_2⟩ : ∃ G : product_finite_type → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      G = fun o j => F j o + ψ j (T o) := ⟨_, rfl⟩
  have hG : uniform_random_variable G := by
    obtain ⟨hF, -, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_obtain_5
    have h := (Indep.rel_update hF h_ae_linear fun t => Equiv.addRight fun j => ψ j t).1
    have e : (fun ω => (Equiv.addRight fun j => ψ j (T ω)) fun i => F i ω) = G := by
      funext ω j
      simp [h_zero_2]
    exact (congrArg uniform_random_variable e).mp h
  have h_reindex : ∀ b : ν × (L ≃ₐ[ℚ] L), ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)),
      (∀ i j, i < j → M i j = 0) ∧ (∀ i, IsUnit (M i i)) ∧
      additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n (A b.1) (fun ω => cone_evaluation_bounds.binomial_power_matrix (s τ - s b.2) fun i => G ω ((i, b.1), b.2)) =
        additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n (fun i => A b.1 (if b.2 = τ then i else Fin.rev i))
          fun ω => M.mulVec fun i => G ω ((i, b.1), b.2) := by
    intro b
    have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω (i : Fin (r + 1)) => G ω ((i, b.1), b.2) := by
      let f : ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →+ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
        { toFun := fun g i => g ((i, b.1), b.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun g => ⟨fun j => g j.1.1, rfl⟩
      exact hG.comp (surjective_add_hom_is_measurable f hf)
    by_cases hb : b.2 = τ
    · refine ⟨1, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp, ?_⟩
      simp only [hb, sub_self, ↓reduceIte, zero_index_identity, Matrix.one_mulVec]
    · obtain ⟨M, h0, h1, hM⟩ := triangularization_of_cone_sum (w.omega_is_good.sys P h7) (hA b.1) (max_reverse_upper_2 b.1) (s τ - s b.2) (hs b.2 hb) one_point_weighted_sum_probabilistic_independence_bounds
      refine ⟨M, h0, h1, ?_⟩
      simpa only [hb, ↓reduceIte, Function.comp_def] using hM
  choose M omega1_relation hM1 scaled_torsion_identity using h_reindex
  have det_diag_product : ∀ b, IsUnit (M b).det := fun b => by
    rw [Matrix.det_of_isLowerTriangular _ fun ⦃i j⦄ hij => omega1_relation b i j hij]
    exact IsUnit.prod_univ_iff.mpr (hM1 b)
  have height_bound_bilinear : ∀ ω (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)),
      (M (prod_swap_equiv r ν _ x).1).mulVec (fun i => G ω ((prod_swap_equiv r ν _).symm ((prod_swap_equiv r ν _ x).1, i)))
          (prod_swap_equiv r ν _ x).2 =
        ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x ω +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) ω else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T ω)) := by
    rintro ω ⟨⟨i, κ⟩, τ'⟩
    have approx_comap_prop : (fun i' => G ω ((i', κ), τ')) = (fun i' => F ((i', κ), τ') ω) + fun i' => ψ ((i', κ), τ') (T ω) := by
      funext i'
      simp [h_zero_2]
    show (M (κ, τ')).mulVec (fun i' => G ω ((i', κ), τ')) i =
      ((hM1 (κ, τ') i).unit : ZMod ((P : ℕ) ^ n)) * F ((i, κ), τ') ω +
        ((∑ j, if j < i then M (κ, τ') i j * F ((j, κ), τ') ω else 0) + ∑ j, M (κ, τ') i j * ψ ((j, κ), τ') (T ω))
    rw [approx_comap_prop, lower_triangular_mulvec_decomposition _ (omega1_relation _), IsUnit.unit_spec]
  have hV : uniform_random_variable fun o (y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      cone_evaluation_bounds.binomial_power_matrix (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2 :=
    mulVec_preserves_vandermonde_type (prod_swap_equiv r ν _) (swap_prod_fin_right r ν _) (fun b => cone_evaluation_bounds.binomial_lower_triangular_matrix r (s τ - s b.2))
      (fun b => Matrix.isUnit_det_of_right_inverse (B := cone_evaluation_bounds.binomial_lower_triangular_matrix r (-(s τ - s b.2)))
        (by rw [cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, add_neg_cancel, cone_evaluation_bounds.at_zero_is_one])) hG
  have hW : uniform_random_variable fun o (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) =>
      ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
        ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
          ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o)) :=
    (congrArg uniform_random_variable (funext fun o => funext fun x => height_bound_bilinear o x)).mp
      (mulVec_preserves_vandermonde_type (prod_swap_equiv r ν _) (prod_swap_equiv r ν _) M det_diag_product hG)
  have key : additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
        (fun o y => cone_evaluation_bounds.binomial_power_matrix (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) =
      additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n
        (fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
        (fun o x => ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o))) := by
    rw [cone_sum_decomposition_cone_sum_decomposition_2 (a := fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2) _ (swap_prod_fin_right r ν _)
        (fun y => hA y.1.1 y.1.2) hV,
      cone_sum_decomposition_cone_sum_decomposition_2 (a := fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) =>
        A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1)) _ (prod_swap_equiv r ν _) (fun x => hA _ _) hW]
    congr 1
    funext ⟨κ, τ'⟩
    refine (scaled_torsion_identity (κ, τ')).trans
      (congrArg (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n _) (funext fun ω => funext fun i => ?_))
    exact height_bound_bilinear ω ((i, κ), τ')
  refine ⟨fun x => (hM1 (x.1.2, x.2) x.1.1).unit, fun x t Y =>
    (∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * Y ((j, x.1.2), x.2) else 0) +
      ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) t, ?_, ?_⟩
  · intro x t Y Y' hY
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with hj
    · rw [hY ((j, x.1.2), x.2) hj]
    · rfl
  · have e1 : construct_modular_element w P n A (fun _ => s τ)
        (fun y o => cone_evaluation_bounds.binomial_power_matrix (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        (w.omega_is_good.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n
          (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
          fun o y => cone_evaluation_bounds.binomial_power_matrix (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) := by
      unfold construct_modular_element
      rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.unfold_core w.omega_is_good P h7]
      congr 2
      funext o y
      rw [h_zero_2, sub_eq_add_neg, ← nested_sum_reindex_cone_sum_decomposition_2]
    rw [e1, additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.unfold_core w.omega_is_good P h7]
    exact congrArg _ key

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer
