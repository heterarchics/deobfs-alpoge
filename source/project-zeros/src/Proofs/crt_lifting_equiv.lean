module

public import Proofs.sieve_weight_construction
public import Proofs.zmod_matrix_crt_decomposition
public import Proofs.binomial_block_matrix_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace crt_lifting

open spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer.binomial_block_matrix_2

def min_add_x (q₁ m : ℕ) (a : ZMod q₁) (t : ZMod m) : ZMod (q₁ * m) := ((a.val + q₁ * t.val : ℕ) : ZMod (q₁ * m))

theorem crt_lift_val (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : ZMod q₁) (t : ZMod m) :
    (min_add_x q₁ m a t).val = a.val + q₁ * t.val := by
  unfold min_add_x
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have ha := ZMod.val_lt a
  have ht := ZMod.val_lt t
  calc a.val + q₁ * t.val < q₁ + q₁ * t.val := by omega
    _ = q₁ * (t.val + 1) := by ring
    _ ≤ q₁ * m := Nat.mul_le_mul_left _ ht

def crt_triple_equiv (q₁ m : ℕ) [NeZero q₁] [NeZero m] : ZMod q₁ × ZMod m ≃ ZMod (q₁ * m) where
  toFun p := min_add_x q₁ m p.1 p.2
  invFun z := ((z.val : ZMod q₁), ((z.val / q₁ : ℕ) : ZMod m))
  left_inv p := by
    obtain ⟨a, t⟩ := p
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [crt_lift_val]
    refine Prod.ext ?_ ?_
    · simp
    · simp only
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add, ZMod.natCast_zmod_val]
  right_inv z := by
    apply ZMod.val_injective
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [crt_lift_val, ZMod.val_natCast]
    have hz := ZMod.val_lt z
    have hd : z.val / q₁ < m := (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_eq hz (Nat.mul_comm q₁ m))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_add_div]

def crt_equiv_fun (J : Type) (q₁ m : ℕ) [NeZero q₁] [NeZero m] :
    (J → ZMod q₁) × (J → ZMod m) ≃ (J → ZMod (q₁ * m)) where
  toFun p := fun j => min_add_x q₁ m (p.1 j) (p.2 j)
  invFun z := (fun j => ((crt_triple_equiv q₁ m).symm (z j)).1, fun j => ((crt_triple_equiv q₁ m).symm (z j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Prod.fst ((crt_triple_equiv q₁ m).symm_apply_apply (p.1 j, p.2 j))
    · exact congrArg Prod.snd ((crt_triple_equiv q₁ m).symm_apply_apply (p.1 j, p.2 j))
  right_inv z := funext fun j => (crt_triple_equiv q₁ m).apply_symm_apply (z j)

theorem crt_equiv_snd {J : Type} (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : J → ZMod q₁) (t : J → ZMod m) :
    spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.truncation_mod_p_restricted q₁ m (fun j => min_add_x q₁ m (a j) (t j)) = t := by
  funext j
  have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  simp only [spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.truncation_mod_p_restricted, crt_lift_val]
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt (a j)), zero_add, ZMod.natCast_zmod_val]

def unit_matrix_equiv {J : Type} [Fintype J] [DecidableEq J] (q : ℕ) (g g' : Matrix J J ℤ) (h : g * g' = 1)
    (h' : g' * g = 1) : (J → ZMod q) ≃ (J → ZMod q) where
  toFun v := (g'.map (Int.cast : ℤ → ZMod q)).mulVec v
  invFun v := (g.map (Int.cast : ℤ → ZMod q)).mulVec v
  left_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h
    rw [map_mul, map_one] at e
    change (g.map (Int.cast : ℤ → ZMod q) * g'.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  right_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h'
    rw [map_mul, map_one] at e
    change (g'.map (Int.cast : ℤ → ZMod q) * g.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

theorem crt_approximation_bound_crt_lifting {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L)
    {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
    (X : Fin (r + 1) × ν → product_finite_type → vec_mod_q D q₁) (T : product_finite_type → Fin (r + 1) × ν → vec_mod_q D m)
    (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T)) :
    ∃ (Z : ν × Fin (r + 1) → product_finite_type → vec_mod_q D (q₁ * m))
      (c : (Fin (r + 1) × ν → vec_mod_q D m) → Fin (r + 1) × ν → 𝓞 L),
      uniform_random_variable (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
      probability_x (fun o => ∃ x : Fin (r + 1) × ν,
        ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * lift_vec_to_O b (Z (x.2, l) o) ≠
          lift_vec_to_O b (X x o) + (q₁ : 𝓞 L) * lift_vec_to_O b (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
        ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D) * norm_sum_bound_binomial_block_matrix b ϖ ^ r / m := by
  classical
  let g := binomial_block_matrix b ϖ r ν
  let g' := binomial_block_matrix b (-ϖ) r ν
  have hgg : g * g' = 1 := block_matrix_inverse b ϖ r ν
  have hgg' : g' * g = 1 := by
    have := block_matrix_inverse b (-ϖ) r ν
    rwa [neg_neg] at this
  let Y : product_finite_type → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o j => min_add_x q₁ m (X j.1 o j.2) (T o j.1 j.2)
  have hY : uniform_random_variable Y := by
    have := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hU
      ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm).trans (crt_equiv_fun _ q₁ m))
    exact this
  let graded_element : product_finite_type → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o => (g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o)
  have weight_component : uniform_random_variable graded_element := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hY (unit_matrix_equiv (q₁ * m) g g' hgg hgg')
  let Z : ν × Fin (r + 1) → product_finite_type → vec_mod_q D (q₁ * m) := fun y o e => graded_element o ((y.2, y.1), e)
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (fun o (y : ν × Fin (r + 1)) => Z y o) := by
    have := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map weight_component
      ((Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl D)) (Equiv.refl _)).trans
        (Equiv.curry _ _ _))
    exact this
  have hunit : IsUnit (g'.map (Int.cast : ℤ → ZMod (q₁ * m))) := by
    have e := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg
    have e' := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg'
    rw [map_mul, map_one] at e e'
    exact ⟨⟨_, _, e', e⟩, rfl⟩
  have hH : ∀ j, ∑ k, ((|g' j k| : ℤ) : ℝ) ≤ norm_sum_bound_binomial_block_matrix b ϖ ^ r := fun j => by
    have := block_matrix_row_sum_bound b (-ϖ) r ν j
    rwa [norm_sum_negation_invariant] at this
  obtain ⟨product_bound_theta_110, hct⟩ := spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.entropy_bound_via_matrix_correction q₁ m g' hunit (norm_sum_bound_binomial_block_matrix b ϖ ^ r) hH hY
  let c : (Fin (r + 1) × ν → vec_mod_q D m) → Fin (r + 1) × ν → 𝓞 L := fun t x =>
    ∑ d, (g.mulVec (product_bound_theta_110 fun j => t j.1 j.2)) (x, d) • b d
  refine ⟨Z, c, one_point_weighted_sum_probabilistic_independence_bounds, ?_⟩
  have hcard : (Fintype.card ((Fin (r + 1) × ν) × D) : ℝ) =
      (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by
    rw [Fintype.card_prod (Fin (r + 1) × ν) D]
    push_cast
    ring
  refine le_trans (measureReal_mono ?_) (hcard ▸ hct)
  intro o ho
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro cone_satisfaction
  obtain ⟨x, hx⟩ := ho
  apply hx
  have h_pow_bound_20 : spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.truncation_mod_p_restricted q₁ m (Y o) = fun j => T o j.1 j.2 := crt_equiv_snd q₁ m _ _
  rw [h_pow_bound_20] at cone_satisfaction
  have hlift := spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.matrix_mul_mod_decomposition (q₁ * m) g' (Y o)
  have discrete_gaussian_lattice : g.mulVec (spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.zmod_to_int (graded_element o)) =
      spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.zmod_to_int (Y o) - ((q₁ * m : ℕ) : ℤ) • g.mulVec (product_bound_theta_110 fun j => T o j.1 j.2) := by
    change g.mulVec (spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.zmod_to_int ((g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o))) = _
    rw [hlift, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, cone_satisfaction]
  have hsum := basis_mulvec_binomial_expansion b ϖ r ν (spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.zmod_to_int (graded_element o)) x
  have hL : ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
      lift_vec_to_O b (Z (x.2, l) o) = ∑ d, (g.mulVec (spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.zmod_to_int (graded_element o))) (x, d) • b d := hsum.symm
  rw [hL, discrete_gaussian_lattice]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.zmod_to_int, Y, crt_lift_val]
  congr 1
  · simp only [additive_combinatorics_sieve.Field.lift_vec_to_O, Nat.cast_add, Nat.cast_mul, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
  · simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, mul_smul, zsmul_eq_mul, Int.cast_natCast]

theorem norm_at_least_one_crt_lifting {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) :
    1 ≤ norm_sum_bound_binomial_block_matrix b ϖ := by
  unfold norm_sum_bound_binomial_block_matrix
  have : (0 : ℝ) ≤ ∑ d, ∑ e, ((|left_mul_matrix b ϖ d e| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => by exact_mod_cast abs_nonneg _
  linarith

end crt_lifting

theorem exists_extension_mod_p_pow (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : main_construction_data_additive_combinatorics_sieve L, w.tomasking_structure = w₀.tomasking_structure →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
      (X : Fin (r + 1) × ν → product_finite_type → vec_mod_q w.D q₁) (T : product_finite_type → Fin (r + 1) × ν → vec_mod_q w.D m),
      uniform_random_variable (shifted_pair (fun o x => X x o) T) →
      ∃ (Z : ν × Fin (r + 1) → product_finite_type → vec_mod_q w.D (q₁ * m))
        (c : (Fin (r + 1) × ν → vec_mod_q w.D m) → Fin (r + 1) × ν → 𝓞 L),
        uniform_random_variable (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
        probability_x (fun o => ∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.twisted_module_map 1 (Z (x.2, l)) o ≠
            w.twisted_module_map 1 (X x) o + (q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
          ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card w.D) * C ^ r / m := by
  refine ⟨binomial_block_matrix_2.norm_sum_bound_binomial_block_matrix (w₀.basis_poly_term 1) ϖ, crt_lifting.norm_at_least_one_crt_lifting _ _, ?_⟩
  intro w hw ν _ _ r q₁ m _ _ X T hU
  have hC : binomial_block_matrix_2.norm_sum_bound_binomial_block_matrix (w.basis_poly_term 1) ϖ = binomial_block_matrix_2.norm_sum_bound_binomial_block_matrix (w₀.basis_poly_term 1) ϖ :=
    congrArg (fun h : additive_combinatorics_sieve.Field.masking_structure L => binomial_block_matrix_2.norm_sum_bound_binomial_block_matrix (h.basis_poly_term 1) ϖ) hw
  rw [← hC]
  exact crt_lifting.crt_approximation_bound_crt_lifting (w.basis_poly_term 1) ϖ X T hU

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer
