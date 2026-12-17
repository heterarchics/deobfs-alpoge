module

public import Proofs.sieve_weight_construction
public import Proofs.field_decoding_density
public import Proofs.basis_evaluation_hom

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lifting_with_error_bound {σ : Type} [Fintype σ] [DecidableEq σ] {D : Type} [Fintype D] [DecidableEq D]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {m : ℕ} [NeZero m]
    {Z : product_finite_type → (α : σ) → vec_mod_q D (q α)} {X' : product_finite_type → (α : σ) → vec_mod_q D (q' α)} (hU : uniform_random_variable (shifted_pair Z X'))
    (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ tiling_type : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (tiling_type α)) (_ : ∀ α, DecidableEq (tiling_type α)) (_ : ∀ α, Nonempty (tiling_type α))
      (dec : (α : σ) → vec_mod_q D m × Θ α → vec_mod_q D (q α)) (eigenvalue_2_decomposition_partial : (α : σ) → vec_mod_q D m × tiling_type α → vec_mod_q D (q' α))
      (F F' : product_finite_type → σ → vec_mod_q D m) (Q : product_finite_type → (α : σ) → Θ α) (Q' : product_finite_type → (α : σ) → tiling_type α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (eigenvalue_2_decomposition_partial α)) ∧
        (∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        (∀ α e θ j, (((eigenvalue_2_decomposition_partial α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        uniform_random_variable (shifted_pair (shifted_pair F Q) (shifted_pair F' Q')) ∧
        (∀ α, probability_x (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ Fintype.card D * (m : ℝ) / q α) ∧
        (∀ α, probability_x (fun o => X' o α ≠ eigenvalue_2_decomposition_partial α (F' o α, Q' o α)) ≤ Fintype.card D * (m : ℝ) / q' α) := by
  classical
  let mod_p_ring_hom : σ × D → ℕ := fun k => q k.1
  let q_prime_comp : σ × D → ℕ := fun k => q' k.1
  have : ∀ k, NeZero (mod_p_ring_hom k) := fun k => inferInstanceAs (NeZero (q k.1))
  have : ∀ k, NeZero (q_prime_comp k) := fun k => inferInstanceAs (NeZero (q' k.1))
  let expression_valuation_geometric_conditions_7 : product_finite_type → (k : σ × D) → ZMod (mod_p_ring_hom k) := fun o k => Z o k.1 k.2
  let option_option_family_morphism : product_finite_type → (k : σ × D) → ZMod (q_prime_comp k) := fun o k => X' o k.1 k.2
  let e : (((α : σ) → vec_mod_q D (q α)) × ((α : σ) → vec_mod_q D (q' α))) ≃
      (((k : σ × D) → ZMod (mod_p_ring_hom k)) × ((k : σ × D) → ZMod (q_prime_comp k))) :=
    { toFun := fun x => (fun k => x.1 k.1 k.2, fun k => x.2 k.1 k.2)
      invFun := fun y => (fun α j => y.1 (α, j), fun α j => y.2 (α, j))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUf : uniform_random_variable (shifted_pair expression_valuation_geometric_conditions_7 option_option_family_morphism) := by
    convert independent_family_measure.indep_equiv_map hU e using 1
  obtain ⟨valuation_subring_equivalence, h_second_component_5, quadratic_form_eval_sieve_constructions, h_quasi_parallelogram, affine_theta_formula, z_eq_eval_sum, h_last_mul_zero⟩ :=
    matrix_split_data.exists_approximate_decomposition_mod_m (σ := σ × D) (q := mod_p_ring_hom) (q' := q_prime_comp) hUf (m := m) (fun k => hm k.1) (fun k => hm' k.1)
  have hlt : ∀ {N : ℕ} (a : ZMod m) (t : Fin (N / m)), a.val + m * (t : ℕ) < N := by
    intro N a t
    have ha : a.val < m := ZMod.val_lt a
    have ht : (t : ℕ) + 1 ≤ N / m := t.isLt
    have h1 : m * ((t : ℕ) + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m ht
    have h2 : m * (N / m) ≤ N := Nat.mul_div_le N m
    nlinarith
  let derivation_lift_to_poly : ∀ {N : ℕ}, vec_mod_q D m × (D → Fin (N / m)) → vec_mod_q D N :=
    fun p j => (((p.1 j).val + m * (p.2 j : ℕ) : ℕ) : ZMod _)
  have complex_sign_to_zmod2 : ∀ {N : ℕ} (p : vec_mod_q D m × (D → Fin (N / m))) (j : D),
      (derivation_lift_to_poly p j).val = (p.1 j).val + m * (p.2 j : ℕ) := by
    intro N p j
    exact ZMod.val_cast_of_lt (hlt (p.1 j) (p.2 j))
  have h_main_bound_3 : ∀ {N : ℕ} (p : vec_mod_q D m × (D → Fin (N / m))) (j : D),
      (((derivation_lift_to_poly p j).val : ℕ) : ZMod m) = p.1 j := by
    intro N p j
    rw [complex_sign_to_zmod2]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hinj : ∀ {N : ℕ}, Function.Injective (derivation_lift_to_poly (N := N)) := by
    intro N p p' h
    have hj : ∀ j, (p.1 j).val + m * (p.2 j : ℕ) = (p'.1 j).val + m * (p'.2 j : ℕ) := by
      intro j
      rw [← complex_sign_to_zmod2 p j, ← complex_sign_to_zmod2 p' j, h]
    have hm0 : 0 < m := NeZero.pos m
    have infimum_related_value : ∀ j, (p.1 j).val = (p'.1 j).val := by
      intro j
      have h1 := congrArg (· % m) (hj j)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
      exact h1
    have log_height_division_bound : ∀ j, (p.2 j : ℕ) = (p'.2 j : ℕ) := by
      intro j
      have h1 := hj j
      rw [infimum_related_value j] at h1
      exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    exact Prod.ext (funext fun j => ZMod.val_injective _ (infimum_related_value j)) (funext fun j => Fin.ext (log_height_division_bound j))
  have hpos : ∀ {N : ℕ}, m ≤ N → Nonempty (Fin (N / m)) := fun {N} h =>
    ⟨⟨0, Nat.div_pos h (NeZero.pos m)⟩⟩
  have hex : ∀ (A : D → product_finite_type → Prop), probability_x (fun o => ∃ j, A j o) ≤ ∑ j, probability_x (A j) := by
    intro A
    have hs : {o | ∃ j, A j o} = ⋃ j ∈ (Finset.univ : Finset D), {o | A j o} := by ext; simp
    show well_typed_assignment.real {o | ∃ j, A j o} ≤ ∑ j, well_typed_assignment.real {o | A j o}
    rw [hs]
    exact measureReal_biUnion_finset_le _ _
  have hypothesis_name_2 : ∀ {N : ℕ} [NeZero N] (z : vec_mod_q D N) (p : vec_mod_q D m × (D → Fin (N / m))),
      z ≠ derivation_lift_to_poly p → ∃ j, ((z j).val : ℤ) ≠ ((p.1 j).val : ℤ) + (m : ℤ) * ((p.2 j : ℕ) : ℤ) := by
    intro N _ z p kernel_nonzero_2
    by_contra hc
    push Not at hc
    apply kernel_nonzero_2
    funext j
    have h1 : (z j).val = (derivation_lift_to_poly p j).val := by
      rw [complex_sign_to_zmod2]
      exact_mod_cast hc j
    exact ZMod.val_injective _ h1
  have hsum : ∀ (N : ℕ) (r : D → ℝ), (∀ j, r j ≤ (m : ℝ) / N) →
      ∑ j, r j ≤ Fintype.card D * (m : ℝ) / N := by
    intro N r hr
    calc ∑ j, r j ≤ ∑ _j : D, (m : ℝ) / N := Finset.sum_le_sum fun j _ => hr j
      _ = Fintype.card D * (m : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  let e2 : (((σ × D → ZMod m) × ((k : σ × D) → Fin (mod_p_ring_hom k / m))) ×
        ((σ × D → ZMod m) × ((k : σ × D) → Fin (q_prime_comp k / m)))) ≃
      (((σ → vec_mod_q D m) × ((α : σ) → D → Fin (q α / m))) ×
        ((σ → vec_mod_q D m) × ((α : σ) → D → Fin (q' α / m)))) :=
    { toFun := fun x => ((fun α j => x.1.1 (α, j), fun α j => x.1.2 (α, j)),
        (fun α j => x.2.1 (α, j), fun α j => x.2.2 (α, j)))
      invFun := fun y => ((fun k => y.1.1 k.1 k.2, fun k => y.1.2 k.1 k.2),
        (fun k => y.2.1 k.1 k.2, fun k => y.2.2 k.1 k.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α => D → Fin (q α / m), fun α => D → Fin (q' α / m), fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm α)).some⟩, fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm' α)).some⟩, fun α => derivation_lift_to_poly, fun α => derivation_lift_to_poly,
    fun o α j => valuation_subring_equivalence o (α, j), fun o α j => h_second_component_5 o (α, j), fun o α j => quadratic_form_eval_sieve_constructions o (α, j),
    fun o α j => h_quasi_parallelogram o (α, j), fun α => hinj, fun α => hinj, fun α e θ j => h_main_bound_3 (e, θ) j,
    fun α e θ j => h_main_bound_3 (e, θ) j, ?_, fun α => ?_, fun α => ?_⟩
  · convert independent_family_measure.indep_equiv_map affine_theta_formula e2 using 1
  · refine (measureReal_mono fun o ho => hypothesis_name_2 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact z_eq_eval_sum (α, j)
  · refine (measureReal_mono fun o ho => hypothesis_name_2 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact h_last_mul_zero (α, j)

theorem equivariant_reduction_mod_pn (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) {q : ℕ} (x : vec_mod_q w.D q)
    (e : vec_mod_q w.D ((P : ℕ) ^ n)) (hx : ∀ j, (((x j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (τ' : L ≃ₐ[ℚ] L) :
    w.sieve_map_definition P n (τ' • additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) x) =
      basis_evaluation_map (w.basis_poly_term 1) (fun τ'' => (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ''))
        e τ' := by
  have hrd : ∀ a, w.sieve_map_definition P n a = w.ring_hom_map P hP n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dite_cond_eq_true (eq_true hP)]; rfl
  rw [hrd]
  simp only [basis_evaluation_map, additive_combinatorics_sieve.Field.lift_vec_to_O, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm τ' (((x j).val : ℤ)), map_zsmul, zsmul_eq_mul, Int.cast_natCast, hx j]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
