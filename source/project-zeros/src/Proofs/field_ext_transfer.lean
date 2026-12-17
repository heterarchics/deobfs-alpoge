module
public import Proofs.crt_encoding_decoding
public import Proofs.field_sieve_approximation_5
public import Proofs.bounded_coefficient_cond

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem field_ext_pigeonhole_decoding (w : main_construction_data_additive_combinatorics_sieve L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → product_finite_type → vec_mod_q w.D (q α)} (hX : uniform_random_variable fun o α => X α o) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (Q : (α : σ) → product_finite_type → Θ α)
      (dec : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α → vec_mod_q w.D (q α)),
      (∀ α, Function.Injective (dec α)) ∧
        (∀ α e θ, w.sieve_map_definition P n (lift_vec_to_O (w.basis_poly_term β) (dec α (e, θ))) = e) ∧
        uniform_random_variable (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, probability_x (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨j, hj⟩ := crt_encoding_decoding.basis_unit_mod_prime_power (w.basis_poly_term β) (P : ℕ) n (w.ring_hom_map P hP n)
  obtain ⟨E, Q, hU, hI, hpr⟩ := crt_encoding_decoding.decompose_finsupp_low_high (σ := σ)
    (fun c => w.ring_hom_map P hP n (w.basis_poly_term β c)) j hj.unit hX one_point_weighted_sum_probabilistic_independence_bounds hXZ hm
  refine ⟨fun α => Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)),
    fun α => (inferInstance : Fintype (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => (inferInstance : DecidableEq (Fin (q α / (P : ℕ) ^ n) × ({c // c ≠ j} → ZMod (q α)))),
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos _)⟩, 0)⟩, E, Q,
    fun α => crt_encoding_decoding.crt_construction_map (q := q α) (fun c => w.ring_hom_map P hP n (w.basis_poly_term β c)) j hj.unit,
    fun α => crt_encoding_decoding.auxiliary_map_injective _ j hj.unit hj.unit_spec.symm, fun α e θ => ?_, hU, hI, ?_⟩
  · rw [crt_encoding_decoding.galois_basis_coefficient_expansion w hP n]
    exact crt_encoding_decoding.sum_projection_equals_first_component _ j hj.unit hj.unit_spec.symm (e, θ)
  · intro α
    exact_mod_cast hpr α

theorem energy_form_bound (w : main_construction_data_additive_combinatorics_sieve L) {β : L ≃ₐ[ℚ] L} {ω : prime_weight_structure} {S : ℝ} (hS : 1 ≤ S) (hω : w.tendsto_to_zero_transverse_tendsto ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n q) {X : (α : σ) → product_finite_type → vec_mod_q w.D (q α)} (hX : uniform_random_variable fun o α => X α o) :
    w.chain_and_tails_property ω S n a fun α => w.twisted_module_map β (X α) := by
  obtain ⟨hA, hcard, nonvanishing_log_representation⟩ := hst
  obtain ⟨iterated_bound_prop, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.pair_relation_base (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, nonvanishing_log_representation P hP, ?_⟩⟩
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have integrality_iff_real_cast : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have h_find_spec := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨Θ, residue_field_alg_inst, total_index_bound, iN, E, Q, dec, -, h_main_bound_3, h_adjoin_le_q, -, hpr⟩ := field_ext_pigeonhole_decoding w (β := β) hX
    (Z := fun _ : product_finite_type => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_index_sets hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _))
    (hω (Finset.mem_coe.2 hP)) integrality_iff_real_cast
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) ≃ ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Θ α) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : uniform_random_variable (shifted_pair (fun o α => E α o) (fun o α => Q α o)) := independent_family_measure.indep_equiv_map h_adjoin_le_q e
  refine ⟨E, independent_family_measure.indep_fst hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w.sieve_map_definition P n (w.twisted_module_map β (X α) o)} ⊆ {o | X α o ≠ dec α (E α o, Q α o)} := by
    intro o ho heq
    apply ho
    show E α o = w.sieve_map_definition P n (lift_vec_to_O (w.basis_poly_term β) (X α o))
    rw [heq, h_main_bound_3]
  have zero_character_bounded_denominator : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have h_good_regime := (hq α).2 P hP
  calc probability_x (fun o => E α o ≠ w.sieve_map_definition P n (w.twisted_module_map β (X α) o))
      ≤ probability_x (fun o => X α o ≠ dec α (E α o, Q α o)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ delta_i S := by
      rw [div_le_iff₀ zero_character_bounded_denominator, delta_i, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have h_find_spec := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation
