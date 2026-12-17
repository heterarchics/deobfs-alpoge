module
public import Proofs.conditional_independence_swap
public import Proofs.cone_independent_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_family_existence {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.good_norm_condition N) {X : product_finite_type → vec_mod_q w.D N} (hX : uniform_random_variable X) :
    ∃ (m : ℕ) (R : product_finite_type → Fin m), uniform_random_variable R ∧ Indep (compose_projection_inclusion p X) R ∧
      Setoid.ker (shifted_pair (compose_projection_inclusion p X) R) = Setoid.ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ Fintype.card w.D := by
  classical
  have hPN : (p.1.P : ℕ) ∣ N := by
    obtain ⟨k, hk⟩ := K.h_gamma_pow
    have transition_matrix_existence : k ≠ 0 := by
      rintro rfl
      rw [hk, pow_zero] at hΓ
      exact lt_irrefl _ hΓ
    have h1 : (p.1.P : ℕ) ∣ K.Γ := by
      rw [hk]
      exact dvd_pow_self _ transition_matrix_existence
    exact h1.trans ((dvd_pow_self _ two_ne_zero).trans hN.2.1)
  let φ : vec_mod_q w.D N →+ algebraic_closure_zmod p.1.P :=
    { toFun := fun x => ∑ c, ZMod.castHom hPN (algebraic_closure_zmod p.1.P) (x c) * p.1.ι (w.basis_poly_term 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, compose_projection_inclusion p X o = φ (X o) := by
    intro o
    simp only [compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map, lift_vec_to_O, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : vec_mod_q w.D N →+ φ.range := φ.rangeRestrict
  let E : product_finite_type → φ.range := fun o => f (X o)
  have hE : uniform_random_variable E := hX.comp (surjective_add_hom_is_measurable f φ.rangeRestrict_surjective)
  have compose_eq : ∀ o, compose_projection_inclusion p X o = (E o : algebraic_closure_zmod p.1.P) := fun o => hcap o
  have h_continuous_map : 0 < Fintype.card (vec_mod_q w.D N) := Fintype.card_pos_iff.2 ⟨X (Classical.arbitrary product_finite_type)⟩
  have h_extra_2 : 0 < Fintype.card φ.range := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary product_finite_type)⟩
  have last_component_7 : ∀ d, Fintype.card {a // f a = d} * Fintype.card φ.range = Fintype.card (vec_mod_q w.D N) := by
    intro d
    have h1 : probability_x (fun ω => E ω = d) = 1 / Fintype.card φ.range := hE.2 d
    rw [probability_of_preimage hX (fun a => f a = d), gl_index_type.probability_x] at h1
    rw [Fintype.card_subtype]
    have card_pos_3 : (0 : ℝ) < Fintype.card (vec_mod_q w.D N) := by exact_mod_cast h_continuous_map
    have h_witness_77 : (0 : ℝ) < Fintype.card φ.range := by exact_mod_cast h_extra_2
    rw [div_eq_div_iff card_pos_3.ne' h_witness_77.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := Fintype.card (vec_mod_q w.D N) / Fintype.card φ.range with h_m_def
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left h_extra_2.ne' (last_component_7 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : vec_mod_q w.D N ≃ φ.range × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  set R : product_finite_type → Fin m := fun ω => (Φ (X ω)).2 with r_def
  have hp : shifted_pair E R = fun ω => Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : uniform_random_variable (shifted_pair E R) := by
    rw [hp]
    exact independent_family_measure.indep_equiv_map hX Φ
  obtain ⟨-, hR, h_taylor_eq⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine h_taylor_eq.mono ?_ (indep_self R)
    intro ω ω' h
    rw [compose_eq, compose_eq, h]
  · ext ω ω'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      simp only [shifted_pair, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [compose_eq, compose_eq] at this
      exact this
    · intro h
      simp only [shifted_pair, Prod.mk.injEq]
      exact ⟨by rw [compose_eq, compose_eq]; simp only [E, h], by simp only [r_def, h]⟩
  · have h1 : m ≤ Fintype.card (vec_mod_q w.D N) := Nat.div_le_self _ _
    have h2 : Fintype.card (vec_mod_q w.D N) = N ^ Fintype.card w.D := by
      rw [Fintype.card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality
