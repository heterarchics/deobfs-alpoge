module
public import Proofs.conditional_independence
public import Proofs.cone_independent_decomp

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_family_existence {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.good_norm_condition N) {X : saturation_set → uniform_ball w.D N} (hX : proper_analytic_action_data X) :
    ∃ (m : ℕ) (R : saturation_set → Fin m), proper_analytic_action_data R ∧ Indep (compose_projection_inclusion p X) R ∧
      Setoid.ker (pair_height_add (compose_projection_inclusion p X) R) = Setoid.ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ Fintype.card w.D := by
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
  let φ : uniform_ball w.D N →+ algebraic_closure_zmod p.1.P :=
    { toFun := fun x => ∑ c, ZMod.castHom hPN (algebraic_closure_zmod p.1.P) (x c) * p.1.ι (w.ext_galois_basis 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, compose_projection_inclusion p X o = φ (X o) := by
    intro o
    simp only [compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map, inv_apply_2, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : uniform_ball w.D N →+ φ.range := φ.rangeRestrict
  let E : saturation_set → φ.range := fun o => f (X o)
  have hE : proper_analytic_action_data E := hX.comp (surjective_add_hom_is_measurable f φ.rangeRestrict_surjective)
  have compose_eq : ∀ o, compose_projection_inclusion p X o = (E o : algebraic_closure_zmod p.1.P) := fun o => hcap o
  have h_continuous_map_2 : 0 < Fintype.card (uniform_ball w.D N) := Fintype.card_pos_iff.2 ⟨X (Classical.arbitrary saturation_set)⟩
  have h_extra_3 : 0 < Fintype.card φ.range := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary saturation_set)⟩
  have last_component_5 : ∀ d, Fintype.card {a // f a = d} * Fintype.card φ.range = Fintype.card (uniform_ball w.D N) := by
    intro d
    have h1 : probability_x (fun ω => E ω = d) = 1 / Fintype.card φ.range := hE.2 d
    rw [probability_of_preimage hX (fun a => f a = d), holomorphic_function.probability_x] at h1
    rw [Fintype.card_subtype]
    have card_pos_2 : (0 : ℝ) < Fintype.card (uniform_ball w.D N) := by exact_mod_cast h_continuous_map_2
    have h_witness_98 : (0 : ℝ) < Fintype.card φ.range := by exact_mod_cast h_extra_3
    rw [div_eq_div_iff card_pos_2.ne' h_witness_98.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := Fintype.card (uniform_ball w.D N) / Fintype.card φ.range with h_m_def_2
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left h_extra_3.ne' (last_component_5 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : uniform_ball w.D N ≃ φ.range × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  set R : saturation_set → Fin m := fun ω => (Φ (X ω)).2 with r_def
  have hp : pair_height_add E R = fun ω => Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : proper_analytic_action_data (pair_height_add E R) := by
    rw [hp]
    exact independent_family_measure.equiv_preserves_valid_config hX Φ
  obtain ⟨-, hR, h_taylor_eq⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine h_taylor_eq.mono ?_ (Z_independent_of_itself R)
    intro ω ω' h
    rw [compose_eq, compose_eq, h]
  · ext ω ω'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      simp only [pair_height_add, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [compose_eq, compose_eq] at this
      exact this
    · intro h
      simp only [pair_height_add, Prod.mk.injEq]
      exact ⟨by rw [compose_eq, compose_eq]; simp only [E, h], by simp only [r_def, h]⟩
  · have h1 : m ≤ Fintype.card (uniform_ball w.D N) := Nat.div_le_self _ _
    have h2 : Fintype.card (uniform_ball w.D N) = N ^ Fintype.card w.D := by
      rw [Fintype.card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality
