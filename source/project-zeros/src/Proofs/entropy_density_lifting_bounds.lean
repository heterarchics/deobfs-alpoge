module

public import Proofs.zeta_approximation_sieve
public import Proofs.rational_approximation_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem projection_preserves_independence_entropy_density_box_inequalities {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : product_finite_type → ∀ α, ZMod (q α)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (α : τ) : uniform_random_variable fun o => Z o α := by
  have hb : uniform_fiber_cardinality (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    surjective_add_hom_is_measurable _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact one_point_weighted_sum_probabilistic_independence_bounds.comp hb

private theorem density_bound_by_finset {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : gl_index_type.probability_x P ≤ (s.card : ℝ) / n := by
  classical
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem binary_tree_evaluation_decomposition (e : root_continuity_and_factorization Unit Empty σ) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, approximation_data_field_sieve_construction w (Γ α))
    (Z : product_finite_type → ∀ α, Γ α) :
    (approximation_data_field_sieve_construction.iInf_mem_x F).Y Z = (F (e.up ())).Y (fun o => Z o (e.up ())) ⊞₂ (F (e.lo ())).Y (fun o => Z o (e.lo ())) := by
  have kernel_nonzero_2 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset σ) = {e.up (), e.lo ()} := by
    ext α
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · left; rfl
      · right; rfl
    · exact x.elim
  show approximation_data_field_sieve_construction.max_of_equivariance_maps F Z = _
  unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
  rw [huniv, entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.finset_sum_pair kernel_nonzero_2]

theorem lifting_congruence_bounds (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi) {Hn T : ℝ}
    (one_le_h : 1 ≤ Hn) (hwH : (wi : ℝ) ≤ Hn) (hT : 1 ≤ T) (hQ : Hn * T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()))
    {X' : product_finite_type → Box (e.rescale_modulus a Q)} (hX' : uniform_random_variable X') :
    uniform_random_variable (shifted_pair (fun o => e.ex a wi (X' o) (e.up ())) (fun o => e.ex a wi (X' o) (e.lo ()))) ∧
      (∀ o, ((e.lifted_coordinate a (X' o) () : ℕ) : ZMod (Q (e.lo ()))) = e.ex a wi (X' o) (e.lo ())) ∧
      probability_x (fun o => ((X' o (e.up ())).val : ℤ) ≠
        (a : ℤ) * (((e.ex a wi (X' o) (e.up ())).val : ℤ) + wi * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) +
          ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ 2 * (T ^ 4)⁻¹ ∧
      ∀ s : ℤ, 0 ≤ s → (s : ℝ) ≤ Hn →
        probability_x (fun o => ((e.rel_update s (e.ex a wi (X' o)) (e.up ())).val : ℤ) ≠
          ((e.ex a wi (X' o) (e.up ())).val : ℤ) + s * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ (T ^ 4)⁻¹ := by
  classical
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  have kernel_nonzero_2 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have transcendence_basis_implies_intermediate_field_generation : e.symm (e.up ()) = Sum.inl ((), 0) := e.symm_apply_apply _
  have group_action_jet_smoothness : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  have semiconj_eq : e.rescale_modulus a Q (e.up ()) = a * Q (e.up ()) := by simp [root_continuity_and_factorization.rescale_modulus, transcendence_basis_implies_intermediate_field_generation]
  have h_semiconj_eq : e.rescale_modulus a Q (e.lo ()) = Q (e.lo ()) / a := by simp [root_continuity_and_factorization.rescale_modulus, group_action_jet_smoothness]
  have h_box_property : ∀ X : Box (e.rescale_modulus a Q),
      e.ex a (n : ℤ) X (e.up ()) = ((e.lifted_offset a n X () : ℤ) : ZMod (Q (e.up ()))) := by
    intro X; simp [root_continuity_and_factorization.ex, transcendence_basis_implies_intermediate_field_generation]
  have box_semiconj_prop : ∀ X : Box (e.rescale_modulus a Q),
      e.ex a (n : ℤ) X (e.lo ()) = ((e.lifted_coordinate a X () : ℕ) : ZMod (Q (e.lo ()))) := by
    intro X; simp [root_continuity_and_factorization.ex, group_action_jet_smoothness]
  have h_lt_one_2 : ∀ X : Box (e.rescale_modulus a Q), (X (e.lo ())).val < Q (e.lo ()) / a := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.lo ()))) h_semiconj_eq
  have box_val_lt_bound : ∀ X : Box (e.rescale_modulus a Q), (X (e.up ())).val < a * Q (e.up ()) := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.up ()))) semiconj_eq
  have ideal_restriction_norm_bound : ∀ X : Box (e.rescale_modulus a Q), e.lifted_coordinate a X () < Q (e.lo ()) := by
    intro X
    have hr : (X (e.up ())).val % a < a := Nat.mod_lt _ ha.1
    have hd : a * (Q (e.lo ()) / a) = Q (e.lo ()) := Nat.mul_div_cancel' (ha.2 ())
    have h1 : a * ((X (e.lo ())).val + 1) ≤ a * (Q (e.lo ()) / a) := Nat.mul_le_mul_left _ (h_lt_one_2 X)
    rw [hd, Nat.mul_add, Nat.mul_one] at h1
    unfold root_continuity_and_factorization.lifted_coordinate
    linarith
  have lifted_coord_eq : ∀ X : Box (e.rescale_modulus a Q), (e.ex a (n : ℤ) X (e.lo ())).val = e.lifted_coordinate a X () := by
    intro X; rw [box_semiconj_prop, ZMod.val_natCast, Nat.mod_eq_of_lt (ideal_restriction_norm_bound X)]
  have hE : uniform_random_variable fun o => e.ex a (n : ℤ) (X' o) := hX'.comp (e.box_lifting_is_valid ha _)
  refine ⟨?_, fun o => (box_semiconj_prop (X' o)).symm, ?_, ?_⟩
  · let g : Box Q →+ ZMod (Q (e.up ())) × ZMod (Q (e.lo ())) :=
      (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.up ())).prod
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.lo ()))
    have hg : uniform_fiber_cardinality g := surjective_add_hom_is_measurable g (by
      rintro ⟨y₁, y₂⟩
      refine ⟨Function.update (Function.update 0 (e.up ()) y₁) (e.lo ()) y₂, ?_⟩
      simp [g, kernel_nonzero_2])
    exact hE.comp hg
  · have key : ∀ X : Box (e.rescale_modulus a Q), ¬ ((X (e.up ())).val / a < (1 + n) * Q (e.lo ())) →
        ((X (e.up ())).val : ℤ) = (a : ℤ) * (((e.ex a (n : ℤ) X (e.up ())).val : ℤ) +
          (n : ℤ) * ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ)) + ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ) := by
      intro X hX
      rw [not_lt] at hX
      have hx := h_lt_one_2 X
      have hxl : (X (e.lo ())).val < Q (e.lo ()) := lt_of_lt_of_le hx (Nat.div_le_self _ _)
      have log_height_division_bound : (X (e.up ())).val / a < Q (e.up ()) := by
        rw [Nat.div_lt_iff_lt_mul ha.1, mul_comm]; exact box_val_lt_bound X
      have h_log_height_6 := ideal_restriction_norm_bound X
      have norm_sq_bound_6 : n * e.lifted_coordinate a X () ≤ n * Q (e.lo ()) := Nat.mul_le_mul_left _ h_log_height_6.le
      have hsum : (X (e.lo ())).val + n * e.lifted_coordinate a X () < (X (e.up ())).val / a := by
        rw [Nat.add_mul, Nat.one_mul] at hX; linarith
      have log_height_nonneg : 0 ≤ e.lifted_offset a n X () := by
        unfold root_continuity_and_factorization.lifted_offset
        have : (((X (e.lo ())).val + n * e.lifted_coordinate a X () : ℕ) : ℤ) < (((X (e.up ())).val / a : ℕ) : ℤ) := by
          exact_mod_cast hsum
        simp only [Nat.cast_add, Nat.cast_mul] at this
        linarith
      have h_height_lower : e.lifted_offset a n X () < Q (e.up ()) := by
        unfold root_continuity_and_factorization.lifted_offset
        have : (((X (e.up ())).val / a : ℕ) : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast log_height_division_bound
        have h2 : (0 : ℤ) ≤ (n : ℤ) * (e.lifted_coordinate a X () : ℤ) := by positivity
        have h3 : (0 : ℤ) ≤ ((X (e.lo ())).val : ℤ) := by positivity
        linarith
      have forall_mv_poly_int : ((e.ex a (n : ℤ) X (e.up ())).val : ℤ) = e.lifted_offset a n X () := by
        rw [h_box_property, ZMod.val_intCast, Int.emod_eq_of_lt log_height_nonneg (by exact_mod_cast h_height_lower)]
      rw [forall_mv_poly_int, lifted_coord_eq X]
      have logHeight_nat_bound := Nat.div_add_mod (X (e.up ())).val a
      have hz : (a : ℤ) * (((X (e.up ())).val / a : ℕ) : ℤ) + (((X (e.up ())).val % a : ℕ) : ℤ) =
          ((X (e.up ())).val : ℤ) := by exact_mod_cast logHeight_nat_bound
      unfold root_continuity_and_factorization.lifted_offset root_continuity_and_factorization.lifted_coordinate
      simp only [Nat.cast_add, Nat.cast_mul]
      linear_combination -hz
    have cumulative_implication : (0 : ℝ) < T ^ 4 := by positivity
    have q_le_u : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hn : (n : ℝ) ≤ Hn := by exact_mod_cast hwH
    have q_ne_zero_5 : (0 : ℝ) ≤ Q (e.lo ()) := by positivity
    calc _ ≤ probability_x (fun o => (X' o (e.up ())).val / a < (1 + n) * Q (e.lo ())) :=
          outer_measure_monotone_crt_zmod_function_equivalences (fun o h => by by_contra h'; exact h (key _ h'))
      _ = gl_index_type.probability_x (fun y : ZMod (e.rescale_modulus a Q (e.up ())) => y.val / a < (1 + n) * Q (e.lo ())) :=
          independent_family_measure.probability_of_preimage (projection_preserves_independence_entropy_density_box_inequalities hX' _) (fun y => y.val / a < (1 + n) * Q (e.lo ()))
      _ ≤ ((Finset.range ((1 + n) * Q (e.lo ()) * a)).card : ℝ) / (e.rescale_modulus a Q (e.up ()) : ℕ) :=
          density_bound_by_finset _ (fun y hy => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha.1).mp hy))
      _ ≤ 2 * (T ^ 4)⁻¹ := by
          rw [Finset.card_range, semiconj_eq]
          push_cast
          have log_bound_8 : (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Q (e.up ()) := by
            have h1 : (1 + n : ℝ) ≤ 2 * Hn := by linarith
            calc (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Hn * Q (e.lo ()) * T ^ 4 := by
                  gcongr
              _ = 2 * (Hn * T ^ 4 * Q (e.lo ())) := by ring
              _ ≤ 2 * Q (e.up ()) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right log_bound_8 (inv_nonneg.mpr cumulative_implication.le)
          rw [mul_assoc, mul_inv_cancel₀ cumulative_implication.ne', mul_one] at this
          nlinarith
  · intro s hs0 h_exp_bound_35
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    have h_det_is_unit_2 : uniform_random_variable fun o => e.ex a (n : ℤ) (X' o) (e.up ()) := projection_preserves_independence_entropy_density_box_inequalities hE _
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.rel_update (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z one_point_weighted_sum_probabilistic_independence_bounds
      rw [not_le] at one_point_weighted_sum_probabilistic_independence_bounds
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_deriv_on_ratfunc : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.box_translation_upper_bound_shift]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    have cumulative_implication : (0 : ℝ) < T ^ 4 := by positivity
    have q_le_u : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hm : (m : ℝ) ≤ Hn := by exact_mod_cast h_exp_bound_35
    calc _ ≤ probability_x (fun o => Q (e.up ()) ≤ (e.ex a (n : ℤ) (X' o) (e.up ())).val + m * Q (e.lo ())) :=
          outer_measure_monotone_crt_zmod_function_equivalences (fun o h => by by_contra h'; exact h (key _ h'))
      _ = gl_index_type.probability_x (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          independent_family_measure.probability_of_preimage h_det_is_unit_2 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          density_bound_by_finset _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ (T ^ 4)⁻¹ := by
          rw [Nat.card_Ico]
          have hc : ((Q (e.up ()) - (Q (e.up ()) - m * Q (e.lo ())) : ℕ) : ℝ) ≤ m * Q (e.lo ()) := by
            exact_mod_cast tsub_tsub_le
          have log_bound_8 : (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Q (e.up ()) := by
            calc (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Hn * Q (e.lo ()) * T ^ 4 := by gcongr
              _ = Hn * T ^ 4 * Q (e.lo ()) := by ring
              _ ≤ Q (e.up ()) := hQ
          rw [div_le_iff₀ q_le_u]
          have := mul_le_mul_of_nonneg_right log_bound_8 (inv_nonneg.mpr cumulative_implication.le)
          rw [mul_assoc, mul_inv_cancel₀ cumulative_implication.ne', mul_one] at this
          nlinarith

end spectral_character_approximation.canonical_submodule_pair.approximation_bounds
