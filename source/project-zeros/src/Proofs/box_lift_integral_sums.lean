module
public import Proofs.box_shift_embedding
public import Proofs.shear_matrix_equidistribution
public import Proofs.conditional_projection_equiv
public import Proofs.spectral_frame_parameters
public import Proofs.weighted_integral_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem box_pair_to_product_map {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    uniform_fiber_cardinality fun V : Box Q × Box N => zmod_shift_add V.1 V.2 := by
  intro c
  let f : {V : Box Q × Box N // zmod_shift_add V.1 V.2 = c} ≃ Box N :=
    { toFun := fun V => V.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (Q α)), d), by
        funext α; simp [zmod_shift_add]⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        subst h
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        simp [zmod_shift_add]
      right_inv := fun d => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

def lift_zmod_to_box {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ) : approximation_data_field_sieve_construction w (Box Q) :=
  matrix_word_data.preimage_2 (e.rel_update u) (e.box_translation_preserves_uniform_fiber_cardinality u) (approximation_data_field_sieve_construction.iInf_mem_x J)

def step_intersection {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : approximation_data_field_sieve_construction w (Box N) :=
  approximation_data_field_sieve_construction.proj (matrix_word_data.perturbed_element_construction 1 Prod.fst (matrix_word_data.preimage_2 (fun V : Box Q × Box N => zmod_shift_add V.1 V.2) box_pair_to_product_map
    (lift_zmod_to_box e J u)))

def h_j_n_bound_condition (N : σ → ℕ) (H J : ℝ) : Prop := ∀ π, H * J * N (e.lo π) ≤ N (e.up π)

def sum_st_diagonal (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, weighted_integral_sum_additive_combinatorics_sieve n (st α) (st α)

def sum_st_difference_up_lo [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, (sum_of_integrals n (st (e.up π)) - sum_of_integrals n (st (e.lo π)))

def sum_up [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ π, single_weight_integral_sum n (st (e.up π))

def sum_lo_plus_inr [Fintype Pl] [Fintype h_pl_type] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, single_weight_integral_sum n (st (e.lo π)) + ∑ i, single_weight_integral_sum n (st (e (Sum.inr i)))

def st_monotone_gap_condition (st : σ → ℕ → ℝ → ℝ≥0) : Prop :=
  ∀ π m μ, st (e.lo π) m μ ≤ st (e.up π) m μ ∧ st (e.up π) (m + 1) μ ≤ st (e.lo π) m μ ∧
    st (e.up π) m μ ≤ 1 ∧ (st (e.up π) m μ = st (e.lo π) m μ ∨ 1 / 2 ≤ (st (e.up π) m μ : ℝ) - st (e.lo π) m μ)

def pl_or_aux_to_sigma : Pl ⊕ h_pl_type → σ := Sum.elim e.lo fun i => e (Sum.inr i)

def zmod_from_box_at_up {N : σ → ℕ} (v : ℤ) (Z : product_finite_type → Box N) : product_finite_type → ∀ π, ZMod (N (e.up π)) :=
  fun o π => e.rel_update v (Z o) (e.up π)

def zmod_from_box_at_index {N : σ → ℕ} (Z : product_finite_type → Box N) : product_finite_type → ∀ x, ZMod (N (pl_or_aux_to_sigma e x)) := fun o x => Z o (pl_or_aux_to_sigma e x)

end spectral_character_approximation.global_zeta_properties
