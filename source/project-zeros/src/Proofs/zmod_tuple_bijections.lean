module

public import Proofs.sieve_lift_constructions
public import Proofs.conditional_projection_equiv
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

structure filter_condition_structure (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) : Prop where
  beta_T_bounds : main_hypothesis_bundle_main_sieve_estimate c sc g
  lambda_at_least_100 : (g.β * sc.T) ^ c ≤ sc.G
  scale_bound : sc.G ^ c ≤ sc.ω.Λ
  main_hypothesis_implies_conclusion_main_hypothesis_bundle : zmod_equidistribution_main.sieve_condition sc

def curried_finset_map {κ m : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) : Finset (is_norm_on_R2 κ m → ℤ) :=
  E.map (Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.toEmbedding

abbrev ultrametric_germ_davenport {κ m : ℕ} (Q : Fin (m + 1) → ℕ) : Type := ∀ α : is_norm_on_R2 κ m, ZMod (Q α.2)

def modulus_growth_condition_sieve_constructions {m : ℕ} (K : ℝ) (Q : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin (m + 1), ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
    ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K ≤ Q i

def zmod_polynomial_update {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) (B : ultrametric_germ_davenport (κ := κ) Q) : ultrametric_germ_davenport (κ := κ) Q := fun α =>
  B α + (((∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l),
    ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ)) : ℤ) : ZMod (Q α.2))

theorem zmod_polynomial_update_bijective {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (a : ℤ) :
    Function.Bijective (zmod_polynomial_update (κ := κ) (Q := Q) a) := by
  have hS : ∀ (B B' : ultrametric_germ_davenport (κ := κ) Q) (α : is_norm_on_R2 κ m), (∀ β : is_norm_on_R2 κ m, α.2 < β.2 → B β = B' β) →
      zmod_polynomial_update a B α - B α = zmod_polynomial_update a B' α - B' α := by
    intro B B' α h
    simp only [zmod_polynomial_update, add_sub_cancel_left]
    refine congrArg (fun z : ℤ => (z : ZMod (Q α.2))) (Finset.sum_congr rfl fun l hl => ?_)
    rw [h (α.1, l) (Finset.mem_filter.mp hl).2]
  have inj : Function.Injective (zmod_polynomial_update (κ := κ) (Q := Q) a) := by
    intro B B' h
    have key : ∀ k : ℕ, ∀ α : is_norm_on_R2 κ m, m + 1 ≤ (α.2 : ℕ) + k → B α = B' α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        have e := hS B B' α fun β hβ => ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega)
        rw [h] at e
        exact sub_right_injective e
    funext α
    exact key (m + 1) α (by omega)
  have surj : Function.Surjective (zmod_polynomial_update (κ := κ) (Q := Q) a) := by
    intro C
    let T : ultrametric_germ_davenport (κ := κ) Q → ultrametric_germ_davenport (κ := κ) Q := fun B α => C α - (zmod_polynomial_update a B α - B α)
    have hT : ∀ k : ℕ, ∀ α : is_norm_on_R2 κ m, m + 1 ≤ (α.2 : ℕ) + k →
        T^[k] (T 0) α = T^[k] (0 : ultrametric_germ_davenport (κ := κ) Q) α := by
      intro k
      induction k with
      | zero => intro α hα; have := α.2.isLt; omega
      | succ k ih =>
        intro α hα
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (C α - ·) (hS (T^[k] (T 0)) (T^[k] 0) α fun β hβ =>
          ih β (by have : (α.2 : ℕ) < β.2 := hβ; omega))
    have hfix : T (T^[m + 1] 0) = T^[m + 1] 0 := by
      rw [(Function.iterate_succ_apply' T (m + 1) 0).symm.trans (Function.iterate_succ_apply T (m + 1) 0)]
      funext α
      exact hT (m + 1) α (by omega)
    obtain ⟨X, hX⟩ : ∃ X, T X = X := ⟨_, hfix⟩
    refine ⟨X, funext fun α => ?_⟩
    have h1 : C α - (zmod_polynomial_update a X α - X α) = X α := congrFun hX α
    linear_combination -h1
  exact ⟨inj, surj⟩

def zmod_tuple_reverse_index {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (B : ultrametric_germ_davenport (κ := κ) Q) : ∀ α : is_norm_on_R2 κ m, ZMod (Q (Fin.rev α.2)) :=
  fun α => B (α.1, Fin.rev α.2)

theorem bijective_index_reversal {κ m : ℕ} {Q : Fin (m + 1) → ℕ} : Function.Bijective (zmod_tuple_reverse_index (κ := κ) (Q := Q)) := by
  exact (Equiv.piCongrLeft' (fun α : is_norm_on_R2 κ m => ZMod (Q α.2))
    ((Equiv.refl (Fin κ)).prodCongr Fin.revPerm)).bijective

theorem bijective_implies_surjective_on_fintype {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f : Γ' → Γ} (hf : Function.Bijective f) :
    uniform_fiber_cardinality f := by
  intro c
  have h1 : Nat.card {a // f a = c} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (hf.1 (x.2.trans y.2.symm))⟩,
      ⟨⟨_, (hf.2 c).choose_spec⟩⟩⟩
  rw [h1, one_mul]
  exact (Fintype.card_of_bijective hf).symm

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def filter_construction_from_bijective {sc : sieve_parameter_context} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.field_sieve_data sc (Q i) a) : option_int_type → approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q)
  | some b => matrix_word_data.preimage_2 (zmod_polynomial_update b) (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective b))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => approximation_data_field_sieve_construction.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
  | none => matrix_word_data.preimage_2 zmod_tuple_reverse_index (bijective_implies_surjective_on_fintype bijective_index_reversal)
      (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => approximation_data_field_sieve_construction.smul ((m : ℝ≥0) - (α.2 : ℕ)) (J (Fin.rev α.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)

def shift_by_integer_modulus {κ m N : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} (c : ℤ) (B : ultrametric_germ_davenport (κ := κ) Q)
    (x : lifted_state 𝓔 N) : ultrametric_germ_davenport (κ := κ) Q :=
  fun α => B α + ((c * lifted_eval 𝓔 N x α : ℤ) : ZMod (Q α.2))

theorem shift_map_is_bijective {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] :
    uniform_fiber_cardinality fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N => shift_by_integer_modulus 1 p.1 p.2 := by
  intro c
  have e : {p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N // shift_by_integer_modulus 1 p.1 p.2 = c} ≃ lifted_state 𝓔 N :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(fun α => c α - ((1 * lifted_eval 𝓔 N x α : ℤ) : ZMod (Q α.2)), x), by
        funext α
        exact sub_add_cancel (c α) _⟩
      left_inv := fun p => by
        obtain ⟨⟨B, x⟩, hp⟩ := p
        subst hp
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        exact add_sub_cancel_right (B α) _
      right_inv := fun x => rfl }
  have h1 : Nat.card {p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N // shift_by_integer_modulus 1 p.1 p.2 = c} = Fintype.card (lifted_state 𝓔 N) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  exact (congrArg (· * Fintype.card (ultrametric_germ_davenport (κ := κ) Q)) h1).trans
    ((mul_comm _ _).trans (Fintype.card_prod (ultrametric_germ_davenport (κ := κ) Q) (lifted_state 𝓔 N)).symm)

def project_shifted_filter {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (J : ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (Q α.2))) : approximation_data_field_sieve_construction w (lifted_state 𝓔 N) :=
  approximation_data_field_sieve_construction.proj (matrix_word_data.perturbed_element_construction 1 Prod.fst
    (matrix_word_data.preimage_2 (fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N => shift_by_integer_modulus 1 p.1 p.2) shift_map_is_bijective (approximation_data_field_sieve_construction.iInf_mem_x J)))

structure lifting_structure_weighted_triple_approximation (C c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ) :
    Prop where
  ε_pos : 0 < ε
  epsilon_upper_bound_one_over_hundred : ε ≤ 1 / 10
  eta_bound_7 : g.η ≤ 1 / 10
  kappa_threshold : κ = ⌈ε⁻¹ ^ 2⌉₊
  r_le_n : r ≤ sc.n
  m_ge_one : 1 ≤ m
  m_le_r : m ≤ r
  r_le : (r : ℝ) ≤ Θ
  kappa_le_theta_3 : (κ : ℝ) ≤ Θ
  approx_weighted_bound : ε⁻¹ ≤ Θ
  log_y_bound_3 : Real.log sc.Y ≤ Θ
  hundred_le_Theta : 100 ≤ Θ
  constant_poly_size_bound : (C : ℝ) ≤ Θ
  theta_power_le_threshold : Θ ^ c ≤ sc.T
  span_bound_via_scaled_vectors : kl ≤ i₀
  h_i0_plus_w_le_k : i₀ + uniform_zero_bound ≤ g.K
  approx_weight_eq : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))
  lattice_param_eq : uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊
  perm_commutes_with_indexing : kl = ⌈Real.log ε⁻¹ / g.η⌉₊
  n_at_least_eight : ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N
  log_n_bound_2 : Real.log N ≤ Θ

end spectral_character_approximation.Filter
