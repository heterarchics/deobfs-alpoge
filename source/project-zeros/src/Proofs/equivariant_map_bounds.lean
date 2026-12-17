module
public import Proofs.degree_split_embedding
public import Proofs.field_data_coefficient_formulas
public import Proofs.encoding_low_disagreement
public import Proofs.twisted_galois_surjectivity
public import Proofs.field_sieve_construction
public import Proofs.independent_family_props
public import Proofs.event_probability_bounds
public import Proofs.sieve_moment_construction

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.degree_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.approximation_embedding_construction spectral_character_approximation.lattice_approximation_and_height_bounds

namespace embedding_and_linear_bounds

theorem injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds {σ ι D : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype D]
    [DecidableEq D] {m : ℕ} [NeZero m] {E : product_finite_type → ι → vec_mod_q D m} (hE : uniform_random_variable E) {f : σ → ι}
    (hf : Function.Injective f) : uniform_random_variable (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → vec_mod_q D m) →+ (σ → vec_mod_q D m) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  have h := hE.comp (surjective_add_hom_is_measurable φ hφ)
  exact h

theorem bound_d_times_linear_combination {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 0 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (q_diagonal_mul_b : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ q_diagonal_mul_b
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by positivity
  rw [mul_add]
  linarith

theorem bound_d_times_extended_combination {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (q_diagonal_mul_b : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + 2 * m / Q + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ q_diagonal_mul_b
  have a3 : d * (2 * m / Q) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * m / Q) = 2 * d * m / Q by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    apply div_le_div_of_nonneg_right _ hQ.le
    have : 0 ≤ d * m := mul_nonneg hd hm
    nlinarith
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by have : (0 : ℝ) ≤ N := by linarith
                                    positivity
  rw [mul_add, mul_add]
  linarith

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem g_le_b_zero : (G.field_R_bound : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.field_val := G.h_valuation_bound_20
  have hq : (0 : ℝ) ≤ G.field_R_bound := Nat.cast_nonneg _
  calc (G.field_R_bound : ℝ) = 1 * 1 * G.field_R_bound := by ring
    _ ≤ c ^ 4 * G.field_val * G.field_R_bound := by gcongr
    _ ≤ G.B₀ := G.h_bound_ineq_4

def embed_sum_into_succ_fin {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Fin (G.n + 1) :=
  ⟨top_index G k γ, by
    rcases γ with a | j
    · have := a.2
      simp only [top_index, Sum.elim_inl]
      omega
    · have := j.2
      simp only [top_index, Sum.elim_inr]
      omega⟩

theorem embed_sum_into_succ_fin_injective {k : ℕ} (hk : k < G.n) : Function.Injective (embed_sum_into_succ_fin G hk) := by
  intro γ γ' h
  have h' : top_index G k γ = top_index G k γ' := congrArg Fin.val h
  rcases γ with a | j <;> rcases γ' with a' | j'
  · simp only [top_index, Sum.elim_inl] at h'
    exact congrArg Sum.inl (Fin.ext h')
  · have := a.2
    simp only [top_index, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · have := a'.2
    simp only [top_index, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · simp only [top_index, Sum.elim_inr] at h'
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem embed_sum_neq_k {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : ((embed_sum_into_succ_fin G hk γ : Fin (G.n + 1)) : ℕ) ≠ k := by
  rcases γ with a | j
  · have := a.2
    simp only [embed_sum_into_succ_fin, top_index, Sum.elim_inl]
    omega
  · simp only [embed_sum_into_succ_fin, top_index, Sum.elim_inr]
    omega

end embedding_and_linear_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only}
  {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {p₀ : place_type_measure_minkowski_constructions L} {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)}

theorem equivariant_map_mod_p_existence (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (low_poly G k γ)) := by
  classical
  have hP' : P ∈ w.multiplicative_submultiplicative := hF.beta_T_bounds.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, h_disjoint_surj_4, hpr⟩ := G.exists_encoding_low_disagreement hk.le ((P : ℕ) ^ sc.n)
  have hU := embedding_and_linear_bounds.injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds h_disjoint_surj_4 (embedding_and_linear_bounds.embed_sum_into_succ_fin_injective G hk)
  have almost_every := twisted_surjectivity_on_galois_pairs (w.good_func_indep P hP') (w.ring_hom_map P hP' sc.n) (w.basis_poly_term 1) hU
  refine ⟨fun p o => basis_evaluation_map (w.basis_poly_term 1) (twist_ring_homomorphism (w.ring_hom_map P hP' sc.n)) (E₀ o (embedding_and_linear_bounds.embed_sum_into_succ_fin G hk p.1)) p.2,
    ?_, ?_⟩
  · convert almost_every
  · intro α τ'
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun o ho => ⟨embedding_and_linear_bounds.embed_sum_into_succ_fin G hk α, embedding_and_linear_bounds.embed_sum_neq_k G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have q_diagonal_mul_b := embedding_and_linear_bounds.g_le_b_zero G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.field_R_bound : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.exists_good_approximation P hP
      have h2 := hF.cubic_bound_inequality_2
      have hQ : (0 : ℝ) < G.field_R_bound := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact embedding_and_linear_bounds.bound_d_times_linear_combination (by positivity) (by positivity) (by positivity) hQ hu q_diagonal_mul_b h1 h2
    · have hiv : w.twisted_module_map 1 (low_poly G k α) o = G.conditional_generator k (top_index G k α) o := congrFun (poly_inl_inr_degree_eq G hk α) o
      show basis_evaluation_map (w.basis_poly_term 1) (twist_ring_homomorphism (w.ring_hom_map P hP' sc.n)) (E₀ o (embedding_and_linear_bounds.embed_sum_into_succ_fin G hk α)) τ' =
        w.sieve_map_definition P sc.n (τ' • w.twisted_module_map 1 (low_poly G k α) o)
      rw [heq, basis_map_eval_simp, twist_ring_homomorphism_eval, hiv]
      simp only [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dif_pos hP']
      rfl

theorem equivariant_map_mod_p_with_constant (hF : auxiliary_hypotheses_structure w G c sc g p₀ approximation_step_frobenius_approximation_convergence) {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ}
    (hk : k < G.n) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1 (high_poly G c₀ k γ)) := by
  classical
  have hP' : P ∈ w.multiplicative_submultiplicative := hF.beta_T_bounds.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, h_disjoint_surj_4, hpr⟩ := G.exists_encoding_low_disagreement_shifted hc hk.le ((P : ℕ) ^ sc.n)
  have hU := embedding_and_linear_bounds.injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds h_disjoint_surj_4 (embedding_and_linear_bounds.embed_sum_into_succ_fin_injective G hk)
  have almost_every := twisted_surjectivity_on_galois_pairs (w.good_func_indep P hP') (w.ring_hom_map P hP' sc.n) (w.basis_poly_term 1) hU
  refine ⟨fun p o => basis_evaluation_map (w.basis_poly_term 1) (twist_ring_homomorphism (w.ring_hom_map P hP' sc.n)) (E₀ o (embedding_and_linear_bounds.embed_sum_into_succ_fin G hk p.1)) p.2,
    ?_, ?_⟩
  · convert almost_every
  · intro α τ'
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event fun o ho => ⟨embedding_and_linear_bounds.embed_sum_into_succ_fin G hk α, embedding_and_linear_bounds.embed_sum_neq_k G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have q_diagonal_mul_b := embedding_and_linear_bounds.g_le_b_zero G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.field_R_bound : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.exists_good_approximation P hP
      have h2 := hF.cubic_bound_inequality_2
      have hQ : (0 : ℝ) < G.field_R_bound := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hN : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
      exact embedding_and_linear_bounds.bound_d_times_extended_combination (by positivity) hN (by positivity) hQ hu q_diagonal_mul_b h1 h2
    · have hiv : w.twisted_module_map 1 (high_poly G c₀ k α) o = G.piecewise_lift_or_scaled c₀ k (top_index G k α) o :=
        congrFun (sum_elim_eq G hc hk α) o
      show basis_evaluation_map (w.basis_poly_term 1) (twist_ring_homomorphism (w.ring_hom_map P hP' sc.n)) (E₀ o (embedding_and_linear_bounds.embed_sum_into_succ_fin G hk α)) τ' =
        w.sieve_map_definition P sc.n (τ' • w.twisted_module_map 1 (high_poly G c₀ k α) o)
      rw [heq, basis_map_eval_simp, twist_ring_homomorphism_eval, hiv]
      simp only [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dif_pos hP']
      rfl

end spectral_character_approximation.lattice_approximation_and_height_bounds.degree_cardinality_bounds
