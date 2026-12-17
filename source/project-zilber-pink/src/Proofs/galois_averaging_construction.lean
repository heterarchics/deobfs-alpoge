module
public import Proofs.index_split_bijection
public import Proofs.galois_approximation_3
public import Proofs.galois_valuation_product
public import Proofs.zmod_approximation_lift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : Parameters} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem product_vanishing_on_zero_factors {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).step_mean = 0) : (span_of_finset_pairwise s u).step_mean = 0 := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).step_mean = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).step_mean = 0
      rw [← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 (0 : w.W.M.F), step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem galois_card_eq_D_card (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_D_eq_finrank]
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem galois_averaging_construction (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only)
    (C : chain_of_boxes g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : transcendental_witness L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.modulus_exponent_shifted k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, saturation_set → uniform_ball w.D (G.modulus_exponent_shifted k)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ k < G.n, proper_analytic_action_data (Z k)) (V : Fin G.n → saturation_set → 𝓞 L)
    (hV : ∀ k : Fin G.n, V k = w.twisted_module_map 1 (Z k)) :
    w.good_reduction_element sc (fun i : Fin G.n × (L ≃ₐ[ℚ] L) => (C.S (G.n - i.1) i.2).iterative_join) V
      (span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau => (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y (Z computable_tau.1)) := by
  classical
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((extended_configuration_data (G.n - 0) 0 1).names (Z 0) (one_point_weighted_sum_probabilistic_independence_bounds 0 hnpos))
  have moller_character_formula : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have h_growth_bound_10 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).iterative_join
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun computable_tau => (if h : computable_tau.1 < G.n then ⟨computable_tau.1, h⟩ else ⟨0, hnpos⟩, computable_tau.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω (e i).2 (G.modulus_exponent_shifted i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => extended_configuration_data (G.n - ((e i).1 : ℕ)) i.1 i.2
  have existence_special_eigenvector : (span_of_finset_pairwise s fun i => (J i).Y (Z i.1)) =
      span_of_finset_pairwise s fun computable_tau => (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y (Z computable_tau.1) := by
    refine finite_sum_congruence_scaled_grid_lattice_3 fun i hi => ?_
    obtain ⟨k, τ'⟩ := i
    show (extended_configuration_data (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
    rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
    rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    rw [hij.1, hij.2]
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
    rintro ⟨k, τ'⟩ hα
    refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
    rw [he k k.2]
  have ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α) := fun α => C.s_sequence_nonneg _ _
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, galois_card_eq_D_card w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_D_pos.ne')
  have hZ' : ∀ i ∈ s, proper_analytic_action_data (Z i.1) := fun i hi => one_point_weighted_sum_probabilistic_independence_bounds i.1 (hmem i hi)
  have hV' : ∀ i ∈ s, V (e i).1 = w.twisted_module_map 1 (Z i.1) := by
    rintro ⟨k, τ'⟩ hi
    rw [he k (hmem _ hi)]
    exact hV ⟨k, hmem _ hi⟩
  have h_root_card_bound := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.cubic_bound_7]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [h_root_card_bound, h_growth_bound_10, moller_character_formula]
  have h4 : 50 * w.supported_by_K_only * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.cubic_bound_2]
  have key := w.main_approximation_theorem_field_galois_approximation_3 (sc := sc) (q := fun i => G.modulus_exponent_shifted i.1) s hcard hN1 e hinj a ha0 ha J
    hF.jacobian_u_bound_exp.2.2.1.2.1 hε₀ (fun i => Z i.1) hZ' V hV' hF.e_positive h1 h2 hF.g0_lower_bound hF.log_ratio_bound h3 h4
  rw [existence_special_eigenvector] at key
  exact key

theorem galois_averaging_distance_bound (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only)
    (C : chain_of_boxes g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : transcendental_witness L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.modulus_exponent_shifted k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (γ γ₀ : equiv_relabeling_as_monodromy_matrix)
    (hγ : ∀ k < G.n, loc_action γ (G.X k) = w.elementary_row_map 1 (G.X k) fun o => G.partial_product_primes k * w.twisted_module_map 1 G.R o)
    (bdd_above_cond : ∀ k < G.n, probability_x (fun o => w.twisted_module_map 1 (loc_action γ₀ (w.elementary_row_map 1 (G.X k) fun o => G.partial_product_primes k * w.twisted_module_map 1 G.R o)) o ≠
      G.small (w.twisted_module_map 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) :
    dist (span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau => (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y (loc_action γ₀ (loc_action γ (G.X computable_tau.1))))
      (span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau =>
        (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.modulus_exponent_shifted computable_tau.1) (G.small (G.scaled_R_element 1) computable_tau.1 o)) ≤
      20 * sc.e := by
  classical
  have hω : w.monotone_predicate_le sc.ω := hF.jacobian_u_bound_exp.2.2.1.2.1
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_D_ge_one
  have supported_by_k_3 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have hc : w.supported_by_K_only ≤ sc.T := by
    have eval_sum_result : w.supported_by_K_only ^ 10 ≤ sc.T := hF.jacobian_u_bound_exp.2.2.2
    have : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ supported_by_k_3 (by norm_num)
    linarith
  have h_preimage_top : G.scaled_R_element 1 = w.twisted_module_map 1 G.R := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have trace_as_unit_matrix := galois_averaging_construction w G C hF hnpos extended_configuration_data (fun k => loc_action γ₀ (loc_action γ (G.X k)))
    (fun k hk => ((G.X_k_is_valid_element hk).loc_action γ).loc_action γ₀) (fun α => w.twisted_module_map 1 (loc_action γ₀ (loc_action γ (G.X α)))) (fun α => rfl)
  have membership_transfer_between_jets := galois_averaging_construction w G C hF hnpos extended_configuration_data (fun k o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.modulus_exponent_shifted k) (G.small (G.scaled_R_element 1) k o))
    (fun k hk => G.small_term_valid_approx (Or.inr rfl) hk) (fun α => G.small (G.scaled_R_element 1) α)
    (fun α => (G.proj_small_term (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have h_u_tau_zero : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.cubic_bound_inequality_2
  have hτ1 : sc.τ ≤ 1 := by
    have hT : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
    have h_ramification_tower : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT]
      have : sc.e ≤ 1 / sc.T := sc.degree_bound_under_map_over_morphism
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.sc_T_lower_bound]
      linarith [sc.sc_T_lower_bound]
    exact sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le hT.le) h_ramification_tower)
  refine additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.limit_is_lipschitz w trace_as_unit_matrix membership_transfer_between_jets hω hc (fun α => ?_) (fun P hP => ?_)
  · have h := bdd_above_cond α α.2
    rw [← hγ α α.2, ← h_preimage_top] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    nlinarith
  · have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hω hP
    have hQR : (0 : ℝ) < (G.has_sesquilinear_decomposition : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.has_sesquilinear_decomposition)
    have sesquilinear_le_b0 : (G.has_sesquilinear_decomposition : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.h_bound_ineq_2
      have h4 : (1 : ℝ) ≤ w.supported_by_K_only ^ 4 * G.field_val := one_le_mul_of_one_le_of_one_le (one_le_pow₀ supported_by_k_3) G.h_valuation_bound_20
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.has_sesquilinear_decomposition : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.exists_good_approximation P hP
    have h_find_spec_3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.has_sesquilinear_decomposition : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.has_sesquilinear_decomposition : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.has_sesquilinear_decomposition : ℝ)) := by ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.has_sesquilinear_decomposition : ℝ) := by positivity
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      nlinarith
    have theta_in_nonunits : (P : ℕ) ^ sc.n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ (G.has_sesquilinear_decomposition : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 32 * G.has_sesquilinear_decomposition := (div_le_iff₀ hQR).1 hX
        nlinarith
      exact_mod_cast this.trans sesquilinear_le_b0
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.modulus_exponent_shifted α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    have witt_vector_exists : proper_analytic_action_data fun o (α : Fin G.n) => G.X α o := by
      have h0 := G.equiv_extension_preserves_injectivity.comp (surjective_add_hom_is_measurable (AddMonoidHom.fst _ _) Prod.fst_surjective)
      exact h0
    obtain ⟨E, hE⟩ := w.existence_of_modular_bound h_weighted_homog_sum sc.n (q := fun α : Fin G.n => G.modulus_exponent_shifted α) G.B₀ theta_in_nonunits hBN
      (fun α => loc_action γ₀ (loc_action γ (G.X α))) ((witt_vector_exists.loc_action γ).loc_action γ₀)
    have h_sum_bound_4 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤ sc.τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le sesquilinear_le_b0
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.has_sesquilinear_decomposition : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR sesquilinear_le_b0
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.tau_positive]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans h_sum_bound_4⟩

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
