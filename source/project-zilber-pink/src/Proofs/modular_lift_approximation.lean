module
public import Proofs.trunc_approximation_bound
public import Proofs.crt_lattice_reconstruction
public import Proofs.bilinear_lipschitz_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem product_vanishing_on_zero_factors {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} (s : Finset σ) (u : σ → A.M.F) (hu : ∀ i ∈ s, (u i).step_mean = 0) :
    (span_of_finset_pairwise s u).step_mean = 0 := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).step_mean = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : A.M.F).step_mean = 0
      rw [← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 (0 : A.M.F), step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

namespace modular_data_structure
variable (L : modular_data_structure)

theorem galois_averaging_construction (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} (t : flat_sequence g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, saturation_set → ZMod (L.modulus_exponent_shifted k)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ k < L.n, proper_analytic_action_data (Z k)) (V : Fin L.n → saturation_set → ℤ)
    (hV : ∀ k : Fin L.n, V k = inv_apply_2 (Z k)) :
    w.good_reduction_element sc (fun α : Fin L.n => (t.trunc (L.n - α)).iterative_join) V
      (span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (Z k)) := by
  classical
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((extended_configuration_data (L.n - 0) 0).names (Z 0) (one_point_weighted_sum_probabilistic_independence_bounds 0 hnpos))
  have hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T := by
    have := hF.card_le
    have := Real.add_one_le_exp sc.T
    linarith
  let a : Fin L.n → ℕ → ℝ → ℝ≥0 := fun α => (t.trunc (L.n - α)).iterative_join
  let e : ℕ → Fin L.n := fun k => if h : k < L.n then ⟨k, h⟩ else ⟨0, hnpos⟩
  have he : ∀ k (hk : k < L.n), e k = ⟨k, hk⟩ := fun k hk => dif_pos hk
  let J : ∀ k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (a (e k)) G₀ G₀ e₀ sc.τ ε₀ := fun k => extended_configuration_data (L.n - (e k : ℕ)) k
  have existence_special_eigenvector : (span_of_finset_pairwise (Finset.range L.n) fun k => (J k).Y (Z k)) =
      span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (Z k) := by
    refine finite_sum_congruence_scaled_grid_lattice_3 _ fun k hk => ?_
    show (extended_configuration_data (L.n - (e k : ℕ)) k).Y (Z k) = _
    rw [he k (Finset.mem_range.1 hk)]
  have hcard : (Finset.range L.n).card ≤ L.n + 1 := by
    rw [Finset.card_range]
    omega
  have hinj : ∀ i ∈ Finset.range L.n, ∀ j ∈ Finset.range L.n, e i = e j → i = j := by
    intro i hi j hj hij
    rw [he i (Finset.mem_range.1 hi), he j (Finset.mem_range.1 hj)] at hij
    exact congrArg Fin.val hij
  have ha0 : ∀ α, (∀ i ∈ Finset.range L.n, e i ≠ α) → a α = 0 := fun α hα =>
    absurd (he α α.2) (hα α (Finset.mem_range.2 α.2))
  have ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α) := fun α => t.trunc_at_n_has_bounded_support ((Nat.sub_le _ _).trans hF.discriminant_n_bound)
  have hZ' : ∀ k ∈ Finset.range L.n, proper_analytic_action_data (Z k) := fun k hk => one_point_weighted_sum_probabilistic_independence_bounds k (Finset.mem_range.1 hk)
  have hV' : ∀ k ∈ Finset.range L.n, V (e k) = inv_apply_2 (Z k) := by
    intro k hk
    rw [he k (Finset.mem_range.1 hk)]
    exact hV ⟨k, Finset.mem_range.1 hk⟩
  have h1 : ((L.n + 1 : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by push_cast; linarith [hF.share]
  have h2 : 60 * ((L.n + 1 : ℕ) : ℝ) * e₀ ≤ sc.e := by push_cast; linarith [hF.cubic_bound_7]
  have h3 : ((L.n + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by push_cast; linarith
  have h4 : 10 ^ 5 * ((L.n + 1 : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by push_cast; linarith [hF.cubic_bound_2]
  have key := w.main_approximation_theorem_field_galois_approximation_3 (sc := sc) (Finset.range L.n) hcard (by omega) e hinj a ha0 ha J hε₀ Z hZ' V hV'
    hF.e_positive h1 h2 hF.g0_lower_bound hF.log_ratio_bound h3 h4
  rw [existence_special_eigenvector] at key
  exact key

theorem galois_averaging_distance_bound (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} (t : flat_sequence g Lp) {c : ℕ} {G₀ e₀ ε₀ : ℝ}
    (hF : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀) (hnpos : 0 < L.n)
    (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀) (γ γ₀ : equiv_relabeling_as_monodromy_matrix)
    (hγ : ∀ k < L.n, loc_action γ (L.X k) = coprimality_of_Z_up (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω)
    (bdd_above_cond : ∀ k < L.n, probability_x (fun ω => inv_apply_2 (loc_action γ₀ (coprimality_of_Z_up (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω)) ω ≠
      L.small (inv_apply_2 L.R) k ω) ≤ L.n / (L.u : ℝ)) :
    dist (span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (loc_action γ₀ (loc_action γ (L.X k))))
      (span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (real_span_lie (L.modulus_exponent_shifted k) (L.small (L.scaled_R_element 1) k))) ≤ 20 * sc.e := by
  classical
  have h_preimage_top : L.scaled_R_element 1 = inv_apply_2 L.R := by
    funext ω
    simp [scaled_R_element]
  have trace_as_unit_matrix := L.galois_averaging_construction w t hF hnpos extended_configuration_data (fun k => loc_action γ₀ (loc_action γ (L.X k)))
    (fun k hk => ((L.X_k_is_valid_element hk).loc_action γ).loc_action γ₀) (fun α => inv_apply_2 (loc_action γ₀ (loc_action γ (L.X α)))) (fun α => rfl)
  have membership_transfer_between_jets := L.galois_averaging_construction w t hF hnpos extended_configuration_data (fun k => real_span_lie (L.modulus_exponent_shifted k) (L.small (L.scaled_R_element 1) k))
    (fun k hk => L.small_term_valid_approx (Or.inr rfl) hk) (fun α => L.small (L.scaled_R_element 1) α)
    (fun α => (L.proj_small_term (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < L.u := by exact_mod_cast pow_pos L.q₀.2.pos L.b
  have h_u_tau_zero : 8 * ((L.n : ℝ) + 1) ≤ sc.τ * L.u := (div_le_iff₀ hu).1 hF.cubic_bound_inequality_2
  refine main_construction_data_additive_combinatorics_sieve.good_reduction_element.limit_is_lipschitz w trace_as_unit_matrix membership_transfer_between_jets (fun α => ?_) (fun P hP => ?_)
  · have h := bdd_above_cond α α.2
    rw [← hγ α α.2, ← h_preimage_top] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    linarith
  · obtain ⟨E₀, h_proper_action_3, indep_mod_p_map⟩ := L.exists_encoding_low_disagreement (k := L.n) le_rfl ((P : ℕ) ^ sc.n)
    let res : (Fin (L.n + 1) → ZMod ((P : ℕ) ^ sc.n)) →+ (Fin L.n → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun f => f ∘ Fin.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hres : Function.Surjective res := fun g₀ =>
      ⟨Fin.snoc (α := fun _ => ZMod ((P : ℕ) ^ sc.n)) g₀ 0, funext fun i => by simp [res]⟩
    have hU : proper_analytic_action_data (fun ω (α : Fin L.n) => E₀ ω (Fin.castSucc α)) := h_proper_action_3.comp (surjective_add_hom_is_measurable res hres)
    refine ⟨fun α => loc_action γ₀ (loc_action γ fun ω => E₀ ω (Fin.castSucc α)), (hU.loc_action γ).loc_action γ₀, fun α => ?_⟩
    let A : saturation_set → Prop := fun ω => E₀ ω (Fin.castSucc α) ≠ real_span_lie _ (inv_apply_2 (L.X α)) ω
    have hA : Loc A := by
      have h1 : Loc (fun ω => E₀ ω (Fin.castSucc α)) := Loc.comp h_proper_action_3.1 (fun f => f (Fin.castSucc α))
      have h2 : Loc (real_span_lie ((P : ℕ) ^ sc.n) (inv_apply_2 (L.X α))) :=
        Loc.comp (L.X_k_is_valid_element α.2).1 (fun x => ((x.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
      exact Loc.comp (Loc.pair_height_add h1 h2) (fun p => p.1 ≠ p.2)
    have hpr : probability_x (fun ω => loc_action γ₀ (loc_action γ fun ω => E₀ ω (Fin.castSucc α)) ω ≠
        real_span_lie _ (inv_apply_2 (loc_action γ₀ (loc_action γ (L.X α)))) ω) = probability_x A := by
      show probability_x (loc_action γ₀ (loc_action γ A)) = probability_x A
      rw [prob_action_invariant γ₀ (hA.loc_action γ), prob_action_invariant γ hA]
    rw [hpr]
    have hmono : probability_x A ≤ probability_x (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ L.n ∧
        E₀ ω j ≠ real_span_lie ((P : ℕ) ^ sc.n) (L.conditional_generator L.n j) ω) := by
      unfold probability_x
      refine MeasureTheory.measureReal_mono ?_
      intro ω hω
      refine ⟨Fin.castSucc α, by simp only [Fin.coe_castSucc]; exact Nat.ne_of_lt α.2, ?_⟩
      have e1 : L.conditional_generator L.n (Fin.castSucc α) = inv_apply_2 (L.X α) := by
        simp only [conditional_generator, Fin.coe_castSucc, if_pos α.2]
      rw [e1]
      exact hω
    refine hmono.trans (indep_mod_p_map.trans ?_)
    have hq₀ : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
    have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
      push_cast [modular_data_structure.B₀]
      exact pow_le_pow_right₀ hq₀ (by have := L.sieve_width_bound; omega)
    have pos_power_term : 0 < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := pow_pos (by linarith) _
    have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
    have t1 : 2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ ≤
        2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      rw [hm]
      exact div_le_div_of_nonneg_left (by positivity) pos_power_term hB
    have t2 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ =
        (4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) / 2 := by ring
    have sum_bounded_by_next_growth : ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 8 := by
      rw [div_le_iff₀ hu]
      linarith
    have hh := hF.exists_good_approximation P hP
    have := sc.tau_positive
    linarith

end modular_data_structure
end additive_combinatorics_sieve
