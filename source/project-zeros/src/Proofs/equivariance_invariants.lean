module

public import Proofs.weight_sieve_construction
public import Proofs.pi_type_equiv_invariance
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.bijective_transfer_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.equivariance_and_type_transport

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.Filter spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_construction_estimates

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def swap_sigma_fin_equiv (σ₀ : Type) (N r : ℕ) : (σ₀ × Fin N) × Fin (r + 1) ≃ (σ₀ × Fin (r + 1)) × Fin N where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def box_congr_left {σ σ' : Type} (d : σ' ≃ σ) (q : ℕ) : (Box fun _ : σ' => q) ≃ (Box fun _ : σ => q) :=
  Equiv.piCongrLeft' (fun _ : σ' => ZMod q) d

theorem invariant_under_equiv_equivariance_and_type_transport {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' ≃ Γ) (X : product_finite_type → Γ') :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := by
  have hk : Setoid.ker (fun o => f (X o)) = Setoid.ker X :=
    Setoid.ext fun a b => by
      show f (X a) = f (X b) ↔ X a = X b
      exact f.injective.eq_iff
  unfold kernel_quotient_path_construction
  rw [hk]

theorem le_preserved_under_equiv {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} (f : Γ' ≃ Γ) (g : Δ' ≃ Δ)
    (hc : ∀ a d, f (act' a d) = act (f a) (g d)) {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ}
    (h : Le act ξ y δ) :
    Le act' (preimage_2 f (matrix_word_data.equiv_is_valid f) ξ) (preimage_2 g (matrix_word_data.equiv_is_valid g) y) δ := by
  refine ⟨fun d => ?_, fun A X h_mul_le_16 => ?_⟩
  · have hb := h.1 (g d)
    have heq : (fun a => act' a d) = f.symm ∘ (fun b => act b (g d)) ∘ f := by
      funext a
      simp only [Function.comp_apply, ← hc, Equiv.symm_apply_apply]
    rw [heq]
    exact f.symm.bijective.comp (hb.comp f.bijective)
  · have hU : uniform_random_variable (fun o => (f (A o), g (X o))) := by
      have := composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (f.prodCongr g)) _ h_mul_le_16
      simpa using this
    have h2 := h.2 (fun o => f (A o)) (fun o => g (X o)) hU
    show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y (fun o => g (X o)))
      (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y (fun o => g (X o))) ≤ δ
    simp only [hc]
    exact h2

theorem le_witness_independence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ index_map_x : approximation_data_field_sieve_construction w Γ}
    {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (hξ : ∀ A : product_finite_type → Γ, uniform_random_variable A → ξ.Y A = index_map_x.Y A) (h : Le act ξ y δ) :
    Le act index_map_x y δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have hA : uniform_random_variable A := composition_preserves_property_predicate_height_bounds prod_fst_is_valid _ h_mul_le_16
  have hA' : uniform_random_variable (fun o => act (A o) (X o)) := composition_preserves_property_predicate_height_bounds (sieve_equidistribution.measure_discrepancy_and_crt_bounds.bijective_action_implies_surj h.1) _ h_mul_le_16
  rw [← hξ A hA, ← hξ _ hA']
  exact h.2 A X h_mul_le_16

theorem le_congr_right_x {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ}
    {y y' : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (hy : ∀ X : product_finite_type → Δ, uniform_random_variable X → y.Y X = y'.Y X) (h : Le act ξ y δ) :
    Le act ξ y' δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  have hX : uniform_random_variable X := composition_preserves_property_predicate_height_bounds prod_snd_is_valid _ h_mul_le_16
  rw [← hy X hX]
  exact h.2 A X h_mul_le_16

theorem cast_congruence_trivial {σ : Type} {sc : sieve_parameter_context} {h η : ℝ} {a : σ → grid_function_type} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (J : w.field_sieve_data sc Q ((a t').iterative_join h η)) :
    (cast (congrArg (fun u => w.field_sieve_data sc Q ((a u).iterative_join h η)) ht) J).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction = J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
  subst ht
  rfl

theorem cast_congr_arg_preserves_snd {σ : Type} {sc : sieve_parameter_context} {h η : ℝ} {a : σ → grid_function_type} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : structure_with_cell_distance_bound w sc Q ((a t').iterative_join h η)) :
    (cast (congrArg (fun u => structure_with_cell_distance_bound w sc Q ((a u).iterative_join h η)) ht) ζ).toapproximation_data_field_sieve_construction = ζ.toapproximation_data_field_sieve_construction := by
  subst ht
  rfl

theorem cast_congr_arg_preserves_predicate {σ : Type} {sc : sieve_parameter_context} {h η : ℝ} {a : σ → grid_function_type} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : structure_with_cell_distance_bound w sc Q ((a t').iterative_join h η)) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) :
    zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (cast (congrArg (fun u => structure_with_cell_distance_bound w sc Q ((a u).iterative_join h η)) ht) ζ) := by
  subst ht
  exact hζ

theorem solution_data_transports_along_equiv {sc : sieve_parameter_context} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] {q q₁ : ℕ} [NeZero q] [NeZero q₁] {a b : σ → grid_function_type} {θ c : ℝ≥0}
    {D R o ν e lo U δ δ₁ cost_structure h_cost em : ℝ} (d : σ' ≃ σ)
    (s : solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ cost_structure h_cost em) :
    Nonempty (solution_data_structure_sieve_construction_estimates w sc h η σ' q q₁ (fun α => a (d α)) (fun α => b (d α)) θ c D R o ν e lo U δ δ₁ cost_structure h_cost
      em) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr d]
  have hb : uniform_fiber_cardinality (box_congr_left d q) := matrix_word_data.equiv_is_valid _
  refine ⟨⟨preimage_2 (box_congr_left d q) hb s.y, predicate_preserved_under_map hb s.rat, ?_, ?_, ?_, ?_, pullback_predicate_height_bounds hb s.mod⟩⟩
  · have h0 : 0 ≤ y_common_value s.y := by
      unfold y_common_value
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold y_common_value
    split_ifs with hx
    · exact (y_common_value_witness s.y _ (composition_preserves_property_predicate_height_bounds hb _ hx.choose_spec)).symm.le.trans s.ball_bounds
    · exact h0.trans s.ball_bounds
  · obtain ⟨ζ, hG, hN⟩ := s.Z_satisfies_relation
    refine ⟨fun α => ζ (d α), fun α => hG (d α), fun X hX => ?_⟩
    have h_sum_elim_eq : (fun k : σ => (ζ (d (d.symm k))).toapproximation_data_field_sieve_construction) = fun k => (ζ k).toapproximation_data_field_sieve_construction := by
      funext k
      rw [d.apply_symm_apply]
    have h2 : (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ => (ζ (d (d.symm k))).toapproximation_data_field_sieve_construction).Y (fun o => box_congr_left d q (X o)) =
        (approximation_data_field_sieve_construction.iInf_mem_x fun i : σ' => (ζ (d i)).toapproximation_data_field_sieve_construction).Y X :=
      pi_congr_invariance.pi_congr_equiv_invariance d (fun i => (ζ (d i)).toapproximation_data_field_sieve_construction) X hX
    rw [h_sum_elim_eq] at h2
    have h1 := hN (fun o => box_congr_left d q (X o)) (composition_preserves_property_predicate_height_bounds hb _ hX)
    rw [hcard]
    calc _ = dist (s.y.Y fun o => box_congr_left d q (X o))
          ((approximation_data_field_sieve_construction.iInf_mem_x fun k : σ => (ζ k).toapproximation_data_field_sieve_construction).Y fun o => box_congr_left d q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ nonvanishing_log_representation J'
    let J : ∀ k : σ, w.field_sieve_data sc (Q' (d.symm k)) ((a k).iterative_join h η) := fun k =>
      cast (congrArg (fun u => w.field_sieve_data sc (Q' (d.symm k)) ((a u).iterative_join h η)) (d.apply_symm_apply k))
        (J' (d.symm k))
    have hL := s.abv (fun k => Q' (d.symm k)) (fun k => hQ (d.symm k)) (fun k => nonvanishing_log_representation (d.symm k)) J
    have hL2 := le_preserved_under_equiv (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d) (box_congr_left d q)
      (act' := zmod_shift_add) (fun _ _ => rfl) hL
    rw [hcard]
    refine le_witness_independence (fun A hA => ?_) hL2
    have h_sum_elim_eq : (fun k : σ => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) = fun k => (J' (d.symm k)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
      funext k
      exact cast_congruence_trivial (a := a) (d.apply_symm_apply k) (J' (d.symm k))
    show (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d (A o)) = _
    rw [h_sum_elim_eq]
    exact pi_congr_invariance.pi_congr_equiv_invariance d (fun i => (J' i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) A hA
  · intro h_27 hG'
    let ζ₁ : ∀ k : σ, structure_with_cell_distance_bound w sc q₁ ((b k).iterative_join h η) := fun k =>
      cast (congrArg (fun u => structure_with_cell_distance_bound w sc q₁ ((b u).iterative_join h η)) (d.apply_symm_apply k)) (h_27 (d.symm k))
    have hG : ∀ k, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ k) := fun k =>
      cast_congr_arg_preserves_predicate (a := b) (d.apply_symm_apply k) (h_27 (d.symm k)) (hG' (d.symm k))
    have hU := s.upper ζ₁ hG
    have threshold_bound_indexing_construction := le_preserved_under_equiv (box_congr_left d q) (box_congr_left d q₁) (act' := zmod_shift_add) (fun _ _ => rfl) hU
    rw [hcard]
    refine le_congr_right_x (fun X hX => ?_) threshold_bound_indexing_construction
    have h_sum_elim_eq : (fun k : σ => (ζ₁ k).toapproximation_data_field_sieve_construction) = fun k => (h_27 (d.symm k)).toapproximation_data_field_sieve_construction := by
      funext k
      exact cast_congr_arg_preserves_snd (a := b) (d.apply_symm_apply k) (h_27 (d.symm k))
    have h2 : (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ => (h_27 (d.symm k)).toapproximation_data_field_sieve_construction).Y (fun o => box_congr_left d q₁ (X o)) =
        (approximation_data_field_sieve_construction.iInf_mem_x fun i : σ' => (h_27 i).toapproximation_data_field_sieve_construction).Y X :=
      pi_congr_invariance.pi_congr_equiv_invariance d (fun i => (h_27 i).toapproximation_data_field_sieve_construction) X hX
    show θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => box_congr_left d q₁ (X o)) ⊞₂
        c • (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ => (ζ₁ k).toapproximation_data_field_sieve_construction).Y (fun o => box_congr_left d q₁ (X o)) =
      θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ c • (approximation_data_field_sieve_construction.iInf_mem_x fun α : σ' => (h_27 α).toapproximation_data_field_sieve_construction).Y X
    rw [h_sum_elim_eq, h2, invariant_under_equiv_equivariance_and_type_transport]

end spectral_character_approximation.sieve_construction_estimates.equivariance_and_type_transport
