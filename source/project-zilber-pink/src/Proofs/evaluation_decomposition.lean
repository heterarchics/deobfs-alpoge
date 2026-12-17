module

public import Proofs.tower_morphism_valuation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : entropy_function_axioms P B G)

theorem log_comparison_implies_inequality {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have hL : Tendsto (fun n : ℕ => C * Real.log (D + 1) / n + C * (Real.log n / n)) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (C * Real.log (D + 1))).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)
  refine sub_nonpos.1 (ge_of_tendsto hL (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn : (0 : ℝ) < n := by linarith
  have hl : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity : (D + 1 : ℝ) ≠ 0) hn.ne']
    exact Real.log_le_log (by positivity) (by push_cast; nlinarith)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hn]
  nlinarith [h n, mul_le_mul_of_nonneg_left hl hC]

theorem evaluation_additivity_on_sum {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (proj_second_component S T)) y = ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B S) y + ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B T) y := by
  rw [← ψ.mul y (embedding_nonzero_iff.2 hS) (embedding_nonzero_iff.2 hT)]
  exact val_eq_under_mutual_morphism ψ (structure_dominance_transitive_closure.map_down (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id)
    (fun v _ _ h => h v rfl) fun _ _ _ => rfl) (structure_dominance_transitive_closure.map_down (Equiv.prodPUnit _) (fun _ => ())
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem evaluation_sum_decomposition_weight_system_pairing {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (indexed_mul (X := fun _ => X) T)) y = ∑ i, ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (T i)) y := by
  rw [← pi_tensor_val_sum ψ _ (fun i => embedding_nonzero_iff.2 (h i))]
  exact val_eq_under_mutual_morphism ψ (structure_dominance_transitive_closure.map_down (.ofUnique _ _) (fun _ _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (structure_dominance_transitive_closure.map_down (.ofUnique _ _) (fun _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl)

def ones_matrix {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true},
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem equal_count_implies_permutation {n : ℕ} {σ τ : Fin n → Bool} (h : ones_matrix σ = ones_matrix τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have hc : ∀ c, Fintype.card {i // τ i = c} = Fintype.card {i // σ i = c} := by
    rintro (_ | _)
    · simpa using Fintype.card_compl_eq_card_compl (τ · = true) (σ · = true)
        (congrArg Fin.val h).symm
    · exact (congrArg Fin.val h).symm
  exact ⟨.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

theorem evaluation_subadditivity_2 (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : S + T ≠ 0) :
    ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (S + T)) y ≤ max (ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B S) y) (ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B T) y) +
      ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (of_finset_x (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : ∀ {X : V → Type} [∀ v, Fintype (X v)] (R : (∀ v, X v) → ℚ),
        ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B R) y = 0 := fun R => ψ.main_conclusion_from_eleven_hypotheses_integral_section_main R y fun u => isEmptyElim u
    simp [h1]
  refine log_comparison_implies_inequality 1 hG.le fun n => ?_
  set m := max (ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B S) y) (ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B T) y)
  set t := fun σ : Fin n → Bool => indexed_mul (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ σ : Fin n → Bool, ∀ i, cond (σ i) S T ≠ 0 := fun σ i => by
    cases σ i; exacts [hT, hS]
  set U := fun k : Fin (n + 1) => ∑ σ : {σ // ones_matrix σ = k}, t σ.1
  have hu := evaluation_sum_decomposition_weight_system_pairing ψ (fun _ : Fin n => basis_element_nonzero_entropy_decomposition_determinant (A := Bool) univ) y
  have hk : ∀ k : Fin (n + 1), compatible_family_truncated_gauge_approximation.weighted_sum_const B (U k) ≠ 0 →
      ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (U k)) y ≤
        n * m + n * ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (of_finset_x (A := Bool) univ)) y := by
    intro k hk
    rcases isEmpty_or_nonempty {σ // ones_matrix σ = k} with _ | kernel_nonzero
    · exact (hk ((congrArg (compatible_family_truncated_gauge_approximation.weighted_sum_const B) (Fintype.sum_empty _)).trans tensor_map_zero)).elim
    obtain ⟨σ₀⟩ := id kernel_nonzero
    have hr : entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence (U k) (proj_second_component (of_finset_x (A := {σ // ones_matrix σ = k}) univ) (t σ₀.1)) :=
      approximation_data_structure_inner_product_convergence.height_sum_le_bounded_arithmetic_instances_3 fun σ => by
        obtain ⟨e, he⟩ := equal_count_implies_permutation (σ₀.2.trans σ.2.symm)
        refine approximation_data_structure_inner_product_convergence.sub' (fun v a j => a (e.symm j)) fun z => ?_
        simp only [t, indexed_mul]
        refine Eq.trans ?_ (e.prod_comp _)
        simp [he]
    calc _ ≤ _ := val_monotone_under_morphism ψ (structure_dominance_transitive_closure.loc_marginal_transfer hr)
      _ = _ := evaluation_additivity_on_sum ψ (basis_element_nonzero_entropy_decomposition_determinant _) (tensor_product_nonzero_entropy_decomposition_determinant (hc σ₀.1)) y
      _ ≤ ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (nat_poly_bound_growth_bound_predicates n (of_finset_x (A := Bool) univ))) y + n * m := by
        refine add_le_add ((val_monotone_under_morphism ψ (structure_dominance_transitive_closure.loc_marginal_transfer ((card_mono_eq univ
          (Fintype.card_subtype_le _)).lift_zmod_equidistribution_approximation))).trans
          (val_monotone_under_morphism ψ (structure_dominance_transitive_closure.loc_marginal_transfer (fin_arrow_eq univ n).2.lift_zmod_equidistribution_approximation))) ?_
        rw [evaluation_sum_decomposition_weight_system_pairing ψ (hc σ₀.1)]
        refine (sum_le_sum fun i _ => (?_ : _ ≤ m)).trans (by simp)
        cases (σ₀ : Fin n → Bool) i
        exacts [le_max_right _ _, le_max_left _ _]
      _ = _ := by rw [as_product, hu]; simp [add_comm]
  have hF : compatible_family_truncated_gauge_approximation.weighted_sum_const B (indexed_mul (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k, compatible_family_truncated_gauge_approximation.weighted_sum_const B (U k) := by
    funext z w x
    simp only [compatible_family_truncated_gauge_approximation.weighted_sum_const, Finset.sum_apply, U]
    rw [Fintype.sum_fiberwise ones_matrix fun σ => t σ x]
    simp only [t, indexed_mul]
    exact (prod_congr rfl fun i _ => by simp [Fintype.sum_bool]).trans
      (Fintype.prod_sum fun i c => cond c S T fun v => x v i)
  have := sum_beta_bound ψ hG _ y hk (by rw [← hF]; exact embedding_nonzero_iff.2 (tensor_product_nonzero_entropy_decomposition_determinant fun _ => h))
  rw [← hF, evaluation_sum_decomposition_weight_system_pairing ψ fun _ => h] at this
  simp at this
  push_cast [one_mul]
  nlinarith

theorem exists_optimal_potential (hG : 0 < G) : ∃ F : valuation_class_entropy_decomposition_determinant_3 P, ψ.entropy_compatibility F id id :=
  ⟨{ val := fun x => ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B x.T) x.y
     zero := ψ.zero
     mono := fun _ _ _ h _ => val_monotone_under_morphism ψ (structure_dominance_transitive_closure.loc_marginal_transfer h)
     mul := fun _ _ y hS hT => evaluation_additivity_on_sum ψ hS hT y
     push := fun h _ y hT => ψ.push h y (embedding_nonzero_iff.2 hT)
     add := fun _ _ => evaluation_subadditivity_2 ψ hG
     main_conclusion_from_eleven_hypotheses_integral_section_main := ψ.main_conclusion_from_eleven_hypotheses_integral_section_main }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem product_decomposition_over_index (T : compatible_family_truncated_gauge_approximation B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.nat_poly_bound_growth_bound_predicates (m * ν)).loc_product_form_transfer u' θ' x =
        ∏ s, (T.nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  set e := @finProdFinEquiv m ν
  refine ⟨fun b z k => u (e.symm k).1 b (fun i => z (e ((e.symm k).1, i))) (e.symm k).2,
    fun b z => ∏ s, θ s b fun i => z (e (s, i)), fun b z => ?_, fun x => ?_⟩
  · exact prod_induction _ (fun a => a = 0 ∨ a = 1) (fun a b ha hb => by
      rcases ha with rfl | rfl <;> simpa) (.inr rfl) fun s _ => hθ _ _ _
  simp only [compatible_family_truncated_gauge_approximation.loc_product_form_transfer, compatible_family_truncated_gauge_approximation.nat_poly_bound_growth_bound_predicates, Fintype.prod_sum]
  refine Fintype.sum_equiv ⟨fun z s b i => z b (e (s, i)),
    fun z b k => z (e.symm k).1 b (e.symm k).2,
    fun z => by simp, fun z => by simp⟩ _ _ fun z => ?_
  rw [prod_mul_distrib]
  congr 1
  · exact prod_comm
  · rw [← e.prod_comp, ← univ_product_univ, prod_product]
    simp

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
