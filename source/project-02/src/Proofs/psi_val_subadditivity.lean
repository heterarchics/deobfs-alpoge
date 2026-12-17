module

public import Proofs.valuation_map_decomposition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : entropy_function_axioms P B G)

theorem asymptotic_inequality_implies_le {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C) (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have l1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have q_times_H1_times_exp_le_H1_pi := (tendsto_const_nhds (x := b)).add
    (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (D + 1))).add l1).const_mul C)
  rw [add_zero, mul_zero, add_zero] at q_times_H1_times_exp_le_H1_pi
  refine ge_of_tendsto q_times_H1_times_exp_le_H1_pi (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have h2 := (h n).trans (add_le_add_right (mul_le_mul_of_nonneg_left this hC) _)
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) (zero_lt_one.trans_le hn')
  field_simp

theorem psi_val_additive {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (add_params S T)) y = ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B S) y + ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B T) y := by
  rw [← ψ.mul y (tensor_map_nonzero_iff.2 hS) (tensor_map_nonzero_iff.2 hT)]
  exact valuation_antisymmetric ψ (structure_dominance_transitive_closure.pullback_finite (Equiv.prodPUnit _).symm default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (structure_dominance_transitive_closure.pullback_finite (Equiv.prodPUnit _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem psi_val_finite_sum {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (indexed_mul (X := fun _ => X) T)) y = ∑ i, ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (T i)) y := by
  rw [← tensor_pi_val_sum ψ _ (fun i => tensor_map_nonzero_iff.2 (h i))]
  exact valuation_antisymmetric ψ (structure_dominance_transitive_closure.pullback_finite (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (structure_dominance_transitive_closure.pullback_finite (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def ones_matrix {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem count_trues_injective_up_to_perm {n : ℕ} {σ τ : Fin n → Bool} (h : ones_matrix σ = ones_matrix τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have h1 : Fintype.card {i // τ i = true} = Fintype.card {i // σ i = true} := (congrArg Fin.val h).symm
  have h2 : Fintype.card {i // τ i = false} = Fintype.card {i // σ i = false} := by
    have := Fintype.card_compl_eq_card_compl _ _ h1
    simpa only [Bool.not_eq_true] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (by cases c; exacts [h2, h1]),
    Equiv.ofFiberEquiv_map _⟩

theorem psi_val_subadditive (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (h : S + T ≠ 0) :
    ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (S + T)) y ≤ max (ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B S) y) (ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B T) y) +
      ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (constant_on_finset_indicator (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [ψ.main_conclusion_from_eleven_hypotheses_integral_section_main _ y fun u => isEmptyElim u]
    exact add_nonneg (le_max_of_le_left (nonneg_order_subring ..)) (nonneg_order_subring ..)
  refine asymptotic_inequality_implies_le 1 hG.le fun n => ?_
  let t : (Fin n → Bool) → (∀ v, Fin n → X v) → ℚ := fun σ => indexed_mul (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ β : Bool, cond β S T ≠ 0 := fun β => by cases β <;> assumption
  have expand : good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (indexed_mul (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k : Fin (n + 1), good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (∑ σ : {σ // ones_matrix σ = k}, t σ) := by
    funext z w x
    simp only [Finset.sum_apply, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const, Fintype.sum_fiberwise ones_matrix fun σ => t σ x]
    simp only [t, indexed_mul]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i β => cond β S T fun v => x v i]
    simp
  have h1 := psi_val_finite_sum ψ (T := fun _ : Fin n => S + T) (fun _ => h) y
  have h0 := (tensor_map_nonzero_iff (B := B)).2 (tensor_product_nonzero_entropy_decomposition_determinant (X := fun _ => X) (T := fun _ : Fin n => S + T) fun _ => h)
  rw [expand] at h1 h0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [← h1, one_mul]
  refine (norm_sum_le_sup ψ hG _ y (fun k hk => ?_) h0).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨σ₀⟩ : Nonempty {σ // ones_matrix σ = k} := by
    by_contra kernel_nonzero
    rw [not_nonempty_iff] at kernel_nonzero
    exact hk (by rw [sum_of_isEmpty]; rfl)
  have : Nonempty {σ // ones_matrix σ = k} := ⟨σ₀⟩
  have r1 : ∀ σ : {σ // ones_matrix σ = k}, approximation_data_structure_inner_product_convergence (t σ) (t σ₀) := fun σ => by
    obtain ⟨e, he⟩ := count_trues_injective_up_to_perm (σ.2.trans σ₀.2.symm)
    refine approximation_data_structure_inner_product_convergence.sub' (fun v a i => a (e i)) fun x => ?_
    simp only [t, indexed_mul, ← he]
    exact (e.prod_comp fun i => cond (σ.1 i) S T fun v => x v i).symm
  have r2 : approximation_data_structure_inner_product_convergence (constant_on_finset_indicator (A := {σ // ones_matrix σ = k}) (univ : Finset V)) (power_2 n (constant_on_finset_indicator (A := Bool) univ)) :=
    (card_mono_eq _ (Fintype.card_subtype_le _)).residue_map_abbrev.trans (fin_arrow_eq univ n).2.residue_map_abbrev
  refine (valuation_monotone_under_relation ψ (structure_dominance_transitive_closure.equivalence_of_scalar (approximation_data_structure_inner_product_convergence.growth_bound_finset_sum r1))).trans ?_
  rw [psi_val_additive ψ (basis_element_nonzero_entropy_decomposition_determinant _) (tensor_product_nonzero_entropy_decomposition_determinant fun i => hc _), mul_add, add_comm]
  refine add_le_add ?_ ((valuation_monotone_under_relation ψ (structure_dominance_transitive_closure.equivalence_of_scalar r2)).trans_eq ?_)
  · rw [psi_val_finite_sum ψ fun i => hc _]
    refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    cases σ₀.1 i
    exacts [le_max_right .., le_max_left ..]
  · rw [eq_fin, psi_val_finite_sum ψ fun _ => basis_element_nonzero_entropy_decomposition_determinant _]; simp

theorem exists_optimal_potential (hG : 0 < G) : ∃ F : valuation_class_entropy_decomposition_determinant_2 P, ψ.derivation_extension_property_derivation_valuation_extension F id id :=
  ⟨{ val := fun x => ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B x.T) x.y
     zero := fun y => ψ.zero y
     mono := fun _ _ _ h _ => valuation_monotone_under_relation ψ (structure_dominance_transitive_closure.equivalence_of_scalar h)
     mul := fun _ _ y hS hT => psi_val_additive ψ hS hT y
     push := fun h _ y h0 => ψ.push h y (tensor_map_nonzero_iff.2 h0)
     add := fun _ _ y hS hT h => psi_val_subadditive ψ hG y hS hT h
     main_conclusion_from_eleven_hypotheses_integral_section_main := fun T y h => ψ.main_conclusion_from_eleven_hypotheses_integral_section_main T y h }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem product_decomposition_binary_function (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.power_2 (m * ν)).weighted_sum_eval_weighted_sum_operations u' θ' x =
        ∏ s, (T.power_2 ν).weighted_sum_eval_weighted_sum_operations (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  classical
  refine ⟨fun b z k => u (finProdFinEquiv.symm k).1 b (fun i => z (finProdFinEquiv ((finProdFinEquiv.symm k).1, i)))
    (finProdFinEquiv.symm k).2, fun b z => ∏ s, θ s b fun i => z (finProdFinEquiv (s, i)), fun b z => ?_,
    fun x => ?_⟩
  · by_cases h : ∀ s, θ s b (fun i => z (finProdFinEquiv (s, i))) = 1
    · exact Or.inr (prod_eq_one fun s _ => h s)
    · obtain ⟨s, hs⟩ := not_forall.1 h
      exact Or.inl (prod_eq_zero (mem_univ s) ((hθ ..).resolve_right hs))
  · let e : (B → Fin (m * ν) → Z) ≃ (Fin m → B → Fin ν → Z) :=
      { toFun := fun z s b i => z b (finProdFinEquiv (s, i))
        invFun := fun z b k => z (finProdFinEquiv.symm k).1 b (finProdFinEquiv.symm k).2
        left_inv := fun z => by funext b k; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun z => by funext s b i; simp only [Equiv.symm_apply_apply] }
    simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations, good_tuple_structure_truncated_gauge_approximation.power_2]
    rw [prod_univ_sum, Fintype.piFinset_univ, ← e.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, prod_comm (s := (univ : Finset B)), ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
