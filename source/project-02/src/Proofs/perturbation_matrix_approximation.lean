import Proofs.kappa_component_bounds
import Proofs.valuation_power_bound

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

def perturbation_property_basic : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s N g ν : ℕ) (b : Fin s → dual_algebraic_closure_Q)
  (l : FinitePlace F) (W : Finset ℕ) (G : ∀ w, Fin (dim g w) → K), frame_branch_points_bound C X b N → genus_2 dual_algebraic_closure_Q K = g → 2 ≤ g →
  (∀ w ∈ W, 2 ≤ w) → l N.factorial = 1 → good_generators_condition C X g l ν G → ∀ v β, weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → good_function_structure_probabilistic_independence_bounds β X b W G ν

def perturbation_property_matrix_approximation : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s g ν : ℕ) (b : Fin s → dual_algebraic_closure_Q)
  (l : FinitePlace F) (W : Finset ℕ) (e G : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue dual_algebraic_closure_Q ℝ) (t κ : ℝ),
  tower_solution X b → genus_2 dual_algebraic_closure_Q K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → (∀ w ∈ W, ∀ j, C.is_fixed F (e w j)) →
  (∀ w ∈ W, ∀ j, C.is_fixed F (G w j)) → (∀ v β, weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → good_function_structure_probabilistic_independence_bounds β X b W G ν) → IsNonarchimedean v₀ → 0 < t →
  (∀ a : F, v₀ (up a) = l a ^ t) → (∀ w ∈ W, witt_congruence_pair v₀ X b w (e w) (t * κ)) →
  ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧
    ∀ (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (ρ : F), l ρ < 1 →
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) * Real.exp κ ≤ l ρ) → (∀ w ∈ W, (c w).det ≠ 0) ∧
        (∀ v β, weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → good_function_structure_probabilistic_independence_bounds β X b W (map_4 e c) ν) ∧ ∀ v, weighted_homogeneous_support_condition v l → ∀ w ∈ W,
          ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) dual_algebraic_closure_Q,
            (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, map_4 e c w i = G w i + ∑ j, A i j • G w j

section

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {v : AbsoluteValue dual_algebraic_closure_Q ℝ} (frame_derivative_formula : IsNonarchimedean v) {N : ℕ}
  {e e' : Fin N → K} {t t' : ℕ → ℝ} {X : Frame dual_algebraic_closure_Q K} {s : ℕ} {b : Fin s → dual_algebraic_closure_Q}

include frame_derivative_formula

theorem norm_sum_le_sup {ι : Type} (s : Finset ι) (a : ι → dual_algebraic_closure_Q) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (a i) ≤ t) :
    v (∑ i ∈ s, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (frame_derivative_formula a b).trans (max_le ha hb)) (by simpa) h

theorem bounded_linear_combination_main_approximation_theorem {r : ℕ} (c : Fin r → dual_algebraic_closure_Q) {ψ : K} {φ : Fin r → K} (h₀ : scheme_height_bounds.represents v e N t ψ)
    (h : ∀ i, scheme_height_bounds.represents v e N t' (φ i)) (hc : ∀ i j, v (c i) * t' j ≤ t j) : scheme_height_bounds.represents v e N t (ψ + ∑ i, c i • φ i) := by
  choose a h1 h2 using h
  obtain ⟨a₀, rfl, h3⟩ := h₀
  refine ⟨fun j => a₀ j + ∑ i, c i * a i j, ?_, fun j hj => (frame_derivative_formula _ _).trans (max_le (h3 j hj)
    (norm_sum_le_sup frame_derivative_formula _ _ ((v.nonneg _).trans (h3 j hj)) fun i _ => ?_))⟩
  · simp only [h1, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (h2 i j hj) (v.nonneg _)).trans (hc i j)

theorem basis_change_bounded_transfer {w ν : ℕ} (li : LinearIndependent dual_algebraic_closure_Q e) (n1 : witt_congruence_pair v X b w e 0) (shift_two_2 : witt_congruence_pair v X b w e' 0)
    {A : Matrix (Fin N) (Fin N) dual_algebraic_closure_Q} (he : ∀ i, e' i = e i + ∑ j, A i j • e j) (ht : ∀ j, t j ≤ 1)
    (hA : ∀ i j, v (A i j) ≤ t j) (h_norm_sq_nonneg : ∀ j < ν, t j ≤ t' j) {φ : K} (h : scheme_height_bounds.represents v e N t φ) : scheme_height_bounds.represents v e' ν t' φ := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', h'⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1
    (show ∑ j, c j • e j ∈ Submodule.span dual_algebraic_closure_Q (.range e') by
      rw [shift_two_2.1, ← n1.1]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have int : ∀ i, v (c' i) ≤ 1 := fun i => by
    have a1 := (shift_two_2.2 c').1
    have a2 := (n1.2 c).2
    rw [Real.exp_zero, one_mul] at a1 a2
    rw [h'] at a1
    exact (le_ciSup (Finite.bddAbove_range fun i => v (c' i)) i).trans (a1.trans (a2.trans
      (Real.iSup_le (fun j => (hc j j.2).trans (ht j)) zero_le_one)))
  have eq : ∀ j, c' j + ∑ i, c' i * A i j = c j := Fintype.linearIndependent_iffₛ.1 li _ _ (by
    rw [← h']
    simp only [he, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm])
  refine ⟨c', h'.symm, fun j hj => le_trans ?_ (h_norm_sq_nonneg j hj)⟩
  rw [eq_sub_of_add_eq (eq j), sub_eq_add_neg]
  refine (frame_derivative_formula _ _).trans (max_le (hc j j.2) ?_)
  rw [v.map_neg]
  refine norm_sum_le_sup frame_derivative_formula _ _ ((v.nonneg _).trans (hc j j.2)) fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (int i)).trans (hA i j)

theorem perturbation_matrix_substitution {g n₀ n₁ ν T : ℕ} {G G' : ∀ w, Fin (dim g w) → K} {q : dual_algebraic_closure_Q} {m : ℕ → ℕ} (hq : v q ≤ 1)
    (hm : ∀ j, m j ≤ T + 1) (li : LinearIndependent dual_algebraic_closure_Q (G (2 * n₀ + n₁ + 1)))
    (n1 : witt_congruence_pair v X b (2 * n₀ + n₁ + 1) (G (2 * n₀ + n₁ + 1)) 0)
    (shift_two_2 : witt_congruence_pair v X b (2 * n₀ + n₁ + 1) (G' (2 * n₀ + n₁ + 1)) 0)
    (hA : ∀ w ∈ weight_set n₀ n₁, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) dual_algebraic_closure_Q,
      (∀ i j, v (A i j) ≤ v q ^ (T + 1)) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j)
    (h : commutator_square_condition v X n₀ n₁ G q ν m) : section_data v X n₀ n₁ G' q ν m 0 := by
  have q0 := v.nonneg q
  have q_bracket_bound : ∀ k, v q ^ k ≤ 1 := fun k => pow_le_one₀ q0 hq
  have pm_identity : v q ^ (T + 1) ≤ v q := by simpa using pow_le_pow_of_le_one q0 hq (Nat.le_add_left 1 T)
  have lin : ∀ w ∈ weight_set n₀ n₁, ∀ (t t' : ℕ → ℝ) (f : K →ₗ[dual_algebraic_closure_Q] K) i, (∀ j, 0 ≤ t' j ∧ v q ^ (T + 1) * t' j ≤ t j) →
      scheme_height_bounds.represents v (G (2 * n₀ + n₁ + 1)) _ t (f (G w i)) → (∀ j, scheme_height_bounds.represents v (G (2 * n₀ + n₁ + 1)) _ t' (f (G w j))) →
        scheme_height_bounds.represents v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) t (f (G' w i)) := fun w hw t t' f i ht h1 h2 => by
    obtain ⟨A, a1, a2⟩ := hA w hw
    simp only [a2, map_add, map_sum, map_smul]
    exact bounded_linear_combination_main_approximation_theorem frame_derivative_formula _ h1 h2 fun k j => (mul_le_mul_of_nonneg_right (a1 i k) (ht j).1).trans (ht j).2
  have eqv_preserves_nonpositivity := fun w hw (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) f i h =>
    lin w hw t t f i (fun j => ⟨ht j, mul_le_of_le_one_left (ht j) (q_bracket_bound _)⟩) (h i) h
  obtain ⟨A, a1, a2⟩ := hA (2 * n₀ + n₁ + 1) (by simp [weight_set])
  refine ⟨fun i i' l => ?_, fun i l hi => ?_⟩
  · have t0 : ∀ j, 0 ≤ if j < ν then v q ^ m j else 1 := fun j => by split_ifs <;> positivity
    refine basis_change_bounded_transfer frame_derivative_formula li n1 shift_two_2 a2 (t := fun j => if j < ν then v q ^ m j else 1)
      (fun j => by split_ifs <;> simp [q_bracket_bound]) (fun i j => (a1 i j).trans ?_) (fun j hj => by simp [hj]) ?_
    · split_ifs
      exacts [pow_le_pow_of_le_one q0 hq (hm j), q_bracket_bound _]
    refine eqv_preserves_nonpositivity n₁ (by simp [weight_set]) _ t0 (.mulLeft dual_algebraic_closure_Q _) l fun l => ?_
    refine eqv_preserves_nonpositivity n₀ (by simp [weight_set]) _ t0 (.mulRight dual_algebraic_closure_Q (G n₁ l) ∘ₗ
      (.mulLeft dual_algebraic_closure_Q (G' n₀ i) ∘ₗ X.D - .mulRight dual_algebraic_closure_Q (X.D (G' n₀ i)))) i' fun i' => ?_
    exact eqv_preserves_nonpositivity n₀ (by simp [weight_set]) _ t0 (.mulRight dual_algebraic_closure_Q (G n₁ l) ∘ₗ
      (.mulRight dual_algebraic_closure_Q (X.D (G n₀ i')) - .mulLeft dual_algebraic_closure_Q (G n₀ i') ∘ₗ X.D)) i fun i => h.wr i i' l
  · have t1 : ∀ (p : Prop) [Decidable p], v q ≤ (if p then v q else 1) ∧ (if p then v q else 1) ≤ 1 := fun p _ => by
      split_ifs <;> simp [hq]
    refine basis_change_bounded_transfer frame_derivative_formula li n1 shift_two_2 a2 (t := fun j => if ν ≤ i ∧ j < ν then v q else 1) (fun j => (t1 _).2)
      (fun i j => (a1 i j).trans (pm_identity.trans (t1 _).1)) (fun j hj => by simp [hi, hj]) ?_
    refine eqv_preserves_nonpositivity _ (by simp [weight_set]) _ (fun j => q0.trans (t1 _).1) (.mulLeft dual_algebraic_closure_Q _) l fun l => ?_
    exact lin 2 (by simp [weight_set]) _ (fun _ => 1) (.mulRight dual_algebraic_closure_Q (G _ l)) i
      (fun j => ⟨zero_le_one, (mul_one _).trans_le (pm_identity.trans (t1 _).1)⟩) (h.sq i l)
      fun i => (h.sq i l).imp fun c h => ⟨h.1, fun j hj => (h.2 j hj).trans (t1 _).2⟩

end

theorem basic_perturbation_from_hypotheses (hPL : main_hypotheses_bundle_main_approximation_theorem) (h_norm_bound_4 : bundled_prop_structure_with_evaluation_and_reduction) (h_finrank_le_s : valuation_subring_membership_and_decay) (h_bound_65 : finiteness_of_valuation_subring_set) (hW : frame_span_condition) (hO : main_approximation_property_main_approximation_theorem) :
    perturbation_property_basic := by
  intro F K _ _ _ _ _ _ n C X s N g ν b l W G hP hgen hg inv_decomp_hypotheses h_mem_cast ⟨T, h1, h2⟩ v β hA frame_derivative_formula
  obtain ⟨P⟩ := hPL.prime_count_in_range F
  have total_coeff_degree : degree_2 X ≤ N := by have := hP.le; omega
  have h_beta_bound : ∀ x, v x = (β x : ℝ) := fun x => congrFun frame_derivative_formula x
  have h_weight_cond_2 : v (N.factorial : dual_algebraic_closure_Q) = 1 := hA.val_eq_one_of_val_eq_one h_mem_cast
  have h_mem_norm : β (N.factorial : dual_algebraic_closure_Q) = 1 := by
    have := h_weight_cond_2; rw [h_beta_bound] at this; exact_mod_cast this
  have hvp : v (P.p l : dual_algebraic_closure_Q) < 1 := hA.val_lt_one_of_val_lt_one (P.lt l)
  have h_integral_point : β (P.p l : dual_algebraic_closure_Q) < 1 := by
    have := hvp; rw [h_beta_bound] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.entry_le_one a)
  have affine_ratio_map : ∀ c, ∀ ρ > 0, ∀ μ, local_data_structure_discriminant_height_main β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.is_fixed F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap dual_algebraic_closure_Q K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := h_finrank_le_s K X s b hP.branch v β N frame_derivative_formula total_coeff_degree c ρ hρ μ hD
    obtain ⟨θ, h_siegel_exists, coeff_mul_hull, h_cb_witness, h_eventually_4⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, h_siegel_exists, ?_, fun w hw j => h_cb_witness w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 coeff_mul_hull
      rwa [h_weight_cond_2, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := h_eventually_4 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [h_weight_cond_2, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have exists_lift_with_decomposition := inv_decomp_hypotheses w hw
    rw [← frame_derivative_formula]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) frame_derivative_formula total_coeff_degree h_weight_cond_2 hp0 hvp (by omega)
      (((h_norm_bound_4 K X).1 g w hgen hg exists_lift_with_decomposition).2 _ (h1 w exists_lift_with_decomposition).1) (h1 w exists_lift_with_decomposition).1 (fun j c ρ hρ μ hD => ?_) (hCA w exists_lift_with_decomposition)
    obtain ⟨θ, h_siegel_exists, h_theta_le_bound, h_cb_witness, -⟩ := affine_ratio_map c ρ hρ μ hD
    exact valuation_power_bound.low h_siegel_exists hρ h_theta_le_bound (h_cb_witness w exists_lift_with_decomposition j)
  · obtain ⟨θ, h_siegel_exists, h_theta_le_bound, h_cb_witness, -⟩ := affine_ratio_map c ρ hρ μ hD
    exact valuation_power_bound.low h_siegel_exists hρ h_theta_le_bound (h_cb_witness w (inv_decomp_hypotheses w hw) j)
  · have hR := h_bound_65 F K n C X s N b β (P.p l) T i hP hp0 h_integral_point
    refine ⟨hR.toFinset, fun ρ hρ rho_negative μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.is_fixed F φ} ∉ T := fun h => rho_negative (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, h_siegel_exists, h_theta_le_bound, h_cb_witness, h_eventually_4⟩ := affine_ratio_map (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := h_eventually_4 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have exists_lift_with_decomposition := inv_decomp_hypotheses w hw
    obtain ⟨a, ha⟩ := h3 w exists_lift_with_decomposition j
    obtain ⟨a', ha'⟩ := h3 w exists_lift_with_decomposition j'
    exact hW K X s b hP.branch β N w total_coeff_degree h_mem_norm (b i) ρ hρ μ hD θ (G w j) (G w j') a a' h_siegel_exists h_theta_le_bound
      (h_cb_witness w exists_lift_with_decomposition j) (h_cb_witness w exists_lift_with_decomposition j') ha ha'

theorem matrix_perturbation_from_hypotheses (T : Val.entropy_admissibility) (hR : scalar_compatibility_main_approximation_theorem) (hF : bundled_prop_structure_with_evaluation_and_reduction) (hM : perturbation_stability_main_approximation_theorem) : perturbation_property_matrix_approximation := by
  intro F K _ _ _ _ _ _ n C X s g ν b l W e G v₀ t κ hP hg h2 hW distributivity_eq he forcing_extension_product G2 frame_derivative_formula ht v_eval_ratio_eq hn
  have a₀ : weighted_homogeneous_support_condition v₀ l := ⟨frame_derivative_formula, t, ht, v_eval_ratio_eq⟩
  obtain ⟨β₀, hβ₀⟩ := T.entropy_admissibility_2 dual_algebraic_closure_Q v₀ (nonarchimedean_absval_nat_le_one frame_derivative_formula)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → witt_congruence_pair v₀ X b w f δ →
      witt_congruence_pair v₀ X b w f' δ' → (∀ j, C.is_fixed F (f j)) → (∀ j, C.is_fixed F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 shift_two_2 r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1
        (show f' i ∈ Submodule.span dual_algebraic_closure_Q (.range f) by rw [n1.1, ← shift_two_2.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have exponential_size_bound := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have product_le_exponential := (shift_two_2.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → dual_algebraic_closure_Q) j • f' j = f' i by simp [Pi.single_apply]] at product_le_exponential
      rw [ha] at exponential_size_bound
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← v_eval_ratio_eq, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact exponential_size_bound.trans (mul_le_mul_of_nonneg_left (product_le_exponential.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (abs_val_single_le_one v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have norm_squared_bound : ∀ w ∈ W, witt_congruence_pair v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).of_target w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (norm_squared_bound w hw) (he w hw) (forcing_extension_product w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c ρ hρ hc => ?_⟩
  have mat : ∀ v, weighted_homogeneous_support_condition v l → ∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) dual_algebraic_closure_Q,
      (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, map_4 e c w i = G w i + ∑ j, A i j • G w j := fun v frame_derivative_formula w hw => by
    obtain ⟨c', exponential_size_bound, product_le_exponential⟩ := co w hw _ _ 0 _ (zero_add _) (norm_squared_bound w hw) (hn w hw) (forcing_extension_product w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => norm_sum_le_sup frame_derivative_formula.1 _ _ (v.nonneg _) fun j _ => ?_,
      fun i => ?_⟩
    · rw [frame_derivative_formula.instance_size_le_iff, map_mul]
      exact (mul_le_mul_of_nonneg_left (exponential_size_bound j k) (apply_nonneg _ _)).trans (hc w hw i j)
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← product_le_exponential]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  have good : ∀ v β, weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → good_function_structure_probabilistic_independence_bounds β X b W (map_4 e c) ν := fun v β frame_derivative_formula hβ =>
    hM K X s b hP β W g ν G _ distributivity_eq (G2 v β frame_derivative_formula hβ) fun w hw => (mat v frame_derivative_formula w hw).imp fun A h => ⟨fun i j => by
      have := (h.1 i j).trans_lt ((frame_derivative_formula.uniformizer_valuation_lt_one ρ).2 hρ)
      rw [hβ] at this
      exact_mod_cast this, h.2⟩
  refine ⟨fun w hw h => ?_, good, mat⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F dual_algebraic_closure_Q)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).of_target w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
