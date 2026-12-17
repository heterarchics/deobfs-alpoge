import Proofs.bounded_integral_element
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField

def main_conjunction_structure (W : Finset ℕ → Prop) (n : ℕ) (b : ℝ) (𝒬 : Finset ℕ) : Prop :=
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ n ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ b ∧ ∀ s ∈ ℱ, W s
namespace main_conjunction_structure
variable {W W' : Finset ℕ → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : Finset ℕ}
theorem one_2 (h : W 𝒬) : main_conjunction_structure W 1 0 𝒬 := ⟨{𝒬}, by simp, by simp, by simpa⟩
theorem integrable_zero_2 (h : ∑ p ∈ 𝒬, Real.log p ≤ b) : main_conjunction_structure W 0 b 𝒬 := ⟨∅, le_rfl, by simpa using h, by simp⟩
theorem mono (h : main_conjunction_structure W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : main_conjunction_structure W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, y.trans f, fun s a => w s (z s a)⟩
theorem add_union_x {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (n : ι → ℕ) (b : ι → ℝ) (index_three : ∀ i, 0 ≤ b i) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → main_conjunction_structure W (n i) (b i) s) : main_conjunction_structure W (∑ i, n i) (∑ i, b i) 𝒬 := by
  classical
  choose F x y z using fun i => show main_conjunction_structure W (n i) (b i) (𝒬.filter (R i)) from (𝒬.filter (R i)).eq_empty_or_nonempty.elim
    (fun e => (integrable_zero_2 (by simpa [e] using index_three i)).mono (fun _ => id) (Nat.zero_le _) le_rfl)
    fun e => o i _ e fun p a => (Finset.mem_filter.1 a).2
  refine ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => x i),
    diophantine_union (fun i p => p ∈ 𝒬.filter (R i) \ (F i).sup id) b _ (fun p a => ?_) fun i s a => (Finset.sum_le_sum_of_subset_of_nonneg a
      fun p _ _ => Real.log_natCast_nonneg p).trans (y i), fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
  obtain ⟨a, c⟩ := Finset.mem_sdiff.1 a
  exact (h p a).imp fun i d => Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨a, d⟩,
    fun e => c (Finset.sup_mono (f := id) (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)) e)⟩
theorem covers_log_bound_uniform_additive {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (index_three : 0 ≤ b) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → main_conjunction_structure W n b s) : main_conjunction_structure W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  simpa using add_union_x R (fun _ => n) (fun _ => b) (fun _ => index_three) h o
theorem inst_or (R : ℕ → Prop) (index_three : 0 ≤ b) (bound_iterated : 0 ≤ b') (o : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ 𝒬 ∧ R p) → ∑ p ∈ s, Real.log p ≤ b)
    (o' : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p ∈ 𝒬 ∧ ¬ R p) → main_conjunction_structure W n b' s) : main_conjunction_structure W n (b + b') 𝒬 := by
  simpa using add_union_x (W := W) (𝒬 := 𝒬) (fun (t : Bool) p => cond t (p ∈ 𝒬 ∧ R p) (p ∈ 𝒬 ∧ ¬ R p)) (cond · 0 n) (cond · b b')
    (Bool.forall_bool.2 ⟨bound_iterated, index_three⟩) (fun p a => (em (R p)).elim (fun r => ⟨true, a, r⟩) fun r => ⟨false, a, r⟩)
    (Bool.forall_bool.2 ⟨o', fun s _ a => integrable_zero_2 (o s a)⟩)
theorem sum_beta_bound (h : main_conjunction_structure W n b 𝒬) {B : ℝ} (e_base_sequence : 0 ≤ B) (w : ∀ s, W s → ∑ p ∈ s, Real.log p ≤ B) :
    ∑ p ∈ 𝒬, Real.log p ≤ b + n * B := by
  obtain ⟨F, x, y, z⟩ := h
  have l := fun {s t : Finset ℕ} (a : s ⊆ t) => Finset.sum_le_sum_of_subset_of_nonneg a fun p _ _ => Real.log_natCast_nonneg p
  have := diophantine_union (ι := Option F) (fun i p => p ∈ i.elim (𝒬 \ F.sup id) (·.1)) (·.elim b fun _ => B) 𝒬 (fun p a => by
      by_cases c : p ∈ F.sup id
      exacts [let ⟨s, d, e⟩ := Finset.mem_sup.1 c; ⟨some ⟨s, d⟩, e⟩, ⟨none, Finset.mem_sdiff.2 ⟨a, c⟩⟩])
    (Option.forall.2 ⟨fun s a => (l a).trans y, fun t s a => (l a).trans (w _ (z _ t.2))⟩)
  simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at this
  exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 x) e_base_sequence))
end main_conjunction_structure

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ) (m₀ m c : ℕ)
def compatible_subring_structure (B : ℕ) (η : ℝ) (y : vec_2 D.n ℝ) (v : sq_matrix D.n ℤ) (s : Finset ℕ) : Prop :=
  ∃ (I : index_data_structure C m) (x : _) (k' : vector_field_and_frame_conditions) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ shift_le_x I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ B ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ B * (η + 1) ∧
    ∀ P', B ≤ P' → Is I P' y' ∧ prime_set_valuation_condition I ζ m₀ c P' x y' v s w
variable {C ζ m₀ m c}
theorem compatible_subring_structure.mono {B B' c' : ℕ} {η : ℝ} {y v s} (h : compatible_subring_structure C ζ m₀ m c B η y v s) (eta_pos : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    compatible_subring_structure C ζ m₀ m c' B' η y v s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q.trans e, ackermann_bound_by_A.trans (by gcongr), fun P p => (iterate_ack_four_le_ack_six P (e.trans p)).imp_right fun g =>
    ⟨g.1, fun l Y Λ bound_iterated k_leq_R_bound card_le_two_pow_T => ?_⟩⟩
  obtain ⟨N, v', d1, d2, d3⟩ := g.2 l Y Λ bound_iterated k_leq_R_bound card_le_two_pow_T
  exact ⟨N, v', d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
abbrev extended_configuration_data (r : ℕ) (E : Type) := Bool ⊕ Bool ⊕ Bool × Fin r ⊕ Fin r ⊕ Finset (Fin r) ⊕ E
def branching_selector {E : Type} (e : extended_configuration_data (C.r 3) E ↪ Fin m) (c₀ : Fin (C.r 3)) (t : Bool) : index_data_structure C m :=
  ⟨e (.inl true), e (.inl false), fun j => e (.inr (.inl j)), fun j c => e (.inr (.inr (.inl (j, c)))),
    fun c => e (.inr (.inr (.inr (.inl c)))), fun T => e (.inr (.inr (.inr (.inr (.inl T))))), c₀, t⟩
theorem coord_change_map {E F : Type} [Zero F] (e : extended_configuration_data (C.r 3) E ↪ Fin m) (c₀ t) (z ω : F) (χ : Bool → F) (u : Bool → Fin (C.r 3) → F)
    (ρ : Fin (C.r 3) → F) (μ : Finset (Fin (C.r 3)) → F) (ε : E → F) : ∃ y : Fin m → F, y (branching_selector e c₀ t).z = z ∧ y (branching_selector e c₀ t).ζ = ω ∧
    (∀ j, y ((branching_selector e c₀ t).χ j) = χ j) ∧ (∀ j c, y ((branching_selector e c₀ t).u j c) = u j c) ∧ (∀ c, y ((branching_selector e c₀ t).ρ c) = ρ c) ∧
    (∀ T, y ((branching_selector e c₀ t).μ T) = μ T) ∧ (∀ a, y (e (.inr (.inr (.inr (.inr (.inr a)))))) = ε a) ∧ ∀ W : F → Prop, W 0 → W z → W ω →
      (∀ j, W (χ j)) → (∀ j c, W (u j c)) → (∀ c, W (ρ c)) → (∀ T, W (μ T)) → (∀ a, W (ε a)) → ∀ i, W (y i) := by
  have h := e.injective.extend_apply (Sum.elim (cond · z ω) (Sum.elim χ (Sum.elim (fun p => u p.1 p.2) (Sum.elim ρ (Sum.elim μ ε))))) 0
  refine ⟨_, h _, h _, fun _ => h _, fun _ _ => h _, fun _ => h _, fun _ => h _, fun _ => h _, fun W w_is_grade_zero w_of_EE_identity w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen h_val_eq_max extended_weight_root_height_bounds_3 weight_two_lt_one_implies_seven_and_six_seven i => ?_⟩
  by_cases c : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := c
    rw [h]
    rcases j with (_ | _) | j | j | j | j | j
    exacts [w_of_WEx_identity, w_of_EE_identity, W_cubed_zero _, W_Ex_zero_if_EE_eigen _ _, h_val_eq_max _, extended_weight_root_height_bounds_3 _, weight_two_lt_one_implies_seven_and_six_seven _]
  · rw [Function.extend_apply' _ _ _ c]; exact w_is_grade_zero
theorem nonzero_element_existence {k y η} (h : C.bounded_growth_embeddings k y η) {c₀} (n0 : C.θ 3 y c₀ ≠ 0) : ∃ s ∈ k, s ≠ 0 ∧ bounded_integral_element_diophantine_approximation_valuation_3 η s ∧ ∀ c, bounded_integral_element_diophantine_approximation_valuation_3 η (s * proportional_entries_from (C.θ 3) c₀ y c) := by
  obtain ⟨-, s, s0, h⟩ := h
  exact ⟨_, (h c₀).1, mul_ne_zero s0 n0, (h c₀).2, fun c => by rw [proportional_entries_from, mul_assoc, mul_div_cancel₀ _ n0]; exact (h c).2⟩

theorem main_conclusion_hypothesis_final : main_alternative_conclusion := by
  intro le_H_plus_one_times_pi sc_implies cls s1 s2 S eval_shift_hom submatrix_2 modular_form_norm_estimates D
  obtain ⟨ζ, m₀, z, submatrix_2⟩ := submatrix_2 D
  choose m c sp using fun t => (show def_family_of_subgroups t by cases t; exacts [s2, s1]) D _ ζ z m₀ (eval_shift_hom D)
  choose e he using fun t => cls D _ ζ z m₀ (m t) (c t) (modular_form_norm_estimates D) submatrix_2
  choose d hd using fun t => ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow (c t)).add (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const 1)).add
    ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow (c t)).mul ((((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow (c t)).mul (matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.pow (c t))).mul matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth).pow (e t)))
  refine ⟨4 * (d false + d true) + 1, fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun subgroup_finiteness_property_base s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((le_H_plus_one_times_pi D U y (almost_complex_lattice_automorphic.L.strong_implies_weak_condition a1)).2.1 N).1 den
  have height_bound_implications : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have p_adic_prime_nonzero := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have eta_pos := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have lie_adjoint_and_bilinear_forms : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := diophantine_union (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (diophantine_triple_conditions (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, valuation_ring_contraction O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ field_data (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ diophantine_triple_conditions (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, ack_monotone_add, n⟩ := sc_implies k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, ack_monotone_add, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr lie_adjoint_and_bilinear_forms hk hq
    have hd := hd t P lie_adjoint_and_bilinear_forms
    have bad_prime_condition : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd bad_prime_condition
    have has_rational_scaling := Nat.mul_le_mul bad_prime_condition bad_prime_condition
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P has_rational_scaling
    have double_submodule_via_product : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos bad_prime_condition (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have matrix_auxiliary_linear_relation_existence : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 bad_prime_condition
    have w_is_grade_zero : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := main_conjunction_structure.sum_beta_bound (W := compatible_subring_structure (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩
        refine ((he t I x k' y' U N _ v r w bound_iterated (le_two_pow_T _ double_submodule_via_product).1 k_leq_R_bound ⟨a1, a2⟩ pr (lie_adjoint_and_bilinear_forms.trans u1) (card_le_two_pow_T.trans double_submodule_via_product)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (le_two_pow_T _ double_submodule_via_product).2).resolve_left fun h => subgroup_finiteness_property_base (bound_monotonicity_diophantine_approximation_valuation_3 h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have g_inverse_lipschitz : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith

end almost_complex_lattice_automorphic.H.U
