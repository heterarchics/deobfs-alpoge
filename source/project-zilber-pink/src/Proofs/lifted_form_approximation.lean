module

public import Proofs.mean_width_properties

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι]
  [DecidableEq ι]

def product_over_indexed_family (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def lift_sigma_to_pair {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) :
    ℚ :=
  singletons_iInf (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem lift_sigma_pair_simp (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι)
    (x : ∀ s, Fin n → X s) : lift_sigma_to_pair B (fun s k => ⟨w k, x s k⟩) = B w x :=
  sigma_weighted_sum_at_constant B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem sigma_decompose_or_vanishing (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, lift_sigma_to_pair B z = 0) ∧
        ∀ a : ι → (∀ s, X s) → ℚ, nat_poly_bound_growth_bound_predicates n (singletons_iInf (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => ?_, fun a => ?_⟩ <;> by_contra h <;> apply hz
  · obtain ⟨w, x, e⟩ := nonzero_sigma_weighted_sum_is_constant h
    simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq] at e
    exact ⟨w, x, funext fun s => funext fun k => Sigma.ext ((e s).1 k) (heq_of_eq ((e s).2 k))⟩
  · choose w x e using fun k => nonzero_sigma_weighted_sum_is_constant (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (e k) s⟩

omit [∀ s, Fintype (X s)] in
theorem lifted_form_eval_on_pair (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    nat_poly_bound_growth_bound_predicates n (singletons_iInf (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = product_over_indexed_family a w x :=
  prod_congr rfl fun k _ => sigma_weighted_sum_at_constant a (w k) fun s => x s k

omit [Nonempty P] in
theorem flat_val_bound_lifted {Q : Type} (F : valuation_class_entropy_decomposition_determinant_3 Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ)
    (p : P → Q) {s : ℝ} (hB : ∀ w, B w ≠ 0 → F.val (approx_of_leq_R (B w) p) ≤ s) (h0 : lift_sigma_to_pair B ≠ 0) :
    F.val (approx_of_leq_R (lift_sigma_to_pair B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := not_lt.1 fun hs => h0 (funext fun z => by
    simp [lift_sigma_to_pair, singletons_iInf, fun w => not_ne_iff.1 fun hw => hs.not_ge ((F.s_nonneg _).trans (hB w hw))])
  have hr : approximation_data_structure_inner_product_convergence (lift_sigma_to_pair B) (singletons_iInf B) :=
    approximation_data_structure_inner_product_convergence.sub' (fun s z => ⟨fun k => (z k).1, fun k => (z k).2⟩) fun _ => rfl
  refine (F.lift_zmod_equidistribution_approximation hr p).trans ((F.unit_submodule_bound _ p hs fun w => ?_).trans_eq ?_)
  · exact (eq_or_ne (B w) 0).elim (fun hw => by rw [hw, F.zero]; exact hs) (hB w)
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

def witt_congruence_pair (F : Flat) (p : P → grid_pair) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧
    (B ≠ 0 → F.val (approx_of_leq_R B p) ≤ s)

theorem good_approx_lifted {F : Flat} {p : P → grid_pair} {a : ι → (∀ s, X s) → ℚ}
    {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ} {N : ℚ} {E s : ℝ}
    (h : ∀ w, witt_congruence_pair F p (product_over_indexed_family a w) (B w) N E s) :
    witt_congruence_pair F p (nat_poly_bound_growth_bound_predicates n (singletons_iInf (X := fun _ => X) a)) (lift_sigma_to_pair B) N E
      (s + Flat.eval_subst_valuation p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => Integral.singletons_iInf (fun w => (h w).1) _, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · rcases sigma_decompose_or_vanishing z with ⟨w, x, rfl⟩ | h0
    · rw [lift_sigma_pair_simp]; exact (h w).2.1 x
    · simp [h0.1 B, Real.exp_nonneg]
  · rcases sigma_decompose_or_vanishing z with ⟨w, x, rfl⟩ | h0
    · rw [lifted_form_eval_on_pair, lift_sigma_pair_simp]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [h0.1 B, h0.2 a]⟩
  · rw [← F.flat_mean_sup_projection_equals_g p]; exact flat_val_bound_lifted F.tovaluation_class_entropy_decomposition_determinant_3 B p (fun w => (h w).2.2.2) h0

theorem flat_density_bound {F : Flat} (hF : F.diophantine_approximation_main_3) (p : P → grid_pair) (a : ι → (∀ s, X s) → ℚ) {t : ℝ}
    (ht : 0 ≤ t) (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (box_extension_bound : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι,
      ∃ B, witt_congruence_pair F p (product_over_indexed_family a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (infimum_related_value : ∀ n > 0, ∀ (w : Fin n → ι) z,
      |(product_over_indexed_family a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.flat_diophantine_approximation_condition (approx_of_leq_R (singletons_iInf (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.eval_subst_valuation p * Real.log (Fintype.card ι))) H c := by
  choose! B hB using box_extension_bound
  refine ((eventually_gt_atTop 0).mono fun m hm => ?_).frequently
  refine ⟨b m, fun ℓ => lift_sigma_to_pair (B m ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · have h := good_approx_lifted (hB m hm ℓ hℓ)
    exact ⟨h.1, h.2.1, h.2.2.1, fun h0 => (hF (approx_of_leq_R (lift_sigma_to_pair (B m ℓ)) p) t ht).trans_le
      ((mul_le_mul_of_nonneg_left (h.2.2.2 h0) ht).trans_eq (by ring))⟩
  · rcases sigma_decompose_or_vanishing z with ⟨w, x, rfl⟩ | h0
    · simp only [approx_of_leq_R, lifted_form_eval_on_pair]; exact infimum_related_value m hm w x
    · simp only [approx_of_leq_R, h0.2 a, Rat.cast_zero, abs_zero, zero_mul]
      exact prod_nonneg fun _ _ => by positivity

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
