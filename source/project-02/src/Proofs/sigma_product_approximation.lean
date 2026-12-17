module

public import Proofs.schmidt_mean_width

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]

def product_over_indexed_family (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def weighted_deriv_monomial_sum {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) : ℚ :=
  singletons_iInf (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem pairing_reindex_identity (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    weighted_deriv_monomial_sum B (fun s k => ⟨w k, x s k⟩) = B w x :=
  dependent_choice_constant_section_eval (W := fun _ s => Fin n → X s) B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem sigma_element_decomposition_dichotomy (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, weighted_deriv_monomial_sum B z = 0) ∧ ∀ a : ι → (∀ s, X s) → ℚ, power_2 n (singletons_iInf (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := dependent_choice_nonzero_implies_constant_section h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => dependent_choice_nonzero_implies_constant_section (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩

omit [∀ s, Fintype (X s)] in
theorem teichmuller_lift_reindex_identity (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    power_2 n (singletons_iInf (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = product_over_indexed_family a w x :=
  prod_congr rfl fun k _ => dependent_choice_constant_section_eval (W := fun _ => X) a (w k) fun s => x s k

omit [Nonempty P] in
theorem flat_val_bound_with_log_correction {Q : Type} (F : valuation_class_entropy_decomposition_determinant_2 Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p : P → Q) {s : ℝ}
    (hB : ∀ w, B w ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant (B w) p) ≤ s) (h0 : weighted_deriv_monomial_sum B ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (weighted_deriv_monomial_sum B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := by
    by_contra hs
    obtain rfl : B = 0 := funext fun w => by_contra fun hw => hs ((F.nonneg_order_subring _).trans (hB w hw))
    exact h0 (funext fun z => by simp [weighted_deriv_monomial_sum, singletons_iInf])
  have h := F.sub_elimination_bound (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw : B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sub' (S := weighted_deriv_monomial_sum B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl

def witt_congruence_pair (F : Flat) (p : P → euclidean_plane) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧ (B ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant B p) ≤ s)

theorem good_approximation_product_step {F : Flat} {p : P → euclidean_plane} {a : ι → (∀ s, X s) → ℚ} {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N : ℚ} {E s : ℝ} (h : ∀ w, witt_congruence_pair F p (product_over_indexed_family a w) (B w) N E s) :
    witt_congruence_pair F p (power_2 n (singletons_iInf (X := fun _ => X) a)) (weighted_deriv_monomial_sum B) N E
      (s + Flat.eval_subst_valuation p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.singletons_iInf (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := sigma_element_decomposition_dichotomy z
    · rw [pairing_reindex_identity]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := sigma_element_decomposition_dichotomy z
    · rw [pairing_reindex_identity, teichmuller_lift_reindex_identity]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.f_g_eq]
    exact flat_val_bound_with_log_correction F.tovaluation_class_entropy_decomposition_determinant_2 B p (fun w => (h w).2.2.2) h0

theorem auxiliary_system_main_bound {F : Flat} (hF : F.diophantine_approximation_main_4) (p : P → euclidean_plane) (a : ι → (∀ s, X s) → ℚ) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (box_extension_bound : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι, ∃ B, witt_congruence_pair F p (product_over_indexed_family a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (infimum_related_value : ∀ n > 0, ∀ (w : Fin n → ι) z, |(product_over_indexed_family a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.flat_diophantine_approximation_condition (mk_valuation_data_entropy_decomposition_determinant (singletons_iInf (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.eval_subst_valuation p * Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using box_extension_bound n hn
  refine ⟨b n, fun ℓ => weighted_deriv_monomial_sum (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := good_approximation_product_step (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (mk_valuation_data_entropy_decomposition_determinant (weighted_deriv_monomial_sum (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := sigma_element_decomposition_dichotomy (X := X) (ι := ι) z
    · exact (teichmuller_lift_reindex_identity a w x).symm ▸ infimum_related_value n hn w x
    · rw [show power_2 n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.special_element_approximation_bounds
