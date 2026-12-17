module

public import Proofs.prop_indicator_fiber

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
variable {A B : Type}

def Loc (e e' : weighted_family A) : Prop :=
  ∃ K ∈ kernel_submonoid e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.step_integral x ≤ e'.step_integral x'

def partial_hypotheses_bundle (e : weighted_family A) (e' : weighted_family B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem step_membership_below {e e' : weighted_family A} : e.matrix_reduction_relation e' ↔ e.partial_hypotheses_bundle e' ∧ e.Loc e' :=
  and_congr Iff.rfl (kernel_transfer_property e.T e'.T fun x x' => e.step_integral x ≤ e'.step_integral x')

theorem Loc.g_S_bound {e e' : weighted_family A} (h : e.Loc e') (h' : e.partial_hypotheses_bundle e') : e.structure_dominance_transitive_closure e' :=
  .single (step_membership_below.2 ⟨h', h⟩)

theorem Loc.loc_criterion_via_map_and_valuation {e e' : weighted_family A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l')
    (f : (∀ l, e.X l) → ℚ) (hf : (fun x _ => f x) ∈ kernel_submonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.step_integral x ≤ e'.step_integral (ψ x)) : e.Loc e' := by
  have hc : (fun x x' => Z_F_family (x' = ψ x)) ∈ kernel_submonoid e.X e'.X e.d e'.d :=
    kernel_contains_indicator_of_intersection e'.d (fun l x x' => x' l = ψ x l)
      (fun l _ _ _ _ h h' => by dsimp only; rw [h' l rfl, hψ l _ _ h]) fun _ _ => funext_iff
  refine ⟨_, kernel_closed_under_multiplication hf hc, fun ω x => ?_, fun ω x x' _ hK => ?_⟩
  · rw [hT, ← sum_indicator_singleton_right (ψ x) fun x' => f x * e'.T ω x']
    exact sum_congr rfl fun _ _ => by ring
  · obtain rfl := indicator_nonzero_iff.1 (right_ne_zero_of_mul hK)
    exact hw ω x (hT ω x ▸ mul_ne_zero (left_ne_zero_of_mul hK) ‹_›)

theorem Loc.matrix_property_by_entrywise_induction {e e' : weighted_family A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ)
    (hT' : ∀ ω x', e'.T ω x' = ∑ p, Z_F_family (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ kernel_submonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.step_integral x ≤ e'.step_integral (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · simp_rw [hT, hT', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_indicator_singleton_right (n ω p) fun x' => K x x' * c ω p]
    exact sum_congr rfl fun _ _ => by ring
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h0)
    obtain rfl := indicator_nonzero_iff.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) hK0

theorem Loc.identity_2 (e : weighted_family A) : e.Loc e :=
  Loc.loc_criterion_via_map_and_valuation id (fun l' _ _ h => h l' rfl) (fun _ => 1) (constant_mem_kernel_submonoid 1)
    (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem partial_hypotheses_bundle.identity_2 (e : weighted_family A) : e.partial_hypotheses_bundle e := fun l => .inr ⟨l, rfl⟩

theorem matrix_reduction_relation.identity_2 (e : weighted_family A) : e.matrix_reduction_relation e := step_membership_below.2 ⟨partial_hypotheses_bundle.identity_2 e, Loc.identity_2 e⟩

def linear_combination_of_evaluations (e : weighted_family A) [Fintype A] (q : B → A → ℚ) : weighted_family B :=
  { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.linear_combination_of_evaluations [Fintype A] {e e' : weighted_family A} (h : e.Loc e') (q : B → A → ℚ) :
    (e.linear_combination_of_evaluations q).Loc (e'.linear_combination_of_evaluations q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β (x : ∀ l, e.X l) => ?_, fun β x x' h0 hK0 => ?_⟩
  · show ∑ α, q β α * e.T α x = ∑ x', K x x' * ∑ α, q β α * e'.T α x'
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact hw α x x' (right_ne_zero_of_mul hα) hK0

theorem Loc.preimage_2 {e e' : weighted_family A} (h : e.Loc e') (f : B → A) : (e.preimage_2 f).Loc (e'.preimage_2 f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun b => hT (f b), fun b => hw (f b)⟩

theorem valuation_of_shifted_locus (e : weighted_family A) (c : ℝ) (x) : (e.up c).step_integral x = e.step_integral x + c :=
  (add_assoc _ _ _).symm

theorem Loc.up {e e' : weighted_family A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') :
    (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h0 hK0 => by
    rw [valuation_of_shifted_locus, valuation_of_shifted_locus]; exact add_le_add (hw ω x x' h0 hK0) hc⟩

theorem Loc.swap_parity_below_bound {e e' : weighted_family A} (h : e.Loc e') : e.swap_parity_below_bound.Loc e'.swap_parity_below_bound :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, kernel_pullback hK negate_second_coord id id (fun v _ _ h => h v rfl) fun v _ _ h => h v rfl, hT, hw⟩

theorem valuation_of_scaled_locus (e : weighted_family A) (t : ℝ) (x : ∀ l, e.X l) : (e.scaling t).step_integral x = t * e.step_integral x := by
  change ∑ l, t * e.wt l (x l) + t * e.w_is_grade_zero = _
  rw [step_integral, mul_add, mul_sum]

theorem Loc.scaling {e e' : weighted_family A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) :
    (e.scaling t).Loc (e'.scaling t) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, kernel_pullback hK (t • ·) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT,
    fun ω x x' h0 hK0 => by
      exact (valuation_of_scaled_locus e t x).trans_le <|
        (mul_le_mul_of_nonneg_left (hw ω x x' h0 hK0) ht).trans_eq (valuation_of_scaled_locus e' t x').symm⟩

theorem mul_eval_add (e : weighted_family A) (f : weighted_family B) (x) :
    (e.mul f).step_integral x = e.step_integral (fun l => x (.inl l)) + f.step_integral fun l => x (.inr l) := by
  change ∑ l : e.L ⊕ f.L, _ + (e.w_is_grade_zero + f.w_is_grade_zero) = _
  rw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem sum_split_sum_type_circuit_complexity_encoding_2 {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)}
    {_ : Fintype (∀ l, X (.inl l))} {_ : Fintype (∀ l, X (.inr l))}
    (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : weighted_family A} {f f' : weighted_family B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨_, kernel_closed_under_multiplication (kernel_pullback hK id (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inl l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inl l)) (fun v _ _ h => h (Sum.inl v) rfl)
      fun v _ _ h => h (Sum.inl v) rfl) (kernel_pullback hK' id
      (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inr l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inr l))
      (fun v _ _ h => h (Sum.inr v) rfl) fun v _ _ h => h (Sum.inr v) rfl),
    fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · refine (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ?_
    refine (sum_split_sum_type_circuit_complexity_encoding_2 (X := (e'.mul f').X) _ _).symm.trans (sum_congr rfl fun _ _ => ?_)
    change _ = _ * (_ * _); ring
  · refine (mul_eval_add e f x).trans_le (le_of_le_of_eq ?_ (mul_eval_add e' f' x').symm)
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul hK0))
      (hw' _ _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul hK0))

theorem sigma_type_weight_decomposition {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, weighted_family (A p)) (x) :
    (iInf_mem_x e).step_integral x = ∑ p, (e p).step_integral fun l => x ⟨p, l⟩ := by
  change ∑ l : (p : P) × (e p).L, _ + ∑ p, (e p).w_is_grade_zero = _
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem partial_hypotheses_bundle.mul {A' B' : Type} {e : weighted_family A} {e' : weighted_family A'} {f : weighted_family B} {f' : weighted_family B'}
    (h : e.partial_hypotheses_bundle e') (h' : f.partial_hypotheses_bundle f') : (e.mul f).partial_hypotheses_bundle (e'.mul f') := fun
  | .inl l => (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  | .inr l => (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem negate_second_coord_at_zero_is_zero : negate_second_coord 0 = 0 := by
  ext i; fin_cases i <;> simp [negate_second_coord]

theorem involution_is_involutive_equivalence_correlation_flat_eval (p : grid_pair) : negate_second_coord (negate_second_coord p) = p := by
  ext i; fin_cases i <;> simp [negate_second_coord]

theorem involution_is_idempotent (e : weighted_family A) : e.swap_parity_below_bound.swap_parity_below_bound = e := by
  simp [swap_parity_below_bound, involution_is_involutive_equivalence_correlation_flat_eval]

theorem structure_dominance_transitive_closure.lift {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') (Φ : weighted_family A → weighted_family B)
    (hΦ : ∀ e e', e.partial_hypotheses_bundle e' → e.Loc e' → (Φ e).partial_hypotheses_bundle (Φ e') ∧ (Φ e).Loc (Φ e')) :
    (Φ e).structure_dominance_transitive_closure (Φ e') := by
  unfold structure_dominance_transitive_closure at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_membership_below.2 ((step_membership_below.1 hs).elim (hΦ _ _)))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
