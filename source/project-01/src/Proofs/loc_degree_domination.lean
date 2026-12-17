module

public import Proofs.prop_indicator_products

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
variable {A B : Type}

def Loc (e e' : weighted_family A) : Prop :=
  ∃ K ∈ kernel_submonoid e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.step_integral x ≤ e'.step_integral x'

def auxiliary_data_spectral_sl2_analytic (e : weighted_family A) (e' : weighted_family B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem iff_degree_and_Loc {e e' : weighted_family A} : e.matrix_reduction_relation e' ↔ e.auxiliary_data_spectral_sl2_analytic e' ∧ e.Loc e' :=
  and_congr_right fun _ => kernel_submonoid_transfer_equiv e.T e'.T fun x x' => e.step_integral x ≤ e'.step_integral x'

theorem Loc.mapped_sub {e e' : weighted_family A} (h : e.Loc e') (h' : e.auxiliary_data_spectral_sl2_analytic e') : e.structure_dominance_transitive_closure e' :=
  Relation.ReflTransGen.single (iff_degree_and_Loc.2 ⟨h', h⟩)

theorem Loc.Loc_criterion_via_factorization {e e' : weighted_family A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l') (f : (∀ l, e.X l) → ℚ)
    (hf : (fun x _ => f x) ∈ kernel_submonoid e.X e'.X e.d e'.d) (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.step_integral x ≤ e'.step_integral (ψ x)) : e.Loc e' := by
  refine ⟨fun x x' => f x * chi_extended (x' = ψ x), kernel_submonoid_mul_closed hf (conjunctive_kernel_mem e'.d (fun l x x' => x' l = ψ x l)
    (fun l _ _ _ _ h h' => by simp only [hψ l _ _ h, h' l rfl]) fun _ _ => funext_iff), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · simp only [hT, mul_assoc, ← mul_sum, sum_indicator_eq_at_indexed_norm_entropy_fiber]
  · obtain ⟨rational_in_zmultiples_implies_zero, hx⟩ := mul_ne_zero_iff.1 h'
    obtain rfl : x' = ψ x := prop_indicator_ne_zero_iff.1 hx
    exact hw ω x (hT ω x ▸ mul_ne_zero rational_in_zmultiples_implies_zero h)

theorem Loc.matrix_property_by_entrywise_induction {e e' : weighted_family A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ) (hT' : ∀ ω x', e'.T ω x' = ∑ p, chi_extended (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ kernel_submonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.step_integral x ≤ e'.step_integral (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h h' => ?_⟩
  · simp only [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), sum_indicator_eq_at_indexed_norm_entropy_fiber]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h)
    obtain rfl := prop_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) h'

theorem Loc.Le_refl (e : weighted_family A) : e.Loc e :=
  Loc.Loc_criterion_via_factorization id (fun l _ _ h => h l rfl) (fun _ => 1) (constant_mem_kernel_submonoid 1) (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem auxiliary_data_spectral_sl2_analytic.Le_refl (e : weighted_family A) : e.auxiliary_data_spectral_sl2_analytic e := fun l => Or.inr ⟨l, rfl⟩

theorem matrix_reduction_relation.Le_refl (e : weighted_family A) : e.matrix_reduction_relation e := iff_degree_and_Loc.2 ⟨auxiliary_data_spectral_sl2_analytic.Le_refl e, Loc.Le_refl e⟩

def linear_map_preserves_reduction (e : weighted_family A) [Fintype A] (q : B → A → ℚ) : weighted_family B := { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.linear_map_preserves_reduction [Fintype A] {e e' : weighted_family A} (h : e.Loc e') (q : B → A → ℚ) : (e.linear_map_preserves_reduction q).Loc (e'.linear_map_preserves_reduction q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β x => ?_, fun β x x' h h' => ?_⟩
  · change ∀ l, e.X l at x
    change ∑ α, q β α * e.T α x = ∑ x' : ∀ l, e'.X l, K x x' * ∑ α, q β α * e'.T α x'
    simp only [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hw α x x' (right_ne_zero_of_mul hα) h'

theorem Loc.reindex_T {e e' : weighted_family A} (h : e.Loc e') (f : B → A) : (e.reindex_T f).Loc (e'.reindex_T f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun β => hT (f β), fun β => hw (f β)⟩

theorem up_adds_constant (e : weighted_family A) (c : ℝ) (x) : (e.up c).step_integral x = e.step_integral x + c := (add_assoc _ _ _).symm

theorem Loc.up {e e' : weighted_family A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h h' => (up_adds_constant e c x).trans_le
    ((add_le_add (hw ω x x' h h') hc).trans_eq (up_adds_constant e' c' x').symm)⟩

theorem Loc.swap_2 {e e' : weighted_family A} (h : e.Loc e') : e.swap_2.Loc e'.swap_2 :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, kernel_submonoid_pullback hK negate_second_coord id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem scale_expectation (e : weighted_family A) (t : ℝ) (x : ∀ l, e.X l) : (e.loc_scale t).step_integral x = t * e.step_integral x := by
  rw [show e.step_integral x = ∑ l, e.wt l (x l) + e.kronecker_delta_index from rfl, mul_add, mul_sum]
  rfl

theorem Loc.loc_scale {e e' : weighted_family A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) : (e.loc_scale t).Loc (e'.loc_scale t) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, kernel_submonoid_pullback hK (t • ·) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, fun ω x x' h h' =>
    (scale_expectation e t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h h') ht).trans_eq (scale_expectation e' t x').symm)⟩

theorem mul_expectation (e : weighted_family A) (f : weighted_family B) (x) :
    (e.mul f).step_integral x = e.step_integral (fun l => x (.inl l)) + f.step_integral fun l => x (.inr l) := by
  refine (congrArg (· + (e.kronecker_delta_index + f.kronecker_delta_index)) (Fintype.sum_sum_type fun l => (e.mul f).wt l (x l))).trans ?_
  exact add_add_add_comm ..

theorem sum_split_sum_type_circuit_complexity_encoding_2 {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)} {_ : Fintype (∀ l, X (.inl l))}
    {_ : Fintype (∀ l, X (.inr l))} (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : weighted_family A} {f f' : weighted_family B} (h : e.Loc e') (h' : f.Loc f') : (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l)) fun l => x' (.inr l),
    kernel_submonoid_mul_closed (kernel_submonoid_pullback hK id _ _ (fun l _ _ h => h (.inl l) rfl) fun l _ _ h => h (.inl l) rfl)
      (kernel_submonoid_pullback hK' id _ _ (fun l _ _ h => h (.inr l) rfl) fun l _ _ h => h (.inr l) rfl), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · exact (congrArg₂ (· * ·) (hT _ _) (hT' _ _)).trans ((sum_split_sum_type_circuit_complexity_encoding_2 (X := (e'.mul f').X) _ _).symm.trans
      (sum_congr rfl fun _ _ => mul_mul_mul_comm ..))
  · rw [mul_expectation, mul_expectation]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h'))
      (hw' _ _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))

theorem pi_expectation {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, weighted_family (A p)) (x) :
    (Sub_prod e).step_integral x = ∑ p, (e p).step_integral fun l => x ⟨p, l⟩ := by
  refine (congrArg (· + ∑ p, (e p).kronecker_delta_index) (Fintype.sum_sigma fun l => (Sub_prod e).wt l (x l))).trans ?_
  exact sum_add_distrib.symm

theorem auxiliary_data_spectral_sl2_analytic.mul {A' B' : Type} {e : weighted_family A} {e' : weighted_family A'} {f : weighted_family B} {f' : weighted_family B'} (h : e.auxiliary_data_spectral_sl2_analytic e') (h' : f.auxiliary_data_spectral_sl2_analytic f') :
    (e.mul f).auxiliary_data_spectral_sl2_analytic (e'.mul f') := by
  rintro (l | l)
  · exact (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  · exact (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem negate_second_coord_zero_is_zero : negate_second_coord 0 = 0 := by
  ext i
  fin_cases i <;> simp [negate_second_coord]

theorem dual_map_involutive (p : grid_pair) : negate_second_coord (negate_second_coord p) = p := by
  ext i
  fin_cases i <;> simp [negate_second_coord]

theorem down_down_id (e : weighted_family A) : e.swap_2.swap_2 = e := by
  simp only [swap_2, dual_map_involutive]

theorem structure_dominance_transitive_closure.lift {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') (Φ : weighted_family A → weighted_family B)
    (hΦ : ∀ e e', e.auxiliary_data_spectral_sl2_analytic e' → e.Loc e' → (Φ e).auxiliary_data_spectral_sl2_analytic (Φ e') ∧ (Φ e).Loc (Φ e')) : (Φ e).structure_dominance_transitive_closure (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ h => iff_degree_and_Loc.2 (hΦ _ _ (iff_degree_and_Loc.1 h).1 (iff_degree_and_Loc.1 h).2)) _ _ h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
