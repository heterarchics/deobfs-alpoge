import Proofs.vanishing_factorization
import Proofs.sublevel_set_conjectures
import Proofs.differential_order_condition
import Proofs.approximation_height_chain
import Proofs.normalized_log_height
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions
open height_chain_conjectures MvPolynomial Module IntermediateField Filter reduction_valuation_roth E291425 ENNReal
noncomputable section
variable {ν : ℕ}

structure field_structure_def : Type 1 where
  σ : ultrafilter_limit_structure_reduction_valuation_roth
  K : σ.I → number_field_data
  neg : ∀ c : ℕ, (σ.limsup_ratio fun i => (finrank ℚ (K i).F : ℝ) ^ c * (1 + log_discriminant_height_chain_conjectures (K i).F)) = 0
def field_structure_def.closure_under_ops_analytic_closure_operations (F : field_structure_def) (a : F.σ.Q) : Prop := (∀ᶠ i in F.σ.U, F.σ.rep a i ∈ (F.K i).F) ∧ F.σ.norm_tuple ![1, a] ≠ ⊤
theorem field_structure_def.good_elements_form_subfield (F : field_structure_def) : ∃ E : Subfield F.σ.Q, ∀ a, a ∈ E ↔ F.closure_under_ops_analytic_closure_operations a := by
  have k : ∀ {a b c g : F.σ.Q}, F.closure_under_ops_analytic_closure_operations a → F.closure_under_ops_analytic_closure_operations b → (∀ᶠ i in F.σ.U, F.σ.rep a i ∈ (F.K i).F → F.σ.rep b i ∈ (F.K i).F →
      F.σ.rep c i ∈ (F.K i).F) → g ≠ 0 → (∀ O : ValuationSubring F.σ.Q, O.valuation g * max 1 (O.valuation c) ≤
        max 1 (O.valuation a) * max 1 (O.valuation b)) → F.closure_under_ops_analytic_closure_operations c := fun ha hb h g_at_base ratio_le_sum_cross =>
    ⟨by filter_upwards [ha.1, hb.1, h] with i h1 h2 h3 using h3 h1 h2,
      ne_top_of_le_ne_top (add_ne_top.2 ⟨ha.2, hb.2⟩) (F.σ.valuation_subring_measure_bound g_at_base fun O _ => ratio_le_sum_cross O)⟩
  have c : ∀ q : ℤ, F.closure_under_ops_analytic_closure_operations q := fun q => by
    rw [← map_intCast (algebraMap dual_algebraic_closure_Q F.σ.Q)]
    exact ⟨(F.σ.pred_comp_constant _).mono fun i h => h ▸ intCast_mem _ q, (F.σ.algebra_map_preserves_valuation _).2.2⟩
  have m : ∀ {a b}, F.closure_under_ops_analytic_closure_operations a → F.closure_under_ops_analytic_closure_operations b → F.closure_under_ops_analytic_closure_operations (a * b) := fun ha hb =>
    k ha hb ((F.σ.ultraproduct_rep_mul _ _).mono fun i h => h ▸ mul_mem) one_ne_zero fun O => by
      rw [map_one, one_mul, map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
  refine ⟨{ carrier := {a | F.closure_under_ops_analytic_closure_operations a}, mul_mem' := m, one_mem' := by simpa using c 1, zero_mem' := by simpa using c 0
            add_mem' := fun ha hb => ?_, neg_mem' := fun ha => by simpa using m (c (-1)) ha
            inv_mem' := fun a ha => ?_ }, fun _ => Iff.rfl⟩
  · refine k ha hb ((F.σ.rep_add _ _).mono fun i h => h ▸ add_mem) one_ne_zero fun O => ?_
    rw [map_one, one_mul]
    exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add _ _).trans (max_le
      ((le_max_right _ _).trans (le_mul_of_one_le_right' (le_max_left _ _)))
      ((le_max_right _ _).trans (le_mul_of_one_le_left' (le_max_left _ _)))))
  · rcases eq_or_ne a 0 with rfl | a0
    · rw [_root_.inv_zero]; exact ha
    refine k ha ha ((F.σ.rep_inv _).mono fun i h h1 _ => h ▸ inv_mem h1) a0 fun O => ?_
    refine le_trans ?_ (le_mul_of_one_le_right' (le_max_left _ _))
    rcases max_choice 1 (O.valuation a⁻¹) with e | e <;> rw [e]
    · rw [mul_one]; exact le_max_right _ _
    · rw [← map_mul, mul_inv_cancel₀ a0, map_one]; exact le_max_left _ _
theorem field_structure_def.nonzero_family_not_top (F : field_structure_def) {ι : Type} [Fintype ι] (a : ι → F.σ.Q) (h : ∀ i, F.closure_under_ops_analytic_closure_operations (a i)) : F.σ.norm_tuple a ≠ ⊤ := by
  rcases eq_or_ne a 0 with rfl | a0
  · exact (F.σ.constant_zero_ultraproduct_valuation_measure 0).trans_ne zero_ne_top
  have := F.σ.valuation_bound_by_minpoly_degree a (fun o : Option ι => o.elim 1 a) a0 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    exact ultrafilter_limit_structure_reduction_valuation_roth.valuation_monotone_bound O a id rfl fun i => ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (fun o : Option ι => o.elim 1 a) (some i)
  rw [Nat.cast_one, one_mul, one_mul] at this
  exact ne_top_of_le_ne_top (F.σ.option_measure_finite a fun j => (h j).2) this
theorem field_structure_def.frames (hV : height_bound_main_conjecture_height_chain_conjectures) (F : field_structure_def) (Ω : IntermediateField dual_algebraic_closure_Q F.σ.Q) {B : Type} [Fintype B] {n : ℕ}
    (D : Fin n → Derivation dual_algebraic_closure_Q Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0) (u : B → Fin n → Ω)
    (hu : ∀ β, normalized_jacobian_ratio D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin dual_algebraic_closure_Q (Set.range y)) (u β i)) (h1 : ∀ a, F.closure_under_ops_analytic_closure_operations (y a))
    (h2 : ∀ β i, F.closure_under_ops_analytic_closure_operations (u β i)) : F.σ.bounded_approximation_def (fun β => (normalized_jacobian_ratio D (u β)).1) (fun β i => (u β i : F.σ.Q)) 0 := by
  obtain ⟨E, hE⟩ := F.good_elements_form_subfield
  let z : bounded_height_framework_2.V.pointed_stalk_hom Ω F.σ.Q := ⟨⊤, Ω.val.toRingHom.comp (Subring.subtype ⊤)⟩
  have evaluate_over_D : ∀ g : Ω, z.val g = g := fun g => dif_pos trivial
  have hp : ∀ o, F.closure_under_ops_analytic_closure_operations (eval_option_indexed y u o : Ω) := by
    rintro (_ | b | p)
    exacts [(hE _).1 E.one_mem, h1 b, h2 p.1 p.2]
  have hT : chain_and_tails_property F.σ F.K := fun C => by
    have := F.σ.upper_density_comparison (C := 0) (g := fun i => (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + log_discriminant_height_chain_conjectures (F.K i).F))
      (f := fun i => C * (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + log_discriminant_height_chain_conjectures (F.K i).F)) zero_le_one (Nat.cast_nonneg C)
      (.of_forall fun i => le_of_eq (by ring))
    rwa [F.neg, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this
  refine F.σ.approximation_limit_collapse (F.nonzero_family_not_top _ hp) fun ε hε => ?_
  obtain ⟨G, hG, h⟩ := transcendence_prop_statement.main_approximation_theorem_height_chain_conjectures hV D y hy u hu alg ε hε
  simpa only [evaluate_over_D] using h F.σ z F.K hT (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
    rw [evaluate_over_D]
    exact ((hE _).1 ((Subfield.closure_le (t := E.comap Ω.val.toRingHom)).2
      (Set.range_subset_iff.2 fun o => (hE _).2 (hp o)) (hG g hg))).1)

def bounded_value_group_property (σ : ultrafilter_limit_structure_reduction_valuation_roth) (f : ∀ O : ValuationSubring σ.Q, O.ValueGroup) (c : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → σ.Q), b ≠ 0 ∧ (∀ O, value_group_of_family O b = f O) ∧ σ.norm_tuple b ≤ c
theorem value_group_mul_product {L ι ι' : Type} [Field L] [Fintype ι] [Fintype ι'] (O : ValuationSubring L) (a : ι → L) (b : ι' → L) :
    value_group_of_family O (fun p : ι × ι' => a p.1 * b p.2) = value_group_of_family O a * value_group_of_family O b :=
  le_antisymm (Finset.sup_le fun p _ => (map_mul _ _ _).trans_le (mul_le_mul' (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O a p.1) (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O b p.2)))
    (ultrafilter_limit_structure_reduction_valuation_roth.valuation_monotone_bound O a (· * value_group_of_family O b) (zero_mul _) fun i => ultrafilter_limit_structure_reduction_valuation_roth.valuation_monotone_bound O b (O.valuation (a i) * ·) (mul_zero _) fun j =>
      (map_mul _ _ _).ge.trans (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (fun p : ι × ι' => a p.1 * b p.2) (i, j)))
theorem product_family_nonzero {L ι ι' : Type} [Field L] {a : ι → L} {b : ι' → L} (ha : a ≠ 0) (hb : b ≠ 0) :
    (fun p : ι × ι' => a p.1 * b p.2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  exact fun e => mul_ne_zero hi hj (congrFun e (i, j))
theorem exists_family_with_product_value_group (σ : ultrafilter_limit_structure_reduction_valuation_roth) {ι : Type} {τ : ι → Type} [∀ i, Fintype (τ i)] (b : ∀ i, τ i → σ.Q) (h : ∀ i, b i ≠ 0)
    (s : Finset ι) : ∃ (κ : Type) (_ : Fintype κ) (a : κ → σ.Q), a ≠ 0 ∧ (∀ O, value_group_of_family O a = ∏ i ∈ s, value_group_of_family O (b i)) ∧
      σ.norm_tuple a = ∑ i ∈ s, σ.norm_tuple (b i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, fun e => one_ne_zero (congrFun e ()), fun O => by simp [value_group_of_family],
      σ.constant_zero_ultraproduct_valuation_measure 1⟩
  | cons i s hi ih =>
    obtain ⟨κ, _, a, h1, h2, h3⟩ := ih
    exact ⟨_, inferInstance, _, product_family_nonzero (h i) h1, fun O => by rw [value_group_mul_product, h2, Finset.prod_cons], by
      rw [σ.product_additive (h i) h1, h3, Finset.sum_cons]⟩
theorem bounded_value_group_property.mul {σ : ultrafilter_limit_structure_reduction_valuation_roth} {f f' c c'} (h : bounded_value_group_property σ f c) (h' : bounded_value_group_property σ f' c') : bounded_value_group_property σ (fun O => f O * f' O) (c + c') := by
  obtain ⟨ι, _, a, a1, a2, a3⟩ := h
  obtain ⟨ι', _, b, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := h'
  exact ⟨_, inferInstance, _, product_family_nonzero a1 box_power, fun O => by rw [value_group_mul_product, a2, box_scalar_multiple], (σ.product_additive a1 box_power).trans_le (add_le_add a3 card_le_two_pow_threshold)⟩
theorem bounded_value_group_property.pow {σ : ultrafilter_limit_structure_reduction_valuation_roth} {f c} (h : bounded_value_group_property σ f c) (n : ℕ) : bounded_value_group_property σ (fun O => f O ^ n) (n * c) := by
  obtain ⟨ι, _, a, a1, a2, a3⟩ := h
  obtain ⟨κ, _, b, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := exists_family_with_product_value_group σ (fun _ : Fin n => a) (fun _ => a1) Finset.univ
  exact ⟨κ, inferInstance, b, box_power, fun O => by simp [box_scalar_multiple, a2], by
    rw [card_le_two_pow_threshold, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_right a3 _⟩
theorem bounded_value_group_property.prod_2 {σ : ultrafilter_limit_structure_reduction_valuation_roth} {ι : Type} [Fintype ι] {f : ι → ∀ O : ValuationSubring σ.Q, O.ValueGroup} {c}
    (h : ∀ i, bounded_value_group_property σ (f i) c) : bounded_value_group_property σ (fun O => ∏ i, f i O) (Fintype.card ι * c) := by
  choose τ _ a a1 a2 a3 using h
  obtain ⟨κ, _, b, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := exists_family_with_product_value_group σ a a1 Finset.univ
  exact ⟨κ, inferInstance, b, box_power, fun O => by simp [box_scalar_multiple, a2], card_le_two_pow_threshold.trans_le ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a3 i).trans_eq
    (nsmul_eq_mul _ _))⟩
theorem derivation_on_transcendence_basis_valuation_and_integral_element_tools {ι Φ : Type} [Field Φ] [Algebra dual_algebraic_closure_Q Φ] {t : ι → Φ} (hb : IsTranscendenceBasis dual_algebraic_closure_Q t) (x : ι → Φ) :
    ∃ D : Derivation dual_algebraic_closure_Q Φ Φ, ∀ i, D (t i) = x i := by
  let f : MvPolynomial ι dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] Φ := aeval t
  let g : MvPolynomial ι dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] TrivSqZeroExt Φ Φ := aeval fun s => .inl (t s) + .inr (x s)
  have hfg : (TrivSqZeroExt.fstHom dual_algebraic_closure_Q Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial ι dual_algebraic_closure_Q) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι dual_algebraic_closure_Q) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι dual_algebraic_closure_Q) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial ι dual_algebraic_closure_Q) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial ι dual_algebraic_closure_Q) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι dual_algebraic_closure_Q)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial ι dual_algebraic_closure_Q)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial ι dual_algebraic_closure_Q)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial ι dual_algebraic_closure_Q) (FractionRing (MvPolynomial ι dual_algebraic_closure_Q)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial ι dual_algebraic_closure_Q] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom dual_algebraic_closure_Q Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun i => ?_⟩
  · have := h2 (algebraMap dual_algebraic_closure_Q _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · change (φ (t i)).snd = x i
    simpa [f, g] using congrArg TrivSqZeroExt.snd (h2 (X i))


theorem field_structure_def.wronskian_det_nonvanishing (hV : height_bound_main_conjecture_height_chain_conjectures) (F : field_structure_def) {B τ : Type} [Fintype B] [Fintype τ] [DecidableEq τ]
    (D : τ → Derivation dual_algebraic_closure_Q F.σ.Q F.σ.Q) (y : τ → F.σ.Q) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → τ → F.σ.Q) (j : B → F.σ.Q) (hj : ∀ β, (Matrix.of fun a i => D a (u β i) / u β i).det = j β)
    (ring_int_embedding : ∀ β, j β ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin dual_algebraic_closure_Q (Set.range y)) (u β i)) (h1 : ∀ a, F.closure_under_ops_analytic_closure_operations (y a))
    (h2 : ∀ β i, F.closure_under_ops_analytic_closure_operations (u β i)) : F.σ.bounded_approximation_def j (fun β i => u β ((Fintype.equivFin τ).symm i)) 0 := by
  obtain ⟨E, hE⟩ := F.good_elements_form_subfield
  generalize (Fintype.equivFin τ).symm = e
  let z : bounded_height_framework_2.V.pointed_stalk_hom F.σ.Q F.σ.Q := ⟨⊤, Subring.subtype ⊤⟩
  have evaluate_over_D : ∀ g, z.val g = g := fun g => dif_pos trivial
  have hp : ∀ o, F.closure_under_ops_analytic_closure_operations (eval_option_indexed (y ∘ e) (fun β => u β ∘ e) o) := by
    rintro (_ | b | p)
    exacts [(hE _).1 E.one_mem, h1 _, h2 _ _]
  have hT : chain_and_tails_property F.σ F.K := fun C => by
    have := F.σ.upper_density_comparison (C := 0) (g := fun i => (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + log_discriminant_height_chain_conjectures (F.K i).F))
      (f := fun i => C * (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + log_discriminant_height_chain_conjectures (F.K i).F)) zero_le_one (Nat.cast_nonneg C)
      (.of_forall fun i => le_of_eq (by ring))
    rwa [F.neg, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this
  have e1 : ∀ β, normalized_jacobian_ratio (D ∘ e) (u β ∘ e) = j β := fun β =>
    (Matrix.det_submatrix_equiv_self e (Matrix.of fun a i => D a (u β i) / u β i)).trans (hj β)
  refine F.σ.approximation_limit_collapse (F.nonzero_family_not_top _ hp) fun ε hε => ?_
  obtain ⟨G, hG, h⟩ := transcendence_prop_statement.main_approximation_theorem_height_chain_conjectures hV (D ∘ e) (y ∘ e) (fun a b => (hy _ _).trans (by simp)) (fun β => u β ∘ e)
    (fun β => e1 β ▸ ring_int_embedding β) (fun β i => by rw [e.surjective.range_comp]; exact alg β _) ε hε
  simpa only [evaluate_over_D, e1, Function.comp_apply] using h F.σ z F.K hT (fun _ _ => trivial)
    ((eventually_all_finset G).2 fun g hg => by
      rw [evaluate_over_D]
      exact ((hE _).1 (Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => (hE _).2 (hp o)) (hG g hg))).1)

theorem derivation_extension_agrees {R Q ι : Type} [CommRing R] [Field Q] [Algebra R Q] {κ : Subfield Q} {y : ι → Q} (𝒟 : Derivation R Q Q)
    (D : Derivation κ (adjoin κ (Set.range y)) (adjoin κ (Set.range y))) (h0 : ∀ x ∈ κ, 𝒟 x = 0)
    (h1 : ∀ b, 𝒟 (y b) = D ⟨y b, subset_adjoin _ _ ⟨b, rfl⟩⟩) (w : adjoin κ (Set.range y)) : 𝒟 w = D w := by
  obtain ⟨w, hw⟩ := w
  induction hw using adjoin_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact h1 b
  | algebraMap x => exact (h0 x x.2).trans (congrArg Subtype.val (D.map_algebraMap x)).symm
  | add x y hx hy a b =>
    refine (𝒟.map_add x y).trans (Eq.trans ?_ (congrArg Subtype.val (D.map_add ⟨x, hx⟩ ⟨y, hy⟩)).symm)
    exact congrArg₂ (· + ·) a b
  | inv x hx a =>
    refine (𝒟.leibniz_inv x).trans (Eq.trans ?_ (congrArg Subtype.val (D.leibniz_inv ⟨x, hx⟩)).symm)
    exact congrArg (-x⁻¹ ^ 2 * ·) a
  | mul x y hx hy a b =>
    refine (𝒟.leibniz x y).trans (Eq.trans ?_ (congrArg Subtype.val (D.leibniz ⟨x, hx⟩ ⟨y, hy⟩)).symm)
    exact congrArg₂ (fun p q => x * p + y * q) b a

theorem valuation_trichotomy_valuation_and_integral_element_tools {Q : Type} [Field Q] (O : ValuationSubring Q) {τ : Q} (h0 : τ ≠ 0) {m : O.ValueGroup} (h1 : 1 ≤ m)
    (h2 : O.valuation τ ≤ m) : ∃ k : Fin 3, O.valuation (![τ, 1 + τ, 1 + τ⁻¹] k) = 1 ∧
      1 ≤ O.valuation (![1, 1, -τ⁻¹ ^ 2] k / ![τ, 1 + τ, 1 + τ⁻¹] k) * m ^ 2 := by
  have k : ∀ w : Q, O.valuation w = 1 → O.valuation w = 1 ∧ 1 ≤ O.valuation (1 / w) * m ^ 2 := fun w h =>
    ⟨h, by rw [map_div₀, h, map_one, div_one, one_mul]; exact one_le_pow_of_one_le' h1 2⟩
  rcases lt_trichotomy (O.valuation τ) 1 with h | h | h
  · exact ⟨1, k _ (O.valuation.map_one_add_of_lt h)⟩
  · exact ⟨0, k _ h⟩
  · have e := O.valuation.map_one_add_of_lt (x := τ⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
    refine ⟨2, e, ?_⟩
    show 1 ≤ O.valuation (-τ⁻¹ ^ 2 / (1 + τ⁻¹)) * m ^ 2
    rw [map_div₀, e, div_one, Valuation.map_neg, map_pow, ← mul_pow]
    refine one_le_pow_of_one_le' (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h2)) 2
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]

theorem field_structure_def.shifted_n {ν : ℕ} (hV : height_bound_main_conjecture_height_chain_conjectures) (F : field_structure_def) (s : Finset F.σ.Q) (hs : ∀ a ∈ s, F.closure_under_ops_analytic_closure_operations a) (κ : Subfield F.σ.Q)
    (hκ : κ = Subfield.closure s) : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ ∀ (n : ℕ) (y : Fin n → Fin ν → F.σ.Q), (∀ i a, F.closure_under_ops_analytic_closure_operations (y i a)) →
    AlgebraicIndependent κ (fun p : Fin n × Fin ν => y p.1 p.2) →
    ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range (y i))) (adjoin κ (Set.range (y i))))
      (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range (y i)))),
    (∀ i a b, D i a ⟨y i b, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) → (∀ i, ∀ u ∈ U i, normalized_jacobian_ratio (D i) u ≠ 0) →
    ∀ (ι : Type) [Fintype ι] (a : ι → F.σ.Q) (g : Fin n → F.σ.Q) (p r : ℕ) (f : Fin n → ∀ O : ValuationSubring F.σ.Q, O.ValueGroup)
      (c : ℝ≥0∞), a ≠ 0 → (∀ i, g i ≠ 0 ∧ bounded_value_group_property F.σ (f i) c) → (∀ O, Over dual_algebraic_closure_Q O → ∀ i, ∃ u ∈ U i,
        (∀ b, O.valuation (u b : F.σ.Q) = 1) ∧
          O.valuation (g i) * value_group_of_family O a ^ p ≤ O.valuation (normalized_jacobian_ratio (D i) u).1 ^ r * f i O) →
      n * (p * F.σ.norm_tuple a) ≤ n * c + r * c₀ := by
  classical
  obtain ⟨E, hE⟩ := F.good_elements_form_subfield
  obtain ⟨t, -, hm⟩ := exists_maximal_algebraicIndependent (R := dual_algebraic_closure_Q) ∅ (s : Set F.σ.Q) (Set.empty_subset _)
    algebraicIndependent_empty
  haveI : Fintype t := (s.finite_toSet.subset hm.prop.2).fintype
  have sc_inv_lam_pow_c : AlgebraicIndependent dual_algebraic_closure_Q ((↑) : t → F.σ.Q) := hm.prop.1
  have l_in_kappa : ∀ l : t, l.1 ∈ κ := fun l => hκ ▸ Subfield.subset_closure (hm.prop.2 l.2)
  have kappa_le_e : κ ≤ E := hκ ▸ Subfield.closure_le.2 fun a ha => (hE a).2 (hs a ha)
  have halg : ∀ S, t ⊆ S → ∀ a ∈ κ, IsAlgebraic (adjoin dual_algebraic_closure_Q S) a := fun S hS a ha => by
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le
      (t := (algebraicClosure (adjoin dual_algebraic_closure_Q S) F.σ.Q).toSubfield)).2 (fun a ha => ?_) (hκ ▸ ha))
    refine mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (IsAlgebraic.tower_top_of_subalgebra_le
      (Algebra.adjoin_mono ((Set.image_id t).trans_subset hS)) (by_contra fun hc => hc ?_)))
    exact isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin ⟨a, hm.le_of_ge ⟨hm.prop.1.insert hc,
      Set.insert_subset ha hm.prop.2⟩ (Set.subset_insert _ _) (Set.mem_insert _ _), rfl⟩⟩ : Algebra.adjoin dual_algebraic_closure_Q (id '' t))
  let T : Option t → F.σ.Q := fun o => o.elim 1 (↑)
  have hT : bounded_value_group_property F.σ (fun O => value_group_of_family O T) (F.σ.norm_tuple T) :=
    ⟨_, inferInstance, T, fun e => one_ne_zero (congrFun e none), fun _ => rfl, le_rfl⟩
  refine ⟨(2 * Fintype.card t : ℕ) * F.σ.norm_tuple T, mul_ne_top (natCast_ne_top _) (F.nonzero_family_not_top T (by
    rintro (_ | l); exacts [(hE _).1 E.one_mem, (hE _).1 (kappa_le_e (l_in_kappa l))])),
    fun n y hy ind D U hD hU ι _ a g p r f c a0 hg loc => ?_⟩
  have hQ : ∀ c, algebraMap dual_algebraic_closure_Q F.σ.Q c ∈ (algebraicClosure κ F.σ.Q).toSubfield := fun c => mem_algebraicClosure_iff.2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).ringHom_of_comp_eq (Rat.castHom κ) (algebraMap dual_algebraic_closure_Q F.σ.Q)
      (RingHom.injective _) (RingHom.ext_rat _ _))
  have hY := sc_inv_lam_pow_c.sumElim_of_tower (S := (algebraicClosure κ F.σ.Q).toSubfield.toIntermediateField hQ)
    (Set.range_subset_iff.2 fun l => ⟨⟨l, (algebraicClosure κ F.σ.Q).algebraMap_mem ⟨l, l_in_kappa l⟩⟩, rfl⟩)
    ind.algebraicClosure
  obtain ⟨Y, mv_polynomial_split_var_equiv⟩ : ∃ Y, Y = Sum.elim (fun p : Fin n × Fin ν => y p.1 p.2) ((↑) : t → F.σ.Q) := ⟨_, rfl⟩
  rw [← mv_polynomial_split_var_equiv] at hY
  have parameter_y_at_least_one : ∀ i b, y i b = Y (.inl (i, b)) := fun _ _ => mv_polynomial_split_var_equiv ▸ rfl
  have y2 : ∀ l : t, l.1 = Y (.inr l) := fun _ => mv_polynomial_split_var_equiv ▸ rfl
  obtain ⟨W, period_matrix_col0, period_matrix_col1⟩ := exists_isTranscendenceBasis_superset (R := dual_algebraic_closure_Q) (s := Set.range Y) hY.to_subtype_range
  choose 𝒟 h_lambda_decay using fun q => derivation_on_transcendence_basis_valuation_and_integral_element_tools period_matrix_col1 fun w => if Y q = w then 1 else 0
  have dual : ∀ q q', 𝒟 q (Y q') = if q = q' then 1 else 0 := fun q q' =>
    (h_lambda_decay q ⟨_, period_matrix_col0 ⟨q', rfl⟩⟩).trans (if_congr hY.injective.eq_iff rfl rfl)
  have nat_index_eq : ∀ q, ∀ x ∈ κ, 𝒟 (.inl q) x = 0 := fun q x hx => (Submodule.mem_bot _).1
    (derivation_preserves_submodule (𝒟 (.inl q)) t ⊤ (fun _ _ => mem_top) ⊥ (fun l hl => (Submodule.mem_bot _).2
      ((congrArg _ (y2 ⟨l, hl⟩)).trans ((dual _ _).trans (if_neg Sum.inl_ne_inr)))) mem_top (halg t le_rfl x hx))
  have pair_two_eq_add : ∀ i b (w : adjoin κ (Set.range (y i))), 𝒟 (.inl (i, b)) w = D i b w := fun i b =>
    derivation_extension_agrees _ _ (nat_index_eq _) fun b' => by
      rw [hD, parameter_y_at_least_one, dual]
      by_cases e : b = b' <;> simp [e]
  have pair_three_eq_mul : ∀ i i' b, i ≠ i' → ∀ w : adjoin κ (Set.range (y i')), 𝒟 (.inl (i, b)) w = 0 := fun i i' b e =>
    derivation_extension_agrees _ 0 (nat_index_eq _) fun b' => by rw [Derivation.zero_apply, parameter_y_at_least_one, dual]; simp [e]
  have t0 : ∀ l : t, l.1 ≠ 0 := sc_inv_lam_pow_c.ne_zero
  have t1 : ∀ l : t, 1 + l.1 ≠ 0 := fun l e => sc_inv_lam_pow_c.transcendental l (by
    rw [eq_neg_of_add_eq_zero_right e]; exact isAlgebraic_one.neg)
  let w : Fin 3 → t → F.σ.Q := fun k l => ![l.1, 1 + l.1, 1 + l.1⁻¹] k
  let d : Fin 3 → t → F.σ.Q := fun k l => ![1, 1, -l.1⁻¹ ^ 2] k
  have h_mem_kappa : ∀ k l, w k l ∈ κ := fun k l => by
    fin_cases k
    exacts [l_in_kappa l, add_mem κ.one_mem (l_in_kappa l), add_mem κ.one_mem (inv_mem (l_in_kappa l))]
  have wd : ∀ q k l, 𝒟 q (w k l) = d k l * 𝒟 q l := fun q k l => by
    fin_cases k <;> simp [w, d, Derivation.leibniz_inv]
  have kronecker_delta_index : ∀ k l, d k l / w k l ≠ 0 := fun k l => by
    fin_cases k
    exacts [div_ne_zero one_ne_zero (t0 l), div_ne_zero one_ne_zero (t1 l),
      div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (t0 l)))) fun e => t1 l (by
        have e' : 1 + l.1⁻¹ = 0 := e
        linear_combination l.1 * e' - mul_inv_cancel₀ (t0 l))]
  have sub : ∀ (L : Subfield F.σ.Q) (h : κ ≤ L) i, (∀ b, y i b ∈ L) → ∀ x : adjoin κ (Set.range (y i)), x.1 ∈ L :=
    fun L h i h' x => (adjoin_le_iff (T := L.toIntermediateField fun c => h c.2)).2 (Set.range_subset_iff.2 h') x.2
  have hb := F.wronskian_det_nonvanishing hV (B := (∀ i, U i) × (t → Fin 3)) 𝒟 Y dual
    (fun β => Sum.elim (fun q => ((β.1 q.1).1 q.2).1) fun l => w (β.2 l) l)
    (fun β => (∏ i, (normalized_jacobian_ratio (D i) (β.1 i).1).1) * ∏ l, d (β.2 l) l / w (β.2 l) l) (fun β => ?_)
    (fun β => mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ e => hU i _ (β.1 i).2 (Subtype.ext e))
      (Finset.prod_ne_zero_iff.2 fun l _ => kronecker_delta_index _ l)) ?_ ?_ ?_
  rotate_left
  · have trace_ball : ∀ A : Matrix (Fin n × Fin ν ⊕ t) (Fin n × Fin ν ⊕ t) F.σ.Q, (∀ q l, A (.inl q) (.inr l) = 0) →
        A.det = A.toBlocks₁₁.det * A.toBlocks₂₂.det := fun A h => by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₁₂ = 0 from Matrix.ext h]
      exact Matrix.det_fromBlocks_zero₁₂ _ _ _
    rw [trace_ball _ fun q l => _root_.div_eq_zero_iff.2 (.inl (nat_index_eq q _ (h_mem_kappa (β.2 l) l))), ← Matrix.det_diagonal (n := t)]
    congr 1
    · have e : ∀ i, (normalized_jacobian_ratio (D i) (β.1 i).1).1 =
          (Matrix.of fun b b' => (D i b ((β.1 i).1 b')).1 / ((β.1 i).1 b').1).det := fun i =>
        (adjoin κ (Set.range (y i))).val.toRingHom.map_det
          (Matrix.of fun b b' => D i b ((β.1 i).1 b') / (β.1 i).1 b')
      rw [Finset.prod_congr rfl fun i _ => e i, ← Matrix.det_blockDiagonal,
        ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine congrArg _ (Matrix.ext fun ⟨i, b⟩ ⟨i', b'⟩ => ?_)
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      show 𝒟 (.inl (i, b)) ((β.1 i').1 b').1 / ((β.1 i').1 b').1 = _
      by_cases h : i = i'
      · subst h
        rw [Matrix.blockDiagonal_apply_eq, pair_two_eq_add]; rfl
      · rw [Matrix.blockDiagonal_apply_ne _ _ _ h, pair_three_eq_mul i i' b h, zero_div]
    · refine congrArg _ (Matrix.ext fun l l' => ?_)
      show 𝒟 (.inr l) (w (β.2 l') l') / w (β.2 l') l' = _
      rw [wd, show 𝒟 (.inr l) l' = _ from (congrArg _ (y2 l')).trans (dual _ _), Matrix.diagonal_apply]
      by_cases h : l = l' <;> simp [h]
  · have h1 := halg (Set.range Y) fun l hl => ⟨_, (y2 ⟨l, hl⟩).symm⟩
    rintro β (q | l)
    · exact mem_algebraicClosure_iff.1 (sub (algebraicClosure (adjoin dual_algebraic_closure_Q (Set.range Y)) F.σ.Q).toSubfield
        (fun x hx => mem_algebraicClosure_iff.2 (h1 x hx)) q.1 (fun b => IntermediateField.algebraMap_mem _
          (⟨y q.1 b, subset_adjoin _ _ ⟨_, (parameter_y_at_least_one _ b).symm⟩⟩ : adjoin dual_algebraic_closure_Q (Set.range Y))) _)
    · exact h1 _ (h_mem_kappa _ l)
  · rintro (q | l)
    exacts [parameter_y_at_least_one q.1 q.2 ▸ hy q.1 q.2, y2 l ▸ (hE _).1 (kappa_le_e (l_in_kappa l))]
  · rintro β (q | l)
    exacts [(hE _).1 (sub E kappa_le_e q.1 (fun b => (hE _).2 (hy _ b)) _), (hE _).1 (kappa_le_e (h_mem_kappa _ l))]
  obtain ⟨ι₁, _, b, -, box_power, box_scalar_multiple⟩ := (bounded_value_group_property.prod_2 fun i => (hg i).2).mul ((hT.pow (2 * Fintype.card t)).pow r)
  obtain ⟨ι₂, _, a', a1, a2, -⟩ := F.σ.exists_power_family a (p * n)
  have key : ∀ O : ValuationSubring F.σ.Q, Over dual_algebraic_closure_Q O → ∃ β : (∀ i, U i) × (t → Fin 3),
      (∀ q, O.valuation (Sum.elim (fun q : Fin n × Fin ν => ((β.1 q.1).1 q.2).1) (fun l => w (β.2 l) l) q) = 1) ∧
      O.valuation (∏ i, g i) * value_group_of_family O a' ≤
        O.valuation ((∏ i, (normalized_jacobian_ratio (D i) (β.1 i).1).1) * ∏ l, d (β.2 l) l / w (β.2 l) l) ^ r * value_group_of_family O b ^ 1 := by
    intro O hO
    choose u u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 using loc O hO
    choose k c1 c2 using fun l : t => valuation_trichotomy_valuation_and_integral_element_tools O (t0 l) (m := value_group_of_family O T)
      ((map_one O.valuation).ge.trans (Finset.le_sup (f := fun o => O.valuation (T o)) (Finset.mem_univ none)))
      (Finset.le_sup (f := fun o => O.valuation (T o)) (Finset.mem_univ (some l)))
    refine ⟨(fun i => ⟨u i, u1 i⟩, k), by rintro (q | l); exacts [primrec_snd_unpair _ _, c1 l], ?_⟩
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => witt_vector_generator_root_height_bounds_3_2 i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => c2 l) r
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul] at h1 h2
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Fintype.card_fin] at h1
    rw [a1, box_power, pow_one, map_mul, map_prod, map_prod, map_prod, mul_pow, mul_mul_mul_comm, ← mul_pow]
    exact h1.trans (le_mul_of_one_le_right' h2)
  have m1 := F.σ.main_inequality_mass b (a2 a0) hb r 0 1 (Finset.prod_ne_zero_iff.2 fun i _ => (hg i).1) ∅ ∅
    (fun O h => (key O h).imp fun _ h => h.2) (fun q _ => (key _ (F.σ.valuation_subring_over_base_ultraproduct_valuation_measure q)).imp fun _ h => ⟨fun _ => h.1 _, h.2⟩)
    fun _ h => h.elim
  have rho_inv_mul_eq_one := F.σ.valuation_bound_by_minpoly_degree a a' a0 (p * n) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
  simp only [F.σ.outer_measure_empty_ultraproduct_valuation_measure, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 rho_inv_mul_eq_one
  rw [Fintype.card_fin] at box_scalar_multiple
  rw [← mul_assoc, mul_comm (n : ℝ≥0∞), ← Nat.cast_mul]
  exact rho_inv_mul_eq_one.trans (m1.trans box_scalar_multiple)


structure matrix_step_function_data_structure (ν s : ℕ) (η : ℝ) extends field_structure_def where
  Φ : Fin (ν + 1) → embedding_data_multivariate_system_framework σ.Q ν
  hom : ∀ a, (Φ a).IsHomogeneous s
  lie_module_property : ∀ x : finsupp_zmod_p σ.Q ν, (∀ a, eval x (Φ a) = 0) → x = 0
  coef : ∀ a α, tofield_structure_def.closure_under_ops_analytic_closure_operations ((Φ a).coeff α)
  pick : ∀ E : Subfield σ.Q, (E : Set σ.Q).Countable → (∀ a ∈ E, tofield_structure_def.closure_under_ops_analytic_closure_operations a) → ∀ u : Matrix (Fin (ν + 1)) (Fin (ν + 1)) σ.Q,
    (∀ a b, u a b ∈ E) → u.det ≠ 0 → ∃ z : finsupp_zmod_p σ.Q ν, z 0 = 1 ∧ (∀ a, tofield_structure_def.closure_under_ops_analytic_closure_operations (z a)) ∧ no_vanishing_over_subfield E z ∧ σ.norm_tuple z ≤ 1 ∧
      σ.norm_tuple (fun a => eval z (Φ a)) ≤ 1 ∧ ENNReal.ofReal η ≤ σ.norm_tuple (u.mulVec z)
theorem number_field_embedding (K : Type) [Field K] [NumberField K] : ∃ (K' : number_field_data) (ι : K →+* dual_algebraic_closure_Q), (∀ x, x ∈ K'.F ↔ ∃ y, ι y = x) ∧
    finrank ℚ K'.F = finrank ℚ K ∧ log_discriminant_height_chain_conjectures K'.F = log_discriminant_height_chain_conjectures K ∧
    ∀ (τ : Type) [Fintype τ] (x : τ → K), weighted_sum_sieve_parameters_and_approximation (fun j => ι (x j)) = log_house x := by
  let ι : K →ₐ[ℚ] dual_algebraic_closure_Q := IsAlgClosed.lift
  obtain ⟨K', e⟩ : ∃ K' : number_field_data, Nonempty (K ≃ₐ[ℚ] K'.F) := ⟨⟨ι.fieldRange,
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional⟩, ⟨AlgEquiv.ofInjectiveField ι⟩⟩
  obtain ⟨e⟩ := e
  refine ⟨K', K'.F.val.toRingHom.comp e.toRingEquiv.toRingHom, fun x => ⟨fun h => ⟨e.symm ⟨x, h⟩,
    congrArg Subtype.val (e.apply_symm_apply _)⟩, fun ⟨y, h⟩ => h ▸ (e y).2⟩, e.toLinearEquiv.finrank_eq.symm, ?_,
    fun τ _ x => ?_⟩
  · rw [log_discriminant_height_chain_conjectures, log_discriminant_height_chain_conjectures, NumberField.discr_eq_discr_of_algEquiv K e]
  · exact (norm_compatible_with_embedding K' fun j => e (x j)).trans (normalized_log_height_ring_hom_invariant e.toRingEquiv.toRingHom x)

theorem mv_polynomial_map_ring_hom {L : Type} [Field L] (f : ℚ →+* L) (N m : ℕ) (μ) : MvPolynomial.map f (extended_model ℚ N m μ) = extended_model L N m μ := by
  unfold extended_model
  split_ifs <;> simp

theorem linear_form_bound_on_sets {K : Type} [Field K] [NumberField K] {s : ℕ} (Φ : homogeneous_injective_system K ν s) {X Y : Set (finsupp_zmod_p K ν)} {U : ℝ} (upper_sub : 0 ≤ U)
    (g : field_data (2 * s) X) (h : Φ.rational_point_structure X Y) (hX : main_arithmetic_geometry_results U X) (hY : main_arithmetic_geometry_results U Y) :
    ∃ (c : Fin (ν + 1) × (Fin (ν + 1) → Fin (s + 1)) → K) (r : K), r ≠ 0 ∧ (∀ i, ∑ μ, C (c (i, μ)) * extended_model K ν s μ = C r * Φ.F i) ∧
      ∀ q, log_house ![1, c q] ≤ ((ν + 1) * (s + 1) ^ (ν + 1) * (1 + s)) * U + ((ν + 1) * (s + 1) ^ (ν + 1)) ^ 2 := by
  obtain ⟨c, r, poly_f, e, b⟩ := rel Φ (extended_model K ν s) monomial_is_homogeneous_height_chain_conjectures (fun i => homogeneous_decomposition_exists_height_chain_conjectures (Φ.hom i)) g (J := (1 + s) * U) (by positivity)
    fun x hx => by
      have := (monomial_height_bound_height_chain_conjectures (m := s) x (hX x hx).1).trans (mul_le_mul_of_nonneg_left (hX x hx).2 s.cast_nonneg)
      linarith [main_arithmetic_geometry_results.H_det_one h hY x hx]
  obtain ⟨q₀, h0⟩ : ∃ q, c q ≠ 0 := by
    by_contra hc
    push Not at hc
    refine one_ne_zero ((eval_X (f := fun _ => (1 : K)) 0).symm.trans (Φ.pderiv_vanishing_implies_zero (eval fun _ => 1) (fun i => ?_) 0))
    have := e i
    simp only [hc, zero_smul, Finset.sum_const_zero] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 poly_f), map_zero]
  refine ⟨(c q₀)⁻¹ • c, (c q₀)⁻¹ * r, mul_ne_zero (inv_ne_zero h0) poly_f, fun i => ?_, fun q => ?_⟩
  · rw [C_mul, mul_assoc, ← e i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, smul_eq_C_mul]
  · refine (normalized_log_height_dominated_le (x := (c q₀)⁻¹ • c) fun a => .inr ?_).trans ((normalized_log_height_scalar_invariant c (inv_ne_zero h0)).trans_le (b.trans_eq ?_))
    · fin_cases a
      exacts [⟨q₀, .inl (inv_mul_cancel₀ h0).symm⟩, ⟨q, .inl rfl⟩]
    · simp only [Fintype.card_fun, Fintype.card_fin]
      push_cast; ring

theorem eventually_empty_implies_main (h : ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, IsEmpty (matrix_step_function_data_structure ν s η)) : canonical_height_and_annihilator_conjectures.omitted_set_continuity ν := by
  classical
  intro η hη
  obtain ⟨s₀, h⟩ := h η hη
  refine ⟨s₀, fun s hs => by_contra fun hc => not_nonempty_iff.2 (h s hs) ?_⟩
  have ex : ∀ b : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (Φ : homogeneous_injective_system K ν s) (X Y : Set (finsupp_zmod_p K ν)) (U : ℝ),
      ((b + 2 * s : ℕ) : ℝ) * (finrank ℚ K : ℝ) ^ (b + 2 * s) * (1 + log_discriminant_height_chain_conjectures K) ≤ U ∧ Φ.rational_point_structure X Y ∧ main_arithmetic_geometry_results U X ∧ main_arithmetic_geometry_results U Y ∧
        ∀ u : GL (Fin (ν + 1)) K, ¬exists_nonvanishing_homogeneous (b + 2 * s) X fun x => ht (u.1.mulVec x) ≤ η * U := fun b => by
    by_contra h1
    exact hc ⟨b + 2 * s, fun K _ _ Φ X Y U a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => by_contra fun h2 =>
      h1 ⟨K, _, inferInstance, Φ, X, Y, U, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, fun u hu => h2 ⟨u, hu⟩⟩⟩
  choose K residue_field_alg_inst iN Φ S Y U a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five using ex
  choose K' ι m1 rho_inv_mul_eq_one implication_chain_14 galois_division_valuation using fun b => number_field_embedding (K b)
  have sigma_tendsto_at_top : ∀ c n b : ℕ, c ≤ b → n ≤ b → n * ((finrank ℚ (K b) : ℝ) ^ c * (1 + log_discriminant_height_chain_conjectures (K b))) ≤ U b ∧ n ≤ U b :=
    fun c n b h1 h2 => by
    have d1 : (1 : ℝ) ≤ finrank ℚ (K b) := Nat.one_le_cast.2 finrank_pos
    have integral_operator_analytic : 0 ≤ log_discriminant_height_chain_conjectures (K b) := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero _))
    have k : n * ((finrank ℚ (K b) : ℝ) ^ c * (1 + log_discriminant_height_chain_conjectures (K b))) ≤ U b := by
      refine le_trans ?_ (a1 b)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (by omega)) (pow_le_pow_right₀ d1 (by omega))
        (by positivity) (by positivity)) (by linarith)
    exact ⟨k, (le_mul_of_one_le_right n.cast_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ d1) (by linarith))).trans k⟩
  have ge : ∀ n : ℕ, ∀ᶠ b in (hyperfilter ℕ : Filter ℕ), n ≤ b := fun n =>
    Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  let σ : ultrafilter_limit_structure_reduction_valuation_roth := ⟨ℕ, hyperfilter ℕ, U, (tendsto_atTop_mono (fun b => (sigma_tendsto_at_top 0 b b b.zero_le le_rfl).2)
    tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop⟩
  let F : field_structure_def := ⟨σ, K', fun c => by
    by_contra l
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l ENNReal.one_ne_top
    have := σ.upper_density_comparison (f := fun i => (finrank ℚ (K' i).F : ℝ) ^ c * (1 + log_discriminant_height_chain_conjectures (K' i).F)) (g := σ.J) (C := 0)
      n.cast_nonneg zero_le_one (((ge c).and (ge n)).mono fun b hb => by
        rw [rho_inv_mul_eq_one, implication_chain_14, one_mul, add_zero]; exact (sigma_tendsto_at_top c n b hb.1 hb.2).1)
    rw [σ.upper_density_J_eq_one, ofReal_one, mul_one, ofReal_natCast] at this
    exact hn.not_ge this⟩
  obtain ⟨E₀, hE⟩ := F.good_elements_form_subfield
  let ρ : (ℕ → dual_algebraic_closure_Q) →+* σ.Q := Germ.coeRingHom (σ.U : Filter ℕ)
  let ι' : (∀ b, K b) →+* ℕ → dual_algebraic_closure_Q := Pi.ringHom fun b => (ι b).comp (Pi.evalRingHom K b)
  let π : (∀ b, K b) →+* σ.Q := ρ.comp ι'
  have r1 : ∀ x, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), σ.rep (π x) i = ι i (x i) := fun x => σ.rep_of_coe_eventually_eq (ι' x)
  have r2 : ∀ x, π x ≠ 0 ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), x i ≠ 0 := fun x =>
    (not_congr (Germ.coe_eq (f := ι' x) (g := 0))).trans (Ultrafilter.eventually_not.symm.trans
      (eventually_congr (.of_forall fun i => map_ne_zero (ι i))))
  have real_inequality_convexity : ∀ {τ : Type} [Fintype τ] (x : τ → ∀ b, K b), σ.norm_tuple (fun j => π (x j)) = σ.limsup_ratio fun i => log_house fun j => x j i :=
    fun x => σ.upper_density_congr ((eventually_all.2 fun j => r1 (x j)).mono fun i h => by rw [_root_.funext h, galois_division_valuation])
  have zmod4_eval_ring_hom : ∀ {τ : Type} [Fintype τ] (x : τ → ∀ b, K b) (p q : ℝ), 0 ≤ p →
      (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), log_house (fun j => x j i) ≤ p * U i + q) →
      σ.norm_tuple (fun j => π (x j)) ≤ ENNReal.ofReal p := fun x p q p0 h => by
    have := σ.upper_density_comparison (f := fun i => log_house fun j => x j i) (g := σ.J) zero_le_one p0 (h.mono fun i h => (one_mul _).trans_le h)
    rwa [σ.upper_density_J_eq_one, ofReal_one, one_mul, mul_one, ← real_inequality_convexity] at this
  have etale_lifting_2 : ∀ (x : ∀ b, K b) (p q : ℝ), 0 ≤ p → (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), log_house ![1, x i] ≤ p * U i + q) →
      F.closure_under_ops_analytic_closure_operations (π x) := fun x p q p0 h => ⟨(r1 x).mono fun i e => (m1 i _).2 ⟨_, e.symm⟩, by
    have := zmod4_eval_ring_hom ![1, x] p q p0 (h.mono fun i h => le_trans (le_of_eq (congrArg log_house (by funext j; fin_cases j <;> rfl))) h)
    refine ne_top_of_le_ne_top ofReal_ne_top (le_trans (le_of_eq (congrArg σ.norm_tuple ?_)) this)
    funext j
    fin_cases j
    exacts [π.map_one.symm, rfl]⟩
  have invariant_poly_extension : ∀ a, F.closure_under_ops_analytic_closure_operations a → ∃ x, π x = a := fun a ha => by
    have : ∀ i, ∃ y, σ.rep a i ∈ (K' i).F → ι i y = σ.rep a i := fun i => by
      by_cases h : σ.rep a i ∈ (K' i).F
      exacts [((m1 i _).1 h).imp fun _ e _ => e, ⟨0, fun h' => absurd h' h⟩]
    choose x hx using this
    exact ⟨x, (Germ.coe_eq.2 (ha.1.mono hx)).trans (σ.rep_coe_eq_ultraproduct_valuation_measure a)⟩
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : Fin (ν + 1) → A) (P : MvPolynomial (Fin (ν + 1)) A),
      eval (fun a => f (x a)) (MvPolynomial.map f P) = f (eval x P) := fun f x P => by
    rw [eval_map, eval₂_comp]; rfl
  choose c r c0 c1 c2 using fun b => linear_form_bound_on_sets (Φ b) (by simpa using (sigma_tendsto_at_top 0 0 b b.zero_le b.zero_le).2)
    (fun h => iterated_double_bound_ackermann_five b 1 (h.mono (Nat.le_add_left _ _) le_rfl fun _ _ h => h.elim)) (a2 b) (a3 b) (a_le_t_minus_invR_times_J_with_Q b)
  let P : Fin (ν + 1) → MvPolynomial (Fin (ν + 1)) (∀ b, K b) := fun a =>
    ∑ μ, C (fun b => c b (a, μ)) * MvPolynomial.map (algebraMap ℚ _) (extended_model ℚ ν s μ)
  have p1 : ∀ a i, MvPolynomial.map (Pi.evalRingHom K i) (P a) = C (r i) * (Φ i).F a := fun a i => by
    rw [← c1, map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_mul, map_C, MvPolynomial.map_map, mv_polynomial_map_ring_hom]; rfl
  refine ⟨⟨F, fun a => MvPolynomial.map π (P a), fun a => IsHomogeneous.map
    (IsHomogeneous.sum _ _ _ fun μ _ => ((monomial_is_homogeneous_height_chain_conjectures μ).map _).C_mul _) _, fun x hx => ?_, fun a α => ?_,
    fun E pi_form_sum residue_field_alg_instance u hu u0 => ?_⟩⟩
  · have h1 : ∀ a, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), eval₂Hom (ι i) (fun j => σ.rep (x j) i) ((Φ i).F a) = 0 := fun a => by
      have h2 := ev ρ (fun j => σ.rep (x j)) (MvPolynomial.map ι' (P a))
      rw [MvPolynomial.map_map, show (fun j => ρ (σ.rep (x j))) = x from _root_.funext fun j => σ.rep_coe_eq_ultraproduct_valuation_measure _] at h2
      refine (Germ.coe_eq.1 (h2.symm.trans (hx a))).mono fun i h3 => ?_
      have h4 := (ev (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i) (fun j => σ.rep (x j)) (MvPolynomial.map ι' (P a))).trans h3
      rw [MvPolynomial.map_map, show (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i).comp ι' = (ι i).comp (Pi.evalRingHom K i) from rfl,
        ← MvPolynomial.map_map, p1, map_mul, map_mul, map_C, eval_C, eval_map] at h4
      exact (mul_eq_zero.1 h4).resolve_left ((map_ne_zero _).2 (c0 i))
    funext j
    obtain ⟨i, h2, h3⟩ := ((eventually_all.2 h1).and (σ.rep_eq_zero_iff (x j))).exists
    exact h3.1 ((eval₂Hom_X' _ _ j).symm.trans ((Φ i).pderiv_vanishing_implies_zero _ h2 j))
  · rw [← hE, coeff_map, coeff_sum, map_sum]
    refine sum_mem fun μ _ => ?_
    rw [coeff_C_mul, map_mul, coeff_map]
    refine mul_mem ((hE _).2 (etale_lifting_2 _ _ _ (by positivity) (.of_forall fun i => c2 i (a, μ)))) ?_
    rw [← RingHom.comp_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  choose l hl using fun a : E => invariant_poly_extension a (residue_field_alg_instance a a.2)
  haveI : Countable E := pi_form_sum.to_subtype
  obtain ⟨en, lift_zeros_mod_nilpotent⟩ := exists_surjective_nat (((Fin (ν + 1) →₀ ℕ) →₀ E) × ℕ)
  let G : ℕ → MvPolynomial (Fin (ν + 1)) (∀ b, K b) := fun k =>
    homogeneousComponent (en k).2 (∑ α ∈ (en k).1.support, monomial α (l ((en k).1 α)))
  let v : Matrix (Fin (ν + 1)) (Fin (ν + 1)) (∀ b, K b) := Matrix.of fun a b => l ⟨u a b, hu a b⟩
  have v1 : π.mapMatrix v = u := Matrix.ext fun a b => hl _
  obtain ⟨x, hx⟩ := σ.const_map_witt_vector_valuation_filtration_2 (X := ∀ b, finsupp_zmod_p (K b) ν) (fun n i x => (x i ∈ S i ∧ x i 0 ≠ 0 ∧
      η * U i < ht (((Pi.evalRingHom K i).mapMatrix v).mulVec (x i))) ∧ ∀ k ∈ Finset.range n,
        MvPolynomial.map (Pi.evalRingHom K i) (G k) ≠ 0 → eval (x i) (MvPolynomial.map (Pi.evalRingHom K i) (G k)) ≠ 0)
    (fun n n' i x le h => ⟨h.1, fun k hk => h.2 k (Finset.range_mono le hk)⟩) fun n => by
      filter_upwards [(r2 v.det).1 (by rw [π.map_det, v1]; exact u0),
        ge (1 + (Finset.range n).card * ∑ k ∈ Finset.range n, (en k).2)] with i h1 h2
      have one_le_I1 : exists_nonvanishing_homogeneous 1 (S i) fun x => x 0 ≠ 0 :=
        ⟨X 0, 1, X_ne_zero 0, isHomogeneous_X _ 0, le_rfl, fun x _ h => by rwa [eval_X] at h⟩
      have one_le_two_pow_nat := exists_nonvanishing_homogeneous.all (X := S i) (k := ∑ k ∈ Finset.range n, (en k).2) (Finset.range n)
        (p := fun k x => MvPolynomial.map (Pi.evalRingHom K i) (G k) ≠ 0 →
          eval x (MvPolynomial.map (Pi.evalRingHom K i) (G k)) ≠ 0) fun k hk => by
          by_cases h : MvPolynomial.map (Pi.evalRingHom K i) (G k) = 0
          · exact separating_of_forall fun _ _ h' => absurd h h'
          · exact ⟨_, _, h, (homogeneousComponent_isHomogeneous _ _).map _,
              Finset.single_le_sum (f := fun k => (en k).2) (fun _ _ => Nat.zero_le _) hk, fun _ _ h' _ => h'⟩
      by_contra h3
      refine iterated_double_bound_ackermann_five i (Matrix.GeneralLinearGroup.mkOfDetNeZero ((Pi.evalRingHom K i).mapMatrix v)
        (by rw [← RingHom.map_det]; exact h1)) ((one_le_I1.holds_for_and one_le_two_pow_nat).mono (h2.trans (Nat.le_add_right _ _)) le_rfl
          fun x h4 h5 => not_lt.1 fun reduction_coordinate_height_dichotomy => h3 ⟨Pi.single i x, ?_⟩)
      rw [Pi.single_eq_same]
      exact ⟨⟨h4, h5.1, reduction_coordinate_height_dichotomy⟩, h5.2⟩
  let z : Fin (ν + 1) → ∀ b, K b := fun a i => ((x i i 0)⁻¹ • x i i) a
  have term_one_x : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), z 0 i = 1 ∧ log_house (fun a => z a i) ≤ 1 * U i + 0 := (hx 0).mono fun i h =>
    ⟨inv_mul_cancel₀ h.1.2.1, (normalized_log_height_scalar_invariant _ (inv_ne_zero h.1.2.1)).trans_le (by
      rw [one_mul, add_zero]; exact (a3 i _ h.1.1).2)⟩
  have total_scale : ∀ (Q : MvPolynomial (Fin (ν + 1)) (∀ b, K b)) i, eval z Q i =
      eval ((x i i 0)⁻¹ • x i i) (MvPolynomial.map (Pi.evalRingHom K i) Q) := fun Q i => (ev (Pi.evalRingHom K i) z Q).symm
  refine ⟨fun a => π (z a), Germ.coe_eq.2 (term_one_x.mono fun i h => (congrArg (ι i) h.1).trans (map_one _)),
    fun a => etale_lifting_2 _ 1 0 zero_le_one (term_one_x.mono fun i h => le_trans (normalized_log_height_dominated_le fun j => .inr ?_) h.2), fun Q m field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity => ?_,
    (zmod4_eval_ring_hom z 1 0 zero_le_one (term_one_x.mono fun _ h => h.2)).trans_eq ofReal_one, ?_, ?_⟩
  · fin_cases j
    exacts [⟨0, .inl h.1.symm⟩, ⟨a, .inl rfl⟩]
  · obtain ⟨k, hk⟩ := lift_zeros_mod_nilpotent (⟨Q.support, fun α => ⟨_, existence_of_t_and_pi α⟩, fun α => by simp [Subtype.ext_iff]⟩, m)
    have e : MvPolynomial.map π (G k) = Q := by
      ext α
      rw [coeff_map, coeff_homogeneousComponent, hk, coeff_sum]
      simp only [coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h1 h2
      exacts [hl _, (map_zero π).trans (notMem_support_iff.1 h2).symm, (map_zero π).trans (field_extension_valuation_closure.coeff_eq_zero h1).symm]
    by_contra q0
    obtain ⟨α, hα⟩ := ne_zero_iff.1 q0
    rw [← e, coeff_map] at hα
    rw [← e, ev] at ev_negation_identity
    refine (r2 _).2 ?_ ev_negation_identity
    filter_upwards [(r2 _).1 hα, hx (k + 1)] with i h1 h2
    rw [total_scale, eval_smul_homogeneous_height_chain_conjectures ((homogeneousComponent_isHomogeneous _ _).map _)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h2.1.2.1)) (h2.2 k (Finset.self_mem_range_succ k)
      (ne_zero_iff.2 ⟨α, by rwa [coeff_map]⟩))
  · simp only [ev]
    refine (zmod4_eval_ring_hom (fun a => eval z (P a)) 1 0 zero_le_one ((hx 0).mono fun i h => ?_)).trans_eq ofReal_one
    rw [show (fun a => eval z (P a) i) = (r i * (x i i 0)⁻¹ ^ s) • (Φ i).H_det_one (x i i) from _root_.funext fun a => by
      rw [total_scale, p1, map_mul, eval_C, eval_smul_homogeneous_height_chain_conjectures ((Φ i).hom a), ← mul_assoc]; rfl,
      normalized_log_height_scalar_invariant _ (mul_ne_zero (c0 i) (pow_ne_zero _ (inv_ne_zero h.1.2.1))), one_mul, add_zero]
    exact main_arithmetic_geometry_results.H_det_one (a2 i) (a_le_t_minus_invR_times_J_with_Q i) _ h.1.1
  · have := σ.upper_density_comparison (f := σ.J) (g := fun i => log_house fun a => v.mulVec z a i) (C := 0) hη.le zero_le_one
      ((hx 0).mono fun i h => by
        rw [show (fun a => v.mulVec z a i) = (x i i 0)⁻¹ • ((Pi.evalRingHom K i).mapMatrix v).mulVec (x i i) from by
          rw [← Matrix.mulVec_smul]
          exact _root_.funext fun a => (Pi.evalRingHom K i).map_mulVec v z a,
          normalized_log_height_scalar_invariant _ (inv_ne_zero h.1.2.1), one_mul, add_zero]
        exact h.1.2.2.le)
    rw [σ.upper_density_J_eq_one, mul_one, ofReal_one, one_mul, ← real_inequality_convexity] at this
    refine this.trans_eq (congrArg σ.norm_tuple (_root_.funext fun a => ?_))
    rw [← v1]
    exact π.map_mulVec v z a


end
end canonical_height_and_annihilator_conjectures.growth_param_conditions
