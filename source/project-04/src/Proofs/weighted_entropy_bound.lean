module

public import Proofs.entropy_valuation_growth
public import Proofs.weak_weight_lift_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.main_implication_framework

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def step_mean (F : valuation_class_entropy_decomposition_determinant_2 P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.reindex_T (Sum.elim id (σ ω))).val x

variable (F : valuation_class_entropy_decomposition_determinant_2 P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem weighted_entropy_sum_nonneg_weighted_entropy_extension (hw : ∀ ω, 0 ≤ w ω) (x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z)) : 0 ≤ step_mean F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (valuation_class_entropy_decomposition_determinant_2.nonneg_s _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem weighted_entropy_sum_invariance (x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z)) : step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant (push x.y x.T) id) = step_mean F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.reindex_T (Sum.elim id (σ ω))).push' x.y x.T id)

theorem weighted_entropy_sum_additive {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant (add_params S T) id) = step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant S id) + step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant T id) := by
  simp only [step_mean, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (valuation_class_entropy_decomposition_determinant_2.mul _ S T id hS hT)

theorem weighted_entropy_sum_trivial_zero : step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.reindex_T (Sum.elim id (σ ω))).mem_and_inv_mem_implies_reduction_nonzero (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : constant_on_finset_indicator (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [constant_on_finset_indicator]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem val_bound_via_section [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f W) id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant W (Sum.elim id s)) := by
  refine le_trans ?_ (F.project_2 (S := place_type_measure_minkowski_constructions.linear_form_in_pi_rho Z (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f W)) (finite_type_weighted_sum_property f W) (Sum.elim id s))
  exact F.entropy_factor_bound (Sum.elim id s) (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f W) (place_type_measure_minkowski_constructions.linear_form_in_pi_rho Z (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem val_bound_by_weighted_entropy [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (mk_valuation_data_entropy_decomposition_determinant (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f W) id) ≤ step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant W id) :=
  calc F.val (mk_valuation_data_entropy_decomposition_determinant (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f W) id) = ∑ ω, w ω * F.val (mk_valuation_data_entropy_decomposition_determinant (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (val_bound_via_section F f W (σ                               ω)) (hw ω)

def entropy_bound_set (w : Ω → ℝ) (G : ℝ) : Set (cone_color_count.indexed_function ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant b.1.f id) / G) ≤ b.2)}

theorem entropy_bound_set_nonempty [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    weak_weight_structure (F.exp_kernel_def id G) (entropy_bound_set F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [weighted_entropy_sum_trivial_zero, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant (add_params b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [weighted_entropy_sum_additive F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold valuation_class_entropy_decomposition_determinant_2.exp_kernel_def
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (val_bound_by_weighted_entropy F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem log_identity {G : ℝ} (hG : 0 < G) (x : valuation_data_entropy_decomposition_determinant_3 P) :
    G * Real.log (F.exp_kernel_def id G (cone_color_count.mk_indexed_function (push x.y x.T))) = F.val x := by
  have hx : F.val (mk_valuation_data_entropy_decomposition_determinant (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold valuation_class_entropy_decomposition_determinant_2.exp_kernel_def
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem extension_dominates_weighted_entropy [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.reindex_T Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.g_nonneg_cone_color_count (id : P → P)]
  obtain ⟨φ, hφ, hu, diophantine_approximation_height_bound_3⟩ := (entropy_bound_set_nonempty F σ hw hw1 hs).extension_exists (F.exp_kernel_is_psd id (by linarith) hs)
  obtain ⟨G, hG⟩ := valuation_class_entropy_decomposition_determinant_2.log_from_psd hφ
  refine ⟨G.loc_scale _ hs.le, valuation_class_entropy_decomposition_determinant_2.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← log_identity F hs x, ← diophantine_approximation_height_bound_3]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (mk_valuation_data_entropy_decomposition_determinant T x.y)) hT).trans (G.zero _)
      rw [valuation_class_entropy_decomposition_determinant_2.scaling_val, this, mul_zero]
      exact weighted_entropy_sum_nonneg_weighted_entropy_extension F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_nonzero hT x.y)
      have hle := hu (cone_color_count.mk_indexed_function (push x.y x.T), Real.exp (step_mean F w σ (mk_valuation_data_entropy_decomposition_determinant (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [valuation_class_entropy_decomposition_determinant_2.scaling_val, hG, ← le_div_iff₀' hs, ← weighted_entropy_sum_invariance,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.lam_ge_1 _ t ht))]
      exact hle

end finite

structure entropy_class (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, valuation_class_entropy_decomposition_determinant_2 Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : valuation_class_entropy_decomposition_determinant_2 Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.reindex_T f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : valuation_class_entropy_decomposition_determinant_2 P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), 𝒞 G ∧ G.reindex_T Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x

theorem entropy_class.color_indicator [Nonempty P] {𝒞 : ∀ {Q : Type}, valuation_class_entropy_decomposition_determinant_2 Q → Prop} (h𝒞 : entropy_class w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), 𝒞 G ∧
      (∀ x : valuation_data_entropy_decomposition_determinant_3 P, (∀ v, .inl (x.y v) ∈ s) → (G.reindex_T Sum.inl).val x = F.val x) ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ step_mean F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.reindex_T ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.reindex_T τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.reindex_T τ).reindex_T Sum.inl).val x = (G.reindex_T Sum.inl).val (mk_valuation_data_entropy_decomposition_determinant x.T (ρ ∘ x.y)) := rfl
      _ = F.val (mk_valuation_data_entropy_decomposition_determinant x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (mk_valuation_data_entropy_decomposition_determinant x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have fatou_component := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at fatou_component
      · exact hρ p fatou_component
      · simp [ι, τ, fatou_component]
    exact congrArg (fun y => w ω * F.val (mk_valuation_data_entropy_decomposition_determinant x.T y)) e

theorem eventually_all_in_finset {Q : Type} (x : valuation_data_entropy_decomposition_determinant_3 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem entropy_class.entropy_class_open_set_extension [Nonempty P] {𝒞 : ∀ {Q : Type}, valuation_class_entropy_decomposition_determinant_2 Q → Prop} (h𝒞 : entropy_class w 𝒞) (hmem : 𝒞 F) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), (∀ O, (∀ H : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), 𝒞 H → H.valuation_data_structure_bounded_ackermann_dependence_framework O) → G.valuation_data_structure_bounded_ackermann_dependence_framework O) ∧ G.reindex_T Sum.inl = F ∧
      ∀ x, G.val x ≤ step_mean F w σ x := by
  classical
  choose H hH hF hle using h𝒞.color_indicator F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have aeval_height_bound_height_valuation_bounds : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ step_mean F w σ x := fun x =>
    ((eventually_all_in_finset x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, infimum_related_value⟩ := valuation_class_entropy_decomposition_determinant_2.ultrafilter_limit_exists_rmk_norm_duality 𝒰 H fun p q => ⟨_, (aeval_height_bound_height_valuation_bounds _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => infimum_related_value O (.of_forall fun s => h _ (hH s)), valuation_class_entropy_decomposition_determinant_2.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (aeval_height_bound_height_valuation_bounds x)⟩
  refine tendsto_nhds_unique (hG (mk_valuation_data_entropy_decomposition_determinant x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((eventually_all_in_finset (mk_valuation_data_entropy_decomposition_determinant x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem extension_dominates_weighted_entropy_simple [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.reindex_T Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x :=
  have all : entropy_class w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (extension_dominates_weighted_entropy F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.entropy_class_open_set_extension F σ trivial).imp fun _ h => h.2

theorem exists_gaussian_extension_with_support [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), (∀ O, F.valuation_data_structure_bounded_ackermann_dependence_framework O → G.valuation_data_structure_bounded_ackermann_dependence_framework O) ∧
    G.reindex_T Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x := by
  rcases isEmpty_or_nonempty Ω with sym_implies | ⟨⟨omega_singleton⟩⟩
  · simp at hw1
  refine ⟨F.reindex_T (Sum.elim id (σ omega_singleton)), fun O h => valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.reindex_T h _, valuation_class_entropy_decomposition_determinant_2.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (valuation_class_entropy_decomposition_determinant_2.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (mk_valuation_data_entropy_decomposition_determinant x.T y)) (Subsingleton.elim ..)

theorem exists_gaussian_extension [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.reindex_T Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x :=
  (exists_gaussian_extension_with_support F σ hw1).imp fun _ h => h.2

end entropy_decomposition_determinant.main_implication_framework
