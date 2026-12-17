module

public import Proofs.flow_val_entropy_growth
public import Proofs.weighted_entropy_fiber_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.main_implication_framework

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def step_mean (F : valuation_class_entropy_decomposition_determinant_3 P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.preimage_2 (Sum.elim id (σ ω))).val x

variable (F : valuation_class_entropy_decomposition_determinant_3 P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem weighted_entropy_sum_nonneg_weighted_entropy_extension (hw : ∀ ω, 0 ≤ w ω) (x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z)) : 0 ≤ step_mean F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (valuation_class_entropy_decomposition_determinant_3.s_nonneg _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem push_invariance_of (x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z)) : step_mean F w σ (mk_problem_instance (push x.y x.T) id) = step_mean F w σ x := by
  simp only [step_mean, valuation_class_entropy_decomposition_determinant_3.push']; rfl

theorem additive_weighted_entropy_extension {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    step_mean F w σ (mk_problem_instance (of_product S T) id) = step_mean F w σ (mk_problem_instance S id) + step_mean F w σ (mk_problem_instance T id) := by
  simp only [step_mean, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => by rw [valuation_class_entropy_decomposition_determinant_3.mul _ S T id hS hT]

theorem of_constant_one_weighted_entropy_extension : step_mean F w σ (mk_problem_instance (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = of_finset_x (A := Unit) univ :=
    funext fun z => by simp [of_finset_x]
  simp [step_mean, this, valuation_class_entropy_decomposition_determinant_3.stdBasis_x]

theorem comap_val_inequality [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ)
    (s : Z → P) : F.val (mk_problem_instance (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f W) id) ≤ F.val (mk_problem_instance W (Sum.elim id s)) :=
  (F.factor_bound_entropy (Sum.elim id s) _ (place_type_measure_minkowski_constructions.restrict_to_left_component Z (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f W)) (fun _ _ => 1) (fun _ x => x)
    (fun z => by simp [place_type_measure_minkowski_constructions.restrict_to_left_component]) id).trans (F.lift_to_power (bilinear_map_property f W) _)

def entropy_bound_set (w : Ω → ℝ) (G : ℝ) : Set (cone_color_count.indexed_function ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (step_mean F w σ (mk_problem_instance b.1.f id) / G) ≤ b.2)}

theorem weighted_average_property [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    weak_weight_structure (F.exp_kernel_def id G) (entropy_bound_set F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (step_mean F w σ (mk_problem_instance (fun _ : P ⊕ Z → Unit => (1 : ℚ)) id) / G) ≤ 1
    rw [of_constant_one_weighted_entropy_extension, zero_div, Real.exp_zero]⟩
  mul a ha b hb := by
    refine ⟨mul_pos ha.1 hb.1, fun h => ?_⟩
    change cone_color_count.of_product a.1.f b.1.f ≠ 0 at h
    have h1 : a.1.f ≠ 0 := fun e => h (funext fun z => by simp [cone_color_count.of_product, e])
    have h2 : b.1.f ≠ 0 := fun e => h (funext fun z => by simp [cone_color_count.of_product, e])
    change Real.exp (step_mean F w σ (mk_problem_instance (of_product a.1.f b.1.f) id) / G) ≤ a.2 * b.2
    rw [additive_weighted_entropy_extension F σ h1 h2, add_div, Real.exp_add]
    exact mul_le_mul (ha.2 h1) (hb.2 h2) (Real.exp_pos _).le ha.1.le
  pos b hb := hb.1
  le b hb f := by
    unfold valuation_class_entropy_decomposition_determinant_3.exp_kernel_def
    split_ifs with h0
    · exact hb.1.le
    have hW : b.1.f ≠ 0 := fun e => h0 (funext fun x => by simp [place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_3, e])
    refine le_trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le)) (hb.2 hW)
    calc F.val (mk_problem_instance (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f b.1.f) id) = ∑ ω, w ω * F.val (mk_problem_instance (place_type_measure_minkowski_constructions.multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f b.1.f) id) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ step_mean F w σ (mk_problem_instance b.1.f id) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (comap_val_inequality F f b.1.f (σ ω)) (hw ω)

omit [Fintype Z] [DecidableEq Z] in
theorem log_identity_for_push {G : ℝ} (hG : 0 < G) (x : valuation_data_entropy_decomposition_determinant_3 P) :
    G * Real.log (F.exp_kernel_def id G (cone_color_count.mk_indexed_function (push x.y x.T))) = F.val x := by
  have e : F.val (mk_problem_instance (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold valuation_class_entropy_decomposition_determinant_3.exp_kernel_def
  split_ifs with h
  · change push x.y x.T = 0 at h
    rw [Real.log_zero, mul_zero, ← e, h, F.zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne']; exact e

theorem exists_extension_bounded_by [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), G.preimage_2 Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x := by
  obtain ⟨s, hg, hs⟩ : ∃ s, F.g (id : P → P) ≤ s ∧ 0 < s :=
    ⟨_, le_add_of_nonneg_right zero_le_one, by linarith [F.g_is_nonneg (id : P → P)]⟩
  obtain ⟨φ, h', hb, diophantine_approximation_height_bound_3⟩ := (weighted_average_property F σ hw hw1 hs).order_dual_separating_function (F.exponential_metric_is_valid id hg hs)
  obtain ⟨H, hH⟩ := valuation_class_entropy_decomposition_determinant_3.log_construction_from_potential h'
  refine ⟨H.scaling s hs.le, valuation_class_entropy_decomposition_determinant_3.ext (funext fun x => ?_), fun x => ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    exact (congrArg (fun r => s * Real.log r) (diophantine_approximation_height_bound_3 (cone_color_count.mk_indexed_function (push x.y x.T)))).trans
      (log_identity_for_push F hs x)
  show s * H.val x ≤ _
  rw [hH x]
  by_cases hT : x.T = 0
  · have : push x.y x.T = 0 := funext fun z => by simp [push, hT]
    rw [this, h'.zero, Real.log_zero, mul_zero]
    exact weighted_entropy_sum_nonneg_weighted_entropy_extension F σ hw x
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_nonzero_2 hT x.y)
  have h1 := h'.one_le_of_nonzero_T _ t ht
  have := hb (cone_color_count.mk_indexed_function (push x.y x.T), Real.exp (step_mean F w σ x / s))
    ⟨Real.exp_pos _, fun _ => (congrArg (fun m => Real.exp (m / s)) (push_invariance_of F σ x)).le⟩
  rw [← le_div_iff₀' hs, Real.log_le_iff_le_exp (by linarith)]
  exact this

end finite

structure closure_class_structure (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, valuation_class_entropy_decomposition_determinant_3 Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : valuation_class_entropy_decomposition_determinant_3 Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.preimage_2 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : valuation_class_entropy_decomposition_determinant_3 P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), 𝒞 G ∧ G.preimage_2 Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x

theorem closure_class_structure.color_indicator [Nonempty P] {𝒞 : ∀ {Q : Type}, valuation_class_entropy_decomposition_determinant_3 Q → Prop} (h𝒞 : closure_class_structure w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), 𝒞 G ∧
      (∀ x : valuation_data_entropy_decomposition_determinant_3 P, (∀ v, .inl (x.y v) ∈ s) → (G.preimage_2 Sum.inl).val x = F.val x) ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ step_mean F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p => if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o => o.elim (Classical.arbitrary P) (·.1)) fun q => σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p => .inl (.inl (ρ p)))
    fun z => if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.preimage_2 ι) (fun ω z => .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.preimage_2 τ, h𝒞.comap τ hG, fun x hx => ?_, fun x hx => ?_⟩
  · refine (congrArg (fun K : valuation_class_entropy_decomposition_determinant_3 _ => K.val {x with y := fun v => .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ =>
    congrArg (w ω * ·) (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

theorem valuation_data_eventually_supported_in_finset {Q : Type} (x : valuation_data_entropy_decomposition_determinant_3 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  exact (eventually_ge_atTop (univ.image x.y)).mono fun s hs v =>
    hs (mem_image_of_mem _ (mem_univ v))

theorem closure_class_structure.exists_extension_preserving_measure_and_bound [Nonempty P] {𝒞 : ∀ {Q : Type}, valuation_class_entropy_decomposition_determinant_3 Q → Prop} (h𝒞 : closure_class_structure w 𝒞)
    (hmem : 𝒞 F) : ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), (∀ O, (∀ H : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), 𝒞 H → H.valuation_ordering_property O) → G.valuation_ordering_property O) ∧
      G.preimage_2 Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x := by
  choose gaussian_summability_and_fourier_approximation hC hA hB using h𝒞.color_indicator F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    fun x => Ultrafilter.of_le _ (valuation_data_eventually_supported_in_finset x)
  obtain ⟨G, hG, hMod⟩ := valuation_class_entropy_decomposition_determinant_3.ultrafilter_limit_of_bounded_family 𝒰 gaussian_summability_and_fourier_approximation fun p q =>
    ⟨_, (homogeneous_form_eval_diophantine_approximation_main_2 (mk_problem_instance (of_finset_x (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs =>
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO => hMod O (.of_forall fun i => hO _ (hC i)), valuation_class_entropy_decomposition_determinant_3.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) ((homogeneous_form_eval_diophantine_approximation_main_2 x).mono fun s hs => hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((homogeneous_form_eval_diophantine_approximation_main_2 {x with y := Sum.inl ∘ x.y}).mono fun s hs =>
      (hA s x hs).symm))

theorem exists_extension_with_probability_weights [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), G.preimage_2 Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x :=
  let ⟨G, _, h⟩ := closure_class_structure.exists_extension_preserving_measure_and_bound (𝒞 := fun _ => True) F σ
    ⟨fun _ _ => trivial, fun F σ _ => (exists_extension_bounded_by F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

theorem exists_extension_when_P_empty [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z),
    (∀ O, F.valuation_ordering_property O → G.valuation_ordering_property O) ∧ G.preimage_2 Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x := by
  obtain ⟨omega_singleton, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have key : ∀ (f g : P ⊕ Z → P) x, (F.preimage_2 f).val x = (F.preimage_2 g).val x :=
    fun f g x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)
  refine ⟨F.preimage_2 (Sum.elim id (σ omega_singleton)), fun O h => h.preimage_2 _,
    valuation_class_entropy_decomposition_determinant_3.ext (funext fun x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)),
    fun x => ?_⟩
  rw [step_mean, ← one_mul ((F.preimage_2 _).val x), ← hw1, sum_mul]
  exact (sum_congr rfl fun ω _ => congrArg (w ω * ·) (key _ _ x)).le

theorem exists_gaussian_extension [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), G.preimage_2 Sum.inl = F ∧ ∀ x, G.val x ≤ step_mean F w σ x :=
  (exists_extension_when_P_empty F σ hw1).imp fun _ h => h.2

end entropy_decomposition_determinant.main_implication_framework
