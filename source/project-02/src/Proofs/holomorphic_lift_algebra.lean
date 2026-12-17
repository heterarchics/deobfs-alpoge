import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.holomorphic_lift_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X X' : Type} {n : ℕ}

section monodromy_around_circle
variable [TopologicalSpace X] (W : structure_with_polynomial_data X n)

private lemma analytic_on_const (a : ℂ) : W.monodromy_around_circle fun _ => a := fun _ _ _ => differentiableOn_const a

private lemma holomorphic_add {f g : X → ℂ} (hf : W.monodromy_around_circle f) (hg : W.monodromy_around_circle g) : W.monodromy_around_circle fun x => f x + g x :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma analytic_on_mul {f g : X → ℂ} (hf : W.monodromy_around_circle f) (hg : W.monodromy_around_circle g) : W.monodromy_around_circle fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma analytic_finset_sum {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.monodromy_around_circle (f i)) :
    W.monodromy_around_circle fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_on_const W 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact holomorphic_add W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma analytic_on_finprod {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.monodromy_around_circle (f i)) :
    W.monodromy_around_circle fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_on_const W 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact analytic_on_mul W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma det_preserves_property_holomorphic_lift_algebra {e : ℕ} {M : X → Matrix (Fin e) (Fin e) ℂ} (hM : ∀ a b, W.monodromy_around_circle fun x => M x a b) :
    W.monodromy_around_circle fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact analytic_finset_sum W _ fun σ _ => analytic_on_mul W (analytic_on_const W _) (analytic_on_finprod W _ fun i _ => hM _ _)

private lemma span_preserves_property_and_vanishing {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.monodromy_around_circle f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.monodromy_around_circle f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

end monodromy_around_circle

private lemma fiber_equiv_fin_of_constant_card {π : X' → X} {s : Set X} {e : ℕ} (h : ∀ x ∈ s, (π ⁻¹' {x}).encard = e)
    {x : X} (hx : x ∈ s) : Nonempty (Fin e ≃ π ⁻¹' {x}) := by
  have hfin : (π ⁻¹' {x}).Finite := Set.finite_of_encard_eq_coe (h x hx)
  have : Finite (π ⁻¹' {x}) := hfin.to_subtype
  have hcard : Nat.card (π ⁻¹' {x}) = e := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, h x hx]
    rfl
  exact ⟨(Finite.equivFinOfCardEq hcard).symm⟩

private lemma finsum_over_fiber_via_equiv {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℂ) :
    ∑ᶠ z ∈ π ⁻¹' {x}, F z = ∑ b, F (Z b) := by
  set t : Finset X' := Finset.univ.map ⟨fun b => (Z b : X'), Subtype.val_injective.comp Z.injective⟩ with t_def
  have ht : (t : Set X') = π ⁻¹' {x} := by
    ext z
    simp only [t_def, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, rfl⟩
      exact (Z b).2
    · intro hz
      exact ⟨Z.symm ⟨z, hz⟩, by simp⟩
  have h := finsum_mem_coe_finset F t
  rw [ht] at h
  rw [h, t_def, Finset.sum_map]
  rfl

private lemma tsum_over_fiber_via_equiv {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℝ≥0∞) :
    ∑' z : π ⁻¹' {x}, F z = ∑ b, F (Z b) :=
  (Z.tsum_eq (fun z : π ⁻¹' {x} => F z)).symm.trans (tsum_fintype _)

variable [TopologicalSpace X]

private lemma covering_map_preimage_closure_holomorphic_lift_algebra [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, h_pos_im, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', h_mem_closure_5, rfl⟩, h_mem_closure_2⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds h_pos_im ht)
  exact ⟨z', h_mem_closure_5, h_mem_closure_2⟩

variable [TopologicalSpace X']

theorem pull_bound_by_fiber_degree (l : entropy_admissibility) (sep : telescoping_theta_bound) (U : structure_with_polynomial_data X n) (π : X' → X) (e : ℕ)
    (hU : U.connected_branch_chart) (hπ : U.degree_d_covering π e) :
    ∃ c : ℕ, ∀ ψ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → dim ((U.pull π).submatrix_adjugate_row (ψ ∘ π)) ≤ e * dim (U.submatrix_adjugate_row (ψ + (c : ℝ) • U.α)) := by
  classical
  have homogeneous_submodule_as_span : U.valid_branch_chart := hU.1
  have cover := l.cover n X X' U π e homogeneous_submodule_as_span hπ
  set P := U.pull π with hP
  have h_lintegral_change := l.lintegral_tsum_ite_eq_change_of_vars n X' P cover.1
  have h_lintegral_change_2 := l.lintegral_tsum_ite_eq_change_of_vars n X U homogeneous_submodule_as_span
  obtain ⟨c, hc⟩ := sep n X' P cover.1
  choose! E hE using hc
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨Z₀⟩ := fiber_equiv_fin_of_constant_card hπ.2 hx₀
  have zero_set_exists : ∀ a, π (Z₀ a) = x₀ := fun a => (Z₀ a).2
  have image_in_omega : ∀ a, (Z₀ a : X') ∈ P.Ω := fun a => show π (Z₀ a) ∈ U.Ω by rw [zero_set_exists a]; exact hx₀
  set ε : Fin e → X' → ℂ := fun a => E (Z₀ a) with set_eps
  have h_in_bounded_set : ∀ a, ε a ∈ P.bounded_function_subalgebra ((c : ℝ) • P.α) := fun a => (hE _ (image_in_omega a)).1
  have h_eps_zero : ∀ a, ∀ z ∉ P.Ω, ε a z = 0 := fun a => (h_in_bounded_set a).2.1
  have h_sum_vanishes : ∀ x ∉ U.Ω, ∀ (F : X' → ℂ) a, ∑ᶠ z ∈ π ⁻¹' {x}, F z * ε a z = 0 := by
    intro x hx F a
    refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hz' : z ∉ P.Ω := fun h => hx (by rw [← show π z = x from hz]; exact h)
    rw [h_eps_zero a z hz', mul_zero]
  let T : (X' → ℂ) →ₗ[ℂ] (Fin e → X → ℂ) :=
    { toFun := fun f a x => ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z
      map_add' := fun f g => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := fiber_equiv_fin_of_constant_card hπ.2 hx
          simp only [Pi.add_apply, finsum_over_fiber_via_equiv Z, add_mul, Finset.sum_add_distrib]
        · simp only [Pi.add_apply, h_sum_vanishes x hx, add_zero]
      map_smul' := fun r f => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := fiber_equiv_fin_of_constant_card hπ.2 hx
          simp only [Pi.smul_apply, smul_eq_mul, finsum_over_fiber_via_equiv Z, RingHom.id_apply, Finset.mul_sum, mul_assoc]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h_sum_vanishes x hx, mul_zero] }
  have hT : ∀ f a x, T f a x = ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z := fun _ _ _ => rfl
  set D : X → ℂ := fun x => (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det with hd_def
  have h_det_diff_at_zero : U.monodromy_around_circle D := det_preserves_property_holomorphic_lift_algebra U fun a b =>
    cover.2.2.2.2.2.2.1 (fun z => ε a z * ε b z) (analytic_on_mul P (h_in_bounded_set a).1 (h_in_bounded_set b).1)
  have h_d_sq_bound : ∀ x ∈ U.Ω, ∀ Z : Fin e ≃ π ⁻¹' {x}, D x = (Matrix.of fun a b => ε a (Z b)).det ^ 2 := by
    intro x _ Z
    have hM : (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z) =
        (Matrix.of fun a b => ε a (Z b)) * (Matrix.of fun a b => ε a (Z b)).transpose := by
      ext a b
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, finsum_over_fiber_via_equiv Z]
    show (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det = _
    rw [hM, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have h_eventually_2 : D x₀ ≠ 0 := by
    rw [h_d_sq_bound x₀ hx₀ Z₀]
    have h1 : (Matrix.of fun a b => ε a (Z₀ b)) = 1 := by
      ext a b
      simp only [Matrix.of_apply, Matrix.one_apply]
      split_ifs with hab
      · subst hab
        exact (hE _ (image_in_omega a)).2.1
      · refine (hE _ (image_in_omega a)).2.2 _ ⟨image_in_omega b, ?_⟩ fun h => hab (Z₀.injective (Subtype.val_injective h)).symm
        show U.p (π (Z₀ b)) = U.p (π (Z₀ a))
        rw [zero_set_exists, zero_set_exists]
    rw [h1, Matrix.det_one]
    norm_num
  have existence_of_differentiable_determinant_function : ∀ f, T f = 0 → ∀ z ∈ P.Ω, D (π z) * f z = 0 := by
    intro f hf z hz
    obtain ⟨Z⟩ := fiber_equiv_fin_of_constant_card (x := π z) hπ.2 hz
    set M := Matrix.of fun a b => ε a (Z b) with matrix_def_proof
    set v : Fin e → ℂ := fun b => f (Z b) with v_def_3
    have h_eval_property : Matrix.mulVec M v = 0 := by
      funext a
      have h : ∑ b, f (Z b) * ε a (Z b) = 0 := by
        have h0 := congrFun (congrFun hf a) (π z)
        rw [hT, finsum_over_fiber_via_equiv Z] at h0
        simpa using h0
      simp only [Matrix.mulVec, dotProduct, matrix_def_proof, v_def_3, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have det_bound_divisibility : ∀ b, M.det * v b = 0 := by
      have h1 : Matrix.mulVec (M.adjugate * M) v = M.det • v := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, h_eval_property, Matrix.mulVec_zero] at h1
      intro b
      simpa using (congrFun h1 b).symm
    have hzb := det_bound_divisibility (Z.symm ⟨z, rfl⟩)
    simp only [v_def_3, Equiv.apply_symm_apply] at hzb
    rw [h_d_sq_bound (π z) hz Z, pow_two, mul_assoc, hzb, mul_zero]
  have h_second_component_17 : P.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) :=
    covering_map_preimage_closure_holomorphic_lift_algebra hπ.1 (h_lintegral_change_2.2.2.2.2.2.2.1 hU.2.isPreconnected D h_det_diff_at_zero ⟨x₀, hx₀, h_eventually_2⟩).1
  have top_val_eq : ∀ ψ, ∀ f ∈ P.submatrix_adjugate_row (ψ ∘ π), ∀ a, T f a ∈ U.submatrix_adjugate_row (ψ + (c : ℝ) • U.α) := by
    intro ψ f hf a
    obtain ⟨h_factor_2, -, h_denom⟩ := hf
    obtain ⟨h_15, -, C, hC⟩ := h_in_bounded_set a
    refine ⟨cover.2.2.2.2.2.2.1 (fun z => f z * ε a z) (analytic_on_mul P h_factor_2 h_15), fun x hx => h_sum_vanishes x hx f a, ?_⟩
    set C₀ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    have key : ∀ x ∈ U.Ω, ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)) ≤
        ENNReal.ofReal (e * C₀) * ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)) := by
      intro x hx
      obtain ⟨Z⟩ := fiber_equiv_fin_of_constant_card hπ.2 hx
      have hypothesis_15 : ∀ b, π (Z b) = x := fun b => (Z b).2
      have h_bound_41 : ∀ b, (Z b : X') ∈ P.Ω := fun b => show π (Z b) ∈ U.Ω by rw [hypothesis_15 b]; exact hx
      have h_free_module_equiv : ∀ b, ‖ε a (Z b)‖ ^ 2 ≤ C₀ * Real.exp (c * U.α x) := by
        intro b
        have h : ‖ε a (Z b)‖ ^ 2 ≤ C * Real.exp (c * U.α (π (Z b))) := hC _ (h_bound_41 b)
        rw [hypothesis_15 b] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [hT, finsum_over_fiber_via_equiv Z, tsum_over_fiber_via_equiv Z (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)))]
      simp only [Function.comp_apply, hypothesis_15, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
        calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ (∑ b, ‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              gcongr
              exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
          _ ≤ e * ∑ b, (‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖f (Z b)‖ * ‖ε a (Z b)‖)
              simpa using this
          _ ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
              gcongr with b
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left (h_free_module_equiv b) (sq_nonneg _)
      have exp_nilpotent_intertiner : Real.exp (c * U.α x) * Real.exp (-(ψ x + c * U.α x)) = Real.exp (-ψ x) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 * Real.exp (-(ψ x + c * U.α x))
          ≤ (e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x))) * Real.exp (-(ψ x + c * U.α x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = e * C₀ * ∑ b, ‖f (Z b)‖ ^ 2 * Real.exp (-ψ x) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← exp_nilpotent_intertiner]
            ring
    calc U.top_val (fun x => ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)))
        ≤ U.top_val (fun x => ENNReal.ofReal (e * C₀) *
            ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) :=
          lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
      _ = ENNReal.ofReal (e * C₀) * P.top_val (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) := by
          rw [cover.2.2.2.2.2.2.2.1]
          simp only [structure_with_polynomial_data.top_val, ENNReal.tsum_mul_left]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_denom
  refine ⟨c, fun ψ hψ => ?_⟩
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (ψ + (c : ℝ) • U.α) :=
    Submodule.add_mem _ hψ (Submodule.smul_mem _ _ (Submodule.subset_span (l.weakly_differentiable_of_norm_bounded n X U homogeneous_submodule_as_span).2.2.2.2.2.2.1))
  set A := U.submatrix_adjugate_row (ψ + (c : ℝ) • U.α)
  have : Module.Finite ℂ (Submodule.span ℂ A) := ((l.chart_growth_finiteness n X U homogeneous_submodule_as_span).2 _ h_cong_lift).1
  have hle : Submodule.span ℂ (P.submatrix_adjugate_row (ψ ∘ π)) ≤
      (Submodule.pi Set.univ fun _ : Fin e => Submodule.span ℂ A).comap T :=
    Submodule.span_le.mpr fun f hf => by
      simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_pi]
      exact fun a _ => Submodule.subset_span (top_val_eq ψ f hf a)
  let Φ : Submodule.span ℂ (P.submatrix_adjugate_row (ψ ∘ π)) →ₗ[ℂ] (Fin e → Submodule.span ℂ A) :=
    { toFun := fun g a => ⟨T g a, Submodule.mem_pi.mp (hle g.2) a (Set.mem_univ a)⟩
      map_add' := fun g h => by
        funext a
        ext1
        simp [map_add]
      map_smul' := fun r g => by
        funext a
        ext1
        simp [map_smul] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, hg⟩ hΦ
    have h_threshold_le_t : T g = 0 := by
      funext a x
      exact congrArg (fun w : Fin e → Submodule.span ℂ A => ((w a : Submodule.span ℂ A) : X → ℂ) x) hΦ
    obtain ⟨h_span_preserves_2, h_span_preserves⟩ := span_preserves_property_and_vanishing P (fun f hf => ⟨hf.1, hf.2.1⟩) hg
    have hcont := h_lintegral_change.2.2.2.2.2.1 g h_span_preserves_2
    have heq : EqOn g 0 P.Ω := by
      refine EqOn.of_subset_closure (s := π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) ?_ hcont continuousOn_const
        (fun z hz => hz.1) h_second_component_17
      intro z hz
      have := existence_of_differentiable_determinant_function g h_threshold_le_t z hz.1
      exact (mul_eq_zero.mp this).resolve_left hz.2
    ext1
    funext z
    by_cases hz : z ∈ P.Ω
    · exact heq hz
    · exact h_span_preserves z hz
  calc dim (P.submatrix_adjugate_row (ψ ∘ π)) ≤ Module.finrank ℂ (Fin e → Submodule.span ℂ A) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = e * dim A := by
        rw [Module.finrank_pi_fintype]
        simp [dim]

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.holomorphic_lift_algebra
